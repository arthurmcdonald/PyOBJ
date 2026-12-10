"""
Stepwise rewriting: ``start``, ``apply``, ``show pending``, ``show rule``.

OBJ3 lets you drive a computation by hand::

    start  (1 + 2) * 3 .
    apply  .1 at (1) .                 *** rule number 1 of the last module
    apply  -NAT.assoc with X = 1 within term .
    apply  red at term .
    show   term .

The Lisp original mutated terms destructively and kept the selection as a
pointer into the term.  Terms are immutable here, so a selection is a pair
``(subterm, put)`` where ``put(new)`` rebuilds the whole term with ``new`` in
place of the subterm.

Rule specifications are ``[-][Module].N`` or ``[-][Module].label`` (``-``
applies the rule right-to-left), plus the special actions ``red`` /
``reduction``, ``print``, ``retr`` and ``-retr with sort S``.  Selectors are
``term`` / ``top``, ``(i j ...)`` (argument path), ``[m..n]`` (a segment of an
associative list) and ``{i, j, ...}`` (a sub-multiset of an AC list); chained
with ``of`` they read right to left: ``(1) of (2)`` is argument 1 of argument 2.

Rules with a condition do not fire directly: the focus *shifts* to the
instantiated condition (``condition(1) Bool: ...``).  Rewrite it to ``true``
and the original rule is applied; rewrite it to ``false`` and it is dropped.
"""
from __future__ import annotations

from typing import Optional

from .core import Var, App, Term, retract_op, subst, term_vars
from .errors import ObjError
from .printer import term_to_str

HELP = """Apply a selected rule, possibly with an instantiation, to selected subterm(s).
Syntax:
    apply { reduction | red | print | retr | -retr with sort <Sort> |
      <RuleSpec> [ with {<variable> = <expr>}... ] }
      [ at | within ] <Selector> { of <Selector> } ... .
    <RuleSpec> ::= [-]<ModId>.<RuleId> | [-].<RuleId>
    <RuleId> ::= <Natural> | <Id>
    <Selector> ::= term | top | (<Natural>...) |
         '[' <Natural> [ .. <Natural> ] ']' | '{' <Natural> {, <Natural>}... '}'"""


class _Shift(Exception):
    """A conditional rule fired: carries the context while unwinding."""
    def __init__(self, entry, put):
        self.entry = entry
        self.put = put


class Rule:
    """A (possibly reversed or instantiated) equation used as a rewrite rule."""
    def __init__(self, lhs, rhs, cond, eq=None):
        self.lhs, self.rhs, self.cond, self.eq = lhs, rhs, cond, eq

    @property
    def builtin(self):
        return self.eq is not None and self.eq.py is not None


class Special:
    """The built-in actions ``retr`` and ``-retr with sort S``."""
    def __init__(self, kind, sort=None):
        self.kind, self.sort = kind, sort


class Proof:
    """State and commands of a stepwise session; the term and the stack of
    pending conditions live on the interpreter (``last_term``, ``action_stack``)."""
    def __init__(self, interpreter):
        self.interpreter = interpreter

    @property
    def module(self):
        return self.interpreter.current_module()

    @property
    def engine(self):
        return self.interpreter.get_engine(self.module)

    def say(self, text=""):
        self.interpreter.say(text)

    def show(self, term, module=None):
        """``Sort: term`` as printed after each step."""
        module = module or self.module
        return "%s: %s" % (module.sort_of(term).name, term_to_str(term, module, True))

    def display(self):
        depth = len(self.interpreter.action_stack)
        prefix = "condition(%d) " % depth if depth else "result "
        self.say(prefix + self.show(self.interpreter.last_term))

    # Start
    def start(self, words):
        module = self.interpreter.current_module()
        term = self.interpreter.parse_in(module, words)
        self.interpreter.action_stack = []
        self.interpreter.last_term, self.interpreter.last_term_module = term, module

    # Rules
    def module_rules(self, module):
        rules = list(module.eqs)
        for imported in reversed(module.closure()[:-1]):
            rules.extend(imported.eqs)
        return rules

    def find_rule(self, spec: str) -> Rule:
        reversed_rule = spec.startswith("-")
        body = spec[1:] if reversed_rule else spec
        dot = body.rfind(".")
        if dot < 0 or not body[dot + 1:]:
            raise ObjError("Error: rule number missing" if dot >= 0 else
                           "Error: action specification is not meaningful: " + spec)
        module_name, rule_id = body[:dot], body[dot + 1:]
        module = self.module
        if module_name and not (module.name == "%" and module.imports
                          and module.imports[0][1].name == module_name):
            module = self.interpreter.eval_modexp([module_name])
        rules = self.module_rules(module)
        if rule_id.isdigit():
            number = int(rule_id)
            if not 1 <= number <= len(rules):
                raise ObjError("Error: rule selected doesn't exist")
            equation = rules[number - 1]
        else:
            found = [candidate for candidate in rules if candidate.label == rule_id]
            if not found:
                raise ObjError("No rule with label: " + rule_id)
            if len(found) > 1:
                raise ObjError("no unique rule with label: " + rule_id)
            equation = found[0]
        if reversed_rule:
            if equation.py is not None:
                raise ObjError("This rule cannot be applied reversed.")
            return Rule(equation.rhs, equation.lhs, equation.cond, None)
        return Rule(equation.lhs, equation.rhs, equation.cond, equation)

    def show_rules(self, module, include_imports=False):
        own_count = len(module.eqs)
        for i, equation in enumerate(self.module_rules(module), 1):
            if i > own_count and not include_imports:
                break
            label = "[%s] " % equation.label if equation.label else ""
            self.say("%d. %s%s ." % (i, label, self.interpreter.rule_text(equation, module)))

    def show_rule(self, words):
        if not words:
            raise ObjError("show rule: rule specification expected")
        spec = words[0]
        if spec in ("red", "reduction"):
            return self.say("special rule for reduction of a selected subterm")
        if spec == "print":
            return self.say("special rule to print the selected subterm")
        if spec == "retr":
            return self.say("special rule which eliminates retracts: r:B>A(X:A) = X:A")
        if spec == "-retr":
            return self.say("special rule for the introduction of retracts; must specify "
                            "sort: -retr with sort B gives X:A = r:B>A(X:A)")
        rule = self.find_rule(spec)
        module = self.module
        text = "%s = %s" % (term_to_str(rule.lhs, module, True), term_to_str(rule.rhs, module, True))
        if rule.cond is not None:
            text += " if " + term_to_str(rule.cond, module, True)
        self.say("rule " + spec)
        self.say("  " + text)

    def show_pending(self):
        stack = self.interpreter.action_stack
        self.say("pending actions")
        if not stack:
            return self.say("  none")
        module = self.module
        for depth, entry in enumerate(stack, 1):
            indent = "   " * (depth - 1)
            self.say("%s%3d| in %s" % (indent, depth, term_to_str(entry["whole"], module, True)))
            self.say("%s   | rule %s = %s" % (indent, term_to_str(entry["rule"].lhs, module, True),
                                             term_to_str(entry["rule"].rhs, module, True)))
            self.say("%s   | condition %s  replacement %s" % (
                indent, term_to_str(entry["cond"], module, True), term_to_str(entry["rhs"], module, True)))

    # Selection
    def select(self, root: Term, selectors):
        """Resolve a chain of selectors against ``root``.

        Returns ``(sort, subterm, put)``: the subterm selected, the sort it
        is expected to have, and a function that rebuilds the whole term
        around a replacement for it.  Selectors are applied right to left
        (``(1) of (2)`` descends into argument 2 first)."""
        engine = self.engine
        sort = self.module.find_sort("Universal")
        subterm, put = root, (lambda x: x)
        for kind, values in reversed(selectors):
            if kind == "top":
                subterm, put, sort = root, (lambda x: x), sort
                continue
            if kind == "path":
                for i in values:
                    if type(subterm) is not App or not 1 <= i <= len(subterm.args):
                        self.say("Warning: selection of occurrence not correct")
                        break
                    sort = subterm.op.arity[i - 1] if i - 1 < len(subterm.op.arity) else sort
                    subterm, put = self._descend(subterm, put, i - 1)
                continue
            if type(subterm) is not App:
                self.say("Warning: top operator is not associative"
                         + (" and commutative" if kind == "set" else ""))
                continue
            theory = engine.theory(subterm.op)
            if kind == "seg":
                first, last = values
                items = engine.items(subterm, subterm.op) if theory.assoc else []
                if not theory.assoc:
                    self.say("Warning: top operator is not associative")
                    continue
                if not (1 <= first <= last <= len(items)):
                    self.say("Warning: error in selection of subsequence")
                    continue
                if first == 1 and last == len(items):
                    continue
                op, outer_put = subterm.op, put
                chosen = engine.rebuild(op, items[first - 1:last])
                before, after = items[:first - 1], items[last:]
                # New put: splice the replacement back between the untouched ends.
                put = (lambda replacement, op=op, outer_put=outer_put, before=before, after=after:
                       outer_put(engine.rebuild(op, before + [replacement] + after)))
                subterm, sort = chosen, op.arity[0]
            else:  # set
                if not (theory.assoc and theory.comm):
                    self.say("Warning: top operator is not associative and commutative")
                    continue
                items = engine.items(subterm, subterm.op)
                chosen_positions = []
                out_of_range = False
                for i in values:
                    if 1 <= i <= len(items) and i not in chosen_positions:
                        chosen_positions.append(i)
                    elif not 1 <= i <= len(items):
                        out_of_range = True
                if out_of_range:
                    self.say("Warning: error in selection of subterms")
                unchosen = [x for k, x in enumerate(items, 1) if k not in chosen_positions]
                if not unchosen or not chosen_positions:
                    continue
                op, outer_put = subterm.op, put
                chosen = engine.rebuild(op, [items[i - 1] for i in chosen_positions])
                # AC: order is irrelevant, so the replacement just joins the unchosen items.
                put = (lambda replacement, op=op, outer_put=outer_put, unchosen=unchosen:
                       outer_put(engine.rebuild(op, [replacement] + unchosen)))
                subterm, sort = chosen, op.arity[0]
        return sort, subterm, put

    @staticmethod
    def _descend(term: App, put, index):
        def put_here(replacement, term=term, index=index, put=put):
            return put(App(term.op, term.args[:index] + (replacement,) + term.args[index + 1:]))
        return term.args[index], put_here

    # Applying one rule at one place
    def _retract_to(self, sort, term):
        module = self.module
        if module.order.leq(module.sort_of(term), sort):
            return term
        return App(retract_op(module.sort_of(term), sort), (term,))

    def _apply_special(self, special: Special, sort, term) -> Optional[Term]:
        module = self.module
        if special.kind == "retr":
            if type(term) is App and term.op.kind == "retract" and \
                    module.order.leq(module.sort_of(term.args[0]), term.op.coarity):
                return self._retract_to(sort, term.args[0])
            return None
        term_sort = module.sort_of(term)
        order = module.order
        if order.same_component(term_sort, special.sort) and not order.leq(term_sort, special.sort):
            return self._retract_to(sort, App(retract_op(term_sort, special.sort), (term,)))
        return None

    def _first_match(self, rule: Rule, term: Term):
        """Match ``rule`` at the root of ``term``; return the first usable
        ``(replacement, instantiated condition or None)``, else None."""
        engine = self.engine
        lhs = rule.lhs
        if type(lhs) is Var:
            if engine.sort_ok(term, lhs.sort):
                matches = [({lhs: term}, None)]
            else:
                return None
        elif type(term) is App:
            matches = engine.match_top(lhs, term)
        else:
            return None
        from .engine import _Fail
        for substitution, leftover in matches:
            if rule.builtin:
                result = engine._fire(rule.eq, substitution)
                if result is None:
                    continue
                cond = None
            else:
                result = subst(rule.rhs, substitution)
                cond = None
                if rule.cond is not None and rule.cond != engine.true:
                    cond = subst(rule.cond, substitution)
            if leftover:
                try:
                    result = engine.plug(term.op, leftover, result)
                except _Fail:
                    continue
            return result, cond
        return None

    def _try(self, rule, sort, term, put) -> Optional[Term]:
        """Apply at ``t``; returns the replacement, or None if not applicable.
        Raises _Shift for conditional rules."""
        if isinstance(rule, Special):
            return self._apply_special(rule, sort, term)
        outcome = self._first_match(rule, term)
        if outcome is None:
            return None
        result, cond = outcome
        result = self._retract_to(sort, result)
        if cond is None:
            return result
        self.say("shifting focus to condition")
        raise _Shift({"whole": put(term), "rule": rule, "cond": cond, "rhs": result}, put)

    def _within(self, rule, sort, term, put):
        """Rewrite every outermost matching position; returns new term."""
        result = self._try(rule, sort, term, put)
        if result is not None:
            self.applied = True
            return result
        if type(term) is not App or not term.args:
            return term
        args = list(term.args)
        for index in range(len(args)):
            arg_sort = term.op.arity[index] if index < len(term.op.arity) else sort
            snapshot = list(args)

            # Defaults bind this iteration's values (the loop variable changes).
            def put_arg(replacement, index=index, snapshot=snapshot, term=term, put=put):
                new_args = list(snapshot)
                new_args[index] = replacement
                return put(App(term.op, tuple(new_args)))
            args[index] = self._within(rule, arg_sort, args[index], put_arg)
        unchanged = all(new is old for new, old in zip(args, term.args))
        return term if unchanged else App(term.op, tuple(args))

    # The command
    def apply(self, words: list[str]):
        if words == ["?"]:
            return self.say(HELP)
        interpreter = self.interpreter
        if interpreter.last_term is None:
            raise ObjError("term is not defined")
        if not words:
            raise ObjError("apply: action expected")
        action, rest = words[0], words[1:]
        substitution_tokens, sort_name = [], None
        if action == "-retr":
            if rest[:2] != ["with", "sort"] or len(rest) < 3:
                raise ObjError("in a -retr, a sort must be given: -retr with sort S")
            sort_name = rest[2]
            rest = rest[3:]
        elif rest and rest[0] == "with":
            pos = 1
            nesting = 0
            while pos < len(rest):
                if rest[pos] in ("(", "[", "{"):
                    nesting += 1
                elif rest[pos] in (")", "]", "}"):
                    nesting -= 1
                elif nesting == 0 and rest[pos] in ("at", "within"):
                    break
                pos += 1
            substitution_tokens, rest = rest[1:pos], rest[pos:]
        mode = "at"
        if rest and rest[0] in ("at", "within"):
            mode, rest = rest[0], rest[1:]
        selectors = self.parse_selectors(rest)

        module = self.module
        engine = self.engine
        if action in ("red", "reduction", "print"):
            rule = action
        elif action == "retr":
            rule = Special("retr")
        elif action == "-retr":
            rule = Special("-retr", module.find_sort(sort_name))
        else:
            rule = self.find_rule(action)
            if substitution_tokens:
                rule = self.instantiate(rule, substitution_tokens)

        sort, subterm, put = self.select(interpreter.last_term, selectors)
        self.applied = True
        if rule == "red" or rule == "reduction":
            interpreter.last_term = put(engine.reduce(subterm))
        elif rule == "print":
            self.say("term " + self.show(subterm))
        else:
            self.applied = False
            try:
                if mode == "within":
                    rewritten = self._within(rule, sort, subterm, put)
                    if self.applied:
                        interpreter.last_term = put(rewritten)
                else:
                    result = self._try(rule, sort, subterm, put)
                    if result is not None:
                        self.applied = True
                        interpreter.last_term = put(result)
            except _Shift as shift:
                self.applied = True
                entry = shift.entry
                entry["put"] = shift.put
                entry["save"] = interpreter.last_term
                interpreter.action_stack.append(entry)
                interpreter.last_term = entry["cond"]
                if mode == "within":
                    self.say("applying rule only at first position found: "
                             + term_to_str(entry["whole"], module, True))
            if not self.applied:
                self.say("Warning: rule not applied")
        self.final()
        self.display()

    def final(self):
        """If the condition being proved has become true or false, pop back to
        the enclosing context (applying the rule if it was true)."""
        interpreter = self.interpreter
        stack = interpreter.action_stack
        if not stack:
            return
        engine = self.engine
        if engine.true is not None and interpreter.last_term == engine.true:
            self.display()
            self.say("condition is satisfied, applying rule")
            self.say("shifting focus back to previous context")
            entry = stack.pop()
            interpreter.last_term = entry["put"](entry["rhs"])
        elif engine.false is not None and interpreter.last_term == engine.false:
            self.display()
            self.say("condition is not satisfied, rule not applied")
            self.say("shifting focus back to previous context")
            entry = stack.pop()
            interpreter.last_term = entry["whole"]

    def instantiate(self, rule: Rule, toks) -> Rule:
        if rule.builtin:
            raise ObjError("Error: cannot instantiate built-in rules")
        from .modbuild import split_depth0
        variables = term_vars(rule.lhs)
        term_vars(rule.rhs, variables)
        if rule.cond is not None:
            term_vars(rule.cond, variables)
        substitution = {}
        module = self.module
        for part in split_depth0(toks, ","):
            if len(part) < 3 or part[1] != "=":
                raise ObjError("Error: specified substitution contains an error")
            variable = variables.get(part[0])
            if variable is None:
                self.say("No such variable in rule: " + part[0])
                raise ObjError("Error: specified substitution contains an error")
            value = self.interpreter.parse_in(module, part[2:])
            if not module.order.leq(module.sort_of(value), variable.sort):
                self.say("Warning: term sort is incompatible with variable sort")
                value = App(retract_op(module.sort_of(value), variable.sort), (value,))
            substitution[variable] = value
        return Rule(subst(rule.lhs, substitution), subst(rule.rhs, substitution),
                    None if rule.cond is None else subst(rule.cond, substitution), None)

    # Selector syntax
    def parse_selectors(self, toks):
        selectors, i, count = [], 0, len(toks)

        def close(closer, i):
            try:
                return toks.index(closer, i)
            except ValueError:
                raise ObjError("Error: selector is missing its closing %s" % closer)

        def num(word):
            try:
                return int(word)
            except ValueError:
                raise ObjError("Error: bad selector, number expected: " + word)
        while i < count:
            token = toks[i]
            if token == "of":
                i += 1
            elif token in ("term", "top"):
                selectors.append(("top", None))
                i += 1
            elif token == "(":
                end = close(")", i)
                selectors.append(("path", [num(word) for word in toks[i + 1:end]]))
                i = end + 1
            elif token == "[":
                end = close("]", i)
                body = []
                for word in toks[i + 1:end]:
                    body.extend(piece for piece in word.split("..") if piece)
                if not 1 <= len(body) <= 2:
                    raise ObjError("Error: bad selector [ ... ]")
                first = num(body[0])
                selectors.append(("seg", (first, num(body[-1]))))
                i = end + 1
            elif token == "{":
                end = close("}", i)
                selectors.append(("set", [num(word) for word in toks[i + 1:end] if word != ","]))
                i = end + 1
            else:
                raise ObjError("Error: selector expected, got: " + token)
        return selectors
