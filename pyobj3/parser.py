"""
Mixfix term parser.

A memoising span parser: ``span(i, j)`` returns every way of reading tokens
``i..j-1`` as a term.  Operator patterns are matched directly against token
spans, argument slots obey the operator's precedence/gather limits, and the
sorts of the arguments select the lowest applicable rank of overloaded
operators.  Where an argument is of a sort that merely lives in the same
connected component as the slot's sort, a retract is inserted (this is how
OBJ3 handles partial functions such as ``p_ : NzNat -> Nat``).  Parses that
need no retracts win over ones that do. among the rest the least sorts win
"""
from __future__ import annotations

from .core import Operator, Term, Var, App, retract_op
from .builtins import make_literal_from_token
from .errors import ParseError


class Candidate:
    __slots__ = ("term", "prec", "retracts")

    def __init__(self, term, prec, retracts):
        self.term, self.prec, self.retracts = term, prec, retracts


class Parser:
    def __init__(self, module, extra_vars=None):
        self.module = module
        flat = module.flat()
        self.order = flat.order
        self.ops = [op for op in flat.ops if op.form]
        self.vars = dict(flat.vars)
        if extra_vars:
            self.vars.update(extra_vars)
        self.sort_names = flat.sort_by_name
        # For each operator, the minimum number of tokens its form needs from
        # item k onward; lets _apply stop trying splits that cannot fit
        self.min_rest: dict[int, list[int]] = {}
        for op in self.ops:
            self.min_rest[op.uid] = self._rest_lengths(op)
        self.tokens: list[str] = []
        self.memo: dict = {}

    @staticmethod
    def _rest_lengths(op):
        """needed[k] = minimum number of tokens used by form items k, k+1, ..."""
        length = len(op.form)
        needed = [0] * (length + 1)
        for k in range(length - 1, -1, -1):
            needed[k] = needed[k + 1] + 1
        return needed

    def parse(self, tokens: list[str]) -> list[Candidate]:
        self.tokens = list(tokens)
        self.memo = {}
        if not self.tokens:
            raise ParseError("empty term")
        self._prepare_balance()
        candidates = self.span(0, len(self.tokens))
        return self.select(candidates)

    def _prepare_balance(self):
        """Depth array and 'next smaller' table so that span(i, j) can reject
        unbalanced token ranges immediately."""
        tokens = self.tokens
        n = len(tokens)
        depth = [0] * (n + 1)
        for pos, token in enumerate(tokens):
            depth[pos + 1] = depth[pos] + (1 if token == "(" else -1 if token == ")" else 0)
        next_smaller = [n + 1] * (n + 1)
        stack: list[int] = []
        for pos in range(n + 1):
            while stack and depth[pos] < depth[stack[-1]]:
                next_smaller[stack.pop()] = pos
            stack.append(pos)
        self._depth, self._next_smaller = depth, next_smaller

    def parse_one(self, tokens, what="term") -> Term:
        candidates = self.parse(tokens)
        if not candidates:
            raise ParseError("no parse for %s: %s" % (what, " ".join(tokens)))
        if len(candidates) > 1:
            from .printer import term_to_str
            alts = "; ".join(term_to_str(cand.term, self.module) for cand in candidates[:4])
            raise ParseError("ambiguous %s: %s  (alternatives: %s)"
                             % (what, " ".join(tokens), alts))
        return candidates[0].term

    def select(self, candidates: list[Candidate]) -> list[Candidate]:
        if not candidates:
            return []
        fewest_retracts = min(cand.retracts for cand in candidates)
        candidates = [cand for cand in candidates if cand.retracts == fewest_retracts]
        sorts = [self.module.sort_of(cand.term) for cand in candidates]
        kept = []
        for cand, sort in zip(candidates, sorts):
            if not any(self.order.lt(other_sort, sort) for other_sort in sorts):
                kept.append(cand)
        return kept

    def span(self, start: int, end: int) -> list[Candidate]:
        key = (start, end)
        cached = self.memo.get(key)
        if cached is not None:
            return cached
        if self._depth[start] != self._depth[end] or end >= self._next_smaller[start]:
            self.memo[key] = []  # unbalanced parentheses
            return self.memo[key]
        # Provisional entry: a span that (through a unary-operator cycle) asks for
        # itself gets no candidates instead of recursing forever
        self.memo[key] = []
        found: dict[Term, Candidate] = {}

        def add_candidate(term, prec, retracts):
            old = found.get(term)
            if old is None or retracts < old.retracts:
                found[term] = Candidate(term, prec, retracts)

        tokens = self.tokens
        if end - start == 1:
            self._atom(tokens[start], add_candidate)
        if tokens[start] == "(" and tokens[end - 1] == ")" and end - start >= 3:
            for cand in self.span(start + 1, end - 1):
                add_candidate(cand.term, 0, cand.retracts)
        # (term).Sort  restricts a term to a sort
        if end - start >= 3 and tokens[end - 1].startswith(".") and len(tokens[end - 1]) > 1 \
                and tokens[end - 2] == ")" and tokens[start] == "(":
            sort_name = tokens[end - 1][1:]
            for cand in self.span(start + 1, end - 2):
                for sort in self.sort_names.get(sort_name, []):
                    if self.order.leq(self.module.sort_of(cand.term), sort):
                        add_candidate(cand.term, 0, cand.retracts)
        # Try every mixfix operator whose first and last literal tokens match the
        # span's ends and whose form is short enough to fit
        for op in self.ops:
            form = op.form
            first_item, last_item = form[0], form[-1]
            if first_item[0] == "t" and first_item[1] != tokens[start]:
                continue
            if last_item[0] == "t" and last_item[1] != tokens[end - 1]:
                continue
            if len(form) > end - start:
                continue
            self._apply(op, start, end, add_candidate)
        result = list(found.values())
        self.memo[key] = result
        return result

    def _atom(self, token: str, add_candidate):
        variable = self.vars.get(token)
        if variable is not None:
            add_candidate(variable, 0, 0)
        elif ":" in token[1:-1]:
            name, _, sort_name = token.partition(":")
            if name and sort_name in self.sort_names:
                add_candidate(Var(name, self.sort_names[sort_name][-1]), 0, 0)
        literal = make_literal_from_token(self.module, token)
        if literal is not None:
            add_candidate(literal, 0, 0)
        # (constants are handled in span(): ordinary operators with an all-token form)

    def _apply(self, op: Operator, start: int, end: int, add_candidate):
        form = op.form
        tokens = self.tokens
        form_len = len(form)
        order = self.order
        module = self.module
        min_rest = self.min_rest[op.uid]
        results: list[list[Candidate]] = []

        # Walk the operator's form left to right.  Literal items must match the
        # token at ``pos``; argument slots try every split point where the next
        # literal token (or the end of the span) allows the slot to stop
        def rec(form_index, pos, chosen):
            if form_index == form_len:
                if pos == end:
                    results.append(list(chosen))
                return
            item = form[form_index]
            if item[0] == "t":
                if pos < end and tokens[pos] == item[1]:
                    rec(form_index + 1, pos + 1, chosen)
                return
            limit = item[1]
            if form_index + 1 == form_len:
                end_positions = [end] if pos < end else []
            else:
                next_item = form[form_index + 1]
                latest_end = end - min_rest[form_index + 1] + 1
                if next_item[0] == "t":
                    end_positions = [k for k in range(pos + 1, latest_end) if tokens[k] == next_item[1]]
                else:
                    end_positions = range(pos + 1, latest_end)
            for k in end_positions:
                if (pos, k) == (start, end):
                    continue # an argument cannot be the whole span
                for cand in self.span(pos, k):
                    if cand.prec <= limit:
                        chosen.append(cand)
                        rec(form_index + 1, k, chosen)
                        chosen.pop()

        rec(0, start, [])
        # Other declarations of the same overloaded operator
        family = module.flat().fam_members.get(op.fam, ()) if op.kind is None else ()

        def fits_exactly(rank, arg_sorts):
            """Do the argument sorts fit ``rank`` without inserting retracts?"""
            return len(rank.arity) == len(arg_sorts) and all(
                order.leq(arg_sort, declared) for arg_sort, declared in zip(arg_sorts, rank.arity))

        for arg_cands in results:
            arg_sorts = [module.sort_of(cand.term) for cand in arg_cands]
            # If this rank would need retracts but another rank of the same
            # operator accepts the arguments as they are, that other rank is the
            # right reading, so skip this one
            if len(family) > 1 and not fits_exactly(op, arg_sorts) \
                    and any(fits_exactly(other, arg_sorts) for other in family):
                continue
            args = []
            retracts = 0
            usable = True
            for cand, arg_sort, declared_sort in zip(arg_cands, arg_sorts, op.arity):
                retracts += cand.retracts
                if order.leq(arg_sort, declared_sort):
                    args.append(cand.term)
                elif order.same_component(arg_sort, declared_sort):
                    # Same kind but too big a sort: wrap the argument in a
                    # retract, e.g. p(N) for p : NzNat -> Nat applied to a Nat
                    from_sort = arg_sort if order.lt(declared_sort, arg_sort) \
                        else order.lub(arg_sort, declared_sort)
                    args.append(App(retract_op(from_sort, declared_sort), (cand.term,)))
                    retracts += 1
                else:
                    usable = False
                    break
            if not usable:
                continue
            if op.kind is None:
                # Use the lowest declaration the actual argument sorts allow, so
                # the term gets its least sort
                lowest, _ = module.lowest_rank(op, tuple(module.sort_of(arg) for arg in args))
            else:
                lowest = op
            add_candidate(App(lowest, args), op.prec, retracts)
