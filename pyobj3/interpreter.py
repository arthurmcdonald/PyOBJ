"""
The OBJ3 top-level: reads commands, defines modules, reduces terms.
"""
from __future__ import annotations

import os
import subprocess
import sys
from typing import Optional

from .core import Operator, Term, Equation
from .errors import ObjError, ParseError
from .lexer import Token, tokenize, line_end
from .module import Module
from .modbuild import (Builder, EQ_KEYWORDS, IMPORT_KEYWORDS, split_depth0, find_depth0)
from .parser import Parser
from .printer import term_to_str
from .engine import Engine
from . import modexp
from .proof import Proof
from .trace import Tracer

BANNER = "=" * 42
END_MARKERS = {"endo", "endth", "endm", "jbo", "endv"}
MODULE_ITEMS = (set(EQ_KEYWORDS) | set(IMPORT_KEYWORDS) | {
    "sort", "sorts", "subsort", "subsorts", "bsort", "psort", "principal-sort",
    "op", "ops", "var", "vars", "let", "dfn", "define", "as", "op-as", "vars-of"})
PRELUDE_PATH = os.path.join(os.path.dirname(__file__), "prelude.obj")


class Quit(Exception):
    """Raised by ``quit`` to leave the command loop."""


class Interpreter:
    """Holds the session: defined modules and views, current module, settings,
    and the command dispatcher.  Commands are run token by token from text."""

    def __init__(self, out=None, prelude: bool = True):
        self.out = out or sys.stdout
        self.modules: dict[str, Module] = {}
        self._sum_modules: dict[str, Module] = {}
        self.views: dict[str, modexp.View] = {}
        self._derived_modules: dict[tuple, Module] = {}
        self._auto_views: dict[tuple, modexp.View] = {}
        self._current_params: dict[str, modexp.ParamInfo] = {}
        self._pending_label: Optional[str] = None
        self.action_stack: list = []
        self.proof = Proof(self)
        self.tracer = Tracer(self)
        self.saved_states: dict = {}
        self.red_loop: Optional[Module] = None
        self.red_loop_first = True
        self.last_module: Optional[Module] = None
        self.open_module: Optional[Module] = None
        self.last_before_open: Optional[Module] = None
        self.builder = Builder(self)
        self.top_level = False
        self.quiet = False
        self.include_bool = True
        # settings
        self.stats = True
        self.show_retracts = False
        self.show_var_sorts = False
        self.trace = False
        self.trace_whole = False
        self.verbose = False
        self.input_level = 0
        self.last_term: Optional[Term] = None
        self.last_term_module: Optional[Module] = None
        self._pos = 0   # token index where the current command ended (used for error recovery)
        self.cwd = os.getcwd()
        if prelude:
            self.load_prelude()

    def _banners_on(self) -> bool:
        """Banner lines separate commands when reading a file, but not for
        top-level (interactive) input or while quiet."""
        return not (self.top_level or self.quiet)

    # Output
    def say(self, text: str = ""):
        self.out.write(text + "\n")

    # Prelude
    def load_prelude(self):
        with open(PRELUDE_PATH, encoding="utf-8") as prelude_file:
            text = prelude_file.read()
        saved_quiet = self.quiet
        self.quiet = True
        self.include_bool = False # the prelude defines BOOL itself
        try:
            self.run_text(text, top_level=False)
        finally:
            self.quiet = saved_quiet
            self.include_bool = True
        self.last_module = None

    # Modules
    def get_module(self, name: str) -> Module:
        module = self.modules.get(name)
        if module is None:
            raise ObjError("undefined module %s" % name)
        return module

    def eval_modexp(self, tokens: list[str]) -> Module:
        """Evaluate a module expression: a name, ``open``, ``A + B`` (sum),
        ``M * (renaming)`` or ``M[view, ...]`` (instantiation).  Derived modules
        are cached so the same expression always yields the same module object."""
        tokens = list(tokens)
        while len(tokens) >= 2 and tokens[0] == "(" and tokens[-1] == ")":
            depth, enclosing = 0, True
            for i, token in enumerate(tokens):
                depth += (token == "(") - (token == ")")
                if depth == 0 and i < len(tokens) - 1:
                    enclosing = False
                    break
            if not enclosing:
                break
            tokens = tokens[1:-1]
        if not tokens:
            raise ObjError("empty module expression")
        if tokens == ["open"]:
            if self.open_module is None:
                raise ObjError("no module is open")
            return self.open_module
        # Sums are built once per distinct list of summands.
        parts = split_depth0(tokens, "+")
        if len(parts) > 1:
            modules = [self.eval_modexp(part) for part in parts]
            name = " + ".join(module.name for module in modules)
            total = self._sum_modules.get(name)
            if total is None or any(a is not b for (_, a), b in zip(total.imports, modules)):
                total = Module(name, "obj")
                for module in modules:
                    total.add_import("including", module)
                self._sum_modules[name] = total
            return total
        star_pos = find_depth0(tokens, "*")
        if star_pos >= 0:
            return self._rename(tokens, star_pos)
        if len(tokens) == 1:
            return self.get_module(tokens[0])
        if len(tokens) >= 4 and tokens[1] == "[" and tokens[-1] == "]":
            return self._instantiate(tokens)
        raise ObjError("unsupported module expression: %s" % " ".join(tokens))

    # Renaming, views, instantiation
    def _rename(self, tokens, star_pos):
        base = self.eval_modexp(tokens[:star_pos])
        rest = tokens[star_pos + 1:]
        if len(rest) < 2 or rest[0] != "(" or rest[-1] != ")":
            raise ObjError("renaming syntax: M * ( sort A to B, op f to g, ... )")
        renamings = modexp.parse_renaming(rest[1:-1])
        # Cache key holds the module object itself (not id()) so it stays alive.
        key = ("ren", base, repr(renamings))
        renamed = self._derived_modules.get(key)
        if renamed is None:
            name = "%s * (%s)" % (base.name, " ".join(rest[1:-1]))
            renamed = modexp.rename_module(base, renamings, name)
            self._derived_modules[key] = renamed
        return renamed

    def _view_arg(self, tokens, theory, param_name):
        """Resolve one instantiation argument to a View from ``theory``.  An
        argument that names a view is used as is; one that names a parameter of
        the module being defined, or a plain module, gets an automatically
        built default view (same-named sorts and operators)."""
        if len(tokens) == 1:
            name = tokens[0]
            if name in self.views:
                return self.views[name]
            if name in self._current_params:
                param = self._current_params[name]
                key = ("param", theory, param.copy)
                view = self._auto_views.get(key)
                if view is None:
                    view = modexp.build_view(name, theory, param.copy, [], hint=name)
                    self._auto_views[key] = view
                return view
        target = self.eval_modexp(tokens)
        key = ("mod", theory, target)
        view = self._auto_views.get(key)
        if view is None:
            view = modexp.build_view(target.name, theory, target, [])
            self._auto_views[key] = view
        return view

    def _instantiate(self, tokens):
        parameterized = self.get_module(tokens[0])
        if not parameterized.params:
            raise ObjError("module %s has no parameters" % parameterized.name)
        args = split_depth0(tokens[2:-1], ",")
        if len(args) != len(parameterized.params):
            raise ObjError("module %s has %d parameter(s) but %d argument(s) were given"
                           % (parameterized.name, len(parameterized.params), len(args)))
        views = [self._view_arg(arg, param.theory, param.name) for arg, param in zip(args, parameterized.params)]
        key = ("inst", parameterized, tuple(views))      # objects, not ids: keeps them alive
        instance = self._derived_modules.get(key)
        if instance is None:
            name = "%s[%s]" % (parameterized.name, ", ".join(" ".join(arg) for arg in args))
            instance = modexp.instantiate(parameterized, views, name)
            self._derived_modules[key] = instance
        return instance

    def _define_view(self, source, tokens, i):
        count = len(tokens)
        end_pos = i + 1
        while end_pos < count and tokens[end_pos].text != "endv":
            end_pos += 1
        if end_pos >= count:
            self._pos = count
            raise ObjError("view: missing endv")
        self._pos = end_pos + 1
        header = [token.text for token in tokens[i + 1:end_pos]]
        try:
            from_pos, to_pos, is_pos = header.index("from"), header.index("to"), header.index("is")
        except ValueError:
            raise ObjError("view syntax: view NAME from THEORY to MODULE is ... endv")
        name = " ".join(header[:from_pos])
        theory = self.eval_modexp(header[from_pos + 1:to_pos])
        if theory.kind != "th":
            raise ObjError("view %s: %s is not a theory" % (name, theory.name))
        target = self.eval_modexp(header[to_pos + 1:is_pos])
        statements = []
        body = header[is_pos + 1:]
        for statement in split_depth0(body, "."):
            if statement:
                statements.append((statement[0], statement[1:]))
        if self._banners_on():
            self.say(BANNER)
            self.say("view %s" % name)
        self.views[name] = modexp.build_view(name, theory, target, statements)
        self._auto_views.clear()
        return end_pos + 1

    def current_module(self) -> Module:
        if self.open_module is not None:
            return self.open_module
        if self.last_module is None:
            raise ObjError("no current module")
        return self.last_module

    # Driver
    def run_text(self, text: str, top_level: bool = False):
        tokens = tokenize(text)
        saved_top_level = self.top_level
        self.top_level = top_level
        try:
            self._run_tokens(text, tokens)
        finally:
            self.top_level = saved_top_level

    def run_file(self, path: str):
        full = path
        if not os.path.isfile(full) and os.path.isfile(full + ".obj"):
            full = full + ".obj"
        if not os.path.isfile(full):
            raise ObjError("Cannot find file: %s" % path)
        if self.input_level > 10:
            raise ObjError("input nesting is too deep (probable input loop)")
        with open(full, encoding="utf-8", errors="replace") as handle:
            text = handle.read()
        self.input_level += 1
        try:
            self.run_text(text, top_level=False)
        finally:
            self.input_level -= 1

    def _run_tokens(self, source: str, tokens: list[Token]):
        i, count = 0, len(tokens)
        while i < count:
            try:
                i = self._command(source, tokens, i)
            except Quit:
                raise       # Quit is an Exception subclass: keep it from the catch-all below
            except ObjError as error:
                self.say(str(error))
                i = self._recover(tokens, i)
            except RecursionError:
                self.say("Error: term too deeply nested (recursion limit)")
                i = self._recover(tokens, i)
            except Exception as error:      # a bug in the port: report, keep the session alive
                self.say("Internal error (%s: %s) -- please report this input"
                         % (type(error).__name__, error))
                i = self._recover(tokens, i)

    def _recover(self, tokens, i):
        """Where to continue after a failed command.  ``_command`` records in
        ``_pos`` how far it had read (normally just past the terminating '.'),
        so a bad command is skipped as a whole; progress is always made."""
        return min(len(tokens), max(i, self._pos))

    # One command
    def _command(self, source, tokens, i) -> int:
        """Execute the command starting at token ``i``; return the index of the
        next unread token.  ``_pos`` is kept up to date so that an error part-way
        through still skips the rest of the offending command."""
        count = len(tokens)
        keyword = tokens[i].text
        self._pos = i + 1
        banner_needed = self._banners_on()
        if self.red_loop is not None:
            return self._loop_step(tokens, i)
        if keyword in ("rl", "red-loop"):
            if i + 1 >= count:
                raise ObjError("red-loop: module name expected")
            self._pos = i + 2
            self.red_loop = self.eval_modexp([tokens[i + 1].text])
            self.red_loop_first = True
            return i + 2

        def banner(text=None):
            if banner_needed:
                self.say(BANNER)
                if text is not None:
                    self.say(text)

        if keyword in ("obj", "object", "th", "theory", "mod", "module"):
            return self._define_module(source, tokens, i, banner)
        if keyword == "view":
            return self._define_view(source, tokens, i)
        if keyword == "make":
            return self._make(source, tokens, i, banner)
        if keyword in ("red", "reduce"):
            statement, j = self._statement(tokens, i + 1)
            if banner_needed:
                self.say(BANNER)
            self.cmd_reduce([token.text for token in statement])
            return j
        if keyword in ("quit", "q", "eof"):
            raise Quit()
        if keyword in ("--->", "***>"):
            self.say(source[tokens[i].start:tokens[i].end])
            return i + 1
        if keyword == ".":
            return i + 1
        if keyword == "[":  # equation label: attached to the next equation
            j = i
            while j < count and tokens[j].text != "]":
                j += 1
            self._pending_label = " ".join(token.text for token in tokens[i + 1:j]) or None
            return j + 1
        if keyword in ("ev", "eval", "evq", "eval-quiet"):
            end = line_end(source, tokens[i].end)
            j = i + 1
            while j < count and tokens[j].start < end:
                j += 1
            expression = source[tokens[i].end:end].strip()
            if banner_needed:
                self.say(BANNER)
                self.say("%s %s" % (keyword, expression) if keyword in ("ev", "eval") else keyword)
            self.cmd_eval(expression, quiet=keyword in ("evq", "eval-quiet"))
            return j
        if keyword in ("in", "input"):
            if i + 1 >= count:
                raise ObjError("in: missing file name")
            # the file name is taken from the raw text: it may contain
            # characters ("_", "(") the tokenizer would split on
            name_start = tokens[i + 1].start
            end_pos = name_start
            while end_pos < len(source) and not source[end_pos].isspace():
                end_pos += 1
            file_name = source[name_start:end_pos].strip('"')
            if file_name.endswith(".") and not os.path.exists(file_name):
                file_name = file_name[:-1]
            j = i + 2
            while j < count and tokens[j].start < end_pos:
                j += 1
            if j < count and tokens[j].text == "." and tokens[j].start == end_pos:
                j += 1
            self._pos = j
            if banner_needed:
                self.say(BANNER)
                self.say('Reading in file : "%s"' % file_name)
            self.run_file(file_name)
            if banner_needed:
                self.say('Done reading in file: "%s"' % file_name)
            return j
        if keyword in ("open", "openr"):
            statement, j = self._statement(tokens, i + 1)
            if banner_needed:
                self.say(BANNER)
                self.say("open " + " ".join(token.text for token in statement))
            self.cmd_open([token.text for token in statement])
            return j
        if keyword == "close":
            statement, j = self._statement(tokens, i + 1)
            if banner_needed:
                self.say(BANNER)
                self.say("close")
            self.cmd_close()
            return j
        if keyword in ("show", "sh", "set", "do", "select", "parse", "test",
                  "apply", "start", "view", "compile", "run", "pwd", "ls", "cd",
                  "cls", "rl", "red-loop", "call-that", "?"):
            if keyword in ("pwd", "ls", "cls"):
                self._pos = i + 1
                self.cmd_shell(keyword, [])
                return i + 1
            statement, j = self._statement(tokens, i + 1, allow_eof=True)
            words = [token.text for token in statement]
            if banner_needed and keyword != "parse":
                self.say(BANNER)
                self.say(" ".join([keyword] + words))
            elif banner_needed:
                self.say(BANNER)
            self.cmd_misc(keyword, words)
            return j
        if keyword in MODULE_ITEMS:
            statement, j = self._statement(tokens, i + 1)
            if banner_needed:
                self.say(BANNER)
                text = source[statement[0].start:statement[-1].end].strip() if statement else ""
                self.say((keyword + " " + text).rstrip() + " .")
            self._open_item(keyword, statement, source)
            return j
        raise ObjError("Unrecognized command: %s" % keyword)

    def _loop_step(self, tokens, i):
        """One term of ``red-loop``: ``t .`` is reduced; a bare ``.``, ``q`` or
        ``quit`` leaves the loop."""
        if tokens[i].text in (".", "q", "quit", "eof"):
            self.red_loop = None
            return i + 1
        statement, j = self._statement(tokens, i, allow_eof=True)
        words = [t.text for t in statement]
        module = self.red_loop
        try:
            if not self.top_level:
                if not self.red_loop_first:
                    self.say("-" * 42)
                self.red_loop_first = False
            term = self.parse_in(module, words)
            if not self.top_level:
                self.say("reduce " + term_to_str(term, module))
            engine = self.get_engine(module)
            self.tracer.reset(module)
            result = engine.reduce(term)
            self.last_term, self.last_term_module = result, module
            self.say("result %s: %s" % (module.sort_of(result).name,
                                        term_to_str(result, module, True)))
        except ObjError as error:
            self.say(str(error))
        return j

    def _statement(self, tokens, i, allow_eof=False):
        """Tokens up to the next '.' outside parentheses (a '.' inside them is
        part of a name or number).  Returns ``(statement_tokens, next_index)``."""
        count = len(tokens)
        depth = 0
        j = i
        while j < count:
            text = tokens[j].text
            if text == "(":
                depth += 1
            elif text == ")":
                depth -= 1
            elif text == "." and depth <= 0:
                self._pos = j + 1
                return tokens[i:j], j + 1
            j += 1
        if allow_eof:
            self._pos = count
            return tokens[i:count], count
        self._pos = count
        raise ObjError("missing '.' at end of statement")

    # Definitions
    def _define_module(self, source, tokens, i, banner):
        count = len(tokens)
        keyword = tokens[i].text
        kind = "th" if keyword in ("th", "theory") else "obj"
        if i + 1 >= count:
            raise ObjError("module name expected")
        name = tokens[i + 1].text
        j = i + 2
        # find 'is' and the end marker
        is_pos = j
        while is_pos < count and tokens[is_pos].text != "is":
            is_pos += 1
        if is_pos >= count:
            self._pos = count
            raise ObjError("module %s: missing 'is'" % name)
        header = [token.text for token in tokens[j:is_pos]]
        end_pos = is_pos + 1
        while end_pos < count and tokens[end_pos].text not in END_MARKERS:
            end_pos += 1
        if end_pos >= count:
            self._pos = count
            raise ObjError("module %s: missing end marker (endo/endth)" % name)
        self._pos = end_pos + 1
        if self._banners_on():
            self.say(BANNER)
            self.say("%s %s" % (keyword, name))
        if name in self.modules and not self.quiet:
            self.say("Warning: redefining module %s" % name)
        module = Module(name, kind)
        if self.include_bool and "BOOL" in self.modules:
            module.add_import("protecting", self.modules["BOOL"])
        saved_params = self._current_params
        self._current_params = {}
        try:
            if header:
                self._add_params(module, header)
            body = tokens[is_pos + 1:end_pos]
            self._module_body(module, source, body)
            self.builder.finalize(module)
        finally:
            self._current_params = saved_params
        self.modules[name] = module
        self.last_module = module
        return end_pos + 1

    def _add_params(self, module: Module, header: list[str]):
        if header[0] != "[" or header[-1] != "]":
            raise ObjError("module %s: bad parameter list %s" % (module.name, " ".join(header)))
        for item in split_depth0(header[1:-1], ","):
            if len(item) < 3 or item[1] != "::":
                raise ObjError("parameter must have the form X :: THEORY, got: %s"
                               % " ".join(item))
            param_name = item[0]
            if param_name in self._current_params:
                raise ObjError("duplicate parameter %s" % param_name)
            theory = self.eval_modexp(item[2:])
            if theory.kind != "th":
                raise ObjError("parameter %s: %s is not a theory" % (param_name, theory.name))
            param = modexp.copy_theory(theory, param_name)
            module.add_import("protecting", param.copy)
            module.params.append(param)
            self._current_params[param_name] = param

    def _module_body(self, module: Module, source: str, body: list[Token]):
        """Run the items between ``is`` and the end marker, one statement at a time.
        A bad item is reported and skipped; the rest of the module is still read."""
        i, n = 0, len(body)
        while i < n:
            keyword = body[i].text
            if keyword in ("ev", "eval", "evq"):  # Lisp-era escape: run as Python
                end = line_end(source, body[i].end)
                j = i + 1
                while j < n and body[j].start < end:
                    j += 1
                try:
                    self.cmd_eval(source[body[i].end:end].strip(), quiet=True)
                except ObjError as error:
                    self.say(str(error))
                i = j
                continue
            if keyword == ".":
                i += 1
                continue
            if keyword == "[":  # equation label: attached to the next equation
                j = i
                while j < n and body[j].text != "]":
                    j += 1
                self._pending_label = " ".join(token.text for token in body[i + 1:j]) or None
                i = j + 1
                continue
            if keyword in ("--->", "***>"):
                i += 1
                continue
            statement, next_pos = self._stmt_in(body, i + 1)
            self._safe_item(module, keyword, statement, source)
            i = next_pos

    def _stmt_in(self, body, i):
        depth = 0
        for j in range(i, len(body)):
            text = body[j].text
            if text == "(":
                depth += 1
            elif text == ")":
                depth -= 1
            elif text == "." and depth <= 0:
                return body[i:j], j + 1
        return body[i:], len(body)

    def _take_label(self, module, keyword, before):
        """Attach a pending ``[ label ]`` to the equations just added (those
        from index ``before`` on)."""
        label, self._pending_label = self._pending_label, None
        if label and keyword in EQ_KEYWORDS:
            for equation in module.eqs[before:]:
                equation.label = label

    def _safe_item(self, module, keyword, statement, source):
        before = len(module.eqs)
        try:
            self.builder.add_item(module, keyword, [token.text for token in statement], source, statement)
            self._take_label(module, keyword, before)
        except ObjError as error:
            self.say("Error in %s %s:" % (keyword, " ".join(token.text for token in statement)))
            self.say("  " + str(error))

    def _make(self, source, tokens, i, banner):
        # make NAME is MODEXP endm
        count = len(tokens)
        body_start = i + 1
        end_pos = body_start
        while end_pos < count and tokens[end_pos].text not in END_MARKERS:
            end_pos += 1
        if end_pos >= count:
            self._pos = count
            raise ObjError("make: missing endm")
        self._pos = end_pos + 1
        parts = [token.text for token in tokens[body_start:end_pos]]
        if len(parts) < 3 or parts[1] != "is":
            raise ObjError("make syntax: make NAME is MODEXP endm")
        name = parts[0]
        if self._banners_on():
            self.say(BANNER)
            self.say("make %s" % name)
        base = self.eval_modexp(parts[2:])
        module = Module(name, "obj")
        module.add_import("protecting", base)
        self.modules[name] = module
        self.last_module = module
        return end_pos + 1

    # Open/close
    def cmd_open(self, words: list[str]):
        if self.open_module is not None:
            self.say("Warning: module already open: %s" % self.last_before_open.name
                     if self.last_before_open else "Warning: module already open")
            self.say("Closing this module")
            self.cmd_close()
        if words:
            base = self.eval_modexp(words)
        else:
            base = self.current_module()
        opened = Module("%", base.kind)
        opened.add_import("including", base)
        self.open_module = opened
        self.last_before_open = base
        self.last_module = opened

    def cmd_close(self):
        if self.open_module is None:
            self.say("Warning: no module open")
            return
        self.open_module = None
        self.last_module = self.last_before_open
        self.last_before_open = None

    def _open_item(self, keyword, statement, source):
        if self.open_module is None:
            self.say("Warning: no module open")
            return
        tokens = [item.text if isinstance(item, Token) else item for item in statement]
        token_objects = [item for item in statement if isinstance(item, Token)]
        before = len(self.open_module.eqs)
        try:
            self.builder.add_item(self.open_module, keyword, tokens, source, token_objects or None)
            self._take_label(self.open_module, keyword, before)
            self.builder.finalize(self.open_module)
        except ObjError as error:
            self.say(str(error))

    # Reduce
    def parse_in(self, module: Module, words: list[str]) -> Term:
        parser = Parser(module)
        candidates = parser.parse(words)
        if not candidates:
            raise ParseError("no parse for term: %s" % " ".join(words))
        if len(candidates) > 1:
            alts = []
            for candidate in candidates[:4]:
                alts.append(term_to_str(candidate.term, module, True))
            raise ParseError("ambiguous term: %s\n  possible parses: %s"
                             % (" ".join(words), "  |  ".join(alts)))
        return candidates[0].term

    def get_engine(self, module: Module) -> Engine:
        """The module's rewrite engine (built on first use), with the tracer
        switched on or off to match the current ``set trace`` setting."""
        if module.engine is None:
            module.engine = Engine(module)
        engine = module.engine
        if self.trace:
            self.tracer.module = module
            self.tracer.whole = self.trace_whole
            engine.tracer = self.tracer
        else:
            engine.tracer = None
        return engine

    def split_in_clause(self, words: list[str]):
        if words and words[0] == "in":
            colon = find_depth0(words, ":")
            if colon < 0:
                raise ObjError("reduce: expected ':' after module expression")
            return words[1:colon], words[colon + 1:]
        return None, words

    def cmd_reduce(self, words: list[str]):
        module_expr, term_words = self.split_in_clause(words)
        if module_expr is not None:
            module = self.eval_modexp(module_expr)
        else:
            module = self.current_module()
        if not term_words:
            raise ObjError("reduce: missing term")
        self.last_module = module if self.open_module is None else self.last_module
        term = self.parse_in(module, term_words)
        name = self.display_name(module)
        self.say("reduce in %s : %s" % (name, term_to_str(term, module)))
        engine = self.get_engine(module)
        self.tracer.reset(module)
        result = engine.reduce(term)
        self.last_term, self.last_term_module = result, module
        if self.stats:
            self.say("rewrites: %d" % engine.rewrite_count)
        self.say("result %s: %s" % (module.sort_of(result).name,
                                    term_to_str(result, module, self.show_retracts,
                                                self.show_var_sorts)))

    # Do save / do restore: in-memory snapshots of the module environment
    def save_state(self, name: str):
        """Snapshot the environment: shallow copies of the module and view tables.
        Modules are shared with the snapshot rather than copied."""
        self.saved_states[name] = (dict(self.modules), dict(self.views),
                                   dict(self._sum_modules), dict(self._derived_modules),
                                   dict(self._auto_views), self.last_module)

    def restore_state(self, name: str):
        state = self.saved_states.get(name)
        if state is None:
            return self.say("Unrecognized name")
        for target, saved in zip((self.modules, self.views, self._sum_modules,
                                  self._derived_modules, self._auto_views), state[:5]):
            target.clear()
            target.update(saved)
        self.last_module = state[5]
        self.open_module = None
        self.say("Done")

    def cmd_test(self, words: list[str]):
        """``test reduction [in M :] t expect: t' .`` -- reduce and compare."""
        if words and words[0] in ("reduction", "red", "reduce"):
            words = words[1:]
        expect_pos = next((i for i, word in enumerate(words) if word in ("expect:", "answer:")), -1)
        if expect_pos < 0:
            raise ObjError("test: 'expect:' missing")
        reduction, expected = words[:expect_pos], words[expect_pos + 1:]
        module_expr, _ = self.split_in_clause(reduction)
        module = self.eval_modexp(module_expr) if module_expr is not None else self.current_module()
        self.cmd_reduce(reduction)
        answer = self.parse_in(module, expected)
        if not self.get_engine(module).eq_mod(self.last_term, answer):
            self.say("*************** Inconsistent ***************")
            self.say("expected: " + " ".join(expected))

    def display_name(self, module: Module) -> str:
        if module is self.open_module and self.last_before_open is not None:
            return self.last_before_open.name
        return module.name

    def rule_text(self, equation: Equation, module) -> str:
        has_condition = equation.cond is not None
        if equation.py is not None:
            head = "cbq " if has_condition else "bq "
            rhs = equation.py_src
        else:
            head = "cq " if has_condition else "eq "
            rhs = term_to_str(equation.rhs, module)
        text = head + term_to_str(equation.lhs, module, True) + " = " + rhs
        if has_condition:
            text += " if " + term_to_str(equation.cond, module)
        return text

    # Ev
    def cmd_eval(self, expr: str, quiet: bool = False):
        environment = {"interpreter": self, "modules": self.modules}
        try:
            value = eval(expr, {"__builtins__": __builtins__}, environment)
        except Exception as error:  # user code
            raise ObjError("ev: %s: %s" % (type(error).__name__, error))
        if not quiet:
            self.say("->")
            self.say(repr(value))

    # Misc cmds
    def cmd_shell(self, keyword, words):
        if keyword == "pwd":
            self.say(os.getcwd())
        elif keyword == "ls":
            for entry in sorted(os.listdir(".")):
                self.say(entry)
        elif keyword == "cls":
            command = 'cls' if os.name == 'nt' else 'clear'
            subprocess.run(command, shell=True)

    def cmd_misc(self, keyword: str, words: list[str]):
        if keyword in ("show", "sh"):
            return self.cmd_show(words)
        if keyword == "set":
            return self.cmd_set(words)
        if keyword == "test":
            return self.cmd_test(words)
        if keyword == "start":
            return self.proof.start(words)
        if keyword == "apply":
            return self.proof.apply(words)
        if keyword == "select":
            self.last_module = self.eval_modexp(words)
            return
        if keyword == "parse":
            module_expr, term_words = self.split_in_clause(words)
            module = self.eval_modexp(module_expr) if module_expr is not None else self.current_module()
            term = self.parse_in(module, term_words)
            prefix = "" if self.top_level else "parse "
            self.say("%s%s: %s" % (prefix, module.sort_of(term).name, term_to_str(term, module)))
            return
        if keyword == "do":
            if words[:2] == ["clear", "memo"]:
                for module in self.modules.values():
                    module.engine = None
            elif words[:1] == ["save"] and len(words) > 1:
                self.save_state(" ".join(words[1:]))
            elif words[:1] == ["restore"] and len(words) > 1:
                self.restore_state(" ".join(words[1:]))
            elif words == ["?"]:
                self.say("  do [gc|clear memo] .")
                self.say("  do [save|restore] <Name> .")
            elif words[:1] != ["gc"]:
                self.say("Not recognized")
            return
        if keyword == "cd":
            if words:
                os.chdir(os.path.expanduser(words[0]))
            return
        if keyword == "?":
            return self.say("Commands: obj/th ... endo/endth, red [in M :] t ., open/close, "
                            "show, set, select, parse, in FILE, quit")
        self.say("%s is not supported in this Python port yet" % keyword)

    def cmd_set(self, words: list[str]):
        if not words:
            raise ObjError("set what?")
        parity = words[-1]
        setting_words = words[:-1] if parity in ("on", "off") else words
        flag = parity == "on"
        setting = " ".join(setting_words)
        if parity not in ("on", "off") and setting != "clear memo":
            self.say("Specify on or off.")
            return
        if setting == "stats":
            self.stats = flag
        elif setting in ("show retracts", "display retracts"):
            self.show_retracts = flag
        elif setting == "show var sorts":
            self.show_var_sorts = flag
        elif setting == "include BOOL":
            self.include_bool = flag
        elif setting == "trace":
            self.trace = flag
        elif setting == "trace whole":
            self.trace_whole = flag
        elif setting in ("verbose",):
            self.verbose = flag
        elif setting in ("print with parens", "abbrev quals", "all eqns", "all rules",
                     "reduce conditions", "clear memo", "blips",
                     "gc show", "obj2", "try", "old"):
            pass  # accepted for compatibility; no effect here
        else:
            self.say("Not recognized")

    # Show
    def cmd_show(self, words: list[str]):
        """``show ...``: dispatch on the first word; anything unrecognised is
        taken as a module expression to display."""
        if not words:
            return self.show_mod(self.current_module())
        what, args = words[0], words[1:]
        if what == "pending":
            return self.proof.show_pending()
        if what == "rule":
            return self.proof.show_rule(args)
        if what == "rules":
            return self.proof.show_rules(self.eval_modexp(args) if args else self.current_module())
        if what in ("sorts", "sort", "ops", "op", "vars", "eqs", "sign",
                  "subs", "params", "name", "mod", "all"):
            if what == "all" and args[:1] == ["rules"]:
                other = self.eval_modexp(args[1:]) if args[1:] else self.current_module()
                return self.proof.show_rules(other, include_imports=True)
            if what == "all":
                module = self.eval_modexp(args) if args else self.current_module()
                return self.show_mod(module, include_imports=True)
            module = self.eval_modexp(args) if args else self.current_module()
            # show_sorts, show_ops, show_vars, ... (singular forms are aliases)
            return getattr(self, "show_" + {"sort": "sorts", "op": "ops"}.get(what, what))(module)
        if what == "modules":
            for name in self.modules:
                self.say(name)
            return
        if what == "term":
            if self.last_term is None:
                return self.say("No current term")
            module = self.current_module()
            return self.say("%s: %s" % (module.sort_of(self.last_term).name,
                                        term_to_str(self.last_term, module,
                                                    self.show_retracts)))
        if what == "?":
            return self.say("  show [sorts|ops|vars|eqs|rules|sign|subs|name|mod|all] "
                            "[<module-expression>] .")
        module = self.eval_modexp(words)
        self.last_module = module
        self.show_mod(module)

    def op_brief(self, op: Operator, module: Module) -> str:
        text = "op %s : " % opname(op.name)
        if op.arity:
            text += " ".join(a.name for a in op.arity) + " "
        text += "-> " + op.coarity.name
        attrs = []
        if op.assoc:
            attrs.append("assoc")
        if op.comm:
            attrs.append("comm")
        if op.idem:
            attrs.append("idem")
        if op.identity is not None:
            attrs.append(("idr: " if op.id_rules else "id: ") + term_to_str(op.identity, module))
        if op.strat is not None and op.strat != list(range(1, len(op.arity) + 1)) + [0] \
                and op.strat != list(range(1, len(op.arity) + 1)):
            attrs.append("strat (%s)" % " ".join(map(str, op.strat)))
        if op.memo:
            attrs.append("memo")
        if op.kind == "ite":
            attrs.append("polymorphic")
        if attrs:
            text += " [" + " ".join(attrs) + "]"
        return text

    def show_sorts(self, module):
        flat = module.flat()
        for sort in flat.sorts:
            if sort.name == "Universal":
                continue
            lower = [other for other in flat.sorts if flat.order.lt(other, sort)]
            higher = [other for other in flat.sorts if flat.order.lt(sort, other)]
            line = "sort %s ." % sort.name
            if lower or higher:
                line += " subsorts "
                if lower:
                    line += " ".join(other.name for other in lower) + " < "
                line += sort.name
                if higher:
                    line += " < " + " ".join(other.name for other in higher)
                line += " ."
            self.say(line)

    def show_ops(self, module):
        for op in module.flat().ops:
            self.say(self.op_brief(op, module) + " .")

    def show_vars(self, module):
        for var in module.flat().vars.values():
            self.say("var %s : %s ." % (var.name, var.sort.name))

    def show_eqs(self, module):
        for equation in module.flat().eqs:
            self.say(self.rule_text(equation, module) + " .")

    show_rules = show_eqs

    def show_sign(self, module):
        self.show_sorts(module)
        self.show_ops(module)

    def show_subs(self, module):
        for mode, imported in module.imports:
            if imported is self.last_before_open and module is self.open_module:
                continue
            self.say("%s %s ." % ({"protecting": "pr", "extending": "ex",
                                   "including": "inc", "using": "us"}[mode], imported.name))

    def show_params(self, module):
        for param in module.params:
            self.say("%s :: %s" % (param.name, param.theory.name))

    def show_name(self, module):
        self.say(self.display_name(module) + (" *** open" if module is self.open_module else ""))

    def show_mod(self, module: Module, include_imports: bool = False):
        kind = "obj" if module.kind == "obj" else "th"
        end = "endo" if module.kind == "obj" else "endth"
        merged = module is self.open_module
        self.say("%s %s is%s" % (kind, self.display_name(module), " *** open" if merged else ""))
        for mode, imported in module.imports:
            if merged and imported is self.last_before_open:
                self.say("  including %s ." % imported.name)
                continue
            if imported.name == "BOOL" and not include_imports:
                continue
            self.say("  %s %s ." % (mode, imported.name))
        sorts = [sort for sort in (module.sorts if not include_imports else module.flat().sorts) if sort.name != "Universal"]
        if sorts:
            self.say("  sorts " + " ".join(sort.name for sort in sorts) + " .")
        subsorts = module.subsorts if not include_imports else [
            (lower, higher) for lower in module.flat().sorts for higher in module.flat().sorts
            if module.flat().order.lt(lower, higher)]
        for lower, higher in subsorts:
            self.say("  subsort %s < %s ." % (lower.name, higher.name))
        for op in (module.ops if not include_imports else module.flat().ops):
            self.say("  " + self.op_brief(op, module) + " .")
        for var in (module.vars.values() if not include_imports else module.flat().vars.values()):
            self.say("  var %s : %s ." % (var.name, var.sort.name))
        for equation in (module.eqs if not include_imports else module.flat().eqs):
            self.say("  " + self.rule_text(equation, module) + " .")
        self.say(end)


def opname(name) -> str:
    """Operator name as written in a declaration: _+_, s_, if_then_else_fi."""
    text = ""
    for k, token in enumerate(name):
        if k and token != "_" and name[k - 1] != "_":
            text += " "
        text += token
    return text
