"""
Rewrite tracing (``set trace on`` / ``set trace whole on``).

Output follows the Lisp original (rew/rule.lsp):

    *********** rule (unconditional equation fires)
    eq f(N) = N + N
    substitution: N <- 3
    f(3) ---> 3 + 3

    *********** trial #1 (conditional equation)
    cq f(N) = 0 if N > 10
    substitution: N <- 20
    ... rewrites of the condition ...
    *********** success #1 *** (or: failure #1 / exhausted (#1))
    f(20) ---> 0

With ``trace whole`` each replacement also shows the whole term (or, inside a
condition, the whole condition) before and after:

    term: f(3) + 1
    f(3) ---> 3 + 3
     ===> 3 + 3 + 1
"""
from __future__ import annotations

from .printer import term_to_str

MARK = "***********"


class Tracer:
    def __init__(self, interpreter):
        self.interpreter = interpreter
        self.module = None # module whose terms are being printed
        self.whole = False # "set trace whole": also show the enclosing term
        self.trials = 1 # numbering of conditional-rule trials, restarted per reduction

    def reset(self, module):
        self.module = module
        self.trials = 1

    def say(self, message):
        self.interpreter.say(message)

    def format_term(self, term):
        return term_to_str(term, self.module)

    def subst_text(self, substitution):
        if not substitution:
            return "empty substitution"
        return "substitution: " + ", ".join(
            "%s <- %s" % (variable.name, self.format_term(term)) for variable, term in substitution.items())

    def header(self, label, equation, substitution):
        self.say("%s %s" % (MARK, label))
        self.say(self.interpreter.rule_text(equation, self.module))
        self.say(self.subst_text(substitution))

    # Events (called by the engine)
    def rule(self, equation, substitution):
        self.header("rule", equation, substitution)

    def trial(self, equation, substitution):
        trial_number = self.trials
        self.trials += 1
        self.say("%s trial #%d" % (MARK, trial_number))
        self.say(self.interpreter.rule_text(equation, self.module))
        self.say(self.subst_text(substitution))
        return trial_number

    def success(self, trial_number):
        self.say("%s success #%d ***" % (MARK, trial_number))

    def failure(self, trial_number):
        self.say("%s failure #%d" % (MARK, trial_number))

    def exhausted(self, trial_number):
        self.say("%s exhausted (#%d)" % (MARK, trial_number))

    def builtin_failed(self):
        self.say("*** built-in equation failed")

    def replace(self, old, new, whole_old=None, whole_new=None, label="term"):
        if self.whole and whole_old is not None:
            self.say("%s: %s" % (label, self.format_term(whole_old)))
        self.say("%s ---> %s" % (self.format_term(old), self.format_term(new)))
        if self.whole and whole_new is not None:
            self.say(" ===> " + self.format_term(whole_new))
