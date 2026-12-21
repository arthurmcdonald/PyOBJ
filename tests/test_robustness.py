"""
Bad input should produce a message not a Python traceback
"""
import unittest
from helpers import make

BAD_INPUTS = [
    "view V from TRIV to NAT is var X : endv",
    "view V from TRIV to NAT is sort Elt to endv",
    "obj P[X :: ] is endo",
    "red in NAT[ NAT ] : 1 .",
    "red in NAT * ( sort Nope to X ) : 1 .",
    "in .",
    "in /nonexistent/file",
    "dfn X is NOPE .",
    "test reduction in NAT : 1 expect: .",
    "rl NOPE",
]

APPLY_BAD = [
    "apply .1 at ( 1 .", "apply .1 at [ 1 .", "apply .1 at { 1 .",
    "apply .1 at [ x ] .", "apply .99 at term .", "apply - .", "apply .1 with .",
    "apply -retr with sort .",
]


class Robustness(unittest.TestCase):
    def test_bad_input_gives_messages(self):
        for text in BAD_INPUTS:
            it, run = make()
            out = run(text)
            self.assertNotIn("Internal error", out, text)

    def test_bad_apply_gives_messages(self):
        it, run = make()
        run("obj A is pr NAT . op f : Nat -> Nat . var N : Nat . eq f(N) = N . endo\nselect A .")
        run("start f(1) .")
        for text in APPLY_BAD:
            out = run(text)
            self.assertNotIn("Internal error", out, text)

    def test_interpreter_survives_internal_errors(self):
        it, run = make()
        it.cmd_show = lambda words: 1 / 0          # simulate a bug in a command
        out = run("show .\nred in NAT : 1 + 1 .")
        self.assertIn("Internal error", out)
        self.assertIn("result NzNat: 2", out)       # later commands still run

    def test_warnings_go_through_interpreter_output(self):
        it, run = make()
        out = run("obj W is pr NAT . op f : Nat -> Nat [assoc] . endo")
        self.assertIn("bad rank", out)

    def test_instance_cache_survives_redefinition(self):
        it, run = make()
        lst = "obj L[X :: TRIV] is sort S . op e : -> S . endo\n"
        run(lst)
        a = it.eval_modexp(["L", "[", "NAT", "]"])
        run(lst)                                    # redefine L
        b = it.eval_modexp(["L", "[", "NAT", "]"])
        self.assertIsNot(a, b)                      # new L gets a fresh instance


if __name__ == "__main__":
    unittest.main()
