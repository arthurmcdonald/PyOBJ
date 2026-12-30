"""
Stepwise proofs: start, apply, selectors, conditional rules, show pending
"""
import unittest
from helpers import make

MODULE = """
obj STEPS is
  pr NAT .
  op f : Nat -> Nat .
  op g : Nat Nat -> Nat .
  op inc : Nat -> Nat .
  vars N A B : Nat .
  [dbl] eq f(N) = N + N .
  cq g(A, B) = A if A > B .
  [inc] eq inc(N) = s N .
endo
select STEPS .
"""


class Proof(unittest.TestCase):
    def setUp(self):
        self.interp, self.run = make()
        self.run(MODULE)

    def term(self):
        """Sort and value of the current term, as ``show term`` prints it."""
        return self.run("show term .").splitlines()[-1]

    # the basic cycle
    def test_start_and_show_term(self):
        self.run("start f(2) + f(3) .")
        self.assertEqual(self.term(), "Nat: f(2) + f(3)")

    def test_apply_rule_at_an_argument(self):
        self.run("start f(2) + f(3) .")
        out = self.run("apply .1 at (1) .")
        self.assertIn("result Nat: 2 + 2 + f(3)", out)

    def test_apply_by_label(self):
        self.run("start f(2) .")
        self.assertIn("result NzNat: 2 + 2", self.run("apply .dbl at top ."))

    def test_apply_red_finishes_the_job(self):
        self.run("start f(2) + f(3) .")
        self.run("apply .1 at (1) .")
        self.assertIn("result NzNat: 10", self.run("apply red at top ."))

    def test_rule_that_does_not_match_is_reported(self):
        self.run("start f(1 + 1) .")
        out = self.run("apply .1 with N = 5 at top .")
        self.assertIn("Warning: rule not applied", out)
        self.assertEqual(self.term(), "Nat: f(1 + 1)") # the term is unchanged

    def test_instantiation_with(self):
        self.run("start f(5) .")
        self.assertIn("result NzNat: 5 + 5", self.run("apply .1 with N = 5 at top ."))

    def test_print_leaves_the_term_alone(self):
        self.run("start f(1) .")
        out = self.run("apply print at top .")
        self.assertIn("term Nat: f(1)", out)

    def test_within_applies_everywhere_outermost(self):
        self.run("start f(1) + f(2) .")
        self.assertIn("result NzNat: 1 + 1 + 2 + 2", self.run("apply .1 within top ."))

    # inspecting rules
    def test_show_rule_and_reverse(self):
        out = self.run("show rule .1 .")
        self.assertIn("f(N) = N + N", out)
        self.assertIn("N + N = f(N)", self.run("show rule -.1 ."))
        self.assertIn("s N = inc(N)", self.run("show rule -.inc ."))

    def test_show_rules_numbers_them(self):
        out = self.run("show rules .")
        self.assertIn("1. [dbl] eq f(N) = N + N .", out)
        self.assertIn("2. cq g(A,B) = A if A > B .", out)
        self.assertIn("3. [inc] eq inc(N) = s N .", out)

    def test_reversed_rule(self):
        self.run("start s 2 .")
        self.assertIn("result Nat: inc(2)", self.run("apply -.3 at top ."))

    # conditional rules
    def test_condition_satisfied(self):
        self.run("start g(3, 1) .")
        out = self.run("apply .2 at top .")
        self.assertIn("shifting focus to condition", out)
        self.assertIn("condition(1) Bool: 3 > 1", out)
        out = self.run("apply red at top .")
        self.assertIn("condition is satisfied, applying rule", out)
        self.assertEqual(self.term(), "NzNat: 3")

    def test_condition_not_satisfied(self):
        self.run("start g(1, 3) .")
        self.run("apply .2 at top .")
        out = self.run("apply red at top .")
        self.assertIn("condition is not satisfied, rule not applied", out)
        self.assertEqual(self.term(), "Nat: g(1,3)")

    def test_show_pending(self):
        self.assertIn("none", self.run("show pending ."))
        self.run("start g(3, 1) .")
        self.run("apply .2 at top .")
        out = self.run("show pending .")
        self.assertIn("in g(3,1)", out)
        self.assertIn("condition 3 > 1  replacement 3", out)

    def test_conditional_rule_within(self):
        self.run("start g(3, 1) + 0 .")
        out = self.run("apply .2 within top .")
        self.assertIn("applying rule only at first position found", out)
        self.run("apply red at top .")
        self.assertEqual(self.term(), "Nat: 3 + 0")

    # selectors
    def test_bad_selectors_warn(self):
        self.run("start f(2) .")
        self.assertIn("Warning: selection of occurrence not correct",
                      self.run("apply print at (5) ."))

    def test_segment_and_set_selectors(self):
        self.run("""obj SEQ is pr NAT . sort L . subsort Nat < L .
                    op __ : L L -> L [assoc] .
                    op _;_ : L L -> L [assoc comm] . endo
                    select SEQ .""")
        self.run("start 1 2 3 4 .")
        self.assertIn("term L: 2 3", self.run("apply print at [2 .. 3] ."))
        self.run("start 1 ; 2 ; 3 .")
        self.assertIn("term L: 1 ; 3", self.run("apply print at { 1 , 3 } ."))

    def test_errors(self):
        self.assertIn("term is not defined", self.run("apply red at top ."))
        self.run("start f(1) .")
        self.assertIn("rule selected doesn't exist", self.run("apply .999 at top ."))
        self.assertIn("No rule with label: nope", self.run("apply .nope at top ."))


if __name__ == "__main__":
    unittest.main()
