"""
Core language tests: matching modulo equational theories, conditional equations,
labels, sorts and the open/close workflow
"""
import unittest
from helpers import make

LISTS = """
obj LISTS is
  pr NAT .
  sort List .
  subsort Nat < List .
  op nil : -> List .
  op __ : List List -> List [assoc id: nil] .
  op len : List -> Nat .
  op rev : List -> List .
  var N : Nat . var L : List .
  eq len(nil) = 0 .
  eq len(N L) = 1 + len(L) .
  eq rev(nil) = nil .
  eq rev(N L) = rev(L) N .
endo
"""

BAG = """
obj BAG is
  pr NAT .
  sort Bag .
  subsort Nat < Bag .
  op empty : -> Bag .
  op _,_ : Bag Bag -> Bag [assoc comm id: empty] .
  op dup? : Bag -> Bool .
  var X : Nat . var B : Bag .
  eq dup?(X , X , B) = true .
  eq dup?(B) = false .
endo
"""


class Language(unittest.TestCase):
    def setUp(self):
        self.interpreter, self.run = make()

    def result(self, text):
        return self.run(text).split("result ", 1)[1].strip()

    # matching modulo theories
    def test_associative_with_identity(self):
        self.run(LISTS)
        self.assertEqual(self.result("red len(1 2 3) ."), "NzNat: 3")
        self.assertEqual(self.result("red rev(1 2 3) ."), "List: 3 2 1")
        self.assertEqual(self.result("red len(nil) ."), "Zero: 0")

    def test_associative_commutative(self):
        self.run(BAG)
        self.assertEqual(self.result("red dup?(1 , 2 , 1) ."), "Bool: true")
        self.assertEqual(self.result("red dup?(1 , 2 , 3) ."), "Bool: false")

    def test_commutative_equality(self):
        self.run(BAG)
        self.assertEqual(self.result("red 1 , 2 , 3 == 3 , 2 , 1 ."), "Bool: true")

    # conditions, labels, redefinition
    def test_conditional_equation(self):
        self.run("""obj COND is pr NAT . op f : Nat -> Nat . var N : Nat .
                    cq f(N) = 0 if N > 10 .
                    eq f(N) = N .
                    endo""")
        self.assertEqual(self.result("red f(20) ."), "Zero: 0")
        self.assertEqual(self.result("red f(3) ."), "NzNat: 3")

    def test_labels_are_attached_to_the_next_equation(self):
        out = self.run("""obj LAB is pr NAT . op g : Nat -> Nat . var N : Nat .
                          [first] eq g(N) = N + 1 .
                          eq g(0) = 0 .
                          endo
                          show rules LAB .""")
        self.assertIn("1. [first] eq g(N) = N + 1 .", out)
        self.assertIn("2. eq g(0) = 0 .", out) # the label did not leak

    def test_redefining_a_module_warns(self):
        self.run("obj R is sort S . endo")
        out = self.run("obj R is sort T . endo")
        self.assertIn("Warning: redefining module R", out)

    # terms and errors
    def test_precedence(self):
        self.assertEqual(self.result("red in NAT : 1 + 2 * 3 ."), "NzNat: 7")
        self.assertEqual(self.result("red in NAT : (1 + 2) * 3 ."), "NzNat: 9")

    def test_parse_command(self):
        out = self.run("parse in NAT : 1 + 2 * 3 .")
        self.assertIn("parse NzNat: 1 + 2 * 3", out)

    def test_unparsable_term_is_reported(self):
        out = self.run("red in NAT : 1 + .")
        self.assertIn("no parse for term", out)

    def test_ambiguous_term_lists_parses(self):
        self.run("""obj AMB is sort S . ops a b : -> S . op _+_ : S S -> S .
                    endo""")
        out = self.run("red a + b + a .")
        self.assertIn("ambiguous term", out)
        self.assertIn("possible parses", out)

    def test_unknown_module(self):
        self.assertIn("undefined module NOPE", self.run("red in NOPE : 1 ."))

    def test_bad_item_does_not_stop_the_module(self):
        out = self.run("""obj PART is pr NAT . op f : Nope -> Nat . op g : -> Nat .
                          eq g = 7 . endo
                          red g .""")
        self.assertIn("unknown sort Nope", out)
        self.assertIn("result NzNat: 7", out)

    # sums, open/close
    def test_sum_of_modules(self):
        self.assertEqual(self.result("red in NAT + BOOL : 1 < 2 and true ."), "Bool: true")

    def test_open_and_close(self):
        out = self.run("""open NAT .
                          op double : Nat -> Nat .
                          var K : Nat .
                          eq double(K) = K + K .
                          red double(4) .
                          close .""")
        self.assertIn("result NzNat: 8", out)
        self.assertIn("no parse for term", self.run("red in NAT : double(2) ."))

    def test_open_module_shows_as_open(self):
        out = self.run("open NAT .\nshow name .")
        self.assertIn("NAT *** open", out)
        self.run("close .")

    # modes
    def test_stats_setting(self):
        self.assertIn("rewrites:", self.run("red in NAT : 1 + 2 ."))
        self.run("set stats off .")
        self.assertNotIn("rewrites:", self.run("red in NAT : 1 + 2 ."))

    def test_red_loop(self):
        out = self.run("rl NAT\n1 + 1 .\n2 * 3 .\n.\n")
        self.assertIn("result NzNat: 2", out)
        self.assertIn("result NzNat: 6", out)

    def test_test_command(self):
        self.assertNotIn("Inconsistent",
                         self.run("test reduction in NAT : 1 + 1 expect: 2 ."))
        self.assertIn("Inconsistent",
                      self.run("test reduction in NAT : 1 + 1 expect: 3 ."))

    def test_trace_output(self):
        self.run("set trace on .")
        out = self.run("red in NAT : 1 + 2 .")
        self.assertIn("*********** rule", out)
        self.assertIn("1 + 2 ---> 3", out)


if __name__ == "__main__":
    unittest.main()
