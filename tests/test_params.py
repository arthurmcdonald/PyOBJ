"""
Parameterized modules, views, renaming and module sums.
"""
import unittest
from helpers import make

LIST = """
obj LIST[X :: TRIV] is
  pr NAT .
  sort List .
  subsort Elt < List .
  op nil : -> List .
  op __ : List List -> List [assoc id: nil] .
  op length : List -> Nat .
  var E : Elt . var L : List .
  eq length(nil) = 0 .
  eq length(E L) = 1 + length(L) .
endo
"""

TWO = """
obj TWO[X :: TRIV, Y :: TRIV] is
  sort Pair .
  op <_,_> : Elt.X Elt.Y -> Pair .
  op fst : Pair -> Elt.X .
  var A : Elt.X . var B : Elt.Y .
  eq fst(< A , B >) = A .
endo
"""

NAT_VIEW = "view NatV from TRIV to NAT is sort Elt to Nat . endv\n"


class Parameterized(unittest.TestCase):
    def setUp(self):
        self.interp, self.run = make()

    def result(self, text):
        return self.run(text).split("result ", 1)[1].strip()

    # instantiation
    def test_default_view_from_module(self):
        self.run(LIST)
        self.assertEqual(self.result("red in LIST[NAT] : length(1 2 3) ."), "NzNat: 3")

    def test_explicit_view(self):
        self.run(LIST + NAT_VIEW)
        self.assertEqual(self.result("red in LIST[NatV] : length(4 5) ."), "NzNat: 2")

    def test_two_parameters(self):
        self.run(TWO + NAT_VIEW)
        self.assertEqual(self.result("red in TWO[NatV, QID] : fst(< 3 , 'a >) ."), "NzNat: 3")
        self.assertEqual(self.result("red in TWO[NAT, NAT] : fst(< 3 , 4 >) ."), "NzNat: 3")

    def test_prelude_2tuple(self):
        self.run("make PAIRS is 2TUPLE[NAT, QID] endm")
        self.assertEqual(self.result("red in PAIRS : 2* << 5 ; 'a >> ."), "Id: 'a")

    def test_instances_are_cached(self):
        self.run(LIST)
        first = self.interp.eval_modexp(["LIST", "[", "NAT", "]"])
        second = self.interp.eval_modexp(["LIST", "[", "NAT", "]"])
        self.assertIs(first, second)

    def test_show_params(self):
        self.run(LIST)
        self.assertIn("X :: TRIV", self.run("show params LIST ."))

    # views
    def test_view_must_map_existing_sorts(self):
        out = self.run("view Bad from TRIV to NAT is sort Nope to Nat . endv")
        self.assertIn("Nope is not a sort of theory TRIV", out)

    def test_view_must_cover_operators(self):
        out = self.run("""th T2 is sort Elt . op e : -> Elt . endth
                          view NoE from T2 to NAT is sort Elt to Nat . endv""")
        self.assertIn("no image for operator e", out)

    def test_view_to_a_non_theory_source_is_rejected(self):
        out = self.run("view V from NAT to NAT is endv")
        self.assertIn("is not a theory", out)

    # parameter errors
    def test_wrong_number_of_arguments(self):
        self.run(LIST)
        self.assertIn("1 parameter(s) but 2 argument(s)",
                      self.run("red in LIST[NAT, NAT] : 1 ."))

    def test_module_without_parameters(self):
        self.assertIn("has no parameters", self.run("red in NAT[NAT] : 1 ."))

    def test_parameter_must_be_a_theory(self):
        self.assertIn("is not a theory", self.run("obj BAD[X :: NAT] is endo"))

    # renaming
    def test_rename_sort_and_operator(self):
        self.run("make N is NAT * (sort Nat to Number, op s_ to succ_) endm")
        self.assertEqual(self.result("red in N : succ 0 ."), "NzNat: 1")
        sorts = self.run("show sorts N .")
        self.assertIn("Number", sorts)
        self.assertNotIn("sort Nat .", sorts)

    def test_renamed_modules_are_cached(self):
        a = self.interp.eval_modexp(["NAT", "*", "(", "sort", "Nat", "to", "Num", ")"])
        b = self.interp.eval_modexp(["NAT", "*", "(", "sort", "Nat", "to", "Num", ")"])
        self.assertIs(a, b)

    # sums
    def test_sum_is_cached(self):
        a = self.interp.eval_modexp(["NAT", "+", "BOOL"])
        b = self.interp.eval_modexp(["NAT", "+", "BOOL"])
        self.assertIs(a, b)


if __name__ == "__main__":
    unittest.main()
