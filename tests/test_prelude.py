"""
The standard prelude: booleans, numbers and the built-in equations
"""
import unittest
from helpers import make


class Prelude(unittest.TestCase):
    def setUp(self):
        self.interpreter, self.run = make()

    def result(self, module, term):
        """The ``Sort: value`` text that ``red in module : term .`` prints."""
        out = self.run("red in %s : %s ." % (module, term))
        return out.split("result ", 1)[1].strip()

    def test_booleans(self):
        self.assertEqual(self.result("BOOL", "true and false"), "Bool: false")
        self.assertEqual(self.result("BOOL", "true or false"), "Bool: true")
        self.assertEqual(self.result("BOOL", "not false"), "Bool: true")
        self.assertEqual(self.result("BOOL", "true xor true"), "Bool: false")
        self.assertEqual(self.result("BOOL", "false implies false"), "Bool: true")

    def test_if_then_else(self):
        self.assertEqual(self.result("NAT", "if 1 < 2 then 10 else 20 fi"), "NzNat: 10")

    def test_equality(self):
        self.assertEqual(self.result("NAT", "2 + 2 == 4"), "Bool: true")
        self.assertEqual(self.result("NAT", "2 + 2 =/= 4"), "Bool: false")

    def test_nat_arithmetic(self):
        self.assertEqual(self.result("NAT", "2 * 3 + 4"), "NzNat: 10")
        self.assertEqual(self.result("NAT", "17 quo 5"), "NzNat: 3")
        self.assertEqual(self.result("NAT", "17 rem 5"), "NzNat: 2")
        self.assertEqual(self.result("NAT", "s s 0"), "NzNat: 2")
        self.assertEqual(self.result("NAT", "0 * 5"), "Zero: 0")

    def test_int_and_rat(self):
        self.assertEqual(self.result("INT", "7 - 10"), "NzInt: -3")
        self.assertEqual(self.result("RAT", "1 / 3 + 1 / 6"), "NzRat: 1/2")

    def test_float(self):
        self.assertEqual(self.result("FLOAT", "sqrt(4.0)"), "Float: 2.0")

    def test_free_variables_block_builtins(self):
        # A built-in equation needs constants with a variable the term stays put
        out = self.run("obj V is pr NAT . op x : -> Nat . endo\nred in V : x + 1 .")
        self.assertIn("x + 1", out)

    def test_identical_vs_equal(self):
        # === compares the terms as written; == reduces both sides first
        self.assertEqual(self.result("NAT + IDENTICAL", "1 + 1 === 2"), "Bool: false")
        self.assertEqual(self.result("NAT + IDENTICAL", "2 === 2"), "Bool: true")
        self.assertEqual(self.result("NAT", "1 + 1 == 2"), "Bool: true")


if __name__ == "__main__":
    unittest.main()
