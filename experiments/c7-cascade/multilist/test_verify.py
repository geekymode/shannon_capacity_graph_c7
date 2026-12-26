"""Regression and negative tests for the new certificate format."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import verify as v


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = v.load()

    def test_original_depth_control(self):
        doc, mass = self.data[:2]
        # Extend the eighth block of the old schedule, preserving its tail.
        for depth in (51, 65):
            control = deepcopy(doc)
            control["later"][7][0] += depth - 51
            lower = 325885763677835
            rounded = {
                n: v.old.solve(control, mass, n, v.DEN, depth)[0][0]
                for n in (lower, lower + 1)
            }
            self.assertGreater(rounded[lower], v.old.U)
            self.assertLess(rounded[lower + 1], v.old.U)
            print(
                "Old integer lower estimate crosses one at",
                depth,
                "rounds",
                "between numerators",
                lower,
                "and",
                lower + 1,
            )

    def test_no_cross_call_separation(self):
        # Deliberately mix a p from one pair with an s from another.
        # The edge I,T would require a false p,s separation on the left.
        original = v.rules

        def broken(active):
            d = deepcopy(original(active))
            if active == (True, True, True):
                d["T"] = ["sG" if term == "qG" else term for term in d["T"]]
            return d

        with patch.object(v, "rules", broken), self.assertRaises(AssertionError):
            v.check_rules()

    def test_bad_trees(self):
        doc, mass = self.data[:2]
        cases = [
            ["a", "b", 100000, -1, -1],  # missing table entry
            ["a", "b", -2, -1, -1],  # invalid negative index
            [["a", "b"], "b", -1, -1, -1],  # main-only join on a spine
            [["a", ["a", "b", 0, -1, -1], -1, -1, -1], "b", -1, -1, -1],
        ]
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            v.old, "physical", return_value=mass
        ):
            path = Path(tmp) / "schedule.json"
            schedule = json.loads((v.HERE / "schedule.json").read_bytes())
            for tree in cases:
                schedule["terminal"][0] = tree
                path.write_text(json.dumps(schedule))
                with self.subTest(tree=tree), self.assertRaises(AssertionError):
                    v.load(path)


if __name__ == "__main__":
    unittest.main()
