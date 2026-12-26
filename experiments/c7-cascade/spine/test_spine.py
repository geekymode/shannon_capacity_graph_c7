"""Regression tests for the public projection and the variant table checks."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import check as v


class TestSpines(unittest.TestCase):
    def test_signatures(self):
        # The first two ordinary B products have independently recomputable
        # odd-only counts (320 even-only, 39 odd-only in the leaf).
        self.assertEqual(v.projection("a")["B"], {1: 320, 2: 39})
        self.assertEqual(v.projection(("a", "b", -1, -1, -1))["B"][2], 25032)
        self.assertEqual(v.projection(("b", "a", 0, 0, 0))["B"][2], 25032)

    def test_bad_inputs(self):
        data = json.loads((v.HERE / "schedule.json").read_bytes())
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            v.old, "physical", return_value={}
        ):
            p = Path(tmp) / "example.json"
            for i, case in enumerate(
                (
                    ["bad", ["a", "b", "a"]],
                    ["small", ["a", "b", "a"]],
                    ["0", [["a", "b", -1, -1, -1], "a", "a"]],
                    ["1", [["a", "b"], "a", "a"]],
                    ["1", [["a", ["b", "a", 0, -1, -1], 0, -1, -1], "a", "b"]],
                )
            ):
                k = (1, 1, 1, 2, 3)[i]
                data["tables"][k - 1].append(case)
                p.write_text(json.dumps(data))
                with self.subTest(example=case), self.assertRaises(AssertionError):
                    v.setup(p)
                data["tables"][k - 1].pop()
            with patch.object(v, "align", lambda x: x), self.assertRaises(
                AssertionError
            ):
                v.setup()

    def test_reject_collision(self):
        with patch.object(v, "SHORT", v.SHORT + [v.SHORT[0]]), self.assertRaises(
            AssertionError
        ):
            v.setup()


if __name__ == "__main__":
    unittest.main()
