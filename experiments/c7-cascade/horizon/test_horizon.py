"""Check representative counts, frozen references and rejected certificates."""
import sys, json, tempfile, unittest
from unittest.mock import patch
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
import geometry as g


class Horizon(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = json.loads(c.prev.BASE.read_bytes())
        cls.counts = c.old.physical(cls.doc)
        cls.words = cls.doc["inner"][0]

    def test_odd_counts(self):
        project = g.prepare(self.doc, self.counts)

        def marked(t, w):
            return project(t, False)[self.words.index(w)][0][2]

        self.assertEqual(marked("a", "TVK"), 2)
        self.assertEqual(marked("a", "THJ"), 0)
        self.assertEqual(marked("a", "JLV"), 2)
        self.assertEqual(marked("a", "BBB"), 39)
        self.assertEqual(marked(("a", "b", True, True, False), "TVK"), 2 * 206 * 2)

    def test_preserve_reference(self):
        self.assertEqual(g.atom_ids("a", "N", set(), False), (3,))
        self.assertEqual(g.atom_ids("a", "N", set(), True), (5,))
        self.assertEqual(g.atom_ids("a", "N", {"V"}, False), (5,))

    def test_unsafe_replacement(self):
        choose = g.atom_ids

        def corrupt(t, a, ns, frozen):
            return (3,) if a == "T" else choose(t, a, ns, frozen)

        with patch.object(g, "atom_ids", corrupt), self.assertRaises(AssertionError):
            g.prepare(self.doc, self.counts)("a", False)

    def test_prefix(self):
        t = ("a", "b", True, True, False)
        parts = g.prepare(self.doc, self.counts)(t, True)
        self.assertEqual(
            dict((x + y, n) for x, y, n in parts[self.words.index("TVK")]),
            {"TT": 2, "qG": 0, "sI": 0},
        )
        self.assertEqual(
            dict((x + y, n) for x, y, n in parts[self.words.index("VLK")]),
            {"VT": 6, "NH": 2},
        )

    def test_reject_bad_shape(self):
        data = json.loads((c.HERE / "schedule.json").read_bytes())
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            c.old, "physical", return_value=self.counts
        ):
            p = Path(tmp) / "bad.json"
            for k, t in [
                (1, ["a", "a"]),
                (2, ["a", "b", 0, 0, 0]),
                (1, ["a", "b", 1000, 0, 0]),
                (3, [["a", ["a", "a", 0, -1, -1], 0, 0, 0], "b", 0, 0, 0]),
            ]:
                data["tables"][k - 1].insert(0, ["p", [t, "a", "b"]])
                p.write_text(json.dumps(data))
                with self.subTest(t=t), self.assertRaises(AssertionError):
                    c.setup(p)
                data["tables"][k - 1].pop(0)


if __name__ == "__main__":
    unittest.main()
