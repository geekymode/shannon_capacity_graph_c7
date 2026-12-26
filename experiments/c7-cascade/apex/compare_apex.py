"""Upper-bound the weight if the first scoring rule is kept to the end."""
from pathlib import Path
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_apex import HERE, integer, weights, schedule, validate, scaled, rate

if __name__ == "__main__":
    path = HERE / "control.json"
    witness = json.loads(schedule.read_bytes())
    raw = json.loads(path.read_bytes())
    routes = validate(raw)
    assert raw["fill"] == witness["fill"] and raw["terminal"] == witness["terminal"]
    assert raw["depth"] == witness["depth"] == 445

    def choices(doc, n):
        return [
            [doc["tables"][k][i] for i in row] for k, row in enumerate(doc["routes"][n])
        ]

    assert all(choices(raw, n) == choices(witness, n) for n in range(300))
    data = integer.setup(path)
    hi = weights.weight(data, routes, int(scaled), upper=True) - integer.SCALE
    print("Excess without switching at", rate, "at most", hi, "/", integer.SCALE)
    assert hi < 0
