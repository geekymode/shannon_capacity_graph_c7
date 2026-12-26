"""Bound the weight with five extra rounds but no reselection."""
from pathlib import Path
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_zenith import HERE, integer, weights, schedule, validate, scaled, rate

if __name__ == "__main__":
    path = HERE / "control.json"
    witness = json.loads(schedule.read_bytes())
    raw = json.loads(path.read_bytes())
    routes = validate(raw)
    prior = json.loads((HERE / "prefit.json").read_bytes())
    for key in ("fill", "terminal"):
        assert raw[key] == witness[key] == prior[key]
    assert raw["depth"] == witness["depth"] == 585
    assert len(prior["prior"]) == 580
    tables = sum(prior["tables"], [])
    indices = (
        list(range(100))
        + [100 + round(i * 334 / 339) for i in range(340)]
        + list(range(435, 580))
    )
    for i, step in zip(indices, routes, strict=True):
        assert list(map(len, step)) == prior["sizes"]
        assert [raw["tables"][k][j] for k, row in enumerate(step) for j in row] == [
            tables[j] for j in prior["prior"][i]
        ]
    data = integer.setup(path)
    hi = weights.weight(data, routes, int(scaled), upper=True) - integer.SCALE
    print("Excess without reselection at", rate, "at most", hi, "/", integer.SCALE)
    assert hi < 0
