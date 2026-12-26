"""Ablation controls: disabling either the two extra exchanges or fill_neg drops weight below one."""
from pathlib import Path
import json, sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_corona import (
    EXCHANGES_4,
    EXCHANGES_6,
    integer,
    rate,
    scaled,
    schedule,
    setup,
    validate,
    weights,
)

if __name__ == "__main__":
    raw = json.loads(schedule.read_bytes())
    routes = validate(raw)
    n = int(scaled)
    # Control 1: disable the two extra public[0] leaf exchanges (revert to Prism's 4 exchanges).
    d1 = setup(schedule, exchanges=EXCHANGES_4, use_fill_neg=True)
    hi1 = weights.weight(d1, routes, n, upper=True) - integer.SCALE
    print("Control without extra exchanges at", rate, "at most", hi1, "/", integer.SCALE)
    assert hi1 < 0
    # Control 2: disable two-sided negative completions (revert sign=-1 to initial seed).
    d2 = setup(schedule, exchanges=EXCHANGES_6, use_fill_neg=False)
    hi2 = weights.weight(d2, routes, n, upper=True) - integer.SCALE
    print("Control without fill_neg at", rate, "at most", hi2, "/", integer.SCALE)
    assert hi2 < 0
    print("PASS both ablation controls fall below one at", rate)
