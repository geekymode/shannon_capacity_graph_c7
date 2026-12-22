"""Export or check the Lean menus from the combined schedule."""

import argparse
import hashlib
import json
from pathlib import Path

SCHEDULE_SHA256 = "2bb9ad9cec149cc3c59494aa810f8c1b8199cbeaf23bb829948b06adeec9a149"
OUTPUT = Path(__file__).resolve().parent / "Seven" / "FrontData.lean"

HEADER = """import Seven.SharedDraw
namespace Seven.Front
structure Row where
  mass : Nat
  slot : Int
  pools : List Int
structure Variant where
  row : Nat
  mass : Nat
  words : List String
structure Menu where
  rows : List Row
  vars : List Variant"""


def rows(entries):
    return "[" + ",\n".join(entries) + "]"


def export(raw):
    if hashlib.sha256(raw).hexdigest() != SCHEDULE_SHA256:
        raise SystemExit("Expected the pinned combined 3.25885255932 schedule")
    schedule = json.loads(raw)
    policies = schedule["policies"]
    variants = schedule["variants"]
    if any(not 0 <= h < len(policies) for h, _, _, _ in variants):
        raise SystemExit("Invalid variant menu index")
    out = [HEADER]
    for h, menu in enumerate(policies):
        ordinary = rows(f"⟨{w}, {slot}, {pools}⟩" for w, slot, *pools in menu)
        alternatives = rows(
            f"⟨{row}, {mass}, {json.dumps(words)}⟩"
            for i, row, mass, words in variants if i == h
        )
        out.append(f"def menu{h} : Menu := ⟨{ordinary}, {alternatives}⟩")
    out.append("def menus : List Menu := " + rows(f"menu{i}" for i in range(len(policies))))
    out.append("end Seven.Front")
    return ("\n".join(out) + "\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schedule", type=Path)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    generated = export(args.schedule.read_bytes())
    if args.check:
        if OUTPUT.read_bytes() != generated:
            raise SystemExit("FrontData.lean differs from the pinned schedule export")
        print("PASS FrontData.lean matches the pinned schedule export")
    else:
        OUTPUT.write_bytes(generated)
