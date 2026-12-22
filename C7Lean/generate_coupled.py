"""Export the coupled catalog or compare it to the checked-in Lean data."""

import argparse
import hashlib
import json
from pathlib import Path

OUTPUT = Path(__file__).resolve().parent / "Seven" / "CoupledData.lean"
HEADER = """import Seven.Front
namespace Seven.Coupled
structure Pair where
  rows : List Nat
  sites : List Nat
  j : Nat
  k : Nat
  pools : List Int
structure Local where
  key : Nat
  policy : Nat
  rows : List Nat
  singleton : Nat
structure Mode where
  key : Nat
  src : Int
  dst : Int
  mass : Nat"""


def read(trial, name, sha):
    raw = (trial / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != sha:
        raise SystemExit(f"Unexpected SHA-256 for {name}")
    return json.loads(raw)


def emit(name, structure, rows):
    items = ",\n".join("⟨" + ", ".join(map(str, row)) + "⟩" for row in rows)
    return f"def {name} : List {structure} := [{items}]"


def export(trial):
    schedule = read(trial, "schedule.json",
                    "bcace206c018c897e52bab317b7b3a1b8c2c716624e4eb820225f096242fcf27")
    base = read(trial, "base.json",
                "f42e620b6c46676256b60b71a12f25223f4cf57c240a496de7dd6f1a57705b1a")
    manifest = read(trial, "schedule-rows.json",
                    "ef9f04749fcfcb18c42f6dc5e62fc07627cfae83639372436645f1a58c29aec4")
    pairs = ([x["rows"], x["slots"], *x["query"][:2], x["query"][2:]]
             for x in base["couplings"])
    local = ([int(k), v["policy"], v["rows"], v["singleton"]]
             for k, v in manifest.items())
    out = [HEADER, emit("pairs", "Pair", pairs), emit("localsData", "Local", local),
           emit("modes", "Mode", schedule["modes"]), "end Seven.Coupled"]
    return ("\n".join(out) + "\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", type=Path)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    generated = export(args.trial)
    if args.check:
        if OUTPUT.read_bytes() != generated:
            raise SystemExit("CoupledData.lean differs from the pinned trial export")
        print("PASS CoupledData.lean matches the pinned trial export")
    else:
        OUTPUT.write_bytes(generated)
