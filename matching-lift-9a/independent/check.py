"""Use the two unmodified verification routines from Kamieth's pinned release."""
import ast, hashlib, json
from pathlib import Path
from verify_certificate import verify_refinement_dag, verify_bilateral_listing
root = Path(__file__).resolve().parents[1]
src = root.parent / 'LiftLean/Seven/Balance.lean'
def checked(p, digest):
    raw = p.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f'unexpected digest for {p}')
    return raw
plan = json.loads(checked(root / 'plan.json', 'b18820cd947653901ea8bee0c973594d0cdd154e65032a1439421fe833884c00'))
proof = json.loads(checked(root / 'proof.json', '1ab21d64c1abf79daa09af808bd927854119a38511255b6b3c924991df93b284'))
data = checked(src, 'd3d95eaf717ddd189bc46f6718dfd21eb51a785778e80f8e97f9b59cd16b0154').decode()
listing = []
for line in data.splitlines():
    if ' : Row := ⟨' in line:
        sig, val, needs, floor = ast.literal_eval(line.partition('⟨')[2].split('⟩')[0])
        if floor != proof['gains'][len(listing)]:
            raise ValueError('exported gain mismatch')
        listing.append([sig, val, needs])
print(json.dumps(verify_refinement_dag(plan),sort_keys=True))
print(json.dumps(verify_bilateral_listing(plan,proof,listing),sort_keys=True))

if plan["numerator"] != proof["threshold"] or plan["numerator"] != 3258852127135637260000000000000:
    raise ValueError("unexpected threshold")
if plan["numerator"] - 3258852126674133110000000000000 != 46150415*10**13:
    raise ValueError("incorrect difference from Kamieth")
print("PASS threshold and difference")

# Negative tests run on copies after the file digest checks.
from copy import deepcopy
def reject(label, routine, *args):
    try:
        routine(*args)
    except ValueError as exc:
        print("REJECTED", label, str(exc)[:105])
        return
    raise AssertionError(f"mutation accepted in {label}")

bad = deepcopy(proof)
bad["gains"][64] += 1
reject("minimum gain", verify_bilateral_listing, plan, bad, listing)
bad = deepcopy(proof)
bad["demand"][0] = hex(int(bad["demand"][0],16)+1)
reject("demand", verify_bilateral_listing, plan, bad, listing)
bad = deepcopy(listing)
bad[0][1] += 1
reject("signature mass", verify_bilateral_listing, plan, proof, bad)
bad = deepcopy(listing)
bad[1][0] = bad[0][0]
reject("duplicate signature", verify_bilateral_listing, plan, proof, bad)
bad = deepcopy(plan)
bad["atoms"]["A"].append(bad["atoms"]["A"][0])
reject("duplicate physical word", verify_refinement_dag, bad)
bad = deepcopy(plan)
roots = bad["refinement"]["roots"][0]
roots["A"] = roots["D"]
reject("conflicting roots", verify_refinement_dag, bad)
