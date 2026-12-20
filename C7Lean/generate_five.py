import json
from pathlib import Path

w = json.loads(Path(
    "../matchlab/anc/data/bpz_seed.json"
).read_bytes())["I0"]
assert len(w) == 367

def table(cols):
    return " ".join(
        f"if n = {i} then {x} else"
        for i,x in enumerate(cols[:-1])
    ) + " " + str(cols[-1])

D = [[x // 7**k % 7 for x in w] for k in range(5)]

def pack(v):
    return sum(x << (3*i) for i,x in enumerate(v))

def mask(v,a):
    return sum(1 << i for i,x in enumerate(v) if x == a)

print("""import Seven.Capacity
-- I0, P. Buys, S. Polak and J. Zuiddam (Apache-2.0).
namespace Seven.Five
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def col (n : Nat) : Nat :=
  """ + table(list(map(pack,D))) + """

def enc (i : Fin 367) (k : Fin 5) : Fin 7 :=
  ⟨((col k.val >>> (3*i.val)) % 8) % 7,
    Nat.mod_lt _ (by decide)⟩

private def bits (k : Fin 5) (a : Fin 7) : Nat :=
  let n := 7*k.val+a.val
  """ + table([mask(v,a) for v in D for a in range(7)]) + """

private def near (i : Fin 367) (k : Fin 5) : Nat :=
  let a := enc i k
  bits k a ||| bits k (a+1) ||| bits k (a-1)

private theorem belongs : ∀ (j : Fin 367) (k : Fin 5),
    (bits k (enc j k)).testBit j.val = true := by
  decide +kernel

private theorem isolated : ∀ i : Fin 367,
    near i 0 &&& near i 1 &&& near i 2 &&&
    near i 3 &&& near i 4 = 2 ^ i.val := by
  decide +kernel

private theorem close_cases : ∀ a b : Fin 7,
    (a = b ∨ (SimpleGraph.cycleGraph 7).Adj a b) →
    b = a ∨ b = a+1 ∨ b = a-1 := by
  decide +kernel

theorem separated {i j : Fin 367} (h : i ≠ j) :
    ∃ k : Fin 5, enc i k ≠ enc j k ∧
      ¬ (SimpleGraph.cycleGraph 7).Adj
        (enc i k) (enc j k) := by
  by_contra bad
  have hit (k : Fin 5) :
      (near i k).testBit j.val = true := by
    have hc : enc i k = enc j k ∨
        (SimpleGraph.cycleGraph 7).Adj
          (enc i k) (enc j k) := by
      by_cases e : enc i k = enc j k
      · exact Or.inl e
      · exact Or.inr
          (Classical.byContradiction fun q =>
            bad ⟨k,e,q⟩)
    have b := belongs j k
    rcases close_cases _ _ hc with e|e|e <;>
      rw [e] at b <;>
      simp [near, Nat.testBit_or, b]
  have t := congrArg
    (fun x : Nat => x.testBit j.val) (isolated i)
  have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp only [Nat.testBit_and, hit,
    Nat.testBit_two_pow_of_ne ne] at t
  contradiction

theorem safe :
    Shannon.Safe (SimpleGraph.cycleGraph 7) enc :=
  fun _ _ h => separated h

theorem hasCode :
    Shannon.HasCode (SimpleGraph.cycleGraph 7) 5 367 :=
  ⟨enc, safe⟩

theorem rate :
    (367 : ℝ) ^ (5 : ℝ)⁻¹ ≤
      Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  simpa using Shannon.rate_le _
    (by decide : 0 < 5) hasCode

theorem lower :
    (3.257865966783515 : ℝ) <
      Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  exact Shannon.lower _ (by norm_num)
    (by decide : 0 < 5) hasCode (by norm_num)

end Seven.Five

#print axioms Seven.Five.separated
#print axioms Seven.Five.rate
#print axioms Seven.Five.lower""")
