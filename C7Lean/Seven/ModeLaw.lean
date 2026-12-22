import Seven.Compile
open Seven.Front
namespace Seven.Coupled

def baseMass (m : Menu) (k : ℤ) : ℕ :=
  ((m.rows.filter fun r => r.pools == [k]).map Row.mass).sum

def splitMass (l : Local) (m : Menu) (k : ℤ) : ℕ :=
  ((m.rows.filter fun r => r.pools == [k]).map fun r => r.mass - spent l r).sum +
  (((switches l).filter fun v => v.src == k).map Mode.mass).sum

def law (l : Local) : Bool :=
  match menus[l.policy]? with
  | none => false
  | some m => (List.finRange 36).all fun i =>
    decide (splitMass l m (key i) = baseMass m (key i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkedModes :
    (pairs.flatMap Pair.rows).length = 172 ∧
    (localsData.flatMap Local.rows).length = 480 ∧
    ((pairs.flatMap Pair.rows) ++ (localsData.flatMap Local.rows)).Nodup ∧
    (modes.map fun v => (v.key,v.src,v.dst)).Nodup ∧
    localsData.all law = true := by decide +kernel

theorem marginal {l : Local} (hl : l ∈ localsData) {m : Menu}
    (hm : menus[l.policy]? = some m) (i : Seven.Reservations.Pool) :
    splitMass l m (key i) = baseMass m (key i) := by
  have h := List.all_eq_true.mp checkedModes.2.2.2.2 l hl
  simp only [law,hm,List.all_eq_true,decide_eq_true_eq] at h
  exact h i (by simp)

theorem normalized_modes {l : Local} (hl : l ∈ localsData) {m : Menu}
    (hm : menus[l.policy]? = some m) :
    ∑ j : Fin (weights l m).length, ((weights l m).get j : ℝ) / budget = 1 := by
  have h : ∑ j, (weights l m).get j = budget := by
    rw [← List.sum_ofFn, List.ofFn_get, (mode_budget hl hm).1]
  have hb : 0 < (budget : ℝ) := by norm_num [budget]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h, mul_inv_cancel₀ hb.ne']

theorem disjoint_rows {p : Pair} (hp : p ∈ pairs) {l : Local} (hl : l ∈ localsData)
    {i : ℕ} (hi : i ∈ p.rows) : i ∉ l.rows := by
  intro h
  exact (List.nodup_append.mp checkedModes.2.2.1).2.2 i
    (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hp, hi⟩) i
    (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hl,h⟩) rfl

#print axioms marginal
#print axioms normalized_modes
#print axioms disjoint_rows
end Seven.Coupled
