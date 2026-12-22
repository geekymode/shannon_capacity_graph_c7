import Seven.FrontData
namespace Seven.Front

def budget : ℕ := 10^42

def debit (m : Menu) (i : ℕ) : ℕ :=
  ((m.vars.filter fun v => v.row == i).map Variant.mass).sum

def amounts (m : Menu) : List ℕ :=
  (m.rows.zipIdx.map fun (r,i) => r.mass - debit m i) ++ m.vars.map Variant.mass

def parents (r : Row) := r.pools.eraseIdx r.slot.toNat

def safe (m : Menu) (v : Variant) : Bool :=
  match m.rows[v.row]? with
  | none => false
  | some r => decide (0 ≤ r.slot ∧ r.slot < 3 ∧ r.pools.length = 3) &&
    !v.words.isEmpty && v.words.all fun w =>
      w.toList.length == 3 && w.toList[r.slot.toNat]? != some '*' &&
      (!(w.toList.contains '*') || decide (parents r).Nodup)

def ok (m : Menu) : Bool :=
  decide ((amounts m).sum = budget) &&
  (amounts m).all (fun a => decide (0 < a)) && m.vars.all (safe m)

set_option maxHeartbeats 6000000 in
theorem checked : menus.length = 107 ∧
    (menus.map fun m => m.rows.length).sum = 893 ∧
    (menus.map fun m => m.vars.length).sum = 59 ∧
    ((menus.flatMap Menu.vars).flatMap fun v =>
      v.words.filter fun w => w.toList.contains '*').length = 102 ∧
    menus.all ok = true := by decide +kernel

theorem valid {m : Menu} (hm : m ∈ menus) :
    (amounts m).sum = budget ∧ (∀ a ∈ amounts m, 0 < a) ∧
    ∀ v ∈ m.vars, safe m v = true := by
  have h := List.all_eq_true.mp checked.2.2.2.2 m hm
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

abbrev Action (m : Menu) := Fin (amounts m).length
noncomputable def prob (m : Menu) (a : Action m) : ℝ :=
  ((amounts m).get a : ℝ) / budget

theorem normalized {m : Menu} (hm : m ∈ menus) :
    (∀ a, 0 < prob m a) ∧ ∑ a, prob m a = 1 := by
  have hb : 0 < (budget : ℝ) := by norm_num [budget]
  constructor
  · intro a
    exact div_pos (by exact_mod_cast (valid hm).2.1 _ (List.get_mem _ a)) hb
  · have h : ∑ a, (amounts m).get a = budget := by
      rw [← List.sum_ofFn, List.ofFn_get, (valid hm).1]
    unfold prob
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h, mul_inv_cancel₀ hb.ne']

#print axioms normalized

theorem masked {m : Menu} (hm : m ∈ menus) {v : Variant} (hv : v ∈ m.vars)
    {r : Row} (hr : m.rows[v.row]? = some r)
    {w : String} (hw : w ∈ v.words) (star : w.toList.contains '*' = true) :
    (parents r).Nodup ∧ w.toList[r.slot.toNat]? ≠ some '*' := by
  have h := (valid hm).2.2 v hv
  simp only [safe, hr, Bool.and_eq_true, List.all_eq_true] at h
  have a := h.2 w hw
  simp at star
  simp [star] at a
  exact ⟨a.2, a.1.2⟩

abbrev Slots (r : Row) (pool : ℤ) :=
  {i : Fin (parents r).length // (parents r).get i = pool}

/-- A single template in the exported schedule. At a masked word there
is at most one parent position in each pool. The placement and mask are
fixed before the permutation and the payoff can inspect all kept slots. -/
theorem masked_draw {m : Menu} (hm : m ∈ menus) {v : Variant} (hv : v ∈ m.vars)
    {r : Row} (hr : m.rows[v.row]? = some r)
    {w : String} (hw : w ∈ v.words) (star : w.toList.contains '*' = true)
    (pool : ℤ) {R : Type} [Fintype R] [DecidableEq R]
    (u : Slots r pool → R) (keep : Slots r pool → Prop)
    (z : Subtype keep → R) (pay : (Subtype keep → R) → ℝ) :
    ∑ σ : Equiv.Perm R, pay (fun k : Subtype keep => σ (u k.val)) =
      ∑ σ : Equiv.Perm R, pay (σ ∘ z) := by
  have unique : ∀ i j : Slots r pool, i = j := by
    intro i j
    exact Subtype.ext ((masked hm hv hr hw star).1.get_inj_iff.mp
      (i.property.trans j.property.symm))
  exact Seven.GlobalMatching.drop_mask u (fun i j _ => unique i j) keep z
    (fun i j _ => Subtype.ext (unique i.val j.val)) pay

#print axioms masked_draw
end Seven.Front
