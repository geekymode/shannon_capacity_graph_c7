import Seven.Balance
import Seven.Margin
namespace Shannon.Balance

/- Relate the recursive kernel computations to the previous table formulas. -/
theorem entry_eq_getD (xs : List Nat) (i : Nat) :
    entry xs i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [entry]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem sumOn_eq_map_sum (f : Row → Nat) (xs : List Row) :
    sumOn f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumOn, List.map_cons, List.sum_cons, ih]

theorem weighted_margin :
    (total : ℝ) * (1 / 10^13) ≤
      (rows.map fun r => (weight r : ℝ) * Real.log ((top r : ℝ) / bottom r)).sum := by
  have h := Seven.weighted weight top bottom rows (by
    intro r hr
    obtain ⟨_,_,_,_,hw,hb,_,_,_,hg⟩ := gains r hr
    exact ⟨hw,hb,hg⟩)
  rw [mass_checked] at h
  exact h
end Shannon.Balance
#print axioms Shannon.Balance.weighted_margin
