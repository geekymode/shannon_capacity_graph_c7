import Seven.Loss

namespace Seven
open Real

theorem margin {a b : ℕ} (hb : 0 < b)
    (h : (10^12 + 1) * b < 10^12 * a) :
    1 / 10^13 < log ((a : ℝ) / b) := by
  have h' : ((10:ℝ)^12 + 1) * b < 10^12 * a := by exact_mod_cast h
  apply Loss.rho.trans
  apply Real.log_lt_log (by positivity)
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < b)]
  linarith

theorem weighted {α : Type} (w a b : α → ℕ) (L : List α)
    (good : ∀ x ∈ L, 0 < w x ∧ 0 < b x ∧ (10^12 + 1) * b x < 10^12 * a x) :
    ((L.map w).sum : ℝ) * (1 / 10^13) ≤
    (L.map fun x => (w x : ℝ) * log ((a x : ℝ) / b x)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨_,hb,hg⟩ := good x (by simp)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (margin hb hg).le (by positivity))
      (ih fun y hy => good y (List.mem_cons_of_mem x hy))

end Seven
