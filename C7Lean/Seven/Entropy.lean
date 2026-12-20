import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic matching arithmetic from paper/count.tex.
The finite types index supported signatures and active roles. For role s,
pool s denotes the total mass of its pool. Multiplicities count repeated
roles, even when both positions of a signature use the same role. -/

namespace MatchingEntropy

open Real

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Per-signature gain in the matching criterion. -/
noncomputable def gain (w U : I → ℝ) (b pool x : S → ℝ) (m : I → S → ℕ) (i : I) : ℝ :=
  U i / w i * ∏ s, (b s / (pool s * x s)) ^ m i s

/-- Logarithm of the completion factor A. -/
noncomputable def logA (w U : I → ℝ) (b x : S → ℝ) : ℝ :=
  (∑ i, w i * log (U i)) - ∑ s, b s * log (x s)

/-- Logarithm of the matching factor B, including the role frequencies. -/
noncomputable def logB (w : I → ℝ) (b pool : S → ℝ) : ℝ :=
  -(∑ i, w i * log (w i)) + ∑ s, b s * log (b s / pool s)

variable {w U : I → ℝ} {b pool x : S → ℝ} {m : I → S → ℕ} {ρ : ℝ}

/-- Averaging log gains collects each role exactly with its supply mass. -/
theorem log_gain_identity
    (hw : ∀ i, 0 < w i) (hU : ∀ i, 0 < U i)
    (hb : ∀ s, 0 < b s) (hp : ∀ s, 0 < pool s) (hx : ∀ s, 0 < x s)
    (hm : ∀ s, b s = ∑ i, w i * (m i s : ℝ)) :
    (∑ i, w i * log (gain w U b pool x m i)) = logA w U b x + logB w b pool := by
  have point (i : I) :
      w i * log (gain w U b pool x m i) =
        w i * log (U i) - w i * log (w i) +
        ∑ s, w i * (m i s : ℝ) * (log (b s / pool s) - log (x s)) := by
    have hr (s : S) : 0 < b s / (pool s * x s) :=
      div_pos (hb s) (mul_pos (hp s) (hx s))
    have hprod : 0 < ∏ s, (b s / (pool s * x s)) ^ m i s :=
      Finset.prod_pos fun s _ => pow_pos (hr s) _
    unfold gain
    rw [Real.log_mul (div_pos (hU i) (hw i)).ne' hprod.ne',
        Real.log_div (hU i).ne' (hw i).ne',
        Real.log_prod (fun s _ => (pow_pos (hr s) (m i s)).ne'),
        mul_add, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.log_pow, ← div_div, Real.log_div (div_pos (hb s) (hp s)).ne' (hx s).ne',
        mul_assoc]
  simp_rw [point]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  have collect :
      (∑ s, ∑ i, w i * (m i s : ℝ) * (log (b s / pool s) - log (x s))) =
      ∑ s, b s * (log (b s / pool s) - log (x s)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← hm s]
  rw [collect]
  simp only [mul_sub, Finset.sum_sub_distrib, logA, logB]
  ring

/-- A weighted log inequality suffices, so no real powers of gains are needed. -/
theorem log_gain_lower
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hU : ∀ i, 0 < U i)
    (hb : ∀ s, 0 < b s) (hp : ∀ s, 0 < pool s) (hx : ∀ s, 0 < x s)
    (hm : ∀ s, b s = ∑ i, w i * (m i s : ℝ))
    (hr : 0 < ρ) (hg : ∀ i, ρ ≤ gain w U b pool x m i) :
    log ρ ≤ logA w U b x + logB w b pool := by
  rw [← log_gain_identity hw hU hb hp hx hm]
  calc
    log ρ = ∑ i, w i * log ρ := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_log hr (hg i)) (hw i).le

/-- Entropy of a finite positive probability vector is at most log cardinality. -/
theorem entropy_upper (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    -(∑ i, w i * log (w i)) ≤ log (Fintype.card I : ℝ) := by
  have hn : 0 < (Fintype.card I : ℝ) := by
    have hn' : 0 < Fintype.card I := by
      by_contra! h
      have : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      simp at hs
    exact_mod_cast hn'
  let n : ℝ := Fintype.card I
  have term (i : I) :
      -(w i * log (w i)) - w i * log n ≤ n⁻¹ - w i := by
    have hi := hw i
    have hpos : 0 < n := hn
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hi hpos))) hi.le
    rw [Real.log_inv, Real.log_mul hi.ne' hpos.ne', mul_sub, mul_one,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ hi.ne', one_mul] at h
    linarith
  have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ => term i
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hs,
      one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hs] at bound
  change _ - log n ≤ n * n⁻¹ - 1 at bound
  rw [mul_inv_cancel₀ hn.ne', sub_self] at bound
  exact sub_nonpos.mp bound

theorem logB_upper (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hb : ∀ s, 0 < b s) (hle : ∀ s, b s ≤ pool s) :
    logB w b pool ≤ log (Fintype.card I : ℝ) := by
  unfold logB
  apply le_trans _ (entropy_upper hw hs)
  apply add_le_of_nonpos_right
  refine Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (hb s).le ?_
  have hp := (hb s).trans_le (hle s)
  exact Real.log_nonpos (div_pos (hb s) hp).le ((div_le_one hp).mpr (hle s))

/-- Leaf loss when matching is omitted and the signatures are prescribed. -/
theorem leaf_log_gain
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hU : ∀ i, 0 < U i)
    (hb : ∀ s, 0 < b s) (hle : ∀ s, b s ≤ pool s) (hx : ∀ s, 0 < x s)
    (hm : ∀ s, b s = ∑ i, w i * (m i s : ℝ))
    (hr : 0 < ρ) (hg : ∀ i, ρ ≤ gain w U b pool x m i) :
    log ρ - log (Fintype.card I : ℝ) ≤ logA w U b x := by
  have hp (s : S) := (hb s).trans_le (hle s)
  exact sub_le_iff_le_add.mpr
    ((log_gain_lower hw hs hU hb hp hx hm hr hg).trans
      (add_le_add_right (logB_upper hw hs hb hle) _))

/-- Strict gain for the internal steps of the matching construction. -/
theorem log_gain_pos
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hU : ∀ i, 0 < U i)
    (hb : ∀ s, 0 < b s) (hp : ∀ s, 0 < pool s) (hx : ∀ s, 0 < x s)
    (hm : ∀ s, b s = ∑ i, w i * (m i s : ℝ))
    (hr : 1 < ρ) (hg : ∀ i, ρ ≤ gain w U b pool x m i) :
    0 < logA w U b x + logB w b pool :=
  (Real.log_pos hr).trans_le (log_gain_lower hw hs hU hb hp hx hm (zero_lt_one.trans hr) hg)

end MatchingEntropy
