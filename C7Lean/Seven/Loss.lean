import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option maxRecDepth 4096
namespace Seven.Loss
open Real

theorem rho : 1 / 10^13 < log (1 + 1 / 10^12) := by
  apply lt_of_lt_of_le _ (one_sub_inv_le_log_of_pos (by norm_num))
  norm_num

theorem ten : log 10 < 5 / 2 := by
  have h := log_le_log (x := (10:ℝ)^2) (y := 2^7)
    (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

noncomputable def loss (D t : ℝ) :=
  log 19 / 10^40 + D * (2 / 10^40 + 147456 / 10^40) * log t +
  147456 / 10^40 * (1 + log (1 + 2 * 10^40))

theorem small {D t : ℝ} (hD : D ≤ 2100)
    (ht : 1 ≤ t) (hu : t < 4) : loss D t < 1 / 10^31 := by
  have a := log_le_log (x := 1 + 2 * 10^40) (y := 10^41)
    (by norm_num) (by norm_num)
  rw [log_pow] at a
  norm_num at a
  have b : D * log t ≤ 2100 * 3 :=
    mul_le_mul hD
      (by linarith [log_le_sub_one_of_pos (show 0 < t by linarith)])
      (log_nonneg ht) (by norm_num)
  unfold loss
  linarith only [a, ten, b,
    log_le_sub_one_of_pos (show (0:ℝ) < 19 by norm_num)]

theorem logSize {N : ℝ} (hN : 2 ≤ N) (h : ℕ) :
    log (N * (10^80)^h + 1) ≤ 2 * log N + 200 * h := by
  have n : 0 < N := by linarith
  have a : (1:ℝ) ≤ (10^80)^h := one_le_pow₀ (by norm_num)
  have b : 1 ≤ N * (10^80)^h :=
    one_le_mul_of_one_le_of_one_le (by linarith) a
  have e := log_le_log (show 0 < N * (10^80)^h + 1 by positivity)
    (show N * (10^80)^h + 1 ≤ N * (N * (10^80)^h) by
      linarith [mul_le_mul_of_nonneg_right hN
        (show 0 ≤ N * (10^80)^h by positivity)])
  rw [log_mul n.ne' (by positivity), log_mul n.ne' (by positivity),
    log_pow, log_pow] at e
  rw [show ((80 : ℕ) : ℝ) = 80 by norm_num] at e
  linarith [mul_le_mul_of_nonneg_left ten.le
    (Nat.cast_nonneg (α := ℝ) h)]

theorem overhead {N P : ℝ} (hN : 10^100 ≤ N) (hP : P ≤ 10^30) :
    2 * P * 10^40 * (2 * log N + 200 * 10^24) < N := by
  have n : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have a := log_le_sub_one_of_pos (show 0 < N / 10^90 by positivity)
  rw [log_div n.ne' (by norm_num), log_pow] at a
  norm_num at a
  have b : 0 ≤ 2 * log N + 200 * 10^24 := by
    have := log_nonneg (show 1 ≤ N from le_trans (by norm_num) hN)
    positivity
  norm_num at hN
  linarith only [hN, a, ten, mul_le_mul_of_nonneg_right hP b]

theorem cost {N P : ℝ} {h : ℕ} (hh : (h : ℝ) = 10^24)
    (hN : 10^100 ≤ N) (hp : 0 ≤ P) (hP : P ≤ 10^30) :
    2 * P * 10^40 * (10^80)^h * log (N * (10^80)^h + 1)
      < N * (10^80)^h := by
  have e := logSize (N := N) (le_trans (by norm_num) hN) h
  rw [hh] at e
  have a := mul_le_mul_of_nonneg_left e
    (show 0 ≤ 2 * P * 10^40 by positivity)
  have b := mul_lt_mul_of_pos_right (a.trans_lt (overhead hN hP))
    (show (0:ℝ) < (10^80)^h by positivity)
  linarith only [b]

theorem estimate {D t σ N P S : ℝ} {h : ℕ} (hh : (h : ℝ) = 10^24)
    (hN : 10^100 ≤ N) (hp : 0 ≤ P) (hP : P ≤ 10^30)
    (hs : 0 < σ) (hσ : σ ≤ 333) (ht : 1 ≤ t) (hu : t < 4)
    (hD : D ≤ 2100) (eq : S = N * (10^80)^h) :
    10^10 * S < ((h : ℝ) - 1) * S * (log (1 + 1 / 10^12) - loss D t)
      - S * (log σ + 4 * D * log t)
      - 2 * P * 10^40 * (10^80)^h * log (S + 1) := by
  have a := cost hh hN hp hP
  rw [← eq] at a
  have n : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have s : 0 < S := eq.symm ▸ (show 0 < N * (10^80)^h by positivity)
  have b : D * log t ≤ 2100 * 3 :=
    mul_le_mul hD
      (by linarith [log_le_sub_one_of_pos (show 0 < t by linarith)])
      (log_nonneg ht) (by norm_num)
  have c : (10:ℝ)^10 + 1 <
      (10^24 - 1) * (log (1 + 1 / 10^12) - loss D t)
      - (log σ + 4 * D * log t) := by
    linarith only [rho, small hD ht hu, b, log_le_sub_one_of_pos hs, hσ]
  rw [hh]
  have d := sub_lt_sub (mul_lt_mul_of_pos_left c s) a
  convert d using 1 <;> ring

theorem paperN {Z : ℝ} (hz : 1 ≤ Z) :
    (10:ℝ)^100 ≤ 10^500 * Z := by
  exact le_trans (pow_le_pow_right₀ (by norm_num)
    (by decide : 100 ≤ 500))
    (le_mul_of_one_le_right (by positivity) hz)

theorem lengthBound {D S : ℝ} {h : ℕ} (hh : (h : ℝ) = 10^24)
    (hs : 0 < S) (hd : 0 ≤ D) (hD : D ≤ 2100) (C : ℕ → ℝ)
    (hc : ∀ i ≤ h, (10^80 : ℝ)^i * C i ≤ 3 * S) :
    D * ∑ i ∈ Finset.range (h+1), (10^80 : ℝ)^i * C i
      < 10^28 * S := by
  have a : ∑ i ∈ Finset.range (h+1), (10^80 : ℝ)^i * C i ≤
      ∑ _i ∈ Finset.range (h+1), 3 * S := by
    exact Finset.sum_le_sum fun i hi =>
      hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, hh] at a
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left a hd)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hD (by positivity))
      (by linarith))

theorem exponent {S W n t : ℝ} (hs : 0 < S) (ht : 1 ≤ t) (hu : t < 4)
    (hn : n < 10^28 * S) (hw : 10^10 * S < log W) :
    n * log t < 10^40 * log W := by
  have a := mul_le_mul hn.le (show log t ≤ 3 by
    linarith [log_le_sub_one_of_pos (show 0 < t by linarith)])
    (log_nonneg ht) (show 0 ≤ 10^28 * S by positivity)
  linarith

theorem powCompare {t W : ℝ} {n k : ℕ} (ht : 0 < t) (hw : 0 < W)
    (h : n * log t < k * log W) : t^n < W^k := by
  apply (log_lt_log_iff (pow_pos ht n) (pow_pos hw k)).mp
  rwa [log_pow, log_pow]

theorem positiveExponent {D t σ N P S W : ℝ} {h n k : ℕ}
    (hk : (k : ℝ) = 10^40)
    (hh : (h : ℝ) = 10^24) (hN : 10^100 ≤ N)
    (hp : 0 ≤ P) (hP : P ≤ 10^30)
    (hs : 0 < σ) (hσ : σ ≤ 333) (ht : 1 ≤ t) (hu : t < 4)
    (hD : D ≤ 2100) (eq : S = N * (10^80)^h)
    (hn : (n : ℝ) < 10^28 * S)
    (hw : 0 < W)
    (he : ((h : ℝ) - 1) * S * (log (1 + 1 / 10^12) - loss D t)
      - S * (log σ + 4 * D * log t)
      - 2 * P * 10^40 * (10^80)^h * log (S + 1)
      ≤ log W) : 1 < W ∧ t^n < W^k := by
  have nN : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have s : 0 < S := by rw [eq]; positivity
  have w := (estimate hh hN hp hP hs hσ ht hu hD eq).trans_le he
  refine ⟨(log_pos_iff hw.le).mp (lt_trans (by positivity) w), ?_⟩
  have t0 : 0 < t := by linarith
  have e := exponent s ht hu hn w
  exact powCompare t0 hw (by rw [hk]; exact e)

theorem conversion {t W M : ℝ} {d n k : ℕ} (ht : 0 < t)
    (he : t^n < W^k) (hl : t^d * W^k ≤ M * t^n) : t^d < M := by
  exact lt_of_mul_lt_mul_right
    ((mul_lt_mul_of_pos_left he (show 0 < t^d by positivity)).trans_le hl)
    (show 0 ≤ t^n by positivity)

end Seven.Loss
