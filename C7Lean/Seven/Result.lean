import Seven.Schedule
import Seven.Loss
namespace Seven
open Shannon Real
noncomputable def target : ℝ := 325885212577686563 / 10^17

/-- Conditional reduction. The matching count must still be supplied. -/
theorem of_matching_count {Ω : Type} [Fintype Ω] {I : Ω → Type}
    [∀ s, Fintype (I s)] {n h : ℕ} {D σ N P S : ℝ}
    (C : ∀ s, Partial (SimpleGraph.cycleGraph 7) (I s) n)
    (p : Ω → ℝ) (hp : ∀ s, 0 ≤ p s) (norm : ∑ s, p s = 1)
    (hn : 0 < n) (hh : (h : ℝ) = 10^24)
    (hN : 10^100 ≤ N) (p0 : 0 ≤ P) (p1 : P ≤ 10^30)
    (hs : 0 < σ) (hσ : σ ≤ 333) (hD : D ≤ 2100) (eq : S = N * (10^80)^h)
    (count : ((h : ℝ) - 1) * S * (log (1 + 1 / 10^12) - Loss.loss D target)
      - S * (log σ + 4 * D * log target)
      - 2 * P * 10^40 * (10^80)^h * log (S + 1) ≤
        log (∑ s, p s * (C s).weight target)) :
    target < capacity (SimpleGraph.cycleGraph 7) := by
  have ht : 1 ≤ target := by norm_num [target]
  have hu : target < 4 := by norm_num [target]
  apply by_average C p hp norm hn ht
  have a : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have b : 0 < S := by rw [eq]; positivity
  exact lt_of_lt_of_le ((show 0 < 10^10 * S by positivity).trans
    (Loss.estimate hh hN p0 p1 hs hσ ht hu hD eq)) count
end Seven
#print axioms Seven.of_matching_count
