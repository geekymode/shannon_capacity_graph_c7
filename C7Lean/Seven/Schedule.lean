import Seven.Conversion

namespace Shannon
variable {V Ω : Type} [Fintype V] [Nonempty V] [Fintype Ω]
  {G : SimpleGraph V} {n : ℕ} {t : ℝ}

theorem by_average {I : Ω → Type} [∀ s, Fintype (I s)]
    (P : ∀ s, Partial G (I s) n) (p : Ω → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hnorm : ∑ s, p s = 1)
    (hn : 0 < n) (ht : 1 ≤ t)
    (h : 0 < Real.log (∑ s, p s * (P s).weight t)) :
    t < capacity G := by
  by_contra! bad
  have nonneg : 0 ≤ ∑ s, p s * (P s).weight t := by
    have ht' : 0 < t := zero_lt_one.trans_le ht
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (hp s)
    unfold Partial.weight
    apply Finset.sum_nonneg
    intros
    positivity
  apply (Real.log_nonpos nonneg _).not_gt h
  rw [← hnorm]
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_of_le_one_right (hp s)
  exact le_of_not_gt fun hw => bad.not_gt ((P s).capacity_gt hn ht hw)
end Shannon
#print axioms Shannon.by_average
