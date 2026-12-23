import Bridge
import Soundness52

/-- The claimed lower bound expressed without any project-specific definitions. -/
theorem seven_cycle_witness :
    ∃ n : ℕ, 0 < n ∧ ∃ S : Finset (Fin n → Fin 7),
      (325885758539609 : ℝ) / 100000000000000 < (S.card : ℝ) ^ (n : ℝ)⁻¹ ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ¬ ∀ k, x k = y k ∨ (SimpleGraph.cycleGraph 7).Adj (x k) (y k) :=
  extract_words Iter52.unconditional_c7_capacity_gt

#print axioms seven_cycle_witness
