import Seven.Types

open Finset Nat
namespace MatchingCount
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

/-- Refining each class independently is exactly equivalent to choosing the refined
histogram at once. Singleton fibres cover unused marks. -/
theorem collapse (c : (i : I) → J i → ℕ) :
    multinomial univ (fun i => ∑ j, c i j) *
      (∏ i, multinomial univ (c i)) =
    multinomial univ (fun p : Sigma J => c p.1 p.2) := by
  apply Nat.eq_of_mul_eq_mul_left
    (prod_factorial_pos univ (fun p : Sigma J => c p.1 p.2))
  rw [multinomial_spec, Fintype.prod_sigma, Fintype.sum_sigma]
  rw [mul_left_comm, ← prod_mul_distrib]
  simp only [multinomial_spec]
  rw [mul_comm, multinomial_spec]

/-- Three successive choices. The first index allocates a pool, the second
chooses a role, the last resolves a conditional refinement. -/
theorem collapse_three {K : (i : I) → J i → Type} [∀ i j, Fintype (K i j)]
    (c : (i : I) → (j : J i) → K i j → ℕ) :
    multinomial univ (fun i => ∑ j, ∑ a, c i j a) *
      (∏ i, multinomial univ (fun j => ∑ a, c i j a)) *
      (∏ i, ∏ j, multinomial univ (c i j)) =
    multinomial univ (fun p : Σ i, Σ j, K i j => c p.1 p.2.1 p.2.2) := by
  rw [mul_assoc, ← prod_mul_distrib]
  simp_rw [collapse]
  have h := collapse (J := fun i => Σ j, K i j)
    (fun i (p : Σ j, K i j) => c i p.1 p.2)
  simp only [Fintype.sum_sigma] at h
  exact h

end MatchingCount
#print axioms MatchingCount.collapse_three
