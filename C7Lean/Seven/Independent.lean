import Seven.Schedule
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Shannon
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {β : ι → Type} [∀ i, Fintype (β i)]

theorem cylinders (p : ∀ i, β i → ℝ) (norm : ∀ i, ∑ x, p i x = 1)
    (used : Finset ι) (v : ∀ i, β i) :
    (∑ f ∈ Fintype.piFinset (fun i => if i ∈ used then {v i} else univ),
      ∏ i, p i (f i)) = ∏ i ∈ used, p i (v i) := by
  rw [← Finset.prod_univ_sum]
  rw [← Finset.prod_filter_of_ne (s := univ) (p := fun i => i ∈ used) (by
    intro i _ h
    by_contra hi
    simp [hi, norm] at h)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.prod_congr rfl
  intro i hi
  simp [hi]
end Shannon
