import Seven.GlobalMatching
import Seven.PoolLaw

/-! Assemble the one-pool law and the schedule average.
A draw consists of one instruction and one uniform permutation. Profiles may
depend on the proposed history and the instruction. They are fixed before
the permutation at this address is exposed. -/

open Finset
open scoped Classical
noncomputable section
namespace Seven.MatchedSchedule
open Seven.GlobalMatching Seven.PoolLaw Seven.Alignment

structure Profile (R T G : Type) [Fintype R] [DecidableEq T] where
  ranks : R → T
  groups : R → G
  target : R → T
  balance : hist target = hist ranks

section Single
variable {R T G A : Type} [Fintype R] [DecidableEq R]
  [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
  [Fintype A] [DecidableEq A]

def ratio (x : Profile R T G) : ℝ :=
  (↑(∏ j, Nat.multinomial univ (hist (part x.groups x.target j))) : ℝ) /
    ↑(Nat.multinomial univ (hist x.ranks))

theorem ratio_eq (x : Profile R T G) :
    ratio x = ((good x.ranks x.groups x.target).card : ℝ) /
      ↑(Fintype.card R).factorial := by
  have pos : 0 < Nat.multinomial univ (hist x.ranks) := by
    rw [← words_card]
    exact card_pos.mpr ⟨x.ranks, by simp [words]⟩
  unfold ratio
  rw [div_eq_div_iff (by exact_mod_cast pos.ne')
    (by exact_mod_cast Nat.factorial_ne_zero (Fintype.card R))]
  rw [mul_comm]
  exact_mod_cast (hypergeometric x.ranks x.groups x.target x.balance).symm

def drawWeight (p : A → ℝ) (z : A × Equiv.Perm R) : ℝ :=
  p z.1 / ↑(Fintype.card R).factorial

omit [DecidableEq A] in
theorem draw_normalized (p : A → ℝ) (h : ∑ a, p a = 1) :
    ∑ z : A × Equiv.Perm R, drawWeight p z = 1 := by
  rw [Fintype.sum_prod_type, ← h]
  apply sum_congr rfl
  intro a _
  have pos : (↑(Fintype.card R).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card R)
  simp only [drawWeight, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  exact mul_div_cancel₀ _ pos

def permitted (U : Finset A) (x : A → Profile R T G) : Finset (A × Equiv.Perm R) :=
  univ.filter fun z => z.1 ∈ U ∧ z.2 ∈ good (x z.1).ranks (x z.1).groups (x z.1).target

/-- Sum over an instruction once even when it affects several tests. -/
theorem local_mass (p : A → ℝ) (U : Finset A) (x : A → Profile R T G) :
    ∑ z ∈ permitted U x, drawWeight p z = ∑ a ∈ U, p a * ratio (x a) := by
  unfold permitted
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [drawWeight]
  conv_rhs => rw [← univ_inter U, ← filter_mem_eq_inter, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ U
  · simp only [ha, true_and, ite_true, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul, ratio_eq]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm]
  · simp [ha]

end Single
end Seven.MatchedSchedule

namespace Seven.MatchedSchedule
open Seven.GlobalMatching Seven.PoolLaw Seven.Alignment

variable {D H T G : Type} [Fintype D] [DecidableEq D] [Fintype H]
  [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
  {A R : D → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

def tests (U : H → ∀ i, Finset (A i)) (X : H → ∀ i, A i → Profile (R i) T G)
    (h : H) : Tests (fun i => A i × Equiv.Perm (R i)) :=
  fun i => permitted (U h i) (X h i)

def score (p : ∀ i, A i → ℝ) (U : H → ∀ i, Finset (A i))
    (X : H → ∀ i, A i → Profile (R i) T G)
    {n : ℕ} (f : H → Word (Fin 7) (Fin n)) (t : ℝ) : ℝ :=
  ∑ h, (∏ i, ∑ a ∈ U h i, p i a * ratio (X h i a)) * wordWeight t (f h)

/-- A capacity reduction with no random-family or normalization hypothesis.
The remaining obligations are comparison of compatible histories and a
lower bound on the explicit sum over proposals. -/
theorem capacity_of_profiles
    (p : ∀ i, A i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (U : H → ∀ i, Finset (A i)) (X : H → ∀ i, A i → Profile (R i) T G)
    {n : ℕ} (f : H → Word (Fin 7) (Fin n))
    (compare : ∀ a b, Compatible (tests U X a) (tests U X b) →
      Replay (SimpleGraph.cycleGraph 7) (f a) (f b) (a = b))
    {t : ℝ} (hn : 0 < n) (ht : 1 ≤ t)
    (gain : 1 < score p U X f t) :
    t < Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  apply capacity_of_tests (tests U X) f (fun i => drawWeight (p i))
    (fun i z => div_nonneg (hp i z.1) (by positivity))
    (fun i => draw_normalized (p i) (h1 i)) compare hn ht
  simpa only [score, mass, tests, local_mass] using gain

#print axioms capacity_of_profiles
end Seven.MatchedSchedule
