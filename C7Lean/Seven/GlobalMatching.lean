import Seven.Alignment
import Seven.Schedule
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-!
A schedule samples once per physical address. A proposal specifies a set of
acceptable outcomes at each address, including any joint tests on a permutation.
The proposal need not succeed at every schedule, and proposals can overlap.
-/

open Finset
open scoped Classical
noncomputable section
namespace Seven.GlobalMatching

variable {D : Type} [Fintype D] [DecidableEq D] {A : D → Type}
  [∀ i, Fintype (A i)] {H : Type} [Fintype H]

abbrev Schedule (A : D → Type) := ∀ i, A i
abbrev Tests (A : D → Type) := ∀ i, Finset (A i)

def prob (p : ∀ i, A i → ℝ) (s : Schedule A) : ℝ := ∏ i, p i (s i)

def mass (p : ∀ i, A i → ℝ) (B : Tests A) : ℝ :=
  ∏ i, ∑ a ∈ B i, p i a

def accepts (B : Tests A) (s : Schedule A) : Prop :=
  ∀ i, s i ∈ B i

theorem normalize (p : ∀ i, A i → ℝ) (h : ∀ i, ∑ a, p i a = 1) :
    ∑ s, prob p s = 1 := by
  unfold prob
  rw [← Fintype.prod_sum]
  simp [h]

/-- Filtering full schedules before summing preserves the joint law.
The tests for a repeated address are intersected in one set. -/
theorem cylinder (p : ∀ i, A i → ℝ) (B : Tests A) :
    ∑ s, (if accepts B s then prob p s else 0) = mass p B := by
  unfold mass
  rw [Finset.prod_univ_sum]
  rw [← Finset.sum_filter]
  have he : univ.filter (accepts B) = Fintype.piFinset B := by
    ext s
    simp [accepts, Fintype.mem_piFinset]
  rw [he]
  rfl

/-- A fixed proposal has one weight even if many schedules realize it. -/
theorem expected (p : ∀ i, A i → ℝ) (B : H → Tests A) (w : H → ℝ) :
    ∑ s, prob p s * (∑ h ∈ univ.filter (fun h => accepts (B h) s), w h) =
      ∑ h, mass p (B h) * w h := by
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← cylinder, Finset.sum_mul]
  exact sum_congr rfl fun s _ => by split <;> simp_all

open Seven.Alignment

/-- Two proposals can coexist only if their tests overlap at every address. -/
def Compatible (b c : Tests A) : Prop := ∀ i, ∃ a, a ∈ b i ∧ a ∈ c i

variable {V : Type} [Inhabited V] {G : SimpleGraph V} {n : ℕ}
  (B : H → Tests A) (f : H → Word V (Fin n))

def live (s : Schedule A) : Finset H := univ.filter fun h => accepts (B h) s

omit [Fintype D] [DecidableEq D] [∀ i, Fintype (A i)] [Inhabited V] in
/-- Only proposals coexisting under *one* schedule require a separation proof. -/
theorem liveCode (compare : ∀ a b, Compatible (B a) (B b) →
      Replay G (f a) (f b) (a = b)) (s : Schedule A) :
    Code G (fun h : ↥(live B s) => f h.val) := by
  intro a b ne
  have ha := (mem_filter.mp a.property).2
  have hb := (mem_filter.mp b.property).2
  have hc : Compatible (B a.val) (B b.val) := fun i => ⟨s i, ha i, hb i⟩
  by_contra h
  exact ne (Subtype.ext ((compare a.val b.val hc).agree h))

def wordWeight (t : ℝ) (x : Word V (Fin n)) :=
  (t ^ (univ.filter fun i => (x i).isSome).card)⁻¹

/-- The local comparison condition prevents duplicate words from inflating the
count, even if different schedules use different placements. -/
theorem capacity_of_tests [Fintype V] (p : ∀ i, A i → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (compare : ∀ a b, Compatible (B a) (B b) → Replay G (f a) (f b) (a = b))
    {t : ℝ} (hn : 0 < n) (ht : 1 ≤ t)
    (gain : 1 < ∑ h, mass p (B h) * wordWeight t (f h)) :
    t < Shannon.capacity G := by
  let P (s : Schedule A) := toPartial (liveCode B f compare s)
  have weight (s : Schedule A) :
      (P s).weight t = ∑ h ∈ live B s, wordWeight t (f h) := by
    rw [Finset.sum_subtype (p := fun h => h ∈ live B s) _ (fun _ => Iff.rfl)]
    rfl
  apply Shannon.by_average P (prob p)
    (fun s => prod_nonneg fun i _ => hp i (s i)) (normalize p h1) hn ht
  apply Real.log_pos
  simp_rw [weight]
  exact (expected p B (fun h => wordWeight t (f h))).symm ▸ gain

#print axioms expected
#print axioms capacity_of_tests
end Seven.GlobalMatching

namespace Seven.GlobalMatching
section Ranks
variable {K R : Type} [Finite K] [Fintype R] [DecidableEq R]

/-- The distribution of all retained ranks under one uniform permutation
is independent of their original locations. This also applies when a full
assignment is restricted to the subtype of unmasked positions. -/
theorem rank_invariance (u v : K → R) (hu : Function.Injective u)
    (hv : Function.Injective v) (pay : (K → R) → ℝ) :
    ∑ σ : Equiv.Perm R, pay (σ ∘ u) = ∑ σ : Equiv.Perm R, pay (σ ∘ v) := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair v u hv hu
  let e : Equiv.Perm (Equiv.Perm R) :=
    { toFun := fun σ => τ.trans σ
      invFun := fun σ => τ.symm.trans σ
      left_inv := by intro σ; ext x; simp
      right_inv := by intro σ; ext x; simp }
  apply Fintype.sum_equiv e
  intro σ
  apply congrArg pay
  funext k
  change σ (u k) = σ (τ (v k))
  rw [hτ]

theorem drop_mask (u : K → R) (hu : Function.Injective u)
    (keep : K → Prop) (v : Subtype keep → R) (hv : Function.Injective v)
    (pay : (Subtype keep → R) → ℝ) :
    ∑ σ : Equiv.Perm R, pay (fun k : Subtype keep => σ (u k.val)) =
      ∑ σ : Equiv.Perm R, pay (σ ∘ v) :=
  rank_invariance (u ∘ Subtype.val) v (hu.comp Subtype.val_injective) hv pay

end Ranks

/-- A branch can be discarded on failure. For a retained branch, the continuation
only needs a uniform lower bound, not independence from previous outcomes. -/
theorem step {I : Type} [Fintype I] (allowed : Finset I) (p cont : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ cont i)
    {q b : ℝ} (hb : 0 ≤ b) (hs : q ≤ ∑ i ∈ allowed, p i)
    (h : ∀ i ∈ allowed, b ≤ cont i) :
    q * b ≤ ∑ i, p i * cont i := by
  calc
    _ ≤ (∑ i ∈ allowed, p i) * b := mul_le_mul_of_nonneg_right hs hb
    _ = ∑ i ∈ allowed, p i * b := sum_mul _ _ _
    _ ≤ ∑ i ∈ allowed, p i * cont i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (hp i) (hn i)

#print axioms drop_mask
#print axioms step
end Seven.GlobalMatching
