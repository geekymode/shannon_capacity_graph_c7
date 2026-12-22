import Seven.MatchedSchedule

open Finset
open scoped Classical
noncomputable section
namespace Seven.SharedDraw
open Seven.RoleMatching Seven.PoolLaw Seven.MatchedSchedule
variable {R T G J : Type} [Fintype R] [DecidableEq R] [Fintype T]
  [DecidableEq T] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]

def regroup (g : R → G) (q : G → J) (w : R → T) (j : J) (t : T) :
    Fiber (part (q ∘ g) w j) t ≃
      (Σ i : Fiber q j, Fiber (part g w i.val) t) where
  toFun x := ⟨⟨g x.val.val, x.val.property⟩, ⟨⟨x.val.val, rfl⟩, x.property⟩⟩
  invFun x := ⟨⟨x.2.val.val, by
    change q (g x.2.val.val) = j
    rw [x.2.val.property, x.1.property]⟩, x.2.property⟩
  left_inv := by intro x; rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨⟨r, hr⟩, ht⟩⟩
    change g r = i at hr
    subst i
    rfl

omit [DecidableEq R] [Fintype T] [Fintype J] in
theorem merge (g : R → G) (q : G → J) (w : R → T) (j : J) (t : T) :
    hist (part (q ∘ g) w j) t =
      ∑ i : Fiber q j, hist (part g w i.val) t := by
  unfold hist
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (regroup g q w j t)

theorem coarsen (r c : R → T) (g : R → G) (q : G → J) :
    good r g c ⊆ good r (q ∘ g) c := by
  intro e he
  simp only [good, grouped, words, mem_filter, mem_univ, true_and] at he ⊢
  intro j
  funext t
  rw [merge, merge]
  exact sum_congr rfl fun i _ => congrFun (he i.val) t

/-- All tests see the same permutation. A common finer profile suffices, even for overlapping groups. No product of marginal laws. -/
theorem shared_subset {I : Type} (x : Profile R T G) (q : I → G → J)
    (target : I → R → T)
    (agree : ∀ i j, hist (part (q i ∘ x.groups) x.target j) =
      hist (part (q i ∘ x.groups) (target i) j)) :
    good x.ranks x.groups x.target ⊆
      univ.filter fun e : Equiv.Perm R => ∀ i,
        e ∈ good x.ranks (q i ∘ x.groups) (target i) := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
  have h := coarsen x.ranks x.target x.groups (q i) he
  simp only [good, grouped, words, mem_filter, mem_univ, true_and] at h ⊢
  exact fun j => (h j).trans (agree i j)

/-- All tests see the same permutation. A common finer profile gives a
lower bound, even for overlapping groups. No product of marginal laws. -/
theorem shared_mass {I : Type} (x : Profile R T G) (q : I → G → J)
    (target : I → R → T)
    (agree : ∀ i j, hist (part (q i ∘ x.groups) x.target j) =
      hist (part (q i ∘ x.groups) (target i) j)) :
    ratio x ≤
      ((univ.filter fun e : Equiv.Perm R => ∀ i,
        e ∈ good x.ranks (q i ∘ x.groups) (target i)).card : ℝ) /
        ↑(Fintype.card R).factorial := by
  rw [ratio_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card (shared_subset x q target agree)

open Seven.GlobalMatching

/-- Transfer the schedule compatibility obligation to a larger physical
event. The same witness works for all the tests at an address. -/
theorem physical_compatible {D H : Type} {A B : D → Type}
    [∀ d, Fintype (A d)] [∀ d, DecidableEq (A d)]
    [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (U : H → ∀ d, Finset (A d)) (X : H → ∀ d, A d → Profile (B d) T G)
    (physical : H → Tests (fun d => A d × Equiv.Perm (B d)))
    (realize : ∀ h d a, a ∈ U h d → ∀ e,
      e ∈ good (X h d a).ranks (X h d a).groups (X h d a).target →
        (a,e) ∈ physical h d)
    {h k : H} (hc : Compatible (tests U X h) (tests U X k)) :
    Compatible (physical h) (physical k) := by
  intro d
  obtain ⟨⟨a,e⟩, ha, hb⟩ := hc d
  have hu := (mem_filter.mp ha).2
  have hv := (mem_filter.mp hb).2
  exact ⟨(a,e), realize h d a hu.1 e hu.2, realize k d a hv.1 e hv.2⟩

#print axioms physical_compatible
#print axioms shared_mass
end Seven.SharedDraw
