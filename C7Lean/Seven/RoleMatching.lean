import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

namespace Seven.RoleMatching
variable {R S T : Type} (r : R → T) (s : S → T)
abbrev Fiber {A : Type} (f : A → T) (t : T) := {a : A // f a = t}
abbrev Choices := ∀ t : T, Fiber r t ≃ Fiber s t
abbrev Preserving := { e : R ≃ S // ∀ i, s (e i) = r i }

/-- Match separately by pool and role, then forget the type tags. -/
def assemble (e : Choices r s) : Preserving r s :=
  ⟨(Equiv.sigmaFiberEquiv r).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv s)),
    fun i => (e (r i) ⟨i,rfl⟩).property⟩

def restrict (e : Preserving r s) : Choices r s := fun t =>
  { toFun := fun x => ⟨e.val x.val, (e.property _).trans x.property⟩
    invFun := fun y => ⟨e.val.symm y.val, by
      rw [← e.property, Equiv.apply_symm_apply, y.property]⟩
    left_inv := fun _ => Subtype.ext (e.val.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (e.val.apply_symm_apply _) }

def bijection : Choices r s ≃ Preserving r s where
  toFun := assemble r s
  invFun := restrict r s
  left_inv := by
    intro e
    funext t
    apply Equiv.ext
    rintro ⟨x,hx⟩
    subst t
    rfl
  right_inv := by
    intro e
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl

variable [Fintype R] [Fintype S] [Fintype T]
  [DecidableEq R] [DecidableEq S] [DecidableEq T]

noncomputable def fromBalance
    (h : ∀ t, Fintype.card (Fiber r t) = Fintype.card (Fiber s t)) :
    Preserving r s := assemble r s fun t => Fintype.equivOfCardEq (h t)

theorem exactCount
    (h : ∀ t, Fintype.card (Fiber r t) = Fintype.card (Fiber s t)) :
    Fintype.card (Preserving r s) = ∏ t, (Fintype.card (Fiber r t)).factorial := by
  rw [← Fintype.card_congr (bijection r s)]
  unfold Choices
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun t _ => Fintype.card_equiv (Fintype.equivOfCardEq (h t))

#print axioms exactCount
end Seven.RoleMatching
