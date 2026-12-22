import Seven.Reservations
open Finset
noncomputable section
namespace Seven.Reservations
open Seven.RoleMatching Seven.PoolLaw

variable {T : Type} [Fintype T] [DecidableEq T] {d s : ℕ}

/-- Give each consumed rank its role and give the spare ranks no role. -/
def label (u : Fin d ↪ Fin (d+s)) (r : Fin d → T) : Fin (d+s) → Option T :=
  Function.extend u (fun i => some (r i)) (fun _ => none)

omit [Fintype T] [DecidableEq T] in
theorem on_rank (u : Fin d ↪ Fin (d+s)) (r : Fin d → T) (i : Fin d) :
    label u r (u i) = some (r i) :=
  u.injective.extend_apply _ _ _

omit [Fintype T] in
theorem assigned (u : Fin d ↪ Fin (d+s)) (r : Fin d → T) (t : T) :
    hist (label u r) (some t) = hist r t := by
  let f : Fiber r t → Fiber (label u r) (some t) :=
    fun i => ⟨u i.val,(on_rank u r i.val).trans (congrArg some i.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      exact Subtype.ext (u.injective (congrArg Subtype.val e))
    · rintro ⟨k,hk⟩
      change label u r k = some t at hk
      by_cases h : ∃ i, u i = k
      · obtain ⟨i,rfl⟩ := h
        rw [on_rank] at hk
        exact ⟨⟨i, Option.some.inj hk⟩,rfl⟩
      · unfold label at hk
        rw [Function.extend_apply' _ _ _ h] at hk
        contradiction
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem unused (u : Fin d ↪ Fin (d+s)) (r : Fin d → T) :
    hist (label u r) none = s := by
  have h := sum_hist (label u r)
  rw [Fintype.sum_option] at h
  simp only [assigned,sum_hist,Fintype.card_fin] at h
  omega

theorem denominator (u : Fin d ↪ Fin (d+s)) (r : Fin d → T) :
    Nat.multinomial univ (hist (label u r)) =
      (d+s).choose s * Nat.multinomial univ (hist r) := by
  rw [spare_split, unused, Fintype.card_fin]
  simp only [assigned]

theorem full_balance (u : Fin d ↪ Fin (d+s)) (r : Fin d → T)
    (c : Fin (d+s) → Option T)
    (balance : ∀ t, hist c (some t) = hist r t) :
    hist c = hist (label u r) := by
  funext t
  cases t with
  | some t => exact (balance t).trans (assigned u r t).symm
  | none =>
    rw [unused]
    have h := sum_hist c
    rw [Fintype.sum_option] at h
    simp only [balance,sum_hist,Fintype.card_fin] at h
    omega

abbrev Space {n : ℕ} (a : Step n) (i : Pool) :=
  Places (loads a) (n * 4096) i

/-- Exact joint count for one fixed pre-exposure trace of all children.
The accepting schedules contain one full permutation per pool. Role totals
suffice for balance, because the number of spares follows from them.
A pure spare group contributes a unit multinomial in the numerator. -/
theorem step_count {n : ℕ} (a : Step n)
    (r : ∀ i, Fin (loads a i) → Fin 2)
    {G : Type} [Fintype G] [DecidableEq G]
    (g : ∀ i, Space a i → G)
    (c : ∀ i, Space a i → Option (Fin 2))
    (balance : ∀ i t, hist (c i) (some t) = hist (r i) t) :
    (Fintype.piFinset (fun i => good (label (placement a i) (r i)) (g i) (c i))).card *
      (∏ i, (loads a i + n * 4096).choose (n * 4096) *
        Nat.multinomial univ (hist (r i))) =
    (∏ i, (loads a i + n * 4096).factorial) *
      (∏ i, ∏ j, Nat.multinomial univ (hist (part (g i) (c i) j))) := by
  rw [Fintype.card_piFinset, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have law := hypergeometric (label (placement a i) (r i)) (g i) (c i)
    (full_balance _ _ _ (balance i))
  rw [denominator] at law
  simpa only [Space, Places, Fintype.card_fin] using law

#print axioms step_count
end Seven.Reservations
