import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

open Finset Nat
namespace MatchingCount

/-- Integer form of the mode bound. No logarithm or division at zero. -/
theorem one_coord (a k : ℕ) : a^k * a.factorial ≤ a^a * k.factorial := by
  rcases le_total a k with h|h
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [pow_succ, factorial_succ]
      calc
        _ = (a^k * a.factorial) * a := by ac_rfl
        _ ≤ (a^a * k.factorial) * (k+1) := Nat.mul_le_mul ih (by omega)
        _ = _ := by ac_rfl
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      rw [pow_succ, factorial_succ] at ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      calc
        _ ≤ (a^k * a.factorial) * a := Nat.mul_le_mul_left _ hk
        _ = a^k * a * a.factorial := by ac_rfl
        _ ≤ _ := ih
        _ = _ := by ac_rfl

variable {I : Type} [Fintype I]

def mass (a k : I → ℕ) := multinomial univ k * ∏ i, a i ^ k i

theorem mode (a k : I → ℕ) (h : ∑ i, k i = ∑ i, a i) :
    mass a k ≤ mass a a := by
  have hprod := Finset.prod_le_prod (s := (univ : Finset I)) (fun i _ => one_coord (a i) (k i))
  rw [prod_mul_distrib, prod_mul_distrib] at hprod
  unfold mass
  apply Nat.le_of_mul_le_mul_right _ (prod_factorial_pos univ a)
  have he : (∏ i, (k i).factorial) * multinomial univ k =
      (∏ i, (a i).factorial) * multinomial univ a := by
    rw [multinomial_spec, multinomial_spec, h]
  calc
    _ = ((∏ i, a i ^ k i) * ∏ i, (a i).factorial) * multinomial univ k := by ac_rfl
    _ ≤ ((∏ i, a i ^ a i) * ∏ i, (k i).factorial) * multinomial univ k :=
      Nat.mul_le_mul_right _ hprod
    _ = _ := by rw [mul_assoc, he]; ac_rfl

theorem type_count [DecidableEq I] (n : ℕ) :
    (univ.piAntidiag n : Finset (I → ℕ)).card ≤ (n+1)^Fintype.card I := by
  let A : Finset (I → ℕ) := univ.piAntidiag n
  have bound (f : ↥A) (i : I) : f.val i < n+1 := by
    have hf : ∑ k, f.val k = n := (mem_piAntidiag.mp f.property).1
    exact Nat.lt_succ_of_le ((single_le_sum (f := f.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hf)
  let enc (f : ↥A) (i : I) : Fin (n+1) := ⟨f.val i,bound f i⟩
  have inj : Function.Injective enc := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  simpa [A,Fintype.card_fun] using Fintype.card_le_of_injective enc inj

/-- Method of types, with the common denominator n^n cleared on both sides. -/
theorem sandwich (a : I → ℕ) (n : ℕ) (ha : ∑ i, a i = n) :
    mass a a ≤ n^n ∧ n^n ≤ (n+1)^Fintype.card I * mass a a := by
  classical
  have total : n^n = ∑ k ∈ univ.piAntidiag n, mass a k := by
    simpa [ha, mass] using (sum_pow_eq_sum_piAntidiag univ a n)
  rw [total]
  constructor
  · exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_piAntidiag.mpr ⟨ha, fun _ _ => mem_univ _⟩)
  · have H := sum_le_card_nsmul (univ.piAntidiag n) (mass a) (mass a a)
      (fun k hk => mode a k ((mem_piAntidiag.mp hk).1.trans ha.symm))
    rw [smul_eq_mul] at H
    exact H.trans (Nat.mul_le_mul_right _ (type_count (I := I) n))

end MatchingCount
#print axioms MatchingCount.sandwich
