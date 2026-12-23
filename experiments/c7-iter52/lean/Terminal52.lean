import Families52
namespace Iter52
abbrev Triple := N × N × N
def finals : List Triple := (tagged 5).map fun s => (s[0]!,s[1]!,s[2]!)
def value (i j : N) : N :=
  let k := (tagged 6).head![i]!
  let vs := terminal[k]!
  vs[j]?.getD 0
def cost (x : Triple) := mul (mul (value 0 x.1) (value 1 x.2.1)) (value 2 x.2.2)
def edge (x y : N) := gap full (alphabet[x]?.getD '*') (alphabet[y]?.getD '*')
def splits (x y : Triple) :=
  edge x.1 y.1 || edge x.2.1 y.2.1 || edge x.2.2 y.2.2
theorem terminal_check : eachPair splits finals = true := by native_decide
theorem total_eq : (finals.map cost).sum = run.2 := by native_decide
theorem sound_pairs {α : Type} (b : α → α → Bool) (l : List α)
    (h : eachPair b l = true) : l.Pairwise (fun x y => b x y = true) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [eachPair,Bool.and_eq_true,List.all_eq_true] at h
    exact .cons h.1 (ih h.2)

noncomputable section
def lower (x : N) : ℝ := (x : ℝ) / (scale : ℝ)
theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
theorem lower_pos (x : N) : 0 ≤ lower x := div_nonneg (by positivity) scale_pos.le
theorem mul_lower (x y : N) : lower (mul x y) ≤ lower x * lower y := by
  have h : (↑(mul x y) : ℝ) * (scale : ℝ) ≤ (x : ℝ) * y := by
    exact_mod_cast Nat.div_mul_le_self (x*y) scale
  unfold lower
  have hs := scale_pos
  field_simp
  nlinarith
theorem mul_step {x y : N} {a b : ℝ} (hx : lower x ≤ a) (hy : lower y ≤ b) :
    lower (mul x y) ≤ a*b :=
  (mul_lower x y).trans (mul_le_mul hx hy (lower_pos _) ((lower_pos _).trans hx))
structure Realizes (I : Type) (k : Nat) where
  fam : N → Family I
  safe : ∀ j, (fam j).Pairwise apart
  separated : ∀ i j, edge i j = true → cross (fam i) (fam j)
  bound : ∀ j, lower (value k j) ≤ mass (fam j)
variable {I J K : Type}

theorem union_bound {α : Type} (f : α → Family I) (v : α → N) (l : List α)
    (h : ∀ a, lower (v a) ≤ mass (f a)) :
    lower (l.map v).sum ≤ mass (l.flatMap f) := by
  induction l with
  | nil => simp [mass,lower]
  | cons x xs ih =>
    have plus (a b : N) : lower (a+b) = lower a + lower b := by
      simp [lower,add_div]
    have add (U V : Family I) : mass (U++V) = mass U + mass V := by simp [mass]
    rw [List.map_cons,List.sum_cons,plus,List.flatMap_cons,add]
    exact add_le_add (h x) ih

theorem assemble [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]
    (A : Realizes I 0) (B : Realizes J 1) (C : Realizes K 2) :
    rate < Shannon.capacity graph := by
  let part := fun x : Triple => box (box (A.fam x.1) (B.fam x.2.1)) (C.fam x.2.2)
  apply toCapacity (finals.flatMap part)
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact box_code (box_code (A.safe _) (B.safe _)) (C.safe _)
    · apply (sound_pairs splits finals terminal_check).imp
      intro x y h
      simp only [splits,Bool.or_eq_true] at h
      rcases h with ((h|h)|h)
      · exact cross_box (.inl (cross_box (.inl (A.separated _ _ h))))
      · exact cross_box (.inl (cross_box (.inr (B.separated _ _ h))))
      · exact cross_box (.inr (C.separated _ _ h))
  · apply lt_of_lt_of_le _ (union_bound part cost finals ?_)
    · rw [total_eq,lower]
      apply (lt_div_iff₀ scale_pos).mpr
      rw [one_mul]
      exact_mod_cast excess
    · intro x
      dsimp only [part,cost]
      rw [mass_box,mass_box]
      exact mul_step (mul_step (A.bound _) (B.bound _)) (C.bound _)
end
end Iter52
#print axioms Iter52.assemble
#print axioms Shannon.Partial.capacity_gt
