import Seven.Conversion
import Proof52
noncomputable section
namespace Iter52
open Shannon
abbrev graph := SimpleGraph.cycleGraph 7
def rate : ℝ := 325885758539609 / 100000000000000
theorem rate_one : 1 ≤ rate := by norm_num [rate]
theorem rate_pos : 0 < rate := lt_of_lt_of_le zero_lt_one rate_one
structure Pattern (I : Type) where
  fixed : Finset I
  word : I → Fin 7
abbrev Family (I : Type) := List (Pattern I)
variable {I J : Type}
def apart (x y : Pattern I) := ∃ i ∈ x.fixed, i ∈ y.fixed ∧
   x.word i ≠ y.word i ∧ ¬ graph.Adj (x.word i) (y.word i)
def cross (A B : Family I) := ∀ x ∈ A, ∀ y ∈ B, apart x y
theorem flipApart {x y : Pattern I} (h : apart x y) : apart y x := by
  obtain ⟨i,a,b,c,d⟩ := h
  exact ⟨i,b,a,Ne.symm c,fun e => d e.symm⟩
def pair (x : Pattern I) (y : Pattern J) : Pattern (I ⊕ J) :=
  ⟨x.fixed.disjSum y.fixed,Sum.elim x.word y.word⟩
def box (A : Family I) (B : Family J) : Family (I ⊕ J) :=
  A.flatMap (fun x => B.map (pair x))
def wt (x : Pattern I) := (rate ^ x.fixed.card)⁻¹
def mass (A : Family I) := (A.map wt).sum
theorem pairL {x y : Pattern I} (u v : Pattern J) (h : apart x y) :
    apart (pair x u) (pair y v) := by
  obtain ⟨i,a,b,c,d⟩ := h
  exact ⟨Sum.inl i,Finset.inl_mem_disjSum.mpr a,Finset.inl_mem_disjSum.mpr b,c,d⟩
theorem pairR (x y : Pattern I) {u v : Pattern J} (h : apart u v) :
    apart (pair x u) (pair y v) := by
  obtain ⟨i,a,b,c,d⟩ := h
  exact ⟨Sum.inr i,Finset.inr_mem_disjSum.mpr a,Finset.inr_mem_disjSum.mpr b,c,d⟩
theorem cross_box {A B : Family I} {C D : Family J}
    (h : cross A B ∨ cross C D) : cross (box A C) (box B D) := by
  intro x hx y hy
  obtain ⟨u,hu,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨s,hs,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  exact h.elim (fun l => pairL v t (l u hu s hs)) (fun r => pairR u s (r v hv t ht))
theorem box_code {A : Family I} {B : Family J}
    (ha : A.Pairwise apart) (hb : B.Pairwise apart) : (box A B).Pairwise apart := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.pairwise_map.mpr (hb.imp (fun h => pairR a a h))
  · apply ha.imp
    intro a b h x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact pairL u v h
theorem mass_box (A : Family I) (B : Family J) :
    mass (box A B) = mass A * mass B := by
  have h (a : Pattern I) : mass (B.map (pair a)) = wt a * mass B := by
    simp only [mass,List.map_map,Function.comp_def,wt,pair,Finset.card_disjSum,pow_add,mul_inv]
    rw [List.sum_map_mul_left]; rfl
  induction A with
  | nil => simp [box,mass]
  | cons a A ih =>
    change mass (B.map (pair a) ++ box A B) = _
    have add (U V : Family (I ⊕ J)) : mass (U++V) = mass U + mass V := by simp [mass]
    rw [add,h,ih,← add_mul]
    rfl
theorem toCapacity [Fintype I] [Nonempty I] (A : Family I) (ha : A.Pairwise apart)
    (hw : 1 < mass A) : rate < capacity graph := by
  let e := Fintype.equivFin I
  let P : Partial graph (Fin A.length) (Fintype.card I) := {
    fixed := fun j => (A.get j).fixed.map e.toEmbedding
    word := fun j k => (A.get j).word (e.symm k)
    apart := by
      intro i j ne
      have h : apart (A.get i) (A.get j) := by
        rcases lt_or_gt_of_ne ne with h|h
        · exact List.pairwise_iff_get.mp ha i j h
        · exact flipApart (List.pairwise_iff_get.mp ha j i h)
      obtain ⟨k,a,b,c,d⟩ := h
      refine ⟨e k,Finset.mem_map.mpr ⟨k,a,rfl⟩,Finset.mem_map.mpr ⟨k,b,rfl⟩,?_⟩
      simpa using (show (A.get i).word k ≠ (A.get j).word k ∧
        ¬ graph.Adj ((A.get i).word k) ((A.get j).word k) from ⟨c,d⟩) }
  apply P.capacity_gt Fintype.card_pos rate_one
  have eq : mass A = P.weight rate := by
    unfold mass
    conv_lhs => rw [← List.ofFn_get A,List.map_ofFn,List.sum_ofFn]
    simp [Partial.weight,Partial.size,P,wt]
  exact eq ▸ hw
end Iter52
