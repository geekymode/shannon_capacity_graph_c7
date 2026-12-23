import Terminal52
noncomputable section
namespace Iter52
variable {I J : Type}

/-- Forget all private coordinates of a pattern. -/
def restrict (x : Pattern (I ⊕ J)) : Pattern I :=
  ⟨x.fixed.toLeft, fun i => x.word (.inl i)⟩

def blank (J : Type) : Pattern J := ⟨∅,fun _ => 0⟩
def extend (J : Type) (x : Pattern I) : Pattern (I ⊕ J) := pair x (blank J)

theorem keep_mass (A : Family I) : mass (A.map (extend J)) = mass A := by
  unfold mass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [wt,extend,pair,blank]

theorem keep_cross {A B : Family I} (h : cross A B) :
    cross (A.map (extend J)) (B.map (extend J)) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact pairL _ _ (h u hu v hv)

theorem keep_safe {A : Family I} (h : A.Pairwise apart) :
    (A.map (extend J)).Pairwise apart :=
  List.pairwise_map.mpr (h.imp (fun e => pairL _ _ e))

/-- Previous-list private coordinates and current spine private coordinates
are distinct. Both share precisely the same public coordinates. -/
def move (K : Type) (x : Pattern (I ⊕ J)) : Pattern ((I ⊕ K) ⊕ J) :=
  let e : (I ⊕ J) ↪ ((I ⊕ K) ⊕ J) :=
    ⟨Sum.elim (fun i => .inl (.inl i)) Sum.inr, by
      rintro (a|a) (b|b) h <;> simp_all⟩
  ⟨x.fixed.map e,Sum.elim (Sum.elim (fun i => x.word (.inl i)) (fun _ => 0))
    (fun j => x.word (.inr j))⟩

variable {K : Type}
theorem move_apart {x y : Pattern (I ⊕ J)} (h : apart x y) :
    apart (move K x) (move K y) := by
  obtain ⟨i,a,b,c,d⟩ := h
  cases i with
  | inl i => exact ⟨.inl (.inl i),Finset.mem_map.mpr ⟨.inl i,a,rfl⟩,
      Finset.mem_map.mpr ⟨.inl i,b,rfl⟩,c,d⟩
  | inr j => exact ⟨.inr j,Finset.mem_map.mpr ⟨.inr j,a,rfl⟩,
      Finset.mem_map.mpr ⟨.inr j,b,rfl⟩,c,d⟩

theorem move_mass (A : Family (I ⊕ J)) : mass (A.map (move K)) = mass A := by
  unfold mass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [wt,move]

theorem call_sep {x : Pattern (I ⊕ J)} {y : Pattern (I ⊕ K)}
    (h : apart (restrict x) (restrict y)) :
    apart (move K x) (extend J y) := by
  obtain ⟨i,a,b,c,d⟩ := h
  have ha : Sum.inl i ∈ x.fixed := by simpa [restrict] using a
  have hb : Sum.inl i ∈ y.fixed := by simpa [restrict] using b
  exact ⟨.inl (.inl i),Finset.mem_map.mpr ⟨.inl i,ha,rfl⟩,
    Finset.inl_mem_disjSum.mpr hb,c,d⟩

/-- P and Q use one common placement. Only Q must separate from N. -/
theorem attach (P Q : Family (I ⊕ J)) (N : Family (I ⊕ K))
    (h : (P++Q).Pairwise apart) (hn : N.Pairwise apart)
    (hp : cross (Q.map restrict) (N.map restrict)) :
    ((P.map (move K)) ++ (Q.map (move K))).Pairwise apart ∧
    (N.map (extend J)).Pairwise apart ∧
    cross (Q.map (move K)) (N.map (extend J)) ∧
    mass (P.map (move K)) = mass P ∧ mass (Q.map (move K)) = mass Q ∧
    mass (N.map (extend J)) = mass N := by
  refine ⟨?_,keep_safe hn,?_,move_mass P,move_mass Q,keep_mass N⟩
  · rw [← List.map_append,List.pairwise_map]
    exact h.imp (fun a => move_apart a)
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact call_sep (hp _ (List.mem_map.mpr ⟨u,hu,rfl⟩) _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
end Iter52
#print axioms Iter52.attach
