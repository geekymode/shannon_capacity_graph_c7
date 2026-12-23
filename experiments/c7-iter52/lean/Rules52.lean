import Placement52
noncomputable section
namespace Iter52
variable {I J : Type}
abbrev Rule := List (Char × Char)
def expand (a : Char → Family I) (b : Char → Family J) (r : Rule) :=
  r.flatMap (fun (x,y) => box (a x) (b y))
def rel (L R : Rule) (x y : Char × Char) :=
  gap L x.1 y.1 || gap R x.2 y.2
structure Bank (I : Type) (L : Rule) where
  fam : Char → Family I
  safe : ∀ a, (fam a).Pairwise apart
  sep : ∀ a b, gap L a b = true → cross (fam a) (fam b)
variable {L R : Rule}
theorem output_safe (a : Bank I L) (b : Bank J R) (r : Rule)
    (ok : eachPair (rel L R) r = true) :
    (expand a.fam b.fam r).Pairwise apart := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => box_code (a.safe _) (b.safe _), ?_⟩
  apply (sound_pairs _ _ ok).imp
  intro x y h
  simp only [rel,Bool.or_eq_true] at h
  exact cross_box (h.imp (a.sep _ _) (b.sep _ _))

theorem output_cross (a : Bank I L) (b : Bank J R) (r s : Rule)
    (ok : r.all (fun x => s.all (rel L R x)) = true) :
    cross (expand a.fam b.fam r) (expand a.fam b.fam s) := by
  intro u hu v hv
  obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,hv⟩ := List.mem_flatMap.mp hv
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok x hx) y hy
  simp only [rel,Bool.or_eq_true] at h
  exact cross_box (h.imp (a.sep _ _) (b.sep _ _)) u hu v hv

def parts (rules : List (Char × String)) (c : Char) :=
  edges ((rules.lookup c).getD "")
theorem expand_rules (a : Bank I L) (b : Bank J R)
    (rules : List (Char × String)) (ok : inspect rules L R = true)
    (c d : Char) (h : (c,d) ∈ R) :
    cross (expand a.fam b.fam (parts rules c)) (expand a.fam b.fam (parts rules d)) := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at ok
  apply output_cross
  simp only [List.all_eq_true]
  exact (ok.2 (c,d) h).2

theorem expand_bound (a : Bank I L) (b : Bank J R) (u v : Char → N)
    (ha : ∀ c, lower (u c) ≤ mass (a.fam c))
    (hb : ∀ c, lower (v c) ≤ mass (b.fam c)) (r : Rule) :
    lower (r.map (fun x => mul (u x.1) (v x.2))).sum ≤ mass (expand a.fam b.fam r) := by
  apply union_bound
  intro x
  rw [mass_box]
  exact mul_step (ha _) (hb _)

theorem across_filter (F : Family I) (h : F.Pairwise apart) :
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → apart a b := by
  induction F with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    intro a ha b hb ne
    rcases List.mem_cons.mp ha with rfl | hax <;> rcases List.mem_cons.mp hb with rfl | hbx
    · exact (ne rfl).elim
    · exact head b hbx
    · exact flipApart (head a hax)
    · exact ih tail a hax b hbx ne

theorem partition (F : Family (I ⊕ J)) (E : Family I) (h : F.Pairwise apart)
    (p : Pattern (I ⊕ J) → Bool)
    (hp : ∀ x ∈ F, p x = false → ∀ y ∈ E, apart (restrict x) y) :
    (F.filter p ++ F.filter (fun x => !p x)).Pairwise apart ∧
    cross ((F.filter (fun x => !p x)).map restrict) E := by
  constructor
  · refine List.pairwise_append.mpr ⟨h.filter _,h.filter _,?_⟩
    intro x hx y hy
    obtain ⟨hx,px⟩ := List.mem_filter.mp hx
    obtain ⟨hy,py⟩ := List.mem_filter.mp hy
    apply across_filter F h x hx y hy
    intro e
    subst y
    simp [px] at py
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hy,py⟩ := List.mem_filter.mp hy
    exact hp y hy (by simpa using py)
end Iter52
#print axioms Iter52.output_safe
#print axioms Iter52.expand_rules
#print axioms Iter52.expand_bound
#print axioms Iter52.partition
