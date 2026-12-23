import Seed52
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unconditional Realization Induction for Iter52

Constructs concrete `Iter52.Realizes` witnesses for all three terminal trees from
`seed_check`, `local_laws`, `row_check`, and `schedule_check`, discharging the
realization hypotheses of `Iter52.assemble` to give an unconditional proof of
`Iter52.rate < Shannon.capacity Iter52.graph`.
-/

noncomputable section
open Classical

namespace Iter52

@[ext]
theorem Pattern.ext {I : Type} {x y : Pattern I}
    (hf : x.fixed = y.fixed) (hw : ∀ i, x.word i = y.word i) : x = y := by
  cases x; cases y; simp only [Pattern.mk.injEq]; exact ⟨hf, funext hw⟩

/-! ## Section 1: Coordinate reindexing -/

def reindex {I J : Type} (e : I ≃ J) (x : Pattern I) : Pattern J :=
  ⟨x.fixed.map e.toEmbedding, fun j => x.word (e.symm j)⟩

theorem reindex_apart {I J : Type} (e : I ≃ J) {x y : Pattern I} (h : apart x y) :
    apart (reindex e x) (reindex e y) := by
  obtain ⟨i, ha, hb, hne, hadj⟩ := h
  refine ⟨e i, Finset.mem_map.mpr ⟨i, ha, rfl⟩, Finset.mem_map.mpr ⟨i, hb, rfl⟩, ?_, ?_⟩
  · simpa [reindex] using hne
  · simpa [reindex] using hadj

theorem reindex_apart_iff {I J : Type} (e : I ≃ J) {x y : Pattern I} :
    apart (reindex e x) (reindex e y) ↔ apart x y := by
  constructor
  · rintro ⟨j, ha, hb, hne, hadj⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp hb
    have hEq : i' = i := e.injective heq
    subst i'
    exact ⟨i, hi, hi', by simpa [reindex] using hne, by simpa [reindex] using hadj⟩
  · exact reindex_apart e

theorem reindex_safe {I J : Type} (e : I ≃ J) {A : Family I} (h : A.Pairwise apart) :
    (A.map (reindex e)).Pairwise apart :=
  List.pairwise_map.mpr (h.imp fun hab => reindex_apart e hab)

theorem reindex_cross {I J : Type} (e : I ≃ J) {A B : Family I} (h : cross A B) :
    cross (A.map (reindex e)) (B.map (reindex e)) := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  exact reindex_apart e (h u hu v hv)

theorem reindex_wt {I J : Type} (e : I ≃ J) (x : Pattern I) :
    wt (reindex e x) = wt x := by
  simp [wt, reindex]

theorem reindex_mass {I J : Type} (e : I ≃ J) (A : Family I) :
    mass (A.map (reindex e)) = mass A := by
  unfold mass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact reindex_wt e x

/-! ## Section 2: Canonical flat public coordinates `Pub k = Fin k × Fin 5` -/

abbrev Pub (k : ℕ) := Fin k × Fin 5

def pub1Equiv : Fin 5 ≃ Pub 1 :=
  { toFun := fun c => (0, c)
    invFun := fun p => p.2
    left_inv := fun _ => rfl
    right_inv := fun ⟨i, c⟩ => by
      have : i = 0 := Subsingleton.elim i 0
      subst this; rfl }

def pubEquiv (a b : ℕ) : Pub a ⊕ Pub b ≃ Pub (a + b) :=
  (Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 5)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 5)))

def pairPub {a b : ℕ} (x : Pattern (Pub a)) (y : Pattern (Pub b)) : Pattern (Pub (a + b)) :=
  reindex (pubEquiv a b) (pair x y)

def boxPub {a b : ℕ} (A : Family (Pub a)) (B : Family (Pub b)) : Family (Pub (a + b)) :=
  (box A B).map (reindex (pubEquiv a b))

theorem boxPub_code {a b : ℕ} {A : Family (Pub a)} {B : Family (Pub b)}
    (ha : A.Pairwise apart) (hb : B.Pairwise apart) : (boxPub A B).Pairwise apart :=
  reindex_safe _ (box_code ha hb)

theorem boxPub_cross {a b : ℕ} {A B : Family (Pub a)} {C D : Family (Pub b)}
    (h : cross A B ∨ cross C D) : cross (boxPub A C) (boxPub B D) :=
  reindex_cross _ (cross_box h)

theorem boxPub_mass {a b : ℕ} (A : Family (Pub a)) (B : Family (Pub b)) :
    mass (boxPub A B) = mass A * mass B := by
  rw [boxPub, reindex_mass, mass_box]

def mixedEquiv (a b : ℕ) (J₁ J₂ : Type) :
    (Pub a ⊕ J₁) ⊕ (Pub b ⊕ J₂) ≃ Pub (a + b) ⊕ (J₁ ⊕ J₂) :=
  { toFun := fun
      | .inl (.inl p) => .inl (pubEquiv a b (.inl p))
      | .inl (.inr j) => .inr (.inl j)
      | .inr (.inl p) => .inl (pubEquiv a b (.inr p))
      | .inr (.inr j) => .inr (.inr j)
    invFun := fun
      | .inl p => match (pubEquiv a b).symm p with
          | .inl pa => .inl (.inl pa)
          | .inr pb => .inr (.inl pb)
      | .inr (.inl j) => .inl (.inr j)
      | .inr (.inr j) => .inr (.inr j)
    left_inv := by
      rintro ((p | j) | (p | j)) <;> simp
    right_inv := by
      rintro (p | (j | j))
      · cases h : (pubEquiv a b).symm p with
        | inl pa =>
          have hp := congrArg (pubEquiv a b) h
          simp at hp
          simp [hp]
        | inr pb =>
          have hp := congrArg (pubEquiv a b) h
          simp at hp
          simp [hp]
      · rfl
      · rfl }

def pairMixed {a b : ℕ} {J₁ J₂ : Type}
    (x : Pattern (Pub a ⊕ J₁)) (y : Pattern (Pub b ⊕ J₂)) :
    Pattern (Pub (a + b) ⊕ (J₁ ⊕ J₂)) :=
  reindex (mixedEquiv a b J₁ J₂) (pair x y)

def boxMixed {a b : ℕ} {J₁ J₂ : Type}
    (A : Family (Pub a ⊕ J₁)) (B : Family (Pub b ⊕ J₂)) :
    Family (Pub (a + b) ⊕ (J₁ ⊕ J₂)) :=
  (box A B).map (reindex (mixedEquiv a b J₁ J₂))

theorem restrict_pairMixed {a b : ℕ} {J₁ J₂ : Type}
    (x : Pattern (Pub a ⊕ J₁)) (y : Pattern (Pub b ⊕ J₂)) :
    restrict (pairMixed x y) = pairPub (restrict x) (restrict y) := by
  cases x with | mk fx wx =>
  cases y with | mk fy wy =>
  ext p
  · simp only [restrict, pairMixed, pairPub, reindex, pair, Finset.mem_toLeft, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_disjSum]
    constructor
    · rintro ⟨q, hq, hEq⟩
      rcases q with (pa | j1) | (pb | j2)
      · simp only [mixedEquiv, Equiv.coe_fn_mk, Sum.inl.injEq] at hEq
        refine ⟨.inl pa, ?_, hEq⟩
        rcases hq with h1 | h2
        · exact Or.inl (by simpa using h1)
        · obtain ⟨_, _, hbad⟩ := h2; exact absurd hbad (by simp)
      · simp [mixedEquiv] at hEq
      · simp only [mixedEquiv, Equiv.coe_fn_mk, Sum.inl.injEq] at hEq
        refine ⟨.inr pb, ?_, hEq⟩
        rcases hq with h1 | h2
        · obtain ⟨_, _, hbad⟩ := h1; exact absurd hbad (by simp)
        · exact Or.inr (by simpa using h2)
      · simp [mixedEquiv] at hEq
    · rintro ⟨q, hq, hEq⟩
      rcases q with pa | pb
      · refine ⟨.inl (.inl pa), ?_, by simpa [mixedEquiv] using hEq⟩
        rcases hq with h1 | h2
        · exact Or.inl (by simpa using h1)
        · obtain ⟨_, _, hbad⟩ := h2; exact absurd hbad (by simp)
      · refine ⟨.inr (.inl pb), ?_, by simpa [mixedEquiv] using hEq⟩
        rcases hq with h1 | h2
        · obtain ⟨_, _, hbad⟩ := h1; exact absurd hbad (by simp)
        · exact Or.inr (by simpa using h2)
  · simp only [restrict, pairMixed, pairPub, reindex, pair, mixedEquiv, Equiv.coe_fn_symm_mk]
    cases (pubEquiv a b).symm p <;> simp

/-! ## Section 3: Associative Ordinary Parity (`EvenSet k`, `OddSet k`) -/

def slice {k : ℕ} (x : Pattern (Pub k)) (i : Fin k) : Pattern (Fin 5) :=
  ⟨Finset.univ, fun c => x.word (i, c)⟩

def isEven1 (w : Pattern (Fin 5)) : Prop := w ∈ seed[1]!.map atom
def isOdd1 (w : Pattern (Fin 5)) : Prop := w ∈ (seed[2]! ++ seed[3]!).map atom

def EvenSet (k : ℕ) (x : Pattern (Pub k)) : Prop :=
  x.fixed = Finset.univ ∧
  (∀ i : Fin k, isEven1 (slice x i) ∨ isOdd1 (slice x i)) ∧
  Even (Finset.univ.filter (fun i : Fin k => isOdd1 (slice x i))).card

def OddSet (k : ℕ) (x : Pattern (Pub k)) : Prop :=
  x.fixed = Finset.univ ∧
  (∀ i : Fin k, isEven1 (slice x i) ∨ isOdd1 (slice x i)) ∧
  Odd (Finset.univ.filter (fun i : Fin k => isOdd1 (slice x i))).card

private theorem seed_even_odd_sep :
    seed[1]!.all (fun u => (seed[2]! ++ seed[3]!).all (sep5 u)) = true := by
  native_decide

private theorem seed_even_valid : valid5 seed[1]! = true := by native_decide
private theorem seed_odd_valid : valid5 (seed[2]! ++ seed[3]!) = true := by native_decide
private theorem seed_even_len : seed[1]!.length = 322 := by native_decide
private theorem seed_odd_len : (seed[2]! ++ seed[3]!).length = 45 := by native_decide

theorem even1_odd1_apart {w₁ w₂ : Pattern (Fin 5)} (h₁ : isEven1 w₁) (h₂ : isOdd1 w₂) :
    apart w₁ w₂ :=
  atom_cross seed_even_odd_sep w₁ h₁ w₂ h₂

theorem even1_not_odd1 {w : Pattern (Fin 5)} (h₁ : isEven1 w) (h₂ : isOdd1 w) : False := by
  obtain ⟨c, _, _, hne, _⟩ := even1_odd1_apart h₁ h₂
  exact hne rfl

theorem evenSet_oddSet_apart {k : ℕ} {x y : Pattern (Pub k)}
    (hx : EvenSet k x) (hy : OddSet k y) : apart x y := by
  have hne_set :
      Finset.univ.filter (fun i : Fin k => isOdd1 (slice x i)) ≠
      Finset.univ.filter (fun i : Fin k => isOdd1 (slice y i)) := by
    intro hEq
    have hcard := congrArg Finset.card hEq
    have hxE := hx.2.2
    rw [hcard] at hxE
    exact (Nat.not_even_iff_odd.mpr hy.2.2) hxE
  have hex : ∃ i : Fin k, ¬ (isOdd1 (slice x i) ↔ isOdd1 (slice y i)) := by
    by_contra hall
    apply hne_set
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_not.mp (fun h => hall ⟨i, h⟩)
  obtain ⟨i, hi⟩ := hex
  have hpart : apart (slice x i) (slice y i) := by
    rcases hx.2.1 i with hxe | hxo <;> rcases hy.2.1 i with hye | hyo
    · exfalso; apply hi; constructor <;> intro h
      · exact (even1_not_odd1 hxe h).elim
      · exact (even1_not_odd1 hye h).elim
    · exact even1_odd1_apart hxe hyo
    · exact flipApart (even1_odd1_apart hye hxo)
    · exfalso; exact hi ⟨fun _ => hyo, fun _ => hxo⟩
  obtain ⟨c, _, _, hne, hadj⟩ := hpart
  exact ⟨(i, c), by rw [hx.1]; exact Finset.mem_univ _, by rw [hy.1]; exact Finset.mem_univ _,
    hne, hadj⟩

theorem slice_pairPub_left {a b : ℕ} (x : Pattern (Pub a)) (y : Pattern (Pub b)) (i : Fin a) :
    slice (pairPub x y) (Fin.castAdd b i) = slice x i := by
  ext c
  · simp [slice]
  · simp only [slice, pairPub, reindex, pair, pubEquiv, Equiv.symm_trans_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply]
    have h : finSumFinEquiv.symm (Fin.castAdd b i) = Sum.inl i := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_left]
    simp [h]

theorem slice_pairPub_right {a b : ℕ} (x : Pattern (Pub a)) (y : Pattern (Pub b)) (j : Fin b) :
    slice (pairPub x y) (Fin.natAdd a j) = slice y j := by
  ext c
  · simp [slice]
  · simp only [slice, pairPub, reindex, pair, pubEquiv, Equiv.symm_trans_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply]
    have h : finSumFinEquiv.symm (Fin.natAdd a j) = Sum.inr j := by
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_right]
    simp [h]

theorem pairPub_fixed_univ {a b : ℕ} {x : Pattern (Pub a)} {y : Pattern (Pub b)}
    (hx : x.fixed = Finset.univ) (hy : y.fixed = Finset.univ) :
    (pairPub x y).fixed = Finset.univ := by
  ext p
  simp only [pairPub, reindex, pair, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_disjSum,
    Finset.mem_univ, iff_true]
  refine ⟨(pubEquiv a b).symm p, ?_, (pubEquiv a b).apply_symm_apply p⟩
  cases (pubEquiv a b).symm p <;> simp [hx, hy]

theorem pairPub_oddCount {a b : ℕ} (x : Pattern (Pub a)) (y : Pattern (Pub b)) :
    (Finset.univ.filter (fun i : Fin (a + b) => isOdd1 (slice (pairPub x y) i))).card =
    (Finset.univ.filter (fun i : Fin a => isOdd1 (slice x i))).card +
    (Finset.univ.filter (fun j : Fin b => isOdd1 (slice y j))).card := by
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  have hcard :
      (Finset.univ.filter (fun i : Fin (a + b) => isOdd1 (slice (pairPub x y) i))).card =
      (Finset.univ.filter (fun s : Fin a ⊕ Fin b => isOdd1 (slice (pairPub x y) (e s)))).card := by
    symm
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
    · intro s₁ _ s₂ _ h; exact e.injective h
    · intro i hi
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
  rw [hcard]
  have hsum :
      (Finset.univ.filter (fun s : Fin a ⊕ Fin b => isOdd1 (slice (pairPub x y) (e s)))) =
      (Finset.univ.filter (fun i : Fin a => isOdd1 (slice x i))).disjSum
        (Finset.univ.filter (fun j : Fin b => isOdd1 (slice y j))) := by
    ext s
    rcases s with i | j
    · simp [e, finSumFinEquiv_apply_left, slice_pairPub_left]
    · simp [e, finSumFinEquiv_apply_right, slice_pairPub_right]
  rw [hsum, Finset.card_disjSum]

theorem pairPub_even_even {a b : ℕ} {x : Pattern (Pub a)} {y : Pattern (Pub b)}
    (hx : EvenSet a x) (hy : EvenSet b y) : EvenSet (a + b) (pairPub x y) := by
  refine ⟨pairPub_fixed_univ hx.1 hy.1, ?_, ?_⟩
  · intro i
    rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
    rcases s with i₁ | i₂
    · simpa [finSumFinEquiv_apply_left, slice_pairPub_left] using hx.2.1 i₁
    · simpa [finSumFinEquiv_apply_right, slice_pairPub_right] using hy.2.1 i₂
  · rw [pairPub_oddCount]; exact hx.2.2.add hy.2.2

theorem pairPub_odd_odd {a b : ℕ} {x : Pattern (Pub a)} {y : Pattern (Pub b)}
    (hx : OddSet a x) (hy : OddSet b y) : EvenSet (a + b) (pairPub x y) := by
  refine ⟨pairPub_fixed_univ hx.1 hy.1, ?_, ?_⟩
  · intro i
    rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
    rcases s with i₁ | i₂
    · simpa [finSumFinEquiv_apply_left, slice_pairPub_left] using hx.2.1 i₁
    · simpa [finSumFinEquiv_apply_right, slice_pairPub_right] using hy.2.1 i₂
  · rw [pairPub_oddCount]; exact hx.2.2.add_odd hy.2.2

theorem pairPub_even_odd {a b : ℕ} {x : Pattern (Pub a)} {y : Pattern (Pub b)}
    (hx : EvenSet a x) (hy : OddSet b y) : OddSet (a + b) (pairPub x y) := by
  refine ⟨pairPub_fixed_univ hx.1 hy.1, ?_, ?_⟩
  · intro i
    rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
    rcases s with i₁ | i₂
    · simpa [finSumFinEquiv_apply_left, slice_pairPub_left] using hx.2.1 i₁
    · simpa [finSumFinEquiv_apply_right, slice_pairPub_right] using hy.2.1 i₂
  · rw [pairPub_oddCount]; exact hx.2.2.add_odd hy.2.2

theorem pairPub_odd_even {a b : ℕ} {x : Pattern (Pub a)} {y : Pattern (Pub b)}
    (hx : OddSet a x) (hy : EvenSet b y) : OddSet (a + b) (pairPub x y) := by
  refine ⟨pairPub_fixed_univ hx.1 hy.1, ?_, ?_⟩
  · intro i
    rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
    rcases s with i₁ | i₂
    · simpa [finSumFinEquiv_apply_left, slice_pairPub_left] using hx.2.1 i₁
    · simpa [finSumFinEquiv_apply_right, slice_pairPub_right] using hy.2.1 i₂
  · rw [pairPub_oddCount]; exact hx.2.2.add_even hy.2.2

theorem split_pattern_pub {a b : ℕ} (z : Pattern (Pub (a + b))) :
    z = pairPub
      ⟨(z.fixed.map (pubEquiv a b).symm.toEmbedding).toLeft, fun p => z.word (pubEquiv a b (.inl p))⟩
      ⟨(z.fixed.map (pubEquiv a b).symm.toEmbedding).toRight, fun p => z.word (pubEquiv a b (.inr p))⟩ := by
  ext p
  · simp only [pairPub, reindex, pair, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_disjSum,
      Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro hp
      cases h : (pubEquiv a b).symm p with
      | inl pa =>
        refine ⟨.inl pa, Or.inl ⟨pa, ⟨p, hp, h⟩, rfl⟩, ?_⟩
        have := congrArg (pubEquiv a b) h; simpa using this.symm
      | inr pb =>
        refine ⟨.inr pb, Or.inr ⟨pb, ⟨p, hp, h⟩, rfl⟩, ?_⟩
        have := congrArg (pubEquiv a b) h; simpa using this.symm
    · rintro ⟨q, hq, rfl⟩
      rcases q with pa | pb
      · rcases hq with ⟨_, ⟨p', hp', hEq⟩, hpa⟩ | ⟨_, _, hbad⟩
        · cases hpa
          have : p' = pubEquiv a b (.inl pa) := by
            have := congrArg (pubEquiv a b) hEq; simpa using this
          simpa [this] using hp'
        · exact absurd hbad (by simp)
      · rcases hq with ⟨_, _, hbad⟩ | ⟨_, ⟨p', hp', hEq⟩, hpb⟩
        · exact absurd hbad (by simp)
        · cases hpb
          have : p' = pubEquiv a b (.inr pb) := by
            have := congrArg (pubEquiv a b) hEq; simpa using this
          simpa [this] using hp'
  · simp only [pairPub, reindex, pair]
    cases h : (pubEquiv a b).symm p with
    | inl pa =>
      have hp := congrArg (pubEquiv a b) h; simp at hp; simp [hp]
    | inr pb =>
      have hp := congrArg (pubEquiv a b) h; simp at hp; simp [hp]

theorem split_oddSet {a b : ℕ} {z : Pattern (Pub (a + b))} (hz : OddSet (a + b) z) :
    ∃ x : Pattern (Pub a), ∃ y : Pattern (Pub b), z = pairPub x y ∧
      ((EvenSet a x ∧ OddSet b y) ∨ (OddSet a x ∧ EvenSet b y)) := by
  let x : Pattern (Pub a) :=
    ⟨(z.fixed.map (pubEquiv a b).symm.toEmbedding).toLeft, fun p => z.word (pubEquiv a b (.inl p))⟩
  let y : Pattern (Pub b) :=
    ⟨(z.fixed.map (pubEquiv a b).symm.toEmbedding).toRight, fun p => z.word (pubEquiv a b (.inr p))⟩
  have hEq : z = pairPub x y := split_pattern_pub z
  have hxf : x.fixed = Finset.univ := by
    ext p; simp [x, hz.1]
  have hyf : y.fixed = Finset.univ := by
    ext p; simp [y, hz.1]
  have hxs : ∀ i : Fin a, isEven1 (slice x i) ∨ isOdd1 (slice x i) := by
    intro i
    have h := hz.2.1 (Fin.castAdd b i)
    rwa [hEq, slice_pairPub_left] at h
  have hys : ∀ j : Fin b, isEven1 (slice y j) ∨ isOdd1 (slice y j) := by
    intro j
    have h := hz.2.1 (Fin.natAdd a j)
    rwa [hEq, slice_pairPub_right] at h
  have hpar := hz.2.2
  rw [hEq, pairPub_oddCount] at hpar
  refine ⟨x, y, hEq, ?_⟩
  rcases Nat.even_or_odd (Finset.univ.filter (fun i : Fin a => isOdd1 (slice x i))).card with hxE | hxO
  · left
    refine ⟨⟨hxf, hxs, hxE⟩, ⟨hyf, hys, ?_⟩⟩
    by_contra hnot
    have hyE := Nat.not_odd_iff_even.mp hnot
    exact (Nat.not_even_iff_odd.mpr hpar) (hxE.add hyE)
  · right
    refine ⟨⟨hxf, hxs, hxO⟩, ⟨hyf, hys, ?_⟩⟩
    by_contra hnot
    have hyO := Nat.not_even_iff_odd.mp hnot
    exact (Nat.not_even_iff_odd.mpr hpar) (hxO.add_odd hyO)

theorem split_evenSet {a b : ℕ} {z : Pattern (Pub (a + b))} (hz : EvenSet (a + b) z) :
    ∃ x : Pattern (Pub a), ∃ y : Pattern (Pub b), z = pairPub x y ∧
      ((EvenSet a x ∧ EvenSet b y) ∨ (OddSet a x ∧ OddSet b y)) := by
  let x : Pattern (Pub a) :=
    ⟨(z.fixed.map (pubEquiv a b).symm.toEmbedding).toLeft, fun p => z.word (pubEquiv a b (.inl p))⟩
  let y : Pattern (Pub b) :=
    ⟨(z.fixed.map (pubEquiv a b).symm.toEmbedding).toRight, fun p => z.word (pubEquiv a b (.inr p))⟩
  have hEq : z = pairPub x y := split_pattern_pub z
  have hxf : x.fixed = Finset.univ := by ext p; simp [x, hz.1]
  have hyf : y.fixed = Finset.univ := by ext p; simp [y, hz.1]
  have hxs : ∀ i : Fin a, isEven1 (slice x i) ∨ isOdd1 (slice x i) := by
    intro i; have h := hz.2.1 (Fin.castAdd b i); rwa [hEq, slice_pairPub_left] at h
  have hys : ∀ j : Fin b, isEven1 (slice y j) ∨ isOdd1 (slice y j) := by
    intro j; have h := hz.2.1 (Fin.natAdd a j); rwa [hEq, slice_pairPub_right] at h
  have hpar := hz.2.2
  rw [hEq, pairPub_oddCount] at hpar
  refine ⟨x, y, hEq, ?_⟩
  rcases Nat.even_or_odd (Finset.univ.filter (fun i : Fin a => isOdd1 (slice x i))).card with hxE | hxO
  · left
    exact ⟨⟨hxf, hxs, hxE⟩, ⟨hyf, hys, (Nat.even_add.mp hpar).mp hxE⟩⟩
  · right
    refine ⟨⟨hxf, hxs, hxO⟩, ⟨hyf, hys, ?_⟩⟩
    by_contra hnot
    have hyE := Nat.not_odd_iff_even.mp hnot
    have hO := hxO.add_even hyE
    exact (Nat.not_even_iff_odd.mpr hO) hpar

/-! ## Section 4: Concrete `evenFam k`, `oddFam k` realizing `parity k` -/

def even1 : Family (Pub 1) := (seed[1]!.map atom).map (reindex pub1Equiv)
def odd1 : Family (Pub 1) := ((seed[2]! ++ seed[3]!).map atom).map (reindex pub1Equiv)

mutual
def evenFam : (k : ℕ) → Family (Pub k)
  | 0 => [⟨∅, fun _ => 0⟩]
  | k + 1 => boxPub (evenFam k) even1 ++ boxPub (oddFam k) odd1

def oddFam : (k : ℕ) → Family (Pub k)
  | 0 => []
  | k + 1 => boxPub (evenFam k) odd1 ++ boxPub (oddFam k) even1
end

theorem even1_mem_evenSet {x : Pattern (Pub 1)} (hx : x ∈ even1) : EvenSet 1 x := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  have hfix : (reindex pub1Equiv (atom u)).fixed = Finset.univ := by
    ext ⟨i, c⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [reindex, atom, pub1Equiv]
  have hslice : ∀ i : Fin 1, slice (reindex pub1Equiv (atom u)) i = atom u := by
    intro i; ext c <;> simp [slice, reindex, atom, pub1Equiv]
  refine ⟨hfix, fun i => Or.inl (by rw [hslice]; exact List.mem_map.mpr ⟨u, hu, rfl⟩), ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin 1 => isOdd1 (slice (reindex pub1Equiv (atom u)) i)) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rw [hslice]
    exact fun ho => even1_not_odd1 (List.mem_map.mpr ⟨u, hu, rfl⟩) ho
  rw [hfilt]; simp

theorem odd1_mem_oddSet {x : Pattern (Pub 1)} (hx : x ∈ odd1) : OddSet 1 x := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  have hfix : (reindex pub1Equiv (atom u)).fixed = Finset.univ := by
    ext ⟨i, c⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [reindex, atom, pub1Equiv]
  have hslice : ∀ i : Fin 1, slice (reindex pub1Equiv (atom u)) i = atom u := by
    intro i; ext c <;> simp [slice, reindex, atom, pub1Equiv]
  refine ⟨hfix, fun i => Or.inr (by rw [hslice]; exact List.mem_map.mpr ⟨u, hu, rfl⟩), ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin 1 => isOdd1 (slice (reindex pub1Equiv (atom u)) i)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [hslice]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  rw [hfilt]; simp

theorem evenFam_props (k : ℕ) :
    (evenFam k).Pairwise apart ∧ (oddFam k).Pairwise apart ∧
    (∀ x ∈ evenFam k, EvenSet k x) ∧ (∀ x ∈ oddFam k, OddSet k x) ∧
    mass (evenFam k) = (((367 : ℝ)^k + (277 : ℝ)^k) / 2) * ((rate^5)⁻¹)^k ∧
    mass (oddFam k) = (((367 : ℝ)^k - (277 : ℝ)^k) / 2) * ((rate^5)⁻¹)^k := by
  induction k with
  | zero =>
    refine ⟨by simp [evenFam], by simp [oddFam], ?_, by simp [oddFam], ?_, ?_⟩
    · intro x hx
      simp only [evenFam, List.mem_singleton] at hx
      subst hx
      refine ⟨by ext ⟨i, _⟩; exact Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    · simp [evenFam, mass, wt]
    · simp [oddFam, mass]
  | succ k ih =>
    obtain ⟨heS, hoS, heM, hoM, hmE, hmO⟩ := ih
    have he1S : even1.Pairwise apart := reindex_safe _ (atom_safe seed_even_valid)
    have ho1S : odd1.Pairwise apart := reindex_safe _ (atom_safe seed_odd_valid)
    have hcross1 : cross even1 odd1 := reindex_cross _ (atom_cross seed_even_odd_sep)
    have hcross1' : cross odd1 even1 := fun x hx y hy => flipApart (hcross1 y hy x hx)
    have hcrossK : cross (evenFam k) (oddFam k) :=
      fun x hx y hy => evenSet_oddSet_apart (heM x hx) (hoM y hy)
    have hm1E : mass even1 = 322 * (rate^5)⁻¹ := by
      have h1 : mass (seed[1]!.map atom) = (seed[1]!.length : ℝ) * (rate^5)⁻¹ := by
        induction seed[1]! with
        | nil => simp [mass]
        | cons x l ihl =>
          change wt (atom x) + mass (l.map atom) = _
          rw [ihl]; simp [wt, atom, add_mul, add_comm]
      rw [even1, reindex_mass, h1, seed_even_len]; norm_num
    have hm1O : mass odd1 = 45 * (rate^5)⁻¹ := by
      have h1 : mass ((seed[2]! ++ seed[3]!).map atom) = ((seed[2]! ++ seed[3]!).length : ℝ) * (rate^5)⁻¹ := by
        induction (seed[2]! ++ seed[3]!) with
        | nil => simp [mass]
        | cons x l ihl =>
          change wt (atom x) + mass (l.map atom) = _
          rw [ihl]; simp [wt, atom, add_mul, add_comm]
      rw [odd1, reindex_mass, h1, seed_odd_len]; norm_num
    have madd (U V : Family (Pub (k + 1))) : mass (U ++ V) = mass U + mass V := by simp [mass]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.pairwise_append.mpr
        ⟨boxPub_code heS he1S, boxPub_code hoS ho1S, boxPub_cross (Or.inl hcrossK)⟩
    · exact List.pairwise_append.mpr
        ⟨boxPub_code heS ho1S, boxPub_code hoS he1S, boxPub_cross (Or.inl hcrossK)⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        obtain ⟨u, hu, hp2⟩ := List.mem_flatMap.mp hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp2
        exact pairPub_even_even (heM u hu) (even1_mem_evenSet hv)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
        obtain ⟨u, hu, hp2⟩ := List.mem_flatMap.mp hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp2
        exact pairPub_odd_odd (hoM u hu) (odd1_mem_oddSet hv)
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        obtain ⟨u, hu, hp2⟩ := List.mem_flatMap.mp hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp2
        exact pairPub_even_odd (heM u hu) (odd1_mem_oddSet hv)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
        obtain ⟨u, hu, hp2⟩ := List.mem_flatMap.mp hp
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp2
        exact pairPub_odd_even (hoM u hu) (even1_mem_evenSet hv)
    · rw [evenFam, madd, boxPub_mass, boxPub_mass, hmE, hmO, hm1E, hm1O]; ring
    · rw [oddFam, madd, boxPub_mass, boxPub_mass, hmE, hmO, hm1E, hm1O]; ring

theorem pow_unit_lower (k : ℕ) :
    lower ((List.replicate k unit5).foldl mul scale) ≤ ((rate^5)⁻¹)^k := by
  induction k with
  | zero => simp [lower, div_self scale_pos.ne']
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_concat, pow_succ]
    exact mul_step ih unit_lower

theorem parity_lower (k : ℕ) :
    lower (parity k).1 ≤ mass (evenFam k) ∧ lower (parity k).2 ≤ mass (oddFam k) := by
  have hp := evenFam_props k
  have h1 : lower (parity k).1 ≤ (((367 : ℝ)^k + (277 : ℝ)^k) / 2) * ((rate^5)⁻¹)^k := by
    have hdiv : ((367^k + 277^k) / 2 : ℕ) ≤ (((367 : ℝ)^k + (277 : ℝ)^k) / 2) := by
      have : ((367^k + 277^k) / 2 : ℕ) * 2 ≤ 367^k + 277^k := Nat.div_mul_le_self _ 2
      have hR : (((367^k + 277^k) / 2 : ℕ) : ℝ) * 2 ≤ (367 : ℝ)^k + (277 : ℝ)^k := by
        exact_mod_cast this
      linarith
    have hmul : lower (((367^k + 277^k) / 2) * (List.replicate k unit5).foldl mul scale) =
        (((367^k + 277^k) / 2 : ℕ) : ℝ) * lower ((List.replicate k unit5).foldl mul scale) := by
      simp [lower, Nat.cast_mul, mul_div_assoc]
    change lower (((367^k + 277^k) / 2) * (List.replicate k unit5).foldl mul scale) ≤ _
    rw [hmul]
    exact mul_le_mul hdiv (pow_unit_lower k) (lower_pos _) (by positivity)
  have h2 : lower (parity k).2 ≤ (((367 : ℝ)^k - (277 : ℝ)^k) / 2) * ((rate^5)⁻¹)^k := by
    have hle : 277^k ≤ 367^k := Nat.pow_le_pow_left (by decide) k
    have hdiv : ((367^k - 277^k) / 2 : ℕ) ≤ (((367 : ℝ)^k - (277 : ℝ)^k) / 2) := by
      have : ((367^k - 277^k) / 2 : ℕ) * 2 ≤ 367^k - 277^k := Nat.div_mul_le_self _ 2
      have hR : (((367^k - 277^k) / 2 : ℕ) : ℝ) * 2 ≤ (367 : ℝ)^k - (277 : ℝ)^k := by
        have hcast : ((367^k - 277^k : ℕ) : ℝ) = (367 : ℝ)^k - (277 : ℝ)^k := by
          rw [Nat.cast_sub hle]; push_cast; rfl
        rw [← hcast]; exact_mod_cast this
      linarith
    have hmul : lower (((367^k - 277^k) / 2) * (List.replicate k unit5).foldl mul scale) =
        (((367^k - 277^k) / 2 : ℕ) : ℝ) * lower ((List.replicate k unit5).foldl mul scale) := by
      simp [lower, Nat.cast_mul, mul_div_assoc]
    change lower (((367^k - 277^k) / 2) * (List.replicate k unit5).foldl mul scale) ≤ _
    rw [hmul]
    have hnonneg : (0 : ℝ) ≤ ((367 : ℝ)^k - (277 : ℝ)^k) / 2 := by
      have : (277 : ℝ)^k ≤ (367 : ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      linarith
    exact mul_le_mul hdiv (pow_unit_lower k) (lower_pos _) hnonneg
  exact ⟨hp.2.2.2.2.1.symm ▸ h1, hp.2.2.2.2.2.symm ▸ h2⟩

/-! ## Section 5: Public DAG Realization -/

theorem mass_append {I : Type} (A B : Family I) : mass (A ++ B) = mass A + mass B := by
  simp [mass]

theorem mass_nonneg {I : Type} (A : Family I) : 0 ≤ mass A := by
  induction A with
  | nil => simp [mass]
  | cons x xs ih =>
    change 0 ≤ wt x + mass xs
    have hwt : 0 ≤ wt x := by unfold wt; positivity [rate_pos]
    linarith

theorem lower_add (a b : N) : lower (a + b) = lower a + lower b := by
  simp [lower, add_div]

theorem lower_zero : lower 0 = 0 := by simp [lower]

theorem lower_scale : lower scale = 1 := by
  simp [lower, div_self scale_pos.ne']

theorem pairwise_apart_perm {I : Type} {A B : Family I} (hp : A.Perm B)
    (h : A.Pairwise apart) : B.Pairwise apart :=
  (hp.pairwise_iff (fun {_ _} hab => flipApart hab)).mp h

theorem pairPub_apart_left {a b : ℕ} {x₁ x₂ : Pattern (Pub a)} (y₁ y₂ : Pattern (Pub b))
    (h : apart x₁ x₂) : apart (pairPub x₁ y₁) (pairPub x₂ y₂) :=
  reindex_apart (pubEquiv a b) (pairL y₁ y₂ h)

theorem pairPub_apart_right {a b : ℕ} (x₁ x₂ : Pattern (Pub a)) {y₁ y₂ : Pattern (Pub b)}
    (h : apart y₁ y₂) : apart (pairPub x₁ y₁) (pairPub x₂ y₂) :=
  reindex_apart (pubEquiv a b) (pairR x₁ x₂ h)

theorem mem_boxPub_iff {a b : ℕ} {A : Family (Pub a)} {B : Family (Pub b)}
    {z : Pattern (Pub (a + b))} :
    z ∈ boxPub A B ↔ ∃ x ∈ A, ∃ y ∈ B, z = pairPub x y := by
  simp only [boxPub, box, pairPub, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨p, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨pair x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

theorem boxPub_append_left {a b : ℕ} (A₁ A₂ : Family (Pub a)) (B : Family (Pub b)) :
    boxPub (A₁ ++ A₂) B = boxPub A₁ B ++ boxPub A₂ B := by
  simp [boxPub, box, List.flatMap_append, List.map_append]

theorem boxPub_append_right_perm {a b : ℕ} (A : Family (Pub a)) (B₁ B₂ : Family (Pub b)) :
    (boxPub A (B₁ ++ B₂)).Perm (boxPub A B₁ ++ boxPub A B₂) := by
  induction A with
  | nil => simp [boxPub, box]
  | cons x xs ih =>
    simp only [boxPub, box, List.flatMap_cons] at ih ⊢
    rw [List.map_append, List.map_append, List.map_append, List.map_append]
    have h1 := List.Perm.append_left
      ((B₁.map (pair x)).map (reindex (pubEquiv a b)) ++
       (B₂.map (pair x)).map (reindex (pubEquiv a b))) ih
    refine h1.trans ?_
    simp only [List.append_assoc]
    apply List.Perm.append_left
    exact (List.perm_append_comm_assoc _ _ _).trans (by simp)

structure PubNode (w : ℕ) where
  f0 : Family (Pub w)
  f1 : Family (Pub w)
  f2 : Family (Pub w)
  safe : (f0 ++ f1 ++ f2).Pairwise apart
  sepOdd : ∀ x ∈ f0, ∀ y, OddSet w y → apart x y
  sepEven : ∀ x ∈ f1, ∀ y, EvenSet w y → apart x y

def PubNode.all {w : ℕ} (n : PubNode w) : Family (Pub w) := n.f0 ++ n.f1 ++ n.f2

def PubNode.realizes {w : ℕ} (n : PubNode w) (v : Vec) : Prop :=
  v.size = 3 ∧ lower v[0]! ≤ mass n.f0 ∧ lower v[1]! ≤ mass n.f1 ∧ lower v[2]! ≤ mass n.f2

def pubFree (w : ℕ) : PubNode w where
  f0 := []
  f1 := []
  f2 := [⟨∅, fun _ => 0⟩]
  safe := by simp
  sepOdd := by simp
  sepEven := by simp

theorem pubFree_realizes (w : ℕ) : (pubFree w).realizes free := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [pubFree, free, lower_zero, mass]
  · simp [pubFree, free, lower_zero, mass]
  · simp [pubFree, free, lower_scale, mass, wt]

def leafCls (x : N) : N :=
  if seed[1]!.any (near x) then
    if seed[2]!.any (near x) || seed[3]!.any (near x) then 2 else 0
  else 1

theorem filter_three_perm {α : Type} (c : α → N) (xs : List α)
    (hc : ∀ x ∈ xs, c x = 0 ∨ c x = 1 ∨ c x = 2) :
    (xs.filter (fun x => c x == 0) ++ xs.filter (fun x => c x == 1) ++
      xs.filter (fun x => c x == 2)).Perm xs := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have ihl := ih (fun x hx => hc x (List.mem_cons_of_mem a hx))
    rcases hc a List.mem_cons_self with h0 | h1 | h2
    · simp only [List.filter_cons, h0, beq_self_eq_true, ↓reduceIte,
        show (0 == 1) = false by decide, show (0 == 2) = false by decide,
        List.cons_append]
      exact ihl.cons a
    · simp only [List.filter_cons, h1, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false by decide, show (1 == 2) = false by decide]
      rw [List.append_assoc]
      have hmid : (l.filter (fun x => c x == 0) ++
          (a :: l.filter (fun x => c x == 1) ++ l.filter (fun x => c x == 2))).Perm
          (a :: (l.filter (fun x => c x == 0) ++
          (l.filter (fun x => c x == 1) ++ l.filter (fun x => c x == 2)))) :=
        List.perm_middle
      exact hmid.trans (by simpa [List.append_assoc] using ihl.cons a)
    · simp only [List.filter_cons, h2, beq_self_eq_true, ↓reduceIte,
        show (2 == 0) = false by decide, show (2 == 1) = false by decide]
      exact List.perm_middle.trans (ihl.cons a)

theorem leafCls_range (x : N) : leafCls x = 0 ∨ leafCls x = 1 ∨ leafCls x = 2 := by
  unfold leafCls
  split_ifs <;> simp

def pubLeaf (xs : List N) (hv : valid5 xs = true)
    (_hno : ∀ x ∈ xs, seed[1]!.any (near x) = true ∨
      (seed[2]!.any (near x) || seed[3]!.any (near x)) = true) : PubNode 1 where
  f0 := ((xs.filter (fun x => leafCls x == 0)).map atom).map (reindex pub1Equiv)
  f1 := ((xs.filter (fun x => leafCls x == 1)).map atom).map (reindex pub1Equiv)
  f2 := ((xs.filter (fun x => leafCls x == 2)).map atom).map (reindex pub1Equiv)
  safe := by
    have hp := ((filter_three_perm leafCls xs (fun x _ => leafCls_range x)).map atom).map
      (reindex pub1Equiv)
    rw [List.map_append, List.map_append, List.map_append, List.map_append] at hp
    exact pairwise_apart_perm hp.symm (reindex_safe pub1Equiv (atom_safe hv))
  sepOdd := by
    intro z hz y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hxm, hcls⟩ := List.mem_filter.mp hx
    have ho_false : (seed[2]!.any (near x) || seed[3]!.any (near x)) = false := by
      unfold leafCls at hcls
      cases h1 : seed[1]!.any (near x) <;>
        cases h2 : (seed[2]!.any (near x) || seed[3]!.any (near x)) <;>
        simp_all
    have hyo : isOdd1 (slice y 0) := by
      have hcard := hy.2.2
      by_contra hnot
      have hempty : Finset.univ.filter (fun i : Fin 1 => isOdd1 (slice y i)) = ∅ := by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp [hnot]
      rw [hempty] at hcard
      simp at hcard
    obtain ⟨u, hu, hslice⟩ := List.mem_map.mp hyo
    have hsep : sep5 x u = true := by
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at ho_false
      rcases List.mem_append.mp hu with hu2 | hu3
      · simp [sep5, ho_false.1 u hu2]
      · simp [sep5, ho_false.2 u hu3]
    obtain ⟨c, _, _, hne, hadj⟩ := sep5_apart hsep
    have hw : (atom u).word c = y.word (0, c) := by rw [hslice]; rfl
    refine ⟨(0, c), by simp [reindex, atom, pub1Equiv], by rw [hy.1]; exact Finset.mem_univ _, ?_, ?_⟩
    · simpa [reindex, pub1Equiv, hw] using hne
    · simpa [reindex, pub1Equiv, hw] using hadj
  sepEven := by
    intro z hz y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hxm, hcls⟩ := List.mem_filter.mp hx
    have he_false : seed[1]!.any (near x) = false := by
      unfold leafCls at hcls
      cases h1 : seed[1]!.any (near x) <;>
        cases h2 : (seed[2]!.any (near x) || seed[3]!.any (near x)) <;>
        simp_all
    have hye : isEven1 (slice y 0) := by
      rcases hy.2.1 0 with he | ho
      · exact he
      · exfalso
        have hfull : Finset.univ.filter (fun i : Fin 1 => isOdd1 (slice y i)) = Finset.univ := by
          ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp [ho]
        have hcard := hy.2.2
        rw [hfull] at hcard
        simp at hcard
    obtain ⟨u, hu, hslice⟩ := List.mem_map.mp hye
    have hsep : sep5 x u = true := by
      simp only [List.any_eq_false] at he_false
      simp [sep5, he_false u hu]
    obtain ⟨c, _, _, hne, hadj⟩ := sep5_apart hsep
    have hw : (atom u).word c = y.word (0, c) := by rw [hslice]; rfl
    refine ⟨(0, c), by simp [reindex, atom, pub1Equiv], by rw [hy.1]; exact Finset.mem_univ _, ?_, ?_⟩
    · simpa [reindex, pub1Equiv, hw] using hne
    · simpa [reindex, pub1Equiv, hw] using hadj

def leafFn (xs : List N) : Vec :=
  #[(xs.filter (fun x => leafCls x == 0)).length * unit5,
    (xs.filter (fun x => leafCls x == 1)).length * unit5,
    (xs.filter (fun x => leafCls x == 2)).length * unit5]

theorem pubLeaf_realizes (xs : List N) (hv : valid5 xs = true)
    (hno : ∀ x ∈ xs, seed[1]!.any (near x) = true ∨
      (seed[2]!.any (near x) || seed[3]!.any (near x)) = true) :
    (pubLeaf xs hv hno).realizes (leafFn xs) := by
  refine ⟨by simp [leafFn], ?_, ?_, ?_⟩
  · change lower ((xs.filter (fun x => leafCls x == 0)).length * unit5) ≤ _
    rw [pubLeaf]; dsimp; rw [reindex_mass]
    exact atom_weight (xs.filter (fun x => leafCls x == 0))
  · change lower ((xs.filter (fun x => leafCls x == 1)).length * unit5) ≤ _
    rw [pubLeaf]; dsimp; rw [reindex_mass]
    exact atom_weight (xs.filter (fun x => leafCls x == 1))
  · change lower ((xs.filter (fun x => leafCls x == 2)).length * unit5) ≤ _
    rw [pubLeaf]; dsimp; rw [reindex_mass]
    exact atom_weight (xs.filter (fun x => leafCls x == 2))

theorem pubLeaf_mem_all (xs : List N) (hv : valid5 xs = true)
    (hno : ∀ x ∈ xs, seed[1]!.any (near x) = true ∨
      (seed[2]!.any (near x) || seed[3]!.any (near x)) = true)
    {z : Pattern (Pub 1)} (hz : z ∈ (pubLeaf xs hv hno).all) :
    ∃ x ∈ xs, z = reindex pub1Equiv (atom x) := by
  have hp := ((filter_three_perm leafCls xs (fun x _ => leafCls_range x)).map atom).map
    (reindex pub1Equiv)
  rw [List.map_append, List.map_append, List.map_append, List.map_append] at hp
  have hz' : z ∈ (xs.map atom).map (reindex pub1Equiv) := hp.mem_iff.mp hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  exact ⟨x, hx, rfl⟩

def mixFn (a b : Vec) : Vec :=
  #[mul a[0]! b[0]! + mul a[1]! b[1]!,
    mul a[0]! b[1]! + mul a[1]! b[0]!,
    mul a[0]! b[2]! + mul a[1]! b[2]! + mul a[2]! b[0]! + mul a[2]! b[1]! + mul a[2]! b[2]!]

def vecAdd3 (a b : Vec) : Vec :=
  #[a[0]! + b[0]!, a[1]! + b[1]!, a[2]! + b[2]!]

private theorem perm_nine {α : Type} (l00 l01 l02 l10 l11 l12 l20 l21 l22 : List α) :
    ((l00 ++ l11) ++ (l01 ++ l10) ++ (l02 ++ l12 ++ l20 ++ l21 ++ l22)).Perm
    ((l00 ++ l01 ++ l02) ++ (l10 ++ l11 ++ l12) ++ (l20 ++ l21 ++ l22)) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  refine (List.perm_append_comm_assoc _ _ _).trans ?_
  apply List.Perm.append_left
  refine (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)).trans ?_
  refine (List.perm_append_comm_assoc _ _ _).trans ?_
  apply List.Perm.append_left
  exact List.perm_append_comm_assoc _ _ _

private theorem boxPub_three_perm {a b : ℕ}
    (u0 u1 u2 : Family (Pub a)) (v0 v1 v2 : Family (Pub b)) :
    (boxPub (u0 ++ u1 ++ u2) (v0 ++ v1 ++ v2)).Perm
    ((boxPub u0 v0 ++ boxPub u0 v1 ++ boxPub u0 v2) ++
     (boxPub u1 v0 ++ boxPub u1 v1 ++ boxPub u1 v2) ++
     (boxPub u2 v0 ++ boxPub u2 v1 ++ boxPub u2 v2)) := by
  have hrow (A : Family (Pub a)) :
      (boxPub A (v0 ++ v1 ++ v2)).Perm (boxPub A v0 ++ boxPub A v1 ++ boxPub A v2) :=
    (boxPub_append_right_perm A (v0 ++ v1) v2).trans
      ((boxPub_append_right_perm A v0 v1).append_right _)
  rw [boxPub_append_left, boxPub_append_left]
  exact ((hrow u0).append (hrow u1)).append (hrow u2)

def pubMix {a b : ℕ} (u : PubNode a) (v : PubNode b) : PubNode (a + b) where
  f0 := boxPub u.f0 v.f0 ++ boxPub u.f1 v.f1
  f1 := boxPub u.f0 v.f1 ++ boxPub u.f1 v.f0
  f2 := boxPub u.f0 v.f2 ++ boxPub u.f1 v.f2 ++ boxPub u.f2 v.f0 ++
        boxPub u.f2 v.f1 ++ boxPub u.f2 v.f2
  safe := by
    have hp := (perm_nine
      (boxPub u.f0 v.f0) (boxPub u.f0 v.f1) (boxPub u.f0 v.f2)
      (boxPub u.f1 v.f0) (boxPub u.f1 v.f1) (boxPub u.f1 v.f2)
      (boxPub u.f2 v.f0) (boxPub u.f2 v.f1) (boxPub u.f2 v.f2)).trans
      (boxPub_three_perm u.f0 u.f1 u.f2 v.f0 v.f1 v.f2).symm
    exact pairwise_apart_perm hp.symm (boxPub_code u.safe v.safe)
  sepOdd := by
    intro z hz w hw
    obtain ⟨w1, w2, rfl, hpar⟩ := split_oddSet hw
    rcases List.mem_append.mp hz with h00 | h11
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_boxPub_iff.mp h00
      rcases hpar with ⟨_, hw2O⟩ | ⟨hw1O, _⟩
      · exact pairPub_apart_right x w1 (v.sepOdd y hy w2 hw2O)
      · exact pairPub_apart_left y w2 (u.sepOdd x hx w1 hw1O)
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_boxPub_iff.mp h11
      rcases hpar with ⟨hw1E, _⟩ | ⟨_, hw2E⟩
      · exact pairPub_apart_left y w2 (u.sepEven x hx w1 hw1E)
      · exact pairPub_apart_right x w1 (v.sepEven y hy w2 hw2E)
  sepEven := by
    intro z hz w hw
    obtain ⟨w1, w2, rfl, hpar⟩ := split_evenSet hw
    rcases List.mem_append.mp hz with h01 | h10
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_boxPub_iff.mp h01
      rcases hpar with ⟨_, hw2E⟩ | ⟨hw1O, _⟩
      · exact pairPub_apart_right x w1 (v.sepEven y hy w2 hw2E)
      · exact pairPub_apart_left y w2 (u.sepOdd x hx w1 hw1O)
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_boxPub_iff.mp h10
      rcases hpar with ⟨hw1E, _⟩ | ⟨_, hw2O⟩
      · exact pairPub_apart_left y w2 (u.sepEven x hx w1 hw1E)
      · exact pairPub_apart_right x w1 (v.sepOdd y hy w2 hw2O)

theorem pubMix_all_perm {a b : ℕ} (u : PubNode a) (v : PubNode b) :
    (pubMix u v).all.Perm (boxPub u.all v.all) :=
  (perm_nine _ _ _ _ _ _ _ _ _).trans (boxPub_three_perm u.f0 u.f1 u.f2 v.f0 v.f1 v.f2).symm

theorem pubMix_realizes {a b : ℕ} {u : PubNode a} {v : PubNode b} {va vb : Vec}
    (hu : u.realizes va) (hv : v.realizes vb) :
    (pubMix u v).realizes (mixFn va vb) := by
  obtain ⟨_, hu0, hu1, hu2⟩ := hu
  obtain ⟨_, hv0, hv1, hv2⟩ := hv
  refine ⟨by simp [mixFn], ?_, ?_, ?_⟩
  · change lower (mul va[0]! vb[0]! + mul va[1]! vb[1]!) ≤ mass (boxPub u.f0 v.f0 ++ boxPub u.f1 v.f1)
    rw [lower_add, mass_append, boxPub_mass, boxPub_mass]
    exact add_le_add (mul_step hu0 hv0) (mul_step hu1 hv1)
  · change lower (mul va[0]! vb[1]! + mul va[1]! vb[0]!) ≤ mass (boxPub u.f0 v.f1 ++ boxPub u.f1 v.f0)
    rw [lower_add, mass_append, boxPub_mass, boxPub_mass]
    exact add_le_add (mul_step hu0 hv1) (mul_step hu1 hv0)
  · change lower (mul va[0]! vb[2]! + mul va[1]! vb[2]! + mul va[2]! vb[0]! +
        mul va[2]! vb[1]! + mul va[2]! vb[2]!) ≤
      mass (boxPub u.f0 v.f2 ++ boxPub u.f1 v.f2 ++ boxPub u.f2 v.f0 ++
        boxPub u.f2 v.f1 ++ boxPub u.f2 v.f2)
    simp only [lower_add, mass_append, boxPub_mass]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_step hu0 hv2) (mul_step hu1 hv2)) (mul_step hu2 hv0)) (mul_step hu2 hv1))
      (mul_step hu2 hv2)

private theorem flatMap_three_perm {α β : Type} (f0 f1 f2 : α → List β) (ns : List α) :
    (ns.flatMap f0 ++ ns.flatMap f1 ++ ns.flatMap f2).Perm
    (ns.flatMap (fun n => f0 n ++ f1 n ++ f2 n)) := by
  induction ns with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc] at ih ⊢
    apply List.Perm.append_left
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    apply List.Perm.append_left
    refine (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)).trans ?_
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    apply List.Perm.append_left
    exact ih

def pubUnion {w : ℕ} (ns : List (PubNode w))
    (hc : ns.Pairwise (fun a b => cross a.all b.all)) : PubNode w where
  f0 := ns.flatMap (·.f0)
  f1 := ns.flatMap (·.f1)
  f2 := ns.flatMap (·.f2)
  safe := by
    have hp := flatMap_three_perm (·.f0) (·.f1) (·.f2) ns
    refine pairwise_apart_perm hp.symm ?_
    exact List.pairwise_flatMap.mpr ⟨fun n _ => n.safe, hc⟩
  sepOdd := by
    intro x hx y hy
    obtain ⟨n, _, hxn⟩ := List.mem_flatMap.mp hx
    exact n.sepOdd x hxn y hy
  sepEven := by
    intro x hx y hy
    obtain ⟨n, _, hxn⟩ := List.mem_flatMap.mp hx
    exact n.sepEven x hxn y hy

theorem pubUnion_all_perm {w : ℕ} (ns : List (PubNode w))
    (hc : ns.Pairwise (fun a b => cross a.all b.all)) :
    (pubUnion ns hc).all.Perm (ns.flatMap (·.all)) :=
  flatMap_three_perm PubNode.f0 PubNode.f1 PubNode.f2 ns

theorem pubUnion_realizes {w : ℕ} (ps : List (PubNode w × Vec))
    (hc : (ps.map Prod.fst).Pairwise (fun a b => cross a.all b.all))
    (hr : ∀ p ∈ ps, p.1.realizes p.2) :
    (pubUnion (ps.map Prod.fst) hc).realizes
      (ps.foldl (fun acc p => vecAdd3 acc p.2) #[0, 0, 0]) := by
  have hfold : ∀ (init : Vec), init.size = 3 →
      ∀ (l : List (PubNode w × Vec)), (∀ p ∈ l, p.1.realizes p.2) →
      let out := l.foldl (fun acc p => vecAdd3 acc p.2) init
      out.size = 3 ∧
      lower out[0]! ≤ lower init[0]! + mass ((l.map Prod.fst).flatMap (·.f0)) ∧
      lower out[1]! ≤ lower init[1]! + mass ((l.map Prod.fst).flatMap (·.f1)) ∧
      lower out[2]! ≤ lower init[2]! + mass ((l.map Prod.fst).flatMap (·.f2)) := by
    intro init hinit l hl
    induction l generalizing init with
    | nil =>
      refine ⟨hinit, by simp [mass], by simp [mass], by simp [mass]⟩
    | cons p l ihl =>
      have hp := hl p List.mem_cons_self
      have hnext : (vecAdd3 init p.2).size = 3 := by simp [vecAdd3]
      obtain ⟨hsz, h0, h1, h2⟩ := ihl (vecAdd3 init p.2) hnext
        (fun q hq => hl q (List.mem_cons_of_mem p hq))
      refine ⟨hsz, ?_, ?_, ?_⟩
      · simp only [List.foldl_cons, List.map_cons, List.flatMap_cons, mass_append]
        have hadd : lower (vecAdd3 init p.2)[0]! = lower init[0]! + lower p.2[0]! := by
          simp [vecAdd3, lower_add]
        linarith [hp.2.1]
      · simp only [List.foldl_cons, List.map_cons, List.flatMap_cons, mass_append]
        have hadd : lower (vecAdd3 init p.2)[1]! = lower init[1]! + lower p.2[1]! := by
          simp [vecAdd3, lower_add]
        linarith [hp.2.2.1]
      · simp only [List.foldl_cons, List.map_cons, List.flatMap_cons, mass_append]
        have hadd : lower (vecAdd3 init p.2)[2]! = lower init[2]! + lower p.2[2]! := by
          simp [vecAdd3, lower_add]
        linarith [hp.2.2.2]
  obtain ⟨hsz, h0, h1, h2⟩ := hfold #[0, 0, 0] (by simp) ps hr
  have hz : lower 0 = 0 := lower_zero
  refine ⟨hsz, ?_, ?_, ?_⟩
  · simpa [pubUnion, hz] using h0
  · simpa [pubUnion, hz] using h1
  · simpa [pubUnion, hz] using h2

structure PubState where
  widths : Vec
  nodes : Array (List N)
  matrix : Table
  vals : Array Vec

def pubInitState : PubState where
  widths := ((List.range 12).reverse.map (· + 1)).toArray
  nodes := Array.replicate 12 []
  matrix := Array.replicate 12 #[]
  vals := Array.replicate 12 free

def pubStepFn (st : PubState) (l : List N) : Option PubState :=
  let isLeaf := l.head! == 1
  let xs := l.tail
  let parts := pairs xs
  let safe := fun (x y : N × N) =>
    separated st.matrix x.1 y.1 || separated st.matrix x.2 y.2
  if isLeaf then
    if !valid5 xs || !xs.all (fun x =>
        seed[1]!.any (near x) || seed[2]!.any (near x) || seed[3]!.any (near x)) then
      none
    else
      let row := ((List.range st.widths.size).map fun j =>
        if j < 12 then false
        else if st.widths[j]! == 1 then
          xs.all (fun x => (st.nodes[j]!).all (sep5 x))
        else false).toArray
      some {
        widths := st.widths.push 1
        nodes := st.nodes.push xs
        matrix := st.matrix.push row
        vals := st.vals.push (leafFn xs) }
  else
    if parts.isEmpty || xs.length % 2 != 0 ||
        !xs.all (fun a => a < st.widths.size) then none
    else
      let (a, b) := parts.head!
      if !parts.all (fun (u, v) =>
          st.widths[u]! == st.widths[a]! && st.widths[v]! == st.widths[b]!) then none
      else if !eachPair safe parts then none
      else
        let size := st.widths[a]! + st.widths[b]!
        let row := ((List.range st.widths.size).map fun j =>
          if j < 12 then false
          else if st.widths[j]! == size then
            parts.all (fun x => (pairs st.nodes[j]!).all (safe x))
          else false).toArray
        let val := parts.foldl (fun w (u, v) => vecAdd3 w (mixFn st.vals[u]! st.vals[v]!)) #[0, 0, 0]
        some {
          widths := st.widths.push size
          nodes := st.nodes.push xs
          matrix := st.matrix.push row
          vals := st.vals.push val }

def pubRun : Option PubState := publicData.foldlM pubStepFn pubInitState

theorem pubRun_matches :
    (match pubRun with
     | some st => some (st.matrix, st.widths) == pubTest && st.vals == masses
     | none => false) = true := by native_decide

def castPub {a b : ℕ} (h : a = b) (x : Pattern (Pub a)) : Pattern (Pub b) := h ▸ x
def castPubNode {a b : ℕ} (h : a = b) (n : PubNode a) : PubNode b := h ▸ n

theorem castPub_rfl {a : ℕ} (x : Pattern (Pub a)) : castPub rfl x = x := rfl

theorem castPub_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : Pattern (Pub a)) :
    castPub h2 (castPub h1 x) = castPub (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem castPub_apart {a b : ℕ} (h : a = b) {x y : Pattern (Pub a)} :
    apart (castPub h x) (castPub h y) ↔ apart x y := by
  subst h; rfl

theorem castPub_eq_iff {a b : ℕ} (h : a = b) (x : Pattern (Pub a)) (y : Pattern (Pub b)) :
    castPub h x = y ↔ x = castPub h.symm y := by
  subst h; rfl

theorem castPubNode_all {a b : ℕ} (h : a = b) (n : PubNode a) :
    (castPubNode h n).all = n.all.map (castPub h) := by
  subst h
  have hid : castPub (rfl : a = a) = id := funext castPub_rfl
  simp [castPubNode, hid]

theorem castPubNode_realizes {a b : ℕ} (h : a = b) (n : PubNode a) (v : Vec) :
    (castPubNode h n).realizes v ↔ n.realizes v := by
  subst h; rfl

theorem getElem!_push_lt {α : Type} [Inhabited α] (arr : Array α) (x : α) {i : ℕ}
    (hi : i < arr.size) : (arr.push x)[i]! = arr[i]! := by
  have h1 : i < (arr.push x).size := by simp; omega
  simp only [getElem!_pos (arr.push x) i h1, getElem!_pos arr i hi, Array.getElem_push_lt hi]

theorem getElem!_push_eq {α : Type} [Inhabited α] (arr : Array α) (x : α) :
    (arr.push x)[arr.size]! = x := by
  have h1 : arr.size < (arr.push x).size := by simp
  simp only [getElem!_pos (arr.push x) arr.size h1, Array.getElem_push_eq]

theorem mem_pairs_all {P : N → Bool} {xs : List N} (h : xs.all P = true) {p : N × N}
    (hp : p ∈ pairs xs) : P p.1 = true ∧ P p.2 = true := by
  match xs with
  | [] => simp [pairs] at hp
  | [_] => simp [pairs] at hp
  | a :: b :: rest =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [pairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨h.1, h.2.1⟩
    · exact mem_pairs_all h.2.2 hp'

structure PubStateWit (st : PubState) where
  sz_n : st.nodes.size = st.widths.size
  sz_m : st.matrix.size = st.widths.size
  sz_v : st.vals.size = st.widths.size
  ge12 : 12 ≤ st.widths.size
  pos : ∀ i, i < st.widths.size → 0 < st.widths[i]!
  node : ∀ i : ℕ, PubNode st.widths[i]!
  real : ∀ i, i < st.widths.size → (node i).realizes st.vals[i]!
  leafMem : ∀ i, i < st.widths.size → 12 ≤ i → ∀ h1 : st.widths[i]! = 1,
    ∀ z ∈ (node i).all, ∃ x ∈ st.nodes[i]!, castPub h1 z = reindex pub1Equiv (atom x)
  nodeMem : ∀ i, i < st.widths.size → 12 ≤ i → 2 ≤ st.widths[i]! →
    ∃ wa wb, ∃ hsum : wa + wb = st.widths[i]!,
    ∀ z ∈ (node i).all, ∃ p ∈ pairs st.nodes[i]!,
      p.1 < st.widths.size ∧ p.2 < st.widths.size ∧
      ∃ hw1 : st.widths[p.1]! = wa, ∃ hw2 : st.widths[p.2]! = wb,
      ∃ x ∈ (node p.1).all, ∃ y ∈ (node p.2).all,
      z = castPub hsum (pairPub (castPub hw1 x) (castPub hw2 y))
  sep : ∀ i j, i < st.widths.size → j < st.widths.size →
    separated st.matrix i j = true →
    ∃ h : st.widths[i]! = st.widths[j]!,
      cross ((node i).all.map (castPub h)) (node j).all

theorem pubInit_sound : Nonempty (PubStateWit pubInitState) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun i => pubFree pubInitState.widths[i]!, ?_, ?_, ?_, ?_⟩⟩
  · decide
  · decide
  · decide
  · decide
  · intro i hi
    have hi' : i < 12 := by simpa [pubInitState] using hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | n + 12 => omega
  · intro i hi
    have hi' : i < 12 := by simpa [pubInitState] using hi
    have hv : pubInitState.vals[i]! = free := by
      change (Array.replicate 12 free)[i]! = free
      rw [getElem!_pos (Array.replicate 12 free) i (by simp; exact hi')]
      simp
    rw [hv]; exact pubFree_realizes _
  · intro i hi h12; exfalso
    have : i < 12 := by simpa [pubInitState] using hi
    omega
  · intro i hi h12; exfalso
    have : i < 12 := by simpa [pubInitState] using hi
    omega
  · intro i j hi hj hsep
    have hi' : i < 12 := by simpa [pubInitState] using hi
    simp [separated, hi'] at hsep

theorem cross_symm {I : Type} {A B : Family I} (h : cross A B) : cross B A :=
  fun x hx y hy => flipApart (h y hy x hx)

theorem pubStep_sound {st st' : PubState} {l : List N}
    (wit : PubStateWit st) (hstep : pubStepFn st l = some st') :
    Nonempty (PubStateWit st') := by
  unfold pubStepFn at hstep
  dsimp only at hstep
  set N0 := st.widths.size with hN0
  split_ifs at hstep with hleaf hbadL hbadI hbadW hbadP
  · -- Leaf case
    cases hstep
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbadL
    have hv : valid5 l.tail = true := by
      cases h : valid5 l.tail <;> simp_all
    have hno : ∀ x ∈ l.tail, seed[1]!.any (near x) = true ∨
        (seed[2]!.any (near x) || seed[3]!.any (near x)) = true := by
      have hall : l.tail.all (fun x =>
          seed[1]!.any (near x) || seed[2]!.any (near x) || seed[3]!.any (near x)) = true := by
        cases h : l.tail.all (fun x =>
            seed[1]!.any (near x) || seed[2]!.any (near x) || seed[3]!.any (near x)) <;> simp_all
      intro x hx
      have h1 := List.all_eq_true.mp hall x hx
      simp only [Bool.or_eq_true] at h1
      rcases h1 with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (by simp [h2])
      · exact Or.inr (by simp [h3])
    let newNode : PubNode 1 := pubLeaf l.tail hv hno
    let row : Array Bool := ((List.range N0).map fun j =>
      if j < 12 then false
      else if st.widths[j]! == 1 then
        l.tail.all (fun x => (st.nodes[j]!).all (sep5 x))
      else false).toArray
    have hrow_get : ∀ j < N0, row[j]! = (if j < 12 then false
        else if st.widths[j]! == 1 then
          l.tail.all (fun x => (st.nodes[j]!).all (sep5 x))
        else false) := by
      intro j hj
      have hsz : row.size = N0 := by simp [row]
      rw [getElem!_pos row j (by omega)]
      simp [row]
    let node' : ∀ i, PubNode (st.widths.push 1)[i]! := fun i =>
      if hi : i < N0 then
        castPubNode (getElem!_push_lt st.widths 1 hi).symm (wit.node i)
      else if heq : i = N0 then
        castPubNode (by subst heq; exact (getElem!_push_eq st.widths 1).symm) newNode
      else pubFree _
    have hnode'_lt : ∀ i (hi : i < N0),
        (node' i).all = (wit.node i).all.map (castPub (getElem!_push_lt st.widths 1 hi).symm) := by
      intro i hi; simp only [node', hi, ↓reduceDIte, castPubNode_all]
    have hnode'_eq :
        (node' N0).all = newNode.all.map (castPub (getElem!_push_eq st.widths 1).symm) := by
      simp only [node', lt_irrefl, ↓reduceDIte, castPubNode_all]
    refine ⟨{
      sz_n := by simp [wit.sz_n]
      sz_m := by simp [wit.sz_m]
      sz_v := by simp [wit.sz_v]
      ge12 := by simp; have := wit.ge12; omega
      pos := by
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · rw [getElem!_push_lt _ _ hlt]; exact wit.pos i hlt
        · have heq : i = N0 := by omega
          subst heq; rw [getElem!_push_eq]; omega
      node := node'
      real := by
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · simp only [node', hlt, ↓reduceDIte, castPubNode_realizes]
          rw [getElem!_push_lt _ _ (by rw [wit.sz_v]; exact hlt)]
          exact wit.real i hlt
        · have heq : i = N0 := by omega
          subst heq
          simp only [node', lt_irrefl, ↓reduceDIte, castPubNode_realizes]
          have hval : (st.vals.push (leafFn l.tail))[N0]! = leafFn l.tail := by
            rw [hN0, ← wit.sz_v, getElem!_push_eq]
          rw [hval]
          exact pubLeaf_realizes l.tail hv hno
      leafMem := by
        intro i hi h12 h1 z hz
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · rw [hnode'_lt i hlt] at hz
          obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
          rw [getElem!_push_lt _ _ (by rw [wit.sz_n]; exact hlt)]
          have hw1 : st.widths[i]! = 1 := by rwa [getElem!_push_lt _ _ hlt] at h1
          rw [castPub_trans]
          exact wit.leafMem i hlt h12 hw1 z0 hz0
        · have heq : i = N0 := by omega
          subst heq
          rw [hnode'_eq] at hz
          obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
          have hnd : (st.nodes.push l.tail)[N0]! = l.tail := by
            rw [hN0, ← wit.sz_n, getElem!_push_eq]
          change ∃ x ∈ (st.nodes.push l.tail)[N0]!, _
          rw [hnd, castPub_trans, castPub_rfl]
          exact pubLeaf_mem_all l.tail hv hno hz0
      nodeMem := by
        intro i hi h12 h2
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · have h2' : 2 ≤ st.widths[i]! := by rwa [getElem!_push_lt _ _ hlt] at h2
          obtain ⟨wa, wb, hsum, hmem⟩ := wit.nodeMem i hlt h12 h2'
          refine ⟨wa, wb, hsum.trans (getElem!_push_lt st.widths 1 hlt).symm, ?_⟩
          intro z hz
          rw [hnode'_lt i hlt] at hz
          obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
          obtain ⟨p, hp, hp1, hp2, hw1, hw2, x, hx, y, hy, rfl⟩ := hmem z0 hz0
          rw [getElem!_push_lt _ _ (by rw [wit.sz_n]; exact hlt)]
          refine ⟨p, hp, by simp; exact hp1.le, by simp; exact hp2.le,
            (getElem!_push_lt _ _ hp1).trans hw1, (getElem!_push_lt _ _ hp2).trans hw2,
            castPub (getElem!_push_lt st.widths 1 hp1).symm x,
            by rw [hnode'_lt p.1 hp1]; exact List.mem_map.mpr ⟨x, hx, rfl⟩,
            castPub (getElem!_push_lt st.widths 1 hp2).symm y,
            by rw [hnode'_lt p.2 hp2]; exact List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
          simp only [castPub_trans]
        · have heq : i = N0 := by omega
          subst heq; rw [getElem!_push_eq] at h2; omega
      sep := by
        intro i j hi hj hsep
        simp only [Array.size_push] at hi hj
        have hsep' := hsep
        unfold separated at hsep'
        have hge : ¬ (i < 12 || j < 12 || i == j) := by
          intro h; simp [h] at hsep'
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hge
        have hnot12i : 12 ≤ i := hge.1.1
        have hnot12j : 12 ≤ j := hge.1.2
        have hne : i ≠ j := hge.2
        have hmat : ((st.matrix.push row)[max i j]!)[min i j]! = true := by
          change separated (st.matrix.push row) i j = true at hsep
          unfold separated at hsep
          have hcond : (decide (i < 12) || decide (j < 12) || (i == j)) = false := by
            simp [show ¬ (i < 12) by omega, show ¬ (j < 12) by omega, hne]
          rw [hcond] at hsep
          exact hsep
        by_cases hBoth : i < N0 ∧ j < N0
        · have hmax : max i j < st.matrix.size := by rw [wit.sz_m]; omega
          rw [getElem!_push_lt _ _ hmax] at hmat
          have hsep0 : separated st.matrix i j = true := by
            simp [separated, show ¬ (i < 12) by omega, show ¬ (j < 12) by omega, hne, hmat]
          obtain ⟨hw, hcr⟩ := wit.sep i j hBoth.1 hBoth.2 hsep0
          refine ⟨(getElem!_push_lt _ _ hBoth.1).trans (hw.trans (getElem!_push_lt _ _ hBoth.2).symm), ?_⟩
          intro z1 hz1 z2 hz2
          obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz1
          rw [hnode'_lt i hBoth.1] at hu1
          obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hu1
          rw [hnode'_lt j hBoth.2] at hz2
          obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hz2
          rw [castPub_trans]
          have hgoal : apart (castPub (getElem!_push_lt st.widths 1 hBoth.2).symm (castPub hw x1))
              (castPub (getElem!_push_lt st.widths 1 hBoth.2).symm x2) :=
            (castPub_apart _).mpr (hcr _ (List.mem_map.mpr ⟨x1, hx1, rfl⟩) x2 hx2)
          simpa [castPub_trans] using hgoal
        · -- One of i, j is N0 and the other is < N0
          have hcross_new : ∀ k < N0, 12 ≤ k → row[k]! = true →
              ∃ h : (st.widths.push 1)[N0]! = (st.widths.push 1)[k]!,
                cross ((node' N0).all.map (castPub h)) (node' k).all := by
            intro k hk hk12 hrk
            rw [hrow_get k hk] at hrk
            simp only [show ¬ (k < 12) by omega, ↓reduceIte] at hrk
            split_ifs at hrk with hwk
            have hwk1 : st.widths[k]! = 1 := by simpa using hwk
            refine ⟨(getElem!_push_eq _ _).trans (hwk1.symm.trans (getElem!_push_lt _ _ hk).symm), ?_⟩
            intro z1 hz1 z2 hz2
            obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz1
            rw [hnode'_eq] at hu1
            obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hu1
            rw [hnode'_lt k hk] at hz2
            obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hz2
            obtain ⟨a1, ha1, rfl⟩ := pubLeaf_mem_all l.tail hv hno hx1
            obtain ⟨a2, ha2, hx2eq⟩ := wit.leafMem k hk hk12 hwk1 x2 hx2
            have hsep5 : sep5 a1 a2 = true :=
              List.all_eq_true.mp (List.all_eq_true.mp hrk a1 ha1) a2 ha2
            have hap1 : apart (reindex pub1Equiv (atom a1)) (reindex pub1Equiv (atom a2)) :=
              reindex_apart pub1Equiv (sep5_apart hsep5)
            rw [← hx2eq] at hap1
            have hap2 : apart (castPub (hwk1.symm.trans (getElem!_push_lt st.widths 1 hk).symm)
                (reindex pub1Equiv (atom a1)))
                (castPub (hwk1.symm.trans (getElem!_push_lt st.widths 1 hk).symm)
                  (castPub hwk1 x2)) :=
              (castPub_apart _).mpr hap1
            simpa [castPub_trans] using hap2
          by_cases hiN : i = N0
          · subst hiN
            have hjlt : j < N0 := by omega
            have hmax : max N0 j = N0 := Nat.max_eq_left hjlt.le
            have hmin : min N0 j = j := Nat.min_eq_right hjlt.le
            rw [hmax, hmin, hN0, ← wit.sz_m, getElem!_push_eq] at hmat
            exact hcross_new j hjlt hnot12j hmat
          · have hjN : j = N0 := by omega
            subst hjN
            have hilt : i < N0 := by omega
            have hmax : max i N0 = N0 := Nat.max_eq_right hilt.le
            have hmin : min i N0 = i := Nat.min_eq_left hilt.le
            rw [hmax, hmin, hN0, ← wit.sz_m, getElem!_push_eq] at hmat
            obtain ⟨hw, hcr⟩ := hcross_new i hilt hnot12i hmat
            refine ⟨hw.symm, ?_⟩
            intro z1 hz1 z2 hz2
            obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz1
            have h1 := hcr _ (List.mem_map.mpr ⟨z2, hz2, rfl⟩) u1 hu1
            have h2 := (castPub_apart hw.symm).mpr (flipApart h1)
            simpa [castPub_trans, castPub_rfl] using h2
    }⟩
  · -- Internal node case
    cases hstep
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbadI hbadW hbadP
    have hne_parts : ¬ (pairs l.tail).isEmpty = true := hbadI.1.1
    have hall_lt : l.tail.all (fun a => decide (a < N0)) = true := hbadI.2
    let parts := pairs l.tail
    let ab := parts.head!
    let wa := st.widths[ab.1]!
    let wb := st.widths[ab.2]!
    let size := wa + wb
    have hall_w : parts.all (fun (u, v) => st.widths[u]! == wa && st.widths[v]! == wb) = true := hbadW
    have hpair_safe : eachPair (fun x y => separated st.matrix x.1 y.1 || separated st.matrix x.2 y.2)
        parts = true := hbadP
    have hab_mem : ab ∈ parts := by
      cases hp : parts with
      | nil => simp [parts, hp] at hne_parts
      | cons hd tl => simp [ab, hp]
    have hab_lt : ab.1 < N0 ∧ ab.2 < N0 := by
      have := mem_pairs_all hall_lt hab_mem
      simpa using this
    have hsize_ge2 : 2 ≤ size := by
      have h1 := wit.pos ab.1 hab_lt.1
      have h2 := wit.pos ab.2 hab_lt.2
      omega
    have hpart_info : ∀ p ∈ parts, p.1 < N0 ∧ p.2 < N0 ∧ st.widths[p.1]! = wa ∧ st.widths[p.2]! = wb := by
      intro p hp
      have hlt := mem_pairs_all hall_lt hp
      have hw := List.all_eq_true.mp hall_w p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      exact ⟨by simpa using hlt.1, by simpa using hlt.2, hw.1, hw.2⟩
    let mkPair : (N × N) → PubNode size × Vec := fun p =>
      if h : st.widths[p.1]! = wa ∧ st.widths[p.2]! = wb then
        (pubMix (castPubNode h.1 (wit.node p.1)) (castPubNode h.2 (wit.node p.2)),
         mixFn st.vals[p.1]! st.vals[p.2]!)
      else (pubFree size, #[0, 0, 0])
    let ps := parts.map mkPair
    have hps_real : ∀ q ∈ ps, q.1.realizes q.2 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hp1, hp2, hw1, hw2⟩ := hpart_info p hp
      simp only [mkPair, hw1, hw2, and_self, ↓reduceDIte]
      exact pubMix_realizes
        ((castPubNode_realizes hw1 _ _).mpr (wit.real p.1 hp1))
        ((castPubNode_realizes hw2 _ _).mpr (wit.real p.2 hp2))
    have hcross_pairs : ∀ p q, p ∈ parts → q ∈ parts →
        (separated st.matrix p.1 q.1 || separated st.matrix p.2 q.2) = true →
        cross (mkPair p).1.all (mkPair q).1.all := by
      intro p q hp hq hs
      obtain ⟨hp1, hp2, hpw1, hpw2⟩ := hpart_info p hp
      obtain ⟨hq1, hq2, hqw1, hqw2⟩ := hpart_info q hq
      simp only [mkPair, hpw1, hpw2, hqw1, hqw2, and_self, ↓reduceDIte]
      intro z1 hz1 z2 hz2
      have hz1' := (pubMix_all_perm _ _).mem_iff.mp hz1
      have hz2' := (pubMix_all_perm _ _).mem_iff.mp hz2
      simp only [Bool.or_eq_true] at hs
      rcases hs with hs1 | hs2
      · obtain ⟨heq, hcr⟩ := wit.sep p.1 q.1 hp1 hq1 hs1
        apply boxPub_cross (Or.inl ?_) z1 hz1' z2 hz2'
        intro x1 hx1 x2 hx2
        rw [castPubNode_all] at hx1 hx2
        obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨u2, hu2, rfl⟩ := List.mem_map.mp hx2
        have h1 := hcr _ (List.mem_map.mpr ⟨u1, hu1, rfl⟩) u2 hu2
        have h2 := (castPub_apart hqw1).mpr h1
        simpa [castPub_trans] using h2
      · obtain ⟨heq, hcr⟩ := wit.sep p.2 q.2 hp2 hq2 hs2
        apply boxPub_cross (Or.inr ?_) z1 hz1' z2 hz2'
        intro y1 hy1 y2 hy2
        rw [castPubNode_all] at hy1 hy2
        obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hy1
        obtain ⟨u2, hu2, rfl⟩ := List.mem_map.mp hy2
        have h1 := hcr _ (List.mem_map.mpr ⟨u1, hu1, rfl⟩) u2 hu2
        have h2 := (castPub_apart hqw2).mpr h1
        simpa [castPub_trans] using h2
    have hps_pw : (ps.map Prod.fst).Pairwise (fun a b => cross a.all b.all) := by
      rw [List.map_map, List.pairwise_map]
      have hpw := sound_pairs _ parts hpair_safe
      have hpw_mem : ∀ l : List (N × N), (∀ x ∈ l, x ∈ parts) →
          l.Pairwise (fun x y => (separated st.matrix x.1 y.1 || separated st.matrix x.2 y.2) = true) →
          l.Pairwise (fun x y => cross (mkPair x).1.all (mkPair y).1.all) := by
        intro l hl hpl
        induction l with
        | nil => exact .nil
        | cons x xs ih =>
          obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpl
          refine List.pairwise_cons.mpr ⟨?_, ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) hxs⟩
          intro y hy
          exact hcross_pairs x y (hl x List.mem_cons_self) (hl y (List.mem_cons_of_mem x hy)) (hx y hy)
      exact hpw_mem parts (fun _ h => h) hpw
    let newNode : PubNode size := pubUnion (ps.map Prod.fst) hps_pw
    have hfold_eq : ps.foldl (fun acc q => vecAdd3 acc q.2) #[0, 0, 0] =
        parts.foldl (fun w (u, v) => vecAdd3 w (mixFn st.vals[u]! st.vals[v]!)) #[0, 0, 0] := by
      have hgen : ∀ (l : List (N × N)) (acc : Vec), (∀ p ∈ l, p ∈ parts) →
          (l.map mkPair).foldl (fun a q => vecAdd3 a q.2) acc =
          l.foldl (fun a p => vecAdd3 a (mixFn st.vals[p.1]! st.vals[p.2]!)) acc := by
        intro l acc hl
        induction l generalizing acc with
        | nil => rfl
        | cons p rest ih =>
          obtain ⟨_, _, hw1, hw2⟩ := hpart_info p (hl p List.mem_cons_self)
          simp only [List.map_cons, List.foldl_cons]
          have hq2 : (mkPair p).2 = mixFn st.vals[p.1]! st.vals[p.2]! := by
            simp [mkPair, hw1, hw2]
          rw [hq2]
          exact ih _ (fun x hx => hl x (List.mem_cons_of_mem p hx))
      exact hgen parts #[0, 0, 0] (fun _ h => h)
    have hnew_real : newNode.realizes
        (parts.foldl (fun w (u, v) => vecAdd3 w (mixFn st.vals[u]! st.vals[v]!)) #[0, 0, 0]) := by
      rw [← hfold_eq]
      exact pubUnion_realizes ps hps_pw hps_real
    have hnew_mem : ∀ z ∈ newNode.all, ∃ p ∈ parts,
        p.1 < N0 ∧ p.2 < N0 ∧
        ∃ hw1 : st.widths[p.1]! = wa, ∃ hw2 : st.widths[p.2]! = wb,
        ∃ x ∈ (wit.node p.1).all, ∃ y ∈ (wit.node p.2).all,
        z = pairPub (castPub hw1 x) (castPub hw2 y) := by
      intro z hz
      have hz' := (pubUnion_all_perm (ps.map Prod.fst) hps_pw).mem_iff.mp hz
      obtain ⟨n, hn, hzn⟩ := List.mem_flatMap.mp hz'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hp1, hp2, hw1, hw2⟩ := hpart_info p hp
      simp only [mkPair, hw1, hw2, and_self, ↓reduceDIte] at hzn
      have hzbox := (pubMix_all_perm _ _).mem_iff.mp hzn
      obtain ⟨x', hx', y', hy', rfl⟩ := mem_boxPub_iff.mp hzbox
      rw [castPubNode_all] at hx' hy'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      exact ⟨p, hp, hp1, hp2, hw1, hw2, x, hx, y, hy, rfl⟩
    let row : Array Bool := ((List.range N0).map fun j =>
      if j < 12 then false
      else if st.widths[j]! == size then
        parts.all (fun x => (pairs st.nodes[j]!).all
          (fun y => separated st.matrix x.1 y.1 || separated st.matrix x.2 y.2))
      else false).toArray
    have hrow_get : ∀ j < N0, row[j]! = (if j < 12 then false
        else if st.widths[j]! == size then
          parts.all (fun x => (pairs st.nodes[j]!).all
            (fun y => separated st.matrix x.1 y.1 || separated st.matrix x.2 y.2))
        else false) := by
      intro j hj
      have hsz : row.size = N0 := by simp [row]
      rw [getElem!_pos row j (by omega)]
      simp [row]
    let node' : ∀ i, PubNode (st.widths.push size)[i]! := fun i =>
      if hi : i < N0 then
        castPubNode (getElem!_push_lt st.widths size hi).symm (wit.node i)
      else if heq : i = N0 then
        castPubNode (by subst heq; exact (getElem!_push_eq st.widths size).symm) newNode
      else pubFree _
    have hnode'_lt : ∀ i (hi : i < N0),
        (node' i).all = (wit.node i).all.map (castPub (getElem!_push_lt st.widths size hi).symm) := by
      intro i hi; simp only [node', hi, ↓reduceDIte, castPubNode_all]
    have hnode'_eq :
        (node' N0).all = newNode.all.map (castPub (getElem!_push_eq st.widths size).symm) := by
      simp only [node', lt_irrefl, ↓reduceDIte, castPubNode_all]
    refine ⟨{
      sz_n := by simp [wit.sz_n]
      sz_m := by simp [wit.sz_m]
      sz_v := by simp [wit.sz_v]
      ge12 := by simp; have := wit.ge12; omega
      pos := by
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · rw [getElem!_push_lt _ _ hlt]; exact wit.pos i hlt
        · have heq : i = N0 := by omega
          subst heq; rw [getElem!_push_eq]; exact Nat.lt_of_lt_of_le (by omega : 0 < 2) hsize_ge2
      node := node'
      real := by
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · simp only [node', hlt, ↓reduceDIte, castPubNode_realizes]
          rw [getElem!_push_lt _ _ (by rw [wit.sz_v]; exact hlt)]
          exact wit.real i hlt
        · have heq : i = N0 := by omega
          subst heq
          simp only [node', lt_irrefl, ↓reduceDIte, castPubNode_realizes]
          have hv : (st.vals.push
              (parts.foldl (fun w (u, v) => vecAdd3 w (mixFn st.vals[u]! st.vals[v]!)) #[0, 0, 0]))[N0]! =
              parts.foldl (fun w (u, v) => vecAdd3 w (mixFn st.vals[u]! st.vals[v]!)) #[0, 0, 0] := by
            rw [hN0, ← wit.sz_v, getElem!_push_eq]
          change newNode.realizes (st.vals.push _)[N0]!
          rw [hv]
          exact hnew_real
      leafMem := by
        intro i hi h12 h1 z hz
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · rw [hnode'_lt i hlt] at hz
          obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
          rw [getElem!_push_lt _ _ (by rw [wit.sz_n]; exact hlt)]
          have hw1 : st.widths[i]! = 1 := by rwa [getElem!_push_lt _ _ hlt] at h1
          rw [castPub_trans]
          exact wit.leafMem i hlt h12 hw1 z0 hz0
        · have heq : i = N0 := by omega
          subst heq
          change (st.widths.push size)[N0]! = 1 at h1
          rw [getElem!_push_eq] at h1; omega
      nodeMem := by
        intro i hi h12 h2
        simp only [Array.size_push] at hi
        by_cases hlt : i < N0
        · have h2' : 2 ≤ st.widths[i]! := by rwa [getElem!_push_lt _ _ hlt] at h2
          obtain ⟨wa', wb', hsum, hmem⟩ := wit.nodeMem i hlt h12 h2'
          refine ⟨wa', wb', hsum.trans (getElem!_push_lt st.widths size hlt).symm, ?_⟩
          intro z hz
          rw [hnode'_lt i hlt] at hz
          obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
          obtain ⟨p, hp, hp1, hp2, hw1, hw2, x, hx, y, hy, rfl⟩ := hmem z0 hz0
          rw [getElem!_push_lt _ _ (by rw [wit.sz_n]; exact hlt)]
          refine ⟨p, hp, by simp; exact hp1.le, by simp; exact hp2.le,
            (getElem!_push_lt _ _ hp1).trans hw1, (getElem!_push_lt _ _ hp2).trans hw2,
            castPub (getElem!_push_lt st.widths size hp1).symm x,
            by rw [hnode'_lt p.1 hp1]; exact List.mem_map.mpr ⟨x, hx, rfl⟩,
            castPub (getElem!_push_lt st.widths size hp2).symm y,
            by rw [hnode'_lt p.2 hp2]; exact List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
          simp only [castPub_trans]
        · have heq : i = N0 := by omega
          subst heq
          refine ⟨wa, wb, (getElem!_push_eq st.widths size).symm, ?_⟩
          intro z hz
          rw [hnode'_eq] at hz
          obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
          obtain ⟨p, hp, hp1, hp2, hw1, hw2, x, hx, y, hy, rfl⟩ := hnew_mem z0 hz0
          have hnd : (st.nodes.push l.tail)[N0]! = l.tail := by
            rw [hN0, ← wit.sz_n, getElem!_push_eq]
          change ∃ p ∈ pairs (st.nodes.push l.tail)[N0]!, _
          rw [hnd]
          refine ⟨p, hp, by simp; exact hp1.le, by simp; exact hp2.le,
            (getElem!_push_lt _ _ hp1).trans hw1, (getElem!_push_lt _ _ hp2).trans hw2,
            castPub (getElem!_push_lt st.widths size hp1).symm x,
            by rw [hnode'_lt p.1 hp1]; exact List.mem_map.mpr ⟨x, hx, rfl⟩,
            castPub (getElem!_push_lt st.widths size hp2).symm y,
            by rw [hnode'_lt p.2 hp2]; exact List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
          simp only [castPub_trans]
      sep := by
        intro i j hi hj hsep
        simp only [Array.size_push] at hi hj
        have hsep' := hsep
        unfold separated at hsep'
        have hge : ¬ (i < 12 || j < 12 || i == j) := by
          intro h; simp [h] at hsep'
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hge
        have hnot12i : 12 ≤ i := hge.1.1
        have hnot12j : 12 ≤ j := hge.1.2
        have hne : i ≠ j := hge.2
        have hmat : ((st.matrix.push row)[max i j]!)[min i j]! = true := by
          change separated (st.matrix.push row) i j = true at hsep
          unfold separated at hsep
          have hcond : (decide (i < 12) || decide (j < 12) || (i == j)) = false := by
            simp [show ¬ (i < 12) by omega, show ¬ (j < 12) by omega, hne]
          rw [hcond] at hsep
          exact hsep
        by_cases hBoth : i < N0 ∧ j < N0
        · have hmax : max i j < st.matrix.size := by rw [wit.sz_m]; omega
          rw [getElem!_push_lt _ _ hmax] at hmat
          have hsep0 : separated st.matrix i j = true := by
            simp [separated, show ¬ (i < 12) by omega, show ¬ (j < 12) by omega, hne, hmat]
          obtain ⟨hw, hcr⟩ := wit.sep i j hBoth.1 hBoth.2 hsep0
          refine ⟨(getElem!_push_lt _ _ hBoth.1).trans (hw.trans (getElem!_push_lt _ _ hBoth.2).symm), ?_⟩
          intro z1 hz1 z2 hz2
          obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz1
          rw [hnode'_lt i hBoth.1] at hu1
          obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hu1
          rw [hnode'_lt j hBoth.2] at hz2
          obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hz2
          rw [castPub_trans]
          have hgoal : apart (castPub (getElem!_push_lt st.widths size hBoth.2).symm (castPub hw x1))
              (castPub (getElem!_push_lt st.widths size hBoth.2).symm x2) :=
            (castPub_apart _).mpr (hcr _ (List.mem_map.mpr ⟨x1, hx1, rfl⟩) x2 hx2)
          simpa [castPub_trans] using hgoal
        · have hcross_new : ∀ k < N0, 12 ≤ k → row[k]! = true →
              ∃ h : (st.widths.push size)[N0]! = (st.widths.push size)[k]!,
                cross ((node' N0).all.map (castPub h)) (node' k).all := by
            intro k hk hk12 hrk
            rw [hrow_get k hk] at hrk
            simp only [show ¬ (k < 12) by omega, ↓reduceIte] at hrk
            split_ifs at hrk with hwk
            have hwk_eq : st.widths[k]! = size := by simpa using hwk
            have hwk2 : 2 ≤ st.widths[k]! := by omega
            obtain ⟨wa', wb', hsum', hmemk⟩ := wit.nodeMem k hk hk12 hwk2
            refine ⟨(getElem!_push_eq _ _).trans (hwk_eq.symm.trans (getElem!_push_lt _ _ hk).symm), ?_⟩
            intro z1 hz1 z2 hz2
            obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz1
            rw [hnode'_eq] at hu1
            obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hu1
            rw [hnode'_lt k hk] at hz2
            obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hz2
            obtain ⟨p, hp, hp1, hp2, hpw1, hpw2, x1, hx1, y1, hy1, rfl⟩ := hnew_mem z0 hz0
            obtain ⟨q, hq, hq1, hq2, hqw1, hqw2, x2, hx2, y2, hy2, rfl⟩ := hmemk w0 hw0
            have hs := List.all_eq_true.mp (List.all_eq_true.mp hrk p hp) q hq
            simp only [Bool.or_eq_true] at hs
            have hwa_wb : wa = wa' ∧ wb = wb' := by
              rcases hs with hs1 | hs2
              · obtain ⟨heq, _⟩ := wit.sep p.1 q.1 hp1 hq1 hs1
                have hwa : wa = wa' := by omega
                exact ⟨hwa, by omega⟩
              · obtain ⟨heq, _⟩ := wit.sep p.2 q.2 hp2 hq2 hs2
                have hwb : wb = wb' := by omega
                exact ⟨by omega, hwb⟩
            obtain ⟨rfl, rfl⟩ := hwa_wb
            have hap_pair : apart (pairPub (castPub hpw1 x1) (castPub hpw2 y1))
                (pairPub (castPub hqw1 x2) (castPub hqw2 y2)) := by
              rcases hs with hs1 | hs2
              · obtain ⟨heq, hcr⟩ := wit.sep p.1 q.1 hp1 hq1 hs1
                apply pairPub_apart_left
                have h1 := hcr _ (List.mem_map.mpr ⟨x1, hx1, rfl⟩) x2 hx2
                have h2 := (castPub_apart hqw1).mpr h1
                simpa [castPub_trans] using h2
              · obtain ⟨heq, hcr⟩ := wit.sep p.2 q.2 hp2 hq2 hs2
                apply pairPub_apart_right
                have h1 := hcr _ (List.mem_map.mpr ⟨y1, hy1, rfl⟩) y2 hy2
                have h2 := (castPub_apart hqw2).mpr h1
                simpa [castPub_trans] using h2
            have hap_cast := (castPub_apart (hsum'.trans (getElem!_push_lt st.widths size hk).symm)).mpr hap_pair
            simpa [castPub_trans] using hap_cast
          by_cases hiN : i = N0
          · subst hiN
            have hjlt : j < N0 := by omega
            have hmax : max N0 j = N0 := Nat.max_eq_left hjlt.le
            have hmin : min N0 j = j := Nat.min_eq_right hjlt.le
            rw [hmax, hmin, hN0, ← wit.sz_m, getElem!_push_eq] at hmat
            exact hcross_new j hjlt hnot12j hmat
          · have hjN : j = N0 := by omega
            subst hjN
            have hilt : i < N0 := by omega
            have hmax : max i N0 = N0 := Nat.max_eq_right hilt.le
            have hmin : min i N0 = i := Nat.min_eq_left hilt.le
            rw [hmax, hmin, hN0, ← wit.sz_m, getElem!_push_eq] at hmat
            obtain ⟨hw, hcr⟩ := hcross_new i hilt hnot12i hmat
            refine ⟨hw.symm, ?_⟩
            intro z1 hz1 z2 hz2
            obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz1
            have h1 := hcr _ (List.mem_map.mpr ⟨z2, hz2, rfl⟩) u1 hu1
            have h2 := (castPub_apart hw.symm).mpr (flipApart h1)
            simpa [castPub_trans, castPub_rfl] using h2
    }⟩

theorem pubFold_sound : ∀ (ls : List (List N)) (st st' : PubState),
    PubStateWit st → ls.foldlM pubStepFn st = some st' → Nonempty (PubStateWit st')
  | [], st, st', wit, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨wit⟩
  | l :: ls, st, st', wit, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    obtain ⟨wit1⟩ := pubStep_sound wit h1
    exact pubFold_sound ls st1 st' wit1 h2

structure PubRealization where
  tab : Table
  ws : Vec
  htest : pubTest = some (tab, ws)
  hsize : ws.size = 4069
  node : ∀ i : ℕ, PubNode ws[i]!
  real : ∀ i, i < ws.size → (node i).realizes masses[i]!
  sep : ∀ i j, i < ws.size → j < ws.size → separated tab i j = true →
    ∃ h : ws[i]! = ws[j]!, cross ((node i).all.map (castPub h)) (node j).all

theorem pub_realizes : Nonempty PubRealization := by
  have hm := pubRun_matches
  cases hr : pubRun with
  | none => simp [hr] at hm
  | some st =>
    simp only [hr, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨htest, hvals⟩ := hm
    obtain ⟨wit0⟩ := pubInit_sound
    obtain ⟨wit⟩ := pubFold_sound publicData pubInitState st wit0 hr
    have hsz : st.widths.size = 4069 := by
      have hrc := row_check
      unfold geometryOK at hrc
      rw [← htest] at hrc
      dsimp only at hrc
      split_ifs at hrc with hbad
      · simp at hrc
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
        exact hbad.1.1
    exact ⟨{
      tab := st.matrix
      ws := st.widths
      htest := htest.symm
      hsize := hsz
      node := wit.node
      real := fun i hi => hvals ▸ wit.real i hi
      sep := wit.sep
    }⟩

/-! ## Section 6A: `PQRealizes` and Initial Round `q0` -/

theorem restrict_extend {I J : Type} (x : Pattern I) :
    restrict (extend J x) = x := by
  cases x with | mk fx wx =>
  ext i
  · simp [restrict, extend, pair, blank]
  · simp [restrict, extend, pair]

theorem restrict_sumAssoc_extend {k : ℕ} {J₁ J₂ : Type} (x : Pattern (Pub k ⊕ J₁)) :
    restrict (reindex (Equiv.sumAssoc (Pub k) J₁ J₂) (extend J₂ x)) = restrict x := by
  cases x with | mk fx wx =>
  ext p
  · simp only [restrict, reindex, extend, pair, blank, Finset.mem_toLeft, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_disjSum, Finset.notMem_empty]
    constructor
    · rintro ⟨q, hq, hEq⟩
      rcases q with (pa | j1) | j2
      · simp only [Equiv.sumAssoc_apply_inl_inl, Sum.inl.injEq] at hEq
        subst hEq
        rcases hq with h1 | ⟨_, _, hbad⟩
        · simpa using h1
        · exact absurd hbad (by simp)
      · simp at hEq
      · simp at hEq
    · intro hp
      exact ⟨.inl (.inl p), Or.inl ⟨.inl p, hp, rfl⟩, by simp⟩
  · simp [restrict, reindex, extend, pair]

theorem parity_fst_le (k : ℕ) :
    lower (parity k).1 ≤ (((367 : ℝ)^k + (277 : ℝ)^k) / 2) * ((rate^5)⁻¹)^k := by
  have h := (parity_lower k).1
  rw [(evenFam_props k).2.2.2.2.1] at h
  exact h

theorem parity_snd_le (k : ℕ) :
    lower (parity k).2 ≤ (((367 : ℝ)^k - (277 : ℝ)^k) / 2) * ((rate^5)⁻¹)^k := by
  have h := (parity_lower k).2
  rw [(evenFam_props k).2.2.2.2.2] at h
  exact h

structure PQEntry (k : ℕ) (pVal qVal : N) where
  J : Type
  fin : Fintype J
  nonempty : Nonempty J
  P : Family (Pub k ⊕ J)
  Q : Family (Pub k ⊕ J)
  safe : (P ++ Q).Pairwise apart
  sepEven : ∀ x ∈ Q, ∀ y, EvenSet k y → apart (restrict x) y
  boundP : lower pVal ≤ mass P
  boundQ : lower qVal ≤ mass Q

def PQRealizes (pq : PQ) : Prop :=
  pq.size = 11 ∧ ∀ k : Fin 11, Nonempty (PQEntry (k.val + 1) pq[k.val]!.1 pq[k.val]!.2)

theorem q0_realizes :
    PQRealizes (((List.range 11).map (fun k => parity (k + 1))).toArray) := by
  refine ⟨by simp, ?_⟩
  intro k
  have hk : k.val < 11 := k.isLt
  have hget : (((List.range 11).map (fun k => parity (k + 1))).toArray)[k.val]! =
      parity (k.val + 1) := by
    rw [getElem!_pos _ k.val (by simp)]
    simp
  rw [hget]
  have hp := evenFam_props (k.val + 1)
  have hpar := parity_lower (k.val + 1)
  refine ⟨{
    J := PUnit
    fin := inferInstance
    nonempty := ⟨PUnit.unit⟩
    P := (evenFam (k.val + 1)).map (extend PUnit)
    Q := (oddFam (k.val + 1)).map (extend PUnit)
    safe := List.pairwise_append.mpr ⟨keep_safe hp.1, keep_safe hp.2.1,
      keep_cross (fun x hx y hy => evenSet_oddSet_apart (hp.2.2.1 x hx) (hp.2.2.2.1 y hy))⟩
    sepEven := by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      rw [restrict_extend]
      exact flipApart (evenSet_oddSet_apart hy (hp.2.2.2.1 u hu))
    boundP := by rw [keep_mass]; exact hpar.1
    boundQ := by rw [keep_mass]; exact hpar.2
  }⟩

/-! ## Section 6B: Tree Library (`TreeWitness`, `base_realizes`, `join_realizes`) -/

def rulesParts (rules : List (Char × String)) (c : Char) : Rule :=
  match rules.lookup c with
  | some s => edges s
  | none => []

theorem rulesParts_eq_parts {rules : List (Char × String)} {c : Char}
    (h : (rules.lookup c).isSome = true) : rulesParts rules c = parts rules c := by
  unfold rulesParts parts
  cases hl : rules.lookup c with
  | none => simp [hl] at h
  | some s => rfl

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: rest, a, b, h => by
    simp only [List.lookup] at h
    cases hka : (a == k) with
    | true =>
      simp only [hka, Option.some.injEq] at h
      have heq : a = k := beq_iff_eq.mp hka
      subst heq; subst h
      exact List.mem_cons_self
    | false =>
      simp only [hka] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem expand_safe_rules {I J : Type} {L R : Rule} (a : Bank I L) (b : Bank J R)
    (rules : List (Char × String)) (ok : inspect rules L R = true) (c : Char) :
    (expand a.fam b.fam (rulesParts rules c)).Pairwise apart := by
  unfold rulesParts
  cases hl : rules.lookup c with
  | none => simp [expand]
  | some s =>
    dsimp only
    have hmem : (c, s) ∈ rules := lookup_mem hl
    simp only [inspect, Bool.and_eq_true, List.all_eq_true] at ok
    have hc := ok.1 (c, s) hmem
    have heq : edges s = edges ((rules.lookup c).getD "") := by simp [hl]
    rw [heq]
    exact output_safe a b _ hc

theorem expand_rules_gap {I J : Type} {L R : Rule} (a : Bank I L) (b : Bank J R)
    (rules : List (Char × String)) (ok : inspect rules L R = true)
    (c d : Char) (h : gap R c d = true) :
    cross (expand a.fam b.fam (rulesParts rules c))
          (expand a.fam b.fam (rulesParts rules d)) := by
  simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at h
  have hok := ok
  simp only [inspect, Bool.and_eq_true, List.all_eq_true] at hok
  rcases h with hcd | hdc
  · have hpair := hok.2 (c, d) hcd
    rw [rulesParts_eq_parts hpair.1.1, rulesParts_eq_parts hpair.1.2]
    exact expand_rules a b rules ok c d hcd
  · have hpair := hok.2 (d, c) hdc
    rw [rulesParts_eq_parts hpair.1.2, rulesParts_eq_parts hpair.1.1]
    exact cross_symm (expand_rules a b rules ok d c hdc)

theorem mass_expand_cons {I J : Type} (fa : Char → Family I) (fb : Char → Family J)
    (p : Char × Char) (r : Rule) :
    mass (expand fa fb (p :: r)) = mass (fa p.1) * mass (fb p.2) + mass (expand fa fb r) := by
  simp [expand, mass_append, mass_box]

theorem mass_expand_nil {I J : Type} (fa : Char → Family I) (fb : Char → Family J) :
    mass (expand fa fb []) = 0 := by simp [expand, mass]

theorem mem_expand_iff {I J : Type} {fa : Char → Family I} {fb : Char → Family J}
    {r : Rule} {z : Pattern (I ⊕ J)} :
    z ∈ expand fa fb r ↔ ∃ p ∈ r, ∃ x ∈ fa p.1, ∃ y ∈ fb p.2, z = pair x y := by
  simp only [expand, box, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, x, hx, y, hy, rfl⟩
    exact ⟨p, hp, x, hx, y, hy, rfl⟩
  · rintro ⟨p, hp, x, hx, y, hy, rfl⟩
    exact ⟨p, hp, x, hx, y, hy, rfl⟩

structure TreeWitness (sh : Shape) (v : Vec) where
  J : Type
  fin : Fintype J
  nonempty : Nonempty J
  fam : Char → Family (Pub sh.width ⊕ J)
  wpos : 1 ≤ sh.width
  vsize : v.size = 15
  hvEq : v[2]! = v[3]!
  xEq : v[7]! = v[8]! + v[10]!
  rkEq : v[10]! = v[11]!
  wEq : v[14]! = v[13]! + v[10]!
  starEq : fam '*' = [⟨∅, fun _ => 0⟩]
  safe : ∀ c, (fam c).Pairwise apart
  sepFull : ∀ a b, gap full a b = true → cross (fam a) (fam b)
  bound : ∀ j : Fin 15, lower v[j.val]! ≤ mass (fam (alphabet[j.val]?.getD '*'))
  sepPlain : sh.spine = true → ∀ a b, gap plain a b = true → cross (fam a) (fam b)
  evenN : sh.spine = true → ∀ x ∈ fam 'N', EvenSet sh.width (restrict x)
  oddA : sh.spine = true → ∀ x ∈ fam 'A', OddSet sh.width (restrict x)
  oddD : sh.spine = true → ∀ x ∈ fam 'D', OddSet sh.width (restrict x)
  boundN : sh.spine = true →
    (((367 : ℝ)^sh.width + (277 : ℝ)^sh.width) / 2) * ((rate^5)⁻¹)^sh.width ≤ mass (fam 'N')
  boundAD : sh.spine = true →
    (((367 : ℝ)^sh.width - (277 : ℝ)^sh.width) / 2) * ((rate^5)⁻¹)^sh.width ≤
      mass (fam 'A') + mass (fam 'D')
  ordSpine : sh.ordinary = true → sh.spine = true
  ordT : sh.ordinary = true → fam 'T' = fam 'N'
  ordI : sh.ordinary = true → fam 'I' = fam 'A'
  ordG : sh.ordinary = true → fam 'G' = fam 'D'

theorem TreeWitness.bound_char {sh : Shape} {v : Vec} (w : TreeWitness sh v)
    (j : Fin 15) : lower v[j.val]! ≤ mass (w.fam (alphabet[j.val]?.getD '*')) :=
  w.bound j

def baseBank (flip : Bool) : Array (List N) :=
  let b := seed[0]!
  let n := seed[1]!
  let a := seed[if flip then 3 else 2]!
  let d := seed[if flip then 2 else 3]!
  let h := seed[if flip then 5 else 4]!
  let v := seed[if flip then 4 else 5]!
  #[[], b, h, v, n, a, d, n ++ d, n, n ++ a, d, d, a, n, n ++ d, n, a, d]

def baseFam (flip : Bool) (c : Char) : Family (Pub 1 ⊕ PUnit) :=
  if c == '*' then [⟨∅, fun _ => 0⟩]
  else if alphabet.idxOf c < 18 then
    (((baseBank flip)[alphabet.idxOf c]!).map atom).map (fun w => extend PUnit (reindex pub1Equiv w))
  else []

private theorem vec15_0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[0]! = a0 := rfl
private theorem vec15_1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[1]! = a1 := rfl
private theorem vec15_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[2]! = a2 := rfl
private theorem vec15_3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[3]! = a3 := rfl
private theorem vec15_4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[4]! = a4 := rfl
private theorem vec15_5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[5]! = a5 := rfl
private theorem vec15_6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[6]! = a6 := rfl
private theorem vec15_7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[7]! = a7 := rfl
private theorem vec15_8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[8]! = a8 := rfl
private theorem vec15_9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[9]! = a9 := rfl
private theorem vec15_10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[10]! = a10 := rfl
private theorem vec15_11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[11]! = a11 := rfl
private theorem vec15_12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[12]! = a12 := rfl
private theorem vec15_13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[13]! = a13 := rfl
private theorem vec15_14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14])[14]! = a14 := rfl
private theorem vec15_size (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : N) : (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14]).size = 15 := rfl

private theorem vec18_get {α : Type} [Inhabited α] (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : α) :
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[1]! = a1 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[2]! = a2 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[3]! = a3 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[4]! = a4 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[5]! = a5 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[6]! = a6 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[7]! = a7 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[8]! = a8 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[9]! = a9 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[10]! = a10 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[11]! = a11 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[12]! = a12 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[13]! = a13 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[14]! = a14 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[15]! = a15 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[16]! = a16 ∧
    (#[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17])[17]! = a17 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def promotedRules : List (Char × String) :=
  (privateRules false false false).map fun (x, w) => (x, w.map promote)

def staticCheckBool : Bool :=
  (alphabet == ['*','B','H','V','T','I','G','X','L','J','R','K','Y','Z','W','N','A','D','P','Q']) &&
  (seed[0]!.length == 359 && seed[1]!.length == 322 && seed[2]!.length == 19 &&
   seed[3]!.length == 26 && seed[4]!.length == 8 && seed[5]!.length == 8) &&
  ([false, true].all fun flip => ((baseBank flip).toList.drop 1).all valid5) &&
  ([false, true].all fun flip =>
    (plain ++ full).all fun p =>
      ((baseBank flip)[alphabet.idxOf p.1]!).all fun u =>
        ((baseBank flip)[alphabet.idxOf p.2]!).all (sep5 u)) &&
  ((plain ++ full).all fun p =>
    p.1 != '*' && p.2 != '*' && alphabet.idxOf p.1 < 18 && alphabet.idxOf p.2 < 18) &&
  (full.all fun p =>
    p.1 != '*' && p.2 != '*' &&
    p.1 != 'N' && p.1 != 'A' && p.1 != 'D' &&
    p.2 != 'N' && p.2 != 'A' && p.2 != 'D') &&
  (plain.all fun p =>
    (p.1 == 'B' || p.1 == 'H' || p.1 == 'V' || p.1 == 'N' || p.1 == 'A' || p.1 == 'D') &&
    (p.2 == 'B' || p.2 == 'H' || p.2 == 'V' || p.2 == 'N' || p.2 == 'A' || p.2 == 'D')) &&
  (edges "PQ QN" == [('P','Q'), ('Q','N')]) &&
  (rulesParts promotedRules 'B' == [('B','B'),('H','G'),('V','I'),('G','V'),('I','H')] &&
   rulesParts promotedRules 'H' == [('H','T'),('T','V')] &&
   rulesParts promotedRules 'V' == [('V','T'),('T','H')] &&
   rulesParts promotedRules 'T' == [('T','T'),('I','G'),('G','G'),('I','I'),('G','I')] &&
   rulesParts promotedRules 'I' == [('I','T'),('T','G')] &&
   rulesParts promotedRules 'G' == [('G','T'),('T','I')] &&
   rulesParts promotedRules 'X' == [('X','T'),('I','G'),('G','G'),('*','I')] &&
   rulesParts promotedRules 'L' == [('L','T'),('I','G'),('G','G')] &&
   rulesParts promotedRules 'J' == [('J','T'),('*','G')] &&
   rulesParts promotedRules 'R' == [('R','T'),('*','I')] &&
   rulesParts promotedRules 'K' == [('K','T'),('*','I')] &&
   rulesParts promotedRules 'Y' == [('Y','T'),('T','G')] &&
   rulesParts promotedRules 'Z' == [('Z','T'),('I','G'),('G','G')] &&
   rulesParts promotedRules 'W' == [('Z','T'),('I','G'),('G','G'),('K','T'),('*','I')]) &&
  ([false, true].all fun s => [false, true].all fun r => [false, true].all fun renew =>
    rulesParts (privateRules s r renew) 'B' == [('B','B'),('H','G'),('V','I'),('D','V'),('A','H')] &&
    rulesParts (privateRules s r renew) 'H' == [('H','T'),('N','V')] &&
    rulesParts (privateRules s r renew) 'V' == [('V','T'),('N','H')] &&
    rulesParts (privateRules s r renew) 'I' == [('I','T'), if s then ('P','G') else ('N','G')] &&
    rulesParts (privateRules s r renew) 'G' == [('G','T'), if r then ('P','I') else ('N','I')] &&
    rulesParts (privateRules s r renew) 'T' ==
      ('T','T') :: (if s then [('Q','G')] else [('A','G'),('D','G')]) ++
                   (if r then [('Q','I')] else [('A','I'),('D','I')]) &&
    rulesParts (privateRules s r renew) 'X' ==
      ('X','T') :: (if s then [('Q','G')] else [('A','G'),('D','G')]) ++ [('*','I')] &&
    rulesParts (privateRules s r renew) 'L' ==
      ('L','T') :: (if s then [('Q','G')] else [('A','G'),('D','G')]) &&
    rulesParts (privateRules s r renew) 'R' == [('R','T'),('*','I')] &&
    rulesParts (privateRules s r renew) 'J' == [('J','T'),('*','G')] &&
    rulesParts (privateRules s r renew) 'K' == [('K','T'),('*','I')] &&
    rulesParts (privateRules s r renew) 'Y' == [('Y','T'), if renew then ('P','G') else ('N','G')] &&
    rulesParts (privateRules s r renew) 'Z' ==
      ('Z','T') :: (if renew then [('Q','G')] else [('A','G'),('D','G')]) &&
    rulesParts (privateRules s r renew) 'W' ==
      ('Z','T') :: (if renew then [('Q','G')] else [('A','G'),('D','G')]) ++ [('K','T'),('*','I')]) &&
  (rulesParts ordinary 'B' == [('B','B'),('H','D'),('V','A'),('D','V'),('A','H')] &&
   rulesParts ordinary 'H' == [('H','N'),('N','V')] &&
   rulesParts ordinary 'V' == [('V','N'),('N','H')] &&
   rulesParts ordinary 'N' == [('N','N'),('A','A'),('A','D'),('D','A'),('D','D')] &&
   rulesParts ordinary 'A' == [('A','N'),('N','D')] &&
   rulesParts ordinary 'D' == [('D','N'),('N','A')])

private theorem staticCheck_true : staticCheckBool = true := by native_decide

private theorem alphabet_eq :
    alphabet = ['*','B','H','V','T','I','G','X','L','J','R','K','Y','Z','W','N','A','D','P','Q'] := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1

private theorem seed_lens :
    seed[0]!.length = 359 ∧ seed[1]!.length = 322 ∧ seed[2]!.length = 19 ∧
    seed[3]!.length = 26 ∧ seed[4]!.length = 8 ∧ seed[5]!.length = 8 := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hs := h.1.1.1.1.1.1.1.1.1.2
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩

private theorem baseBank_valid_all :
    [false, true].all (fun flip => ((baseBank flip).toList.drop 1).all valid5) = true := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2

private theorem baseBank_sep_all :
    [false, true].all (fun flip =>
      (plain ++ full).all (fun p =>
        ((baseBank flip)[alphabet.idxOf p.1]!).all (fun u =>
          ((baseBank flip)[alphabet.idxOf p.2]!).all (sep5 u)))) = true := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2

private theorem edges_in_range :
    (plain ++ full).all (fun p =>
      p.1 != '*' && p.2 != '*' && alphabet.idxOf p.1 < 18 && alphabet.idxOf p.2 < 18) = true := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2

private theorem full_ne_star_all :
    full.all (fun p =>
      p.1 != '*' && p.2 != '*' &&
      p.1 != 'N' && p.1 != 'A' && p.1 != 'D' &&
      p.2 != 'N' && p.2 != 'A' && p.2 != 'D') = true := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2

private theorem plain_chars_all :
    plain.all (fun p =>
      (p.1 == 'B' || p.1 == 'H' || p.1 == 'V' || p.1 == 'N' || p.1 == 'A' || p.1 == 'D') &&
      (p.2 == 'B' || p.2 == 'H' || p.2 == 'V' || p.2 == 'N' || p.2 == 'A' || p.2 == 'D')) = true := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2

private theorem edges_PQQN_eq : edges "PQ QN" = [('P','Q'), ('Q','N')] := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2

private theorem promoted_parts_all :
    rulesParts promotedRules 'B' = [('B','B'),('H','G'),('V','I'),('G','V'),('I','H')] ∧
    rulesParts promotedRules 'H' = [('H','T'),('T','V')] ∧
    rulesParts promotedRules 'V' = [('V','T'),('T','H')] ∧
    rulesParts promotedRules 'T' = [('T','T'),('I','G'),('G','G'),('I','I'),('G','I')] ∧
    rulesParts promotedRules 'I' = [('I','T'),('T','G')] ∧
    rulesParts promotedRules 'G' = [('G','T'),('T','I')] ∧
    rulesParts promotedRules 'X' = [('X','T'),('I','G'),('G','G'),('*','I')] ∧
    rulesParts promotedRules 'L' = [('L','T'),('I','G'),('G','G')] ∧
    rulesParts promotedRules 'J' = [('J','T'),('*','G')] ∧
    rulesParts promotedRules 'R' = [('R','T'),('*','I')] ∧
    rulesParts promotedRules 'K' = [('K','T'),('*','I')] ∧
    rulesParts promotedRules 'Y' = [('Y','T'),('T','G')] ∧
    rulesParts promotedRules 'Z' = [('Z','T'),('I','G'),('G','G')] ∧
    rulesParts promotedRules 'W' = [('Z','T'),('I','G'),('G','G'),('K','T'),('*','I')] := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hp := h.1.1.2
  exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.1.2, hp.1.1.1.1.1.2, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

private theorem private_parts_all (s r renew : Bool) :
    rulesParts (privateRules s r renew) 'B' = [('B','B'),('H','G'),('V','I'),('D','V'),('A','H')] ∧
    rulesParts (privateRules s r renew) 'H' = [('H','T'),('N','V')] ∧
    rulesParts (privateRules s r renew) 'V' = [('V','T'),('N','H')] ∧
    rulesParts (privateRules s r renew) 'I' = [('I','T'), if s then ('P','G') else ('N','G')] ∧
    rulesParts (privateRules s r renew) 'G' = [('G','T'), if r then ('P','I') else ('N','I')] ∧
    rulesParts (privateRules s r renew) 'T' =
      ('T','T') :: (if s then [('Q','G')] else [('A','G'),('D','G')]) ++
                   (if r then [('Q','I')] else [('A','I'),('D','I')]) ∧
    rulesParts (privateRules s r renew) 'X' =
      ('X','T') :: (if s then [('Q','G')] else [('A','G'),('D','G')]) ++ [('*','I')] ∧
    rulesParts (privateRules s r renew) 'L' =
      ('L','T') :: (if s then [('Q','G')] else [('A','G'),('D','G')]) ∧
    rulesParts (privateRules s r renew) 'R' = [('R','T'),('*','I')] ∧
    rulesParts (privateRules s r renew) 'J' = [('J','T'),('*','G')] ∧
    rulesParts (privateRules s r renew) 'K' = [('K','T'),('*','I')] ∧
    rulesParts (privateRules s r renew) 'Y' = [('Y','T'), if renew then ('P','G') else ('N','G')] ∧
    rulesParts (privateRules s r renew) 'Z' =
      ('Z','T') :: (if renew then [('Q','G')] else [('A','G'),('D','G')]) ∧
    rulesParts (privateRules s r renew) 'W' =
      ('Z','T') :: (if renew then [('Q','G')] else [('A','G'),('D','G')]) ++ [('K','T'),('*','I')] := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true] at h
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.2
    s (by cases s <;> simp)) r (by cases r <;> simp)) renew (by cases renew <;> simp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.1.2, hp.1.1.1.1.1.2, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

private theorem ordinary_parts_all :
    rulesParts ordinary 'B' = [('B','B'),('H','D'),('V','A'),('D','V'),('A','H')] ∧
    rulesParts ordinary 'H' = [('H','N'),('N','V')] ∧
    rulesParts ordinary 'V' = [('V','N'),('N','H')] ∧
    rulesParts ordinary 'N' = [('N','N'),('A','A'),('A','D'),('D','A'),('D','D')] ∧
    rulesParts ordinary 'A' = [('A','N'),('N','D')] ∧
    rulesParts ordinary 'D' = [('D','N'),('N','A')] := by
  have h := staticCheck_true; unfold staticCheckBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have ho := h.2
  exact ⟨ho.1.1.1.1.1, ho.1.1.1.1.2, ho.1.1.1.2, ho.1.1.2, ho.1.2, ho.2⟩

private theorem baseBank_valid (flip : Bool) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < 18) :
    valid5 ((baseBank flip)[i]!) = true := by
  have hall := List.all_eq_true.mp baseBank_valid_all flip (by cases flip <;> simp)
  have hmem : (baseBank flip)[i]! ∈ ((baseBank flip).toList.drop 1) := by
    have hsz : (baseBank flip).size = 18 := by unfold baseBank; dsimp only; rfl
    have hget : (baseBank flip)[i]! = (baseBank flip).toList[i]'(by simp [hsz]; omega) := by
      rw [getElem!_pos _ i (by omega)]; rfl
    rw [hget]
    have hdrop : (baseBank flip).toList[i]'(by simp [hsz]; omega) =
        ((baseBank flip).toList.drop 1)[i - 1]'(by simp [hsz]; omega) := by
      simp only [List.getElem_drop]; congr 1; omega
    rw [hdrop]
    exact List.getElem_mem _
  exact List.all_eq_true.mp hall _ hmem

private theorem baseBank_sep (flip : Bool) {x y : Char} (h : (x, y) ∈ plain ++ full) :
    ((baseBank flip)[alphabet.idxOf x]!).all (fun u =>
      ((baseBank flip)[alphabet.idxOf y]!).all (sep5 u)) = true := by
  have hall := List.all_eq_true.mp baseBank_sep_all flip (by cases flip <;> simp)
  exact List.all_eq_true.mp hall (x, y) h

private theorem map_lift1_eq (l : List N) :
    (l.map atom).map (fun w => extend PUnit (reindex pub1Equiv w)) =
      ((l.map atom).map (reindex pub1Equiv)).map (extend PUnit) := by
  simp only [List.map_map]; rfl

private theorem findIdx_go_ge {α : Type} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ), n ≤ List.findIdx.go p l n
  | [], n => le_refl n
  | a :: l, n => by
    unfold List.findIdx.go
    cases p a
    · exact Nat.le_trans (Nat.le_succ n) (findIdx_go_ge p l (n + 1))
    · exact le_refl n

private theorem mass_lift1 (l : List N) :
    mass ((l.map atom).map (fun w => extend PUnit (reindex pub1Equiv w))) =
      (l.length : ℝ) * (rate^5)⁻¹ := by
  rw [map_lift1_eq, keep_mass, reindex_mass]
  induction l with
  | nil => simp [mass]
  | cons x xs ih =>
    change wt (atom x) + mass (xs.map atom) = _
    rw [ih]; simp [wt, atom, add_mul, add_comm]

private theorem lift1_weight (l : List N) :
    lower (l.length * unit5) ≤
      mass ((l.map atom).map (fun w => extend PUnit (reindex pub1Equiv w))) := by
  rw [map_lift1_eq, keep_mass, reindex_mass]
  exact atom_weight l

private theorem baseFam_sep (flip : Bool) {x y : Char} (h : (x, y) ∈ plain ++ full) :
    cross (baseFam flip x) (baseFam flip y) := by
  have hr := List.all_eq_true.mp edges_in_range (x, y) h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hr
  have hxne : (x == '*') = false := beq_false_of_ne hr.1.1.1
  have hyne : (y == '*') = false := beq_false_of_ne hr.1.1.2
  have hxlt : alphabet.idxOf x < 18 := hr.1.2
  have hylt : alphabet.idxOf y < 18 := hr.2
  simp only [baseFam, hxne, hyne, hxlt, hylt, ↓reduceIte, Bool.false_eq_true]
  rw [map_lift1_eq, map_lift1_eq]
  exact keep_cross (reindex_cross pub1Equiv (atom_cross (baseBank_sep flip h)))

theorem base_realizes (flip : Bool) :
    Nonempty (TreeWitness ⟨1, true, true⟩ (base flip)) := by
  have hlen := seed_lens
  have hbb := vec18_get ([] : List N) seed[0]! seed[if flip then 5 else 4]!
    seed[if flip then 4 else 5]! seed[1]! seed[if flip then 3 else 2]! seed[if flip then 2 else 3]!
    (seed[1]! ++ seed[if flip then 2 else 3]!) seed[1]! (seed[1]! ++ seed[if flip then 3 else 2]!)
    seed[if flip then 2 else 3]! seed[if flip then 2 else 3]! seed[if flip then 3 else 2]!
    seed[1]! (seed[1]! ++ seed[if flip then 2 else 3]!)
    seed[1]! seed[if flip then 3 else 2]! seed[if flip then 2 else 3]!
  refine ⟨{
    J := PUnit
    fin := inferInstance
    nonempty := ⟨PUnit.unit⟩
    fam := baseFam flip
    wpos := le_refl 1
    vsize := by unfold base; dsimp only; exact vec15_size ..
    hvEq := by
      unfold base; dsimp only
      rw [vec15_2, vec15_3, hlen.2.2.2.2.1, hlen.2.2.2.2.2]
    xEq := by unfold base; dsimp only; rw [vec15_7, vec15_8, vec15_10]
    rkEq := by unfold base; dsimp only; rw [vec15_10, vec15_11]
    wEq := by unfold base; dsimp only; rw [vec15_14, vec15_13, vec15_10]
    starEq := by simp [baseFam]
    safe := by
      intro c
      unfold baseFam
      split_ifs with h1 h2
      · simp
      · have hpos : 1 ≤ alphabet.idxOf c := by
          have hcne : c ≠ '*' := by simpa using h1
          rw [alphabet_eq]
          unfold List.idxOf List.findIdx List.findIdx.go
          have h0 : ('*' == c) = false := beq_false_of_ne hcne.symm
          rw [h0]
          exact findIdx_go_ge _ _ 1
        rw [map_lift1_eq]
        exact keep_safe (reindex_safe pub1Equiv (atom_safe (baseBank_valid flip _ hpos h2)))
      · simp
    sepFull := by
      intro a b hab
      simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hab
      rcases hab with h1 | h2
      · exact baseFam_sep flip (List.mem_append_right plain h1)
      · exact cross_symm (baseFam_sep flip (List.mem_append_right plain h2))
    bound := by
      intro ⟨j, hj⟩
      rw [alphabet_eq]
      match j with
      | 0 =>
        unfold base; dsimp only; rw [vec15_0]
        change lower scale ≤ mass (baseFam flip '*')
        simp [baseFam, lower_scale, mass, wt]
      | 1 =>
        unfold base; dsimp only; rw [vec15_1]
        change lower (seed[0]!.length * unit5) ≤ mass (baseFam flip 'B')
        have hidx : alphabet.idxOf 'B' = 1 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('B' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (1 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.1]
        exact lift1_weight seed[0]!
      | 2 =>
        unfold base; dsimp only; rw [vec15_2]
        change lower (seed[4]!.length * unit5) ≤ mass (baseFam flip 'H')
        have hidx : alphabet.idxOf 'H' = 2 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('H' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (2 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.1]
        cases flip
        · exact lift1_weight seed[4]!
        · rw [hlen.2.2.2.2.1, ← hlen.2.2.2.2.2]; exact lift1_weight seed[5]!
      | 3 =>
        unfold base; dsimp only; rw [vec15_3]
        change lower (seed[5]!.length * unit5) ≤ mass (baseFam flip 'V')
        have hidx : alphabet.idxOf 'V' = 3 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('V' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (3 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.1]
        cases flip
        · exact lift1_weight seed[5]!
        · rw [hlen.2.2.2.2.2, ← hlen.2.2.2.2.1]; exact lift1_weight seed[4]!
      | 4 =>
        unfold base; dsimp only; rw [vec15_4]
        change lower (seed[1]!.length * unit5) ≤ mass (baseFam flip 'T')
        have hidx : alphabet.idxOf 'T' = 4 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('T' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (4 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.1]
        exact lift1_weight seed[1]!
      | 5 =>
        unfold base; dsimp only; rw [vec15_5]
        change lower ((seed[if flip then 3 else 2]!).length * unit5) ≤ mass (baseFam flip 'I')
        have hidx : alphabet.idxOf 'I' = 5 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('I' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (5 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.1]
        exact lift1_weight _
      | 6 =>
        unfold base; dsimp only; rw [vec15_6]
        change lower ((seed[if flip then 2 else 3]!).length * unit5) ≤ mass (baseFam flip 'G')
        have hidx : alphabet.idxOf 'G' = 6 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('G' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (6 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.1]
        exact lift1_weight _
      | 7 =>
        unfold base; dsimp only; rw [vec15_7]
        change lower (seed[1]!.length * unit5 + (seed[if flip then 2 else 3]!).length * unit5) ≤
          mass (baseFam flip 'X')
        have hidx : alphabet.idxOf 'X' = 7 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('X' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (7 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.1]
        have heq : seed[1]!.length * unit5 + (seed[if flip then 2 else 3]!).length * unit5 =
            (seed[1]! ++ seed[if flip then 2 else 3]!).length * unit5 := by
          rw [List.length_append, add_mul]
        rw [heq]; exact lift1_weight _
      | 8 =>
        unfold base; dsimp only; rw [vec15_8]
        change lower (seed[1]!.length * unit5) ≤ mass (baseFam flip 'L')
        have hidx : alphabet.idxOf 'L' = 8 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('L' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (8 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.1]
        exact lift1_weight seed[1]!
      | 9 =>
        unfold base; dsimp only; rw [vec15_9]
        change lower (seed[1]!.length * unit5 + (seed[if flip then 3 else 2]!).length * unit5) ≤
          mass (baseFam flip 'J')
        have hidx : alphabet.idxOf 'J' = 9 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('J' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (9 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.2.1]
        have heq : seed[1]!.length * unit5 + (seed[if flip then 3 else 2]!).length * unit5 =
            (seed[1]! ++ seed[if flip then 3 else 2]!).length * unit5 := by
          rw [List.length_append, add_mul]
        rw [heq]; exact lift1_weight _
      | 10 =>
        unfold base; dsimp only; rw [vec15_10]
        change lower ((seed[if flip then 2 else 3]!).length * unit5) ≤ mass (baseFam flip 'R')
        have hidx : alphabet.idxOf 'R' = 10 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('R' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (10 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.2.2.1]
        exact lift1_weight _
      | 11 =>
        unfold base; dsimp only; rw [vec15_11]
        change lower ((seed[if flip then 2 else 3]!).length * unit5) ≤ mass (baseFam flip 'K')
        have hidx : alphabet.idxOf 'K' = 11 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('K' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (11 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.2.2.2.1]
        exact lift1_weight _
      | 12 =>
        unfold base; dsimp only; rw [vec15_12]
        change lower ((seed[if flip then 3 else 2]!).length * unit5) ≤ mass (baseFam flip 'Y')
        have hidx : alphabet.idxOf 'Y' = 12 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('Y' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (12 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.2.2.2.2.1]
        exact lift1_weight _
      | 13 =>
        unfold base; dsimp only; rw [vec15_13]
        change lower (seed[1]!.length * unit5) ≤ mass (baseFam flip 'Z')
        have hidx : alphabet.idxOf 'Z' = 13 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('Z' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (13 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact lift1_weight seed[1]!
      | 14 =>
        unfold base; dsimp only; rw [vec15_14]
        change lower (seed[1]!.length * unit5 + (seed[if flip then 2 else 3]!).length * unit5) ≤
          mass (baseFam flip 'W')
        have hidx : alphabet.idxOf 'W' = 14 := by rw [alphabet_eq]; decide
        simp only [baseFam, hidx, show ('W' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (14 < 18) by omega]
        unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have heq : seed[1]!.length * unit5 + (seed[if flip then 2 else 3]!).length * unit5 =
            (seed[1]! ++ seed[if flip then 2 else 3]!).length * unit5 := by
          rw [List.length_append, add_mul]
        rw [heq]; exact lift1_weight _
    sepPlain := by
      intro _ a b hab
      simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hab
      rcases hab with h1 | h2
      · exact baseFam_sep flip (List.mem_append_left full h1)
      · exact cross_symm (baseFam_sep flip (List.mem_append_left full h2))
    evenN := by
      intro _ x hx
      have hidx : alphabet.idxOf 'N' = 15 := by rw [alphabet_eq]; decide
      simp only [baseFam, hidx, show ('N' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (15 < 18) by omega] at hx
      unfold baseBank at hx; dsimp only at hx; rw [hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      rw [restrict_extend]
      exact even1_mem_evenSet (List.mem_map.mpr ⟨w, hw, rfl⟩)
    oddA := by
      intro _ x hx
      have hidx : alphabet.idxOf 'A' = 16 := by rw [alphabet_eq]; decide
      simp only [baseFam, hidx, show ('A' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (16 < 18) by omega] at hx
      unfold baseBank at hx; dsimp only at hx; rw [hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [restrict_extend]
      apply odd1_mem_oddSet
      refine List.mem_map.mpr ⟨atom u, List.mem_map.mpr ⟨u, ?_, rfl⟩, rfl⟩
      cases flip
      · exact List.mem_append_left _ hu
      · exact List.mem_append_right _ hu
    oddD := by
      intro _ x hx
      have hidx : alphabet.idxOf 'D' = 17 := by rw [alphabet_eq]; decide
      simp only [baseFam, hidx, show ('D' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (17 < 18) by omega] at hx
      unfold baseBank at hx; dsimp only at hx; rw [hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [restrict_extend]
      apply odd1_mem_oddSet
      refine List.mem_map.mpr ⟨atom u, List.mem_map.mpr ⟨u, ?_, rfl⟩, rfl⟩
      cases flip
      · exact List.mem_append_right _ hu
      · exact List.mem_append_left _ hu
    boundN := by
      intro _
      have hidx : alphabet.idxOf 'N' = 15 := by rw [alphabet_eq]; decide
      simp only [baseFam, hidx, show ('N' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (15 < 18) by omega]
      unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rw [mass_lift1, hlen.2.1]; norm_num
    boundAD := by
      intro _
      have hidxA : alphabet.idxOf 'A' = 16 := by rw [alphabet_eq]; decide
      have hidxD : alphabet.idxOf 'D' = 17 := by rw [alphabet_eq]; decide
      simp only [baseFam, hidxA, hidxD, show ('A' == '*') = false by decide,
        show ('D' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (16 < 18) by omega, show (17 < 18) by omega]
      unfold baseBank; dsimp only
      rw [hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      rw [mass_lift1, mass_lift1]
      cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, hlen.2.2.1, hlen.2.2.2.1] <;>
        (norm_num; linarith)
    ordSpine := fun _ => rfl
    ordT := by
      intro _
      have hT : alphabet.idxOf 'T' = 4 := by rw [alphabet_eq]; decide
      have hN : alphabet.idxOf 'N' = 15 := by rw [alphabet_eq]; decide
      simp only [baseFam, hT, hN, show ('T' == '*') = false by decide,
        show ('N' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (4 < 18) by omega, show (15 < 18) by omega]
      unfold baseBank; dsimp only; rw [hbb.2.2.2.1, hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ordI := by
      intro _
      have hI : alphabet.idxOf 'I' = 5 := by rw [alphabet_eq]; decide
      have hA : alphabet.idxOf 'A' = 16 := by rw [alphabet_eq]; decide
      simp only [baseFam, hI, hA, show ('I' == '*') = false by decide,
        show ('A' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (5 < 18) by omega, show (16 < 18) by omega]
      unfold baseBank; dsimp only; rw [hbb.2.2.2.2.1, hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    ordG := by
      intro _
      have hG : alphabet.idxOf 'G' = 6 := by rw [alphabet_eq]; decide
      have hD : alphabet.idxOf 'D' = 17 := by rw [alphabet_eq]; decide
      simp only [baseFam, hG, hD, show ('G' == '*') = false by decide,
        show ('D' == '*') = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (6 < 18) by omega, show (17 < 18) by omega]
      unfold baseBank; dsimp only; rw [hbb.2.2.2.2.2.1, hbb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  }⟩

/-! ### Local law extractions from `local_laws` -/

theorem laws_ordinary : inspect ordinary plain plain = true := by
  have h := local_laws
  simp only [lawsOK, Bool.and_eq_true] at h
  exact h.1.1

theorem laws_promoted : inspect promotedRules full full = true := by
  have h := local_laws
  simp only [lawsOK, Bool.and_eq_true] at h
  exact h.1.2

theorem laws_private (s r renew : Bool) :
    inspect (privateRules s r renew) (full ++ plain ++ edges "PQ QN") full = true := by
  have h := local_laws
  simp only [lawsOK, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 s (by cases s <;> simp) r (by cases r <;> simp) renew (by cases renew <;> simp)

private theorem promoted_B : rulesParts promotedRules 'B' = [('B','B'),('H','G'),('V','I'),('G','V'),('I','H')] := promoted_parts_all.1
private theorem promoted_H : rulesParts promotedRules 'H' = [('H','T'),('T','V')] := promoted_parts_all.2.1
private theorem promoted_V : rulesParts promotedRules 'V' = [('V','T'),('T','H')] := promoted_parts_all.2.2.1
private theorem promoted_T : rulesParts promotedRules 'T' = [('T','T'),('I','G'),('G','G'),('I','I'),('G','I')] := promoted_parts_all.2.2.2.1
private theorem promoted_I : rulesParts promotedRules 'I' = [('I','T'),('T','G')] := promoted_parts_all.2.2.2.2.1
private theorem promoted_G : rulesParts promotedRules 'G' = [('G','T'),('T','I')] := promoted_parts_all.2.2.2.2.2.1
private theorem promoted_X : rulesParts promotedRules 'X' = [('X','T'),('I','G'),('G','G'),('*','I')] := promoted_parts_all.2.2.2.2.2.2.1
private theorem promoted_L : rulesParts promotedRules 'L' = [('L','T'),('I','G'),('G','G')] := promoted_parts_all.2.2.2.2.2.2.2.1
private theorem promoted_J : rulesParts promotedRules 'J' = [('J','T'),('*','G')] := promoted_parts_all.2.2.2.2.2.2.2.2.1
private theorem promoted_R : rulesParts promotedRules 'R' = [('R','T'),('*','I')] := promoted_parts_all.2.2.2.2.2.2.2.2.2.1
private theorem promoted_K : rulesParts promotedRules 'K' = [('K','T'),('*','I')] := promoted_parts_all.2.2.2.2.2.2.2.2.2.2.1
private theorem promoted_Y : rulesParts promotedRules 'Y' = [('Y','T'),('T','G')] := promoted_parts_all.2.2.2.2.2.2.2.2.2.2.2.1
private theorem promoted_Z : rulesParts promotedRules 'Z' = [('Z','T'),('I','G'),('G','G')] := promoted_parts_all.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem promoted_W : rulesParts promotedRules 'W' = [('Z','T'),('I','G'),('G','G'),('K','T'),('*','I')] := promoted_parts_all.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem join_empty_realizes {sh_u sh_v : Shape} {u v : Vec} {pq : PQ}
    (wu : TreeWitness sh_u u) (wv : TreeWitness sh_v v) :
    Nonempty (TreeWitness ⟨sh_u.width + sh_v.width, false, false⟩ (join u v sh_u.width [] pq)) := by
  let bu : Bank (Pub sh_u.width ⊕ wu.J) full := ⟨wu.fam, wu.safe, wu.sepFull⟩
  let bv : Bank (Pub sh_v.width ⊕ wv.J) full := ⟨wv.fam, wv.safe, wv.sepFull⟩
  let e := mixedEquiv sh_u.width sh_v.width wu.J wv.J
  let outFam : Char → Family (Pub (sh_u.width + sh_v.width) ⊕ (wu.J ⊕ wv.J)) := fun c =>
    if c == '*' then [⟨∅, fun _ => 0⟩]
    else (expand bu.fam bv.fam (rulesParts promotedRules c)).map (reindex e)
  have hstar_u : mass (wu.fam '*') = 1 := by rw [wu.starEq]; simp [mass, wt]
  have huB : lower u[1]! ≤ mass (wu.fam 'B') := by have h := wu.bound ⟨1, by omega⟩; rw [alphabet_eq] at h; exact h
  have huH : lower u[2]! ≤ mass (wu.fam 'H') := by have h := wu.bound ⟨2, by omega⟩; rw [alphabet_eq] at h; exact h
  have huV : lower u[3]! ≤ mass (wu.fam 'V') := by have h := wu.bound ⟨3, by omega⟩; rw [alphabet_eq] at h; exact h
  have huT : lower u[4]! ≤ mass (wu.fam 'T') := by have h := wu.bound ⟨4, by omega⟩; rw [alphabet_eq] at h; exact h
  have huI : lower u[5]! ≤ mass (wu.fam 'I') := by have h := wu.bound ⟨5, by omega⟩; rw [alphabet_eq] at h; exact h
  have huG : lower u[6]! ≤ mass (wu.fam 'G') := by have h := wu.bound ⟨6, by omega⟩; rw [alphabet_eq] at h; exact h
  have huX : lower u[7]! ≤ mass (wu.fam 'X') := by have h := wu.bound ⟨7, by omega⟩; rw [alphabet_eq] at h; exact h
  have huL : lower u[8]! ≤ mass (wu.fam 'L') := by have h := wu.bound ⟨8, by omega⟩; rw [alphabet_eq] at h; exact h
  have huJ : lower u[9]! ≤ mass (wu.fam 'J') := by have h := wu.bound ⟨9, by omega⟩; rw [alphabet_eq] at h; exact h
  have huR : lower u[10]! ≤ mass (wu.fam 'R') := by have h := wu.bound ⟨10, by omega⟩; rw [alphabet_eq] at h; exact h
  have huK : lower u[11]! ≤ mass (wu.fam 'K') := by have h := wu.bound ⟨11, by omega⟩; rw [alphabet_eq] at h; exact h
  have huY : lower u[12]! ≤ mass (wu.fam 'Y') := by have h := wu.bound ⟨12, by omega⟩; rw [alphabet_eq] at h; exact h
  have huZ : lower u[13]! ≤ mass (wu.fam 'Z') := by have h := wu.bound ⟨13, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvB : lower v[1]! ≤ mass (wv.fam 'B') := by have h := wv.bound ⟨1, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvH : lower v[2]! ≤ mass (wv.fam 'H') := by have h := wv.bound ⟨2, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvV : lower v[3]! ≤ mass (wv.fam 'V') := by have h := wv.bound ⟨3, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvT : lower v[4]! ≤ mass (wv.fam 'T') := by have h := wv.bound ⟨4, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvI : lower v[5]! ≤ mass (wv.fam 'I') := by have h := wv.bound ⟨5, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvG : lower v[6]! ≤ mass (wv.fam 'G') := by have h := wv.bound ⟨6, by omega⟩; rw [alphabet_eq] at h; exact h
  have hfull_ne_star : ∀ a b, gap full a b = true → a ≠ '*' ∧ b ≠ '*' := by
    intro a b hab
    simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hab
    rcases hab with h1 | h2
    · have := List.all_eq_true.mp full_ne_star_all (a, b) h1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2⟩
    · have := List.all_eq_true.mp full_ne_star_all (b, a) h2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact ⟨this.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1⟩
  refine ⟨{
    J := wu.J ⊕ wv.J
    fin := @instFintypeSum _ _ wu.fin wv.fin
    nonempty := ⟨.inl wu.nonempty.some⟩
    fam := outFam
    wpos := Nat.le_add_right_of_le wu.wpos
    vsize := by unfold join; dsimp only; exact vec15_size ..
    hvEq := by unfold join; dsimp only; rw [vec15_2, vec15_3]
    xEq := by unfold join; dsimp only; rw [vec15_7, vec15_8, vec15_10]
    rkEq := by unfold join; dsimp only; rw [vec15_10, vec15_11]
    wEq := by unfold join; dsimp only; rw [vec15_14, vec15_13, vec15_10]
    starEq := by simp [outFam]
    safe := by
      intro c
      unfold outFam
      split_ifs
      · simp
      · exact reindex_safe e (expand_safe_rules bu bv promotedRules laws_promoted c)
    sepFull := by
      intro a b hab
      obtain ⟨ha, hb⟩ := hfull_ne_star a b hab
      simp only [outFam, beq_false_of_ne ha, beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]
      exact reindex_cross e (expand_rules_gap bu bv promotedRules laws_promoted a b hab)
    bound := by
      intro ⟨j, hj⟩
      rw [alphabet_eq]
      match j with
      | 0 =>
        unfold join; dsimp only; rw [vec15_0]
        change lower scale ≤ mass (outFam '*')
        simp [outFam, lower_scale, mass, wt]
      | 1 =>
        unfold join; dsimp only; rw [vec15_1]
        change lower (mul u[1]! v[1]! + mul u[2]! v[6]! + mul u[3]! v[5]! + mul (u[5]! + u[6]!) v[2]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'B')).map (reindex e))
        rw [promoted_B, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_cons,
            mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero]
        simp only [lower_add]
        have h1 : lower (mul u[1]! v[1]!) ≤ mass (wu.fam 'B') * mass (wv.fam 'B') := mul_step huB hvB
        have h2 : lower (mul u[2]! v[6]!) ≤ mass (wu.fam 'H') * mass (wv.fam 'G') := mul_step huH hvG
        have h3 : lower (mul u[3]! v[5]!) ≤ mass (wu.fam 'V') * mass (wv.fam 'I') := mul_step huV hvI
        have h4 : lower (mul (u[5]! + u[6]!) v[2]!) ≤
            mass (wu.fam 'G') * mass (wv.fam 'V') + mass (wu.fam 'I') * mass (wv.fam 'H') := by
          have hv2V : lower v[2]! ≤ mass (wv.fam 'V') := wv.hvEq ▸ hvV
          have hmul := mul_lower (u[5]! + u[6]!) v[2]!
          rw [lower_add, add_mul] at hmul
          have ha : lower u[5]! * lower v[2]! ≤ mass (wu.fam 'I') * mass (wv.fam 'H') :=
            mul_le_mul huI hvH (lower_pos _) (mass_nonneg _)
          have hb : lower u[6]! * lower v[2]! ≤ mass (wu.fam 'G') * mass (wv.fam 'V') :=
            mul_le_mul huG hv2V (lower_pos _) (mass_nonneg _)
          linarith
        linarith
      | 2 =>
        unfold join; dsimp only; rw [vec15_2]
        change lower (mul u[2]! v[4]! + mul u[4]! v[3]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'H')).map (reindex e))
        rw [promoted_H, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        exact add_le_add (mul_step huH hvT) (mul_step huT hvV)
      | 3 =>
        unfold join; dsimp only; rw [vec15_3]
        change lower (mul u[2]! v[4]! + mul u[4]! v[3]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'V')).map (reindex e))
        rw [promoted_V, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        rw [wu.hvEq, ← wv.hvEq]
        exact add_le_add (mul_step huV hvT) (mul_step huT hvH)
      | 4 =>
        unfold join; dsimp only; rw [vec15_4]
        change lower (mul u[4]! v[4]! + mul (u[5]! + u[6]!) v[6]! + mul (u[5]! + u[6]!) v[5]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'T')).map (reindex e))
        rw [promoted_T, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_cons,
            mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero]
        simp only [lower_add]
        have h1 := mul_step huT hvT
        have h2 : lower (mul (u[5]! + u[6]!) v[6]!) ≤
            mass (wu.fam 'I') * mass (wv.fam 'G') + mass (wu.fam 'G') * mass (wv.fam 'G') := by
          have hm := mul_lower (u[5]! + u[6]!) v[6]!; rw [lower_add, add_mul] at hm
          have ha := mul_le_mul huI hvG (lower_pos _) (mass_nonneg _)
          have hb := mul_le_mul huG hvG (lower_pos _) (mass_nonneg _)
          linarith
        have h3 : lower (mul (u[5]! + u[6]!) v[5]!) ≤
            mass (wu.fam 'I') * mass (wv.fam 'I') + mass (wu.fam 'G') * mass (wv.fam 'I') := by
          have hm := mul_lower (u[5]! + u[6]!) v[5]!; rw [lower_add, add_mul] at hm
          have ha := mul_le_mul huI hvI (lower_pos _) (mass_nonneg _)
          have hb := mul_le_mul huG hvI (lower_pos _) (mass_nonneg _)
          linarith
        linarith
      | 5 =>
        unfold join; dsimp only; rw [vec15_5]
        change lower (mul u[5]! v[4]! + mul u[4]! v[6]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'I')).map (reindex e))
        rw [promoted_I, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        exact add_le_add (mul_step huI hvT) (mul_step huT hvG)
      | 6 =>
        unfold join; dsimp only; rw [vec15_6]
        change lower (mul u[6]! v[4]! + mul u[4]! v[5]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'G')).map (reindex e))
        rw [promoted_G, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        exact add_le_add (mul_step huG hvT) (mul_step huT hvI)
      | 7 =>
        unfold join; dsimp only; rw [vec15_7]
        change lower ((mul u[8]! v[4]! + mul (u[5]! + u[6]!) v[6]!) + (mul u[10]! v[4]! + v[5]!)) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'X')).map (reindex e))
        rw [promoted_X, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_cons,
            mass_expand_cons, mass_expand_nil, add_zero, hstar_u, one_mul]
        simp only [lower_add]
        have hXT : lower (mul u[8]! v[4]!) + lower (mul u[10]! v[4]!) ≤
            mass (wu.fam 'X') * mass (wv.fam 'T') := by
          have hm1 := mul_lower u[8]! v[4]!
          have hm2 := mul_lower u[10]! v[4]!
          have hsum : lower u[8]! + lower u[10]! ≤ mass (wu.fam 'X') := by
            rw [← lower_add, ← wu.xEq]; exact huX
          have hmul := mul_le_mul hsum hvT (lower_pos _) (mass_nonneg _)
          linarith
        have hIG : lower (mul (u[5]! + u[6]!) v[6]!) ≤
            mass (wu.fam 'I') * mass (wv.fam 'G') + mass (wu.fam 'G') * mass (wv.fam 'G') := by
          have hm := mul_lower (u[5]! + u[6]!) v[6]!; rw [lower_add, add_mul] at hm
          have ha := mul_le_mul huI hvG (lower_pos _) (mass_nonneg _)
          have hb := mul_le_mul huG hvG (lower_pos _) (mass_nonneg _)
          linarith
        linarith
      | 8 =>
        unfold join; dsimp only; rw [vec15_8]
        change lower (mul u[8]! v[4]! + mul (u[5]! + u[6]!) v[6]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'L')).map (reindex e))
        rw [promoted_L, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_cons,
            mass_expand_nil, add_zero, lower_add]
        have h1 := mul_step huL hvT
        have h2 : lower (mul (u[5]! + u[6]!) v[6]!) ≤
            mass (wu.fam 'I') * mass (wv.fam 'G') + mass (wu.fam 'G') * mass (wv.fam 'G') := by
          have hm := mul_lower (u[5]! + u[6]!) v[6]!; rw [lower_add, add_mul] at hm
          have ha := mul_le_mul huI hvG (lower_pos _) (mass_nonneg _)
          have hb := mul_le_mul huG hvG (lower_pos _) (mass_nonneg _)
          linarith
        linarith
      | 9 =>
        unfold join; dsimp only; rw [vec15_9]
        change lower (mul u[9]! v[4]! + v[6]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'J')).map (reindex e))
        rw [promoted_J, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero,
            hstar_u, one_mul, lower_add]
        exact add_le_add (mul_step huJ hvT) hvG
      | 10 =>
        unfold join; dsimp only; rw [vec15_10]
        change lower (mul u[10]! v[4]! + v[5]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'R')).map (reindex e))
        rw [promoted_R, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero,
            hstar_u, one_mul, lower_add]
        exact add_le_add (mul_step huR hvT) hvI
      | 11 =>
        unfold join; dsimp only; rw [vec15_11]
        change lower (mul u[10]! v[4]! + v[5]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'K')).map (reindex e))
        rw [promoted_K, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero,
            hstar_u, one_mul, lower_add, wu.rkEq]
        exact add_le_add (mul_step huK hvT) hvI
      | 12 =>
        unfold join; dsimp only; rw [vec15_12]
        simp only [List.isEmpty_nil, ↓reduceIte, List.head?_nil,
          show (none == some 1) = false by decide, Bool.false_eq_true, ite_self]
        change lower (mul u[12]! v[4]! + mul u[4]! v[6]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'Y')).map (reindex e))
        rw [promoted_Y, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        exact add_le_add (mul_step huY hvT) (mul_step huT hvG)
      | 13 =>
        unfold join; dsimp only; rw [vec15_13]
        simp only [List.isEmpty_nil, ↓reduceIte, List.head?_nil,
          show (none == some 1) = false by decide, Bool.false_eq_true, ite_self]
        change lower (mul u[13]! v[4]! + mul (u[5]! + u[6]!) v[6]!) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'Z')).map (reindex e))
        rw [promoted_Z, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_cons,
            mass_expand_nil, add_zero, lower_add]
        have h1 := mul_step huZ hvT
        have h2 : lower (mul (u[5]! + u[6]!) v[6]!) ≤
            mass (wu.fam 'I') * mass (wv.fam 'G') + mass (wu.fam 'G') * mass (wv.fam 'G') := by
          have hm := mul_lower (u[5]! + u[6]!) v[6]!; rw [lower_add, add_mul] at hm
          have ha := mul_le_mul huI hvG (lower_pos _) (mass_nonneg _)
          have hb := mul_le_mul huG hvG (lower_pos _) (mass_nonneg _)
          linarith
        linarith
      | 14 =>
        unfold join; dsimp only; rw [vec15_14]
        simp only [List.isEmpty_nil, ↓reduceIte, List.head?_nil,
          show (none == some 1) = false by decide, Bool.false_eq_true, ite_self]
        change lower ((mul u[13]! v[4]! + mul (u[5]! + u[6]!) v[6]!) + (mul u[10]! v[4]! + v[5]!)) ≤
          mass ((expand bu.fam bv.fam (rulesParts promotedRules 'W')).map (reindex e))
        rw [promoted_W, reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_cons,
            mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, hstar_u, one_mul]
        simp only [lower_add]
        have h1 := mul_step huZ hvT
        have h2 : lower (mul (u[5]! + u[6]!) v[6]!) ≤
            mass (wu.fam 'I') * mass (wv.fam 'G') + mass (wu.fam 'G') * mass (wv.fam 'G') := by
          have hm := mul_lower (u[5]! + u[6]!) v[6]!; rw [lower_add, add_mul] at hm
          have ha := mul_le_mul huI hvG (lower_pos _) (mass_nonneg _)
          have hb := mul_le_mul huG hvG (lower_pos _) (mass_nonneg _)
          linarith
        have h3 : lower (mul u[10]! v[4]!) ≤ mass (wu.fam 'K') * mass (wv.fam 'T') := by
          rw [wu.rkEq]; exact mul_step huK hvT
        linarith
    sepPlain := by simp
    evenN := by simp
    oddA := by simp
    oddD := by simp
    boundN := by simp
    boundAD := by simp
    ordSpine := by simp
    ordT := by simp
    ordI := by simp
    ordG := by simp
  }⟩

def castPQEntry {a b : ℕ} {p q : N} (h : a = b) (e : PQEntry a p q) : PQEntry b p q := h ▸ e

structure LeftAttached (sh : Shape) (u : Vec) (pq : PQ) (usePrior : Bool)
    (wu : TreeWitness sh u) where
  J : Type
  fin : Fintype J
  nonempty : Nonempty J
  fam : Char → Family (Pub sh.width ⊕ J)
  starMass : mass (fam '*') = 1
  safe : ∀ c, (fam c).Pairwise apart
  sepAll : ∀ a b, gap (full ++ plain ++ edges "PQ QN") a b = true → cross (fam a) (fam b)
  massEq : ∀ c, c ≠ 'P' → c ≠ 'Q' → mass (fam c) = mass (wu.fam c)
  boundP : usePrior = true → lower pq[sh.width - 1]!.1 ≤ mass (fam 'P')
  boundQ : usePrior = true → lower pq[sh.width - 1]!.2 ≤ mass (fam 'Q')
  evenN : ∀ x ∈ fam 'N', EvenSet sh.width (restrict x)
  oddA : ∀ x ∈ fam 'A', OddSet sh.width (restrict x)
  oddD : ∀ x ∈ fam 'D', OddSet sh.width (restrict x)
  ordT : sh.ordinary = true → fam 'T' = fam 'N'
  ordI : sh.ordinary = true → fam 'I' = fam 'A'
  ordG : sh.ordinary = true → fam 'G' = fam 'D'

private theorem edges_ne_PQ {a b : Char} (h : (a, b) ∈ plain ++ full) :
    a ≠ 'P' ∧ a ≠ 'Q' ∧ b ≠ 'P' ∧ b ≠ 'Q' := by
  have hr := List.all_eq_true.mp edges_in_range (a, b) h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hr
  have hP : alphabet.idxOf 'P' = 18 := by rw [alphabet_eq]; decide
  have hQ : alphabet.idxOf 'Q' = 19 := by rw [alphabet_eq]; decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> omega

private theorem gap_split3 {a b : Char} (h : gap (full ++ plain ++ edges "PQ QN") a b = true) :
    gap full a b = true ∨ gap plain a b = true ∨ (a = 'P' ∧ b = 'Q') ∨ (a = 'Q' ∧ b = 'P') ∨
      (a = 'Q' ∧ b = 'N') ∨ (a = 'N' ∧ b = 'Q') := by
  rw [edges_PQQN_eq] at h
  simp only [gap, Bool.or_eq_true, List.contains_iff_mem, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (((h1 | h2) | (h3 | h4)) | ((h5 | h6) | (h7 | h8)))
  · exact Or.inl (by simp [gap, h1])
  · exact Or.inr (Or.inl (by simp [gap, h2]))
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inl (by simp [gap, h5])
  · exact Or.inr (Or.inl (by simp [gap, h6]))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h7.2, h7.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h8.2, h8.1⟩))))

theorem attach_left {sh : Shape} {u : Vec} {pq : PQ} {usePrior : Bool}
    (wu : TreeWitness sh u) (hpq : PQRealizes pq) (hspine : sh.spine = true)
    (hprior : usePrior = true → sh.width ≤ 11) :
    Nonempty (LeftAttached sh u pq usePrior wu) := by
  cases usePrior with
  | false =>
    let fam : Char → Family (Pub sh.width ⊕ wu.J) := fun c =>
      if c == 'P' || c == 'Q' then [] else wu.fam c
    have hnotPQ : ∀ c, c ≠ 'P' → c ≠ 'Q' → fam c = wu.fam c := by
      intro c h1 h2; simp [fam, h1, h2]
    refine ⟨{
      J := wu.J
      fin := wu.fin
      nonempty := wu.nonempty
      fam := fam
      starMass := by rw [hnotPQ '*' (by decide) (by decide), wu.starEq]; simp [mass, wt]
      safe := by
        intro c; unfold fam; split_ifs
        · simp
        · exact wu.safe c
      sepAll := by
        intro a b hab
        rcases gap_split3 hab with hf | hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hf
          have hne : a ≠ 'P' ∧ a ≠ 'Q' ∧ b ≠ 'P' ∧ b ≠ 'Q' := by
            rcases hf with h1 | h2
            · exact edges_ne_PQ (List.mem_append_right plain h1)
            · have := edges_ne_PQ (List.mem_append_right plain h2); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
          rw [hnotPQ a hne.1 hne.2.1, hnotPQ b hne.2.2.1 hne.2.2.2]
          exact wu.sepFull a b (by simp [gap, hf])
        · simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hp
          have hne : a ≠ 'P' ∧ a ≠ 'Q' ∧ b ≠ 'P' ∧ b ≠ 'Q' := by
            rcases hp with h1 | h2
            · exact edges_ne_PQ (List.mem_append_left full h1)
            · have := edges_ne_PQ (List.mem_append_left full h2); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
          rw [hnotPQ a hne.1 hne.2.1, hnotPQ b hne.2.2.1 hne.2.2.2]
          exact wu.sepPlain hspine a b (by simp [gap, hp])
        · simp [fam, cross]
        · simp [fam, cross]
        · simp [fam, cross]
        · simp [fam, cross]
      massEq := fun c h1 h2 => by rw [hnotPQ c h1 h2]
      boundP := by simp
      boundQ := by simp
      evenN := by rw [hnotPQ 'N' (by decide) (by decide)]; exact wu.evenN hspine
      oddA := by rw [hnotPQ 'A' (by decide) (by decide)]; exact wu.oddA hspine
      oddD := by rw [hnotPQ 'D' (by decide) (by decide)]; exact wu.oddD hspine
      ordT := fun ho => by rw [hnotPQ 'T' (by decide) (by decide), hnotPQ 'N' (by decide) (by decide)]; exact wu.ordT ho
      ordI := fun ho => by rw [hnotPQ 'I' (by decide) (by decide), hnotPQ 'A' (by decide) (by decide)]; exact wu.ordI ho
      ordG := fun ho => by rw [hnotPQ 'G' (by decide) (by decide), hnotPQ 'D' (by decide) (by decide)]; exact wu.ordG ho
    }⟩
  | true =>
    have hw11 : sh.width ≤ 11 := hprior rfl
    have hw1 : 1 ≤ sh.width := wu.wpos
    have hlt11 : sh.width - 1 < 11 := by omega
    have hEqW : (sh.width - 1) + 1 = sh.width := by omega
    obtain ⟨e0⟩ := hpq.2 ⟨sh.width - 1, hlt11⟩
    let e := castPQEntry hEqW e0
    have hQN_restr : cross (e.Q.map restrict) ((wu.fam 'N').map restrict) := by
      intro x hx y hy
      obtain ⟨qx, hqx, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ny, hny, rfl⟩ := List.mem_map.mp hy
      exact e.sepEven qx hqx (restrict ny) (wu.evenN hspine ny hny)
    have hatt := attach e.P e.Q (wu.fam 'N') e.safe (wu.safe 'N') hQN_restr
    let assoc := Equiv.sumAssoc (Pub sh.width) wu.J e.J
    let fam : Char → Family (Pub sh.width ⊕ (wu.J ⊕ e.J)) := fun c =>
      if c == 'P' then (e.P.map (move wu.J)).map (reindex assoc)
      else if c == 'Q' then (e.Q.map (move wu.J)).map (reindex assoc)
      else ((wu.fam c).map (extend e.J)).map (reindex assoc)
    have hnotPQ : ∀ c, c ≠ 'P' → c ≠ 'Q' →
        fam c = ((wu.fam c).map (extend e.J)).map (reindex assoc) := by
      intro c h1 h2; simp [fam, h1, h2]
    have hP_eq : fam 'P' = (e.P.map (move wu.J)).map (reindex assoc) := by simp [fam]
    have hQ_eq : fam 'Q' = (e.Q.map (move wu.J)).map (reindex assoc) := by simp [fam]
    have hPQ_pw := List.pairwise_append.mp hatt.1
    refine ⟨{
      J := wu.J ⊕ e.J
      fin := @instFintypeSum _ _ wu.fin e.fin
      nonempty := ⟨.inl wu.nonempty.some⟩
      fam := fam
      starMass := by
        rw [hnotPQ '*' (by decide) (by decide), reindex_mass, keep_mass, wu.starEq]; simp [mass, wt]
      safe := by
        intro c
        unfold fam
        split_ifs
        · exact reindex_safe assoc hPQ_pw.1
        · exact reindex_safe assoc hPQ_pw.2.1
        · exact reindex_safe assoc (keep_safe (wu.safe c))
      sepAll := by
        intro a b hab
        rcases gap_split3 hab with hf | hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hf
          have hne : a ≠ 'P' ∧ a ≠ 'Q' ∧ b ≠ 'P' ∧ b ≠ 'Q' := by
            rcases hf with h1 | h2
            · exact edges_ne_PQ (List.mem_append_right plain h1)
            · have := edges_ne_PQ (List.mem_append_right plain h2); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
          rw [hnotPQ a hne.1 hne.2.1, hnotPQ b hne.2.2.1 hne.2.2.2]
          exact reindex_cross assoc (keep_cross (wu.sepFull a b (by simp [gap, hf])))
        · simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hp
          have hne : a ≠ 'P' ∧ a ≠ 'Q' ∧ b ≠ 'P' ∧ b ≠ 'Q' := by
            rcases hp with h1 | h2
            · exact edges_ne_PQ (List.mem_append_left full h1)
            · have := edges_ne_PQ (List.mem_append_left full h2); exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
          rw [hnotPQ a hne.1 hne.2.1, hnotPQ b hne.2.2.1 hne.2.2.2]
          exact reindex_cross assoc (keep_cross (wu.sepPlain hspine a b (by simp [gap, hp])))
        · rw [hP_eq, hQ_eq]; exact reindex_cross assoc hPQ_pw.2.2
        · rw [hQ_eq, hP_eq]; exact cross_symm (reindex_cross assoc hPQ_pw.2.2)
        · rw [hQ_eq, hnotPQ 'N' (by decide) (by decide)]; exact reindex_cross assoc hatt.2.2.1
        · rw [hnotPQ 'N' (by decide) (by decide), hQ_eq]; exact cross_symm (reindex_cross assoc hatt.2.2.1)
      massEq := fun c h1 h2 => by rw [hnotPQ c h1 h2, reindex_mass, keep_mass]
      boundP := fun _ => by rw [hP_eq, reindex_mass, move_mass]; exact e.boundP
      boundQ := fun _ => by rw [hQ_eq, reindex_mass, move_mass]; exact e.boundQ
      evenN := by
        rw [hnotPQ 'N' (by decide) (by decide)]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        rw [restrict_sumAssoc_extend]
        exact wu.evenN hspine z hz
      oddA := by
        rw [hnotPQ 'A' (by decide) (by decide)]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        rw [restrict_sumAssoc_extend]
        exact wu.oddA hspine z hz
      oddD := by
        rw [hnotPQ 'D' (by decide) (by decide)]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        rw [restrict_sumAssoc_extend]
        exact wu.oddD hspine z hz
      ordT := fun ho => by
        rw [hnotPQ 'T' (by decide) (by decide), hnotPQ 'N' (by decide) (by decide), wu.ordT ho]
      ordI := fun ho => by
        rw [hnotPQ 'I' (by decide) (by decide), hnotPQ 'A' (by decide) (by decide), wu.ordI ho]
      ordG := fun ho => by
        rw [hnotPQ 'G' (by decide) (by decide), hnotPQ 'D' (by decide) (by decide), wu.ordG ho]
    }⟩

private theorem gap_plain_to_all {a b : Char} (h : gap plain a b = true) :
    gap (full ++ plain ++ edges "PQ QN") a b = true := by
  simp only [gap, Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl (Or.inl (Or.inr h1))
  · exact Or.inr (Or.inl (Or.inr h2))

theorem join_bits_realizes {sh_u sh_v : Shape} {u v : Vec} {pq : PQ} {s r : N}
    (wu : TreeWitness sh_u u) (wv : TreeWitness sh_v v) (hpq : PQRealizes pq)
    (hspine : sh_u.spine = true)
    (hprior : (s == 1 || r == 1) = true → sh_u.width ≤ 11) :
    Nonempty (TreeWitness
      ⟨sh_u.width + sh_v.width, sh_v.ordinary,
        !(s == 1 || r == 1) && sh_u.ordinary && sh_v.ordinary⟩
      (join u v sh_u.width [s, r] pq)) := by
  let sb : Bool := (s == 1)
  let rb : Bool := (r == 1)
  let usePrior : Bool := (sb || rb)
  let renew : Bool := (decide (sh_u.width > 5) && sb)
  let outOrd : Bool := (!usePrior && sh_u.ordinary && sh_v.ordinary)
  obtain ⟨la⟩ := attach_left (usePrior := usePrior) wu hpq hspine hprior
  let rules := privateRules sb rb renew
  let bL : Bank (Pub sh_u.width ⊕ la.J) (full ++ plain ++ edges "PQ QN") :=
    ⟨la.fam, la.safe, la.sepAll⟩
  let bR : Bank (Pub sh_v.width ⊕ wv.J) full := ⟨wv.fam, wv.safe, wv.sepFull⟩
  let e := mixedEquiv sh_u.width sh_v.width la.J wv.J
  let outFam : Char → Family (Pub (sh_u.width + sh_v.width) ⊕ (la.J ⊕ wv.J)) := fun c =>
    if c == '*' then [⟨∅, fun _ => 0⟩]
    else if c == 'N' then
      if outOrd then (expand bL.fam bR.fam (rulesParts rules 'T')).map (reindex e)
      else if sh_v.ordinary then (expand bL.fam bR.fam (rulesParts ordinary 'N')).map (reindex e)
      else []
    else if c == 'A' then
      if outOrd then (expand bL.fam bR.fam (rulesParts rules 'I')).map (reindex e)
      else if sh_v.ordinary then (expand bL.fam bR.fam (rulesParts ordinary 'A')).map (reindex e)
      else []
    else if c == 'D' then
      if outOrd then (expand bL.fam bR.fam (rulesParts rules 'G')).map (reindex e)
      else if sh_v.ordinary then (expand bL.fam bR.fam (rulesParts ordinary 'D')).map (reindex e)
      else []
    else (expand bL.fam bR.fam (rulesParts rules c)).map (reindex e)
  have hout_other : ∀ c, c ≠ '*' → c ≠ 'N' → c ≠ 'A' → c ≠ 'D' →
      outFam c = (expand bL.fam bR.fam (rulesParts rules c)).map (reindex e) := by
    intro c h1 h2 h3 h4; simp [outFam, h1, h2, h3, h4]
  have hL_mass : ∀ c, c ≠ 'P' → c ≠ 'Q' → mass (la.fam c) = mass (wu.fam c) := la.massEq
  have huB : lower u[1]! ≤ mass (la.fam 'B') := by
    rw [hL_mass 'B' (by decide) (by decide)]; have h := wu.bound ⟨1, by omega⟩; rw [alphabet_eq] at h; exact h
  have huH : lower u[2]! ≤ mass (la.fam 'H') := by
    rw [hL_mass 'H' (by decide) (by decide)]; have h := wu.bound ⟨2, by omega⟩; rw [alphabet_eq] at h; exact h
  have huV : lower u[3]! ≤ mass (la.fam 'V') := by
    rw [hL_mass 'V' (by decide) (by decide)]; have h := wu.bound ⟨3, by omega⟩; rw [alphabet_eq] at h; exact h
  have huT : lower u[4]! ≤ mass (la.fam 'T') := by
    rw [hL_mass 'T' (by decide) (by decide)]; have h := wu.bound ⟨4, by omega⟩; rw [alphabet_eq] at h; exact h
  have huI : lower u[5]! ≤ mass (la.fam 'I') := by
    rw [hL_mass 'I' (by decide) (by decide)]; have h := wu.bound ⟨5, by omega⟩; rw [alphabet_eq] at h; exact h
  have huG : lower u[6]! ≤ mass (la.fam 'G') := by
    rw [hL_mass 'G' (by decide) (by decide)]; have h := wu.bound ⟨6, by omega⟩; rw [alphabet_eq] at h; exact h
  have huX : lower u[7]! ≤ mass (la.fam 'X') := by
    rw [hL_mass 'X' (by decide) (by decide)]; have h := wu.bound ⟨7, by omega⟩; rw [alphabet_eq] at h; exact h
  have huL : lower u[8]! ≤ mass (la.fam 'L') := by
    rw [hL_mass 'L' (by decide) (by decide)]; have h := wu.bound ⟨8, by omega⟩; rw [alphabet_eq] at h; exact h
  have huJ : lower u[9]! ≤ mass (la.fam 'J') := by
    rw [hL_mass 'J' (by decide) (by decide)]; have h := wu.bound ⟨9, by omega⟩; rw [alphabet_eq] at h; exact h
  have huR : lower u[10]! ≤ mass (la.fam 'R') := by
    rw [hL_mass 'R' (by decide) (by decide)]; have h := wu.bound ⟨10, by omega⟩; rw [alphabet_eq] at h; exact h
  have huK : lower u[11]! ≤ mass (la.fam 'K') := by
    rw [hL_mass 'K' (by decide) (by decide)]; have h := wu.bound ⟨11, by omega⟩; rw [alphabet_eq] at h; exact h
  have huY : lower u[12]! ≤ mass (la.fam 'Y') := by
    rw [hL_mass 'Y' (by decide) (by decide)]; have h := wu.bound ⟨12, by omega⟩; rw [alphabet_eq] at h; exact h
  have huZ : lower u[13]! ≤ mass (la.fam 'Z') := by
    rw [hL_mass 'Z' (by decide) (by decide)]; have h := wu.bound ⟨13, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvB : lower v[1]! ≤ mass (wv.fam 'B') := by have h := wv.bound ⟨1, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvH : lower v[2]! ≤ mass (wv.fam 'H') := by have h := wv.bound ⟨2, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvV : lower v[3]! ≤ mass (wv.fam 'V') := by have h := wv.bound ⟨3, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvT : lower v[4]! ≤ mass (wv.fam 'T') := by have h := wv.bound ⟨4, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvI : lower v[5]! ≤ mass (wv.fam 'I') := by have h := wv.bound ⟨5, by omega⟩; rw [alphabet_eq] at h; exact h
  have hvG : lower v[6]! ≤ mass (wv.fam 'G') := by have h := wv.bound ⟨6, by omega⟩; rw [alphabet_eq] at h; exact h
  have haN : lower (parity sh_u.width).1 ≤ mass (la.fam 'N') := by
    rw [hL_mass 'N' (by decide) (by decide)]
    exact (parity_fst_le sh_u.width).trans (wu.boundN hspine)
  have hbAD : lower (parity sh_u.width).2 ≤ mass (la.fam 'A') + mass (la.fam 'D') := by
    rw [hL_mass 'A' (by decide) (by decide), hL_mass 'D' (by decide) (by decide)]
    exact (parity_snd_le sh_u.width).trans (wu.boundAD hspine)
  have hfst : ∀ (flag : Bool), (flag = true → usePrior = true) →
      lower (if flag then pq[sh_u.width - 1]! else parity sh_u.width).1 ≤
        mass (la.fam (if flag then 'P' else 'N')) := by
    intro flag hfl
    cases flag
    · simpa using haN
    · simpa using la.boundP (hfl rfl)
  have hsnd_mul : ∀ (flag : Bool), (flag = true → usePrior = true) →
      ∀ (x : N) (c : Char), lower x ≤ mass (wv.fam c) →
      lower (mul (if flag then pq[sh_u.width - 1]! else parity sh_u.width).2 x) ≤
        mass (expand bL.fam bR.fam (if flag then [('Q', c)] else [('A', c), ('D', c)])) := by
    intro flag hfl x c hx
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte, mass_expand_cons, mass_expand_nil, add_zero]
      have hm := mul_lower (parity sh_u.width).2 x
      have hmul : lower (parity sh_u.width).2 * lower x ≤
          (mass (la.fam 'A') + mass (la.fam 'D')) * mass (wv.fam c) :=
        mul_le_mul hbAD hx (lower_pos _) (add_nonneg (mass_nonneg _) (mass_nonneg _))
      linarith
    · simp only [↓reduceIte, mass_expand_cons, mass_expand_nil, add_zero]
      exact mul_step (la.boundQ (hfl rfl)) hx
  have hpr := private_parts_all sb rb renew
  have ho_parts := ordinary_parts_all
  have hfull_ok : ∀ a b, gap full a b = true →
      (a ≠ '*' ∧ a ≠ 'N' ∧ a ≠ 'A' ∧ a ≠ 'D') ∧ (b ≠ '*' ∧ b ≠ 'N' ∧ b ≠ 'A' ∧ b ≠ 'D') := by
    intro a b hab
    simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hab
    rcases hab with h1 | h2
    · have := List.all_eq_true.mp full_ne_star_all (a, b) h1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact ⟨⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2⟩,
             ⟨this.1.1.1.1.1.1.2, this.1.1.2, this.1.2, this.2⟩⟩
    · have := List.all_eq_true.mp full_ne_star_all (b, a) h2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact ⟨⟨this.1.1.1.1.1.1.2, this.1.1.2, this.1.2, this.2⟩,
             ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2⟩⟩
  have hhead_sr : ([s, r].head? == some 1) = sb := by simp [sb]
  have hget1_sr : ([s, r][1]? == some 1) = rb := by simp [rb]
  have hpair_yz : (if sh_u.width > 5 then
        (if sb then pq[sh_u.width - 1]! else parity sh_u.width)
      else parity sh_u.width) =
      (if renew then pq[sh_u.width - 1]! else parity sh_u.width) := by
    unfold renew; cases sb <;> by_cases h5 : sh_u.width > 5 <;> simp [h5]
  -- Helper when sh_v.ordinary = true: bL, bR are valid plain banks and outFam agrees with ordinary
  have hord_equiv : sh_v.ordinary = true →
      ∀ c, (c = 'B' ∨ c = 'H' ∨ c = 'V' ∨ c = 'N' ∨ c = 'A' ∨ c = 'D') →
      (∀ z, z ∈ outFam c ↔ z ∈ (expand bL.fam bR.fam (rulesParts ordinary c)).map (reindex e)) ∧
      mass (outFam c) = mass ((expand bL.fam bR.fam (rulesParts ordinary c)).map (reindex e)) := by
    intro hvOrd c hc
    have hvT := wv.ordT hvOrd
    have hvI := wv.ordI hvOrd
    have hvG := wv.ordG hvOrd
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hout_other 'B' (by decide) (by decide) (by decide) (by decide), hpr.1, ho_parts.1]
      have heq : expand bL.fam bR.fam [('B','B'),('H','G'),('V','I'),('D','V'),('A','H')] =
          expand bL.fam bR.fam [('B','B'),('H','D'),('V','A'),('D','V'),('A','H')] := by
        simp [expand, bR, hvG, hvI]
      rw [heq]; exact ⟨fun _ => Iff.rfl, rfl⟩
    · rw [hout_other 'H' (by decide) (by decide) (by decide) (by decide), hpr.2.1, ho_parts.2.1]
      have heq : expand bL.fam bR.fam [('H','T'),('N','V')] =
          expand bL.fam bR.fam [('H','N'),('N','V')] := by simp [expand, bR, hvT]
      rw [heq]; exact ⟨fun _ => Iff.rfl, rfl⟩
    · rw [hout_other 'V' (by decide) (by decide) (by decide) (by decide), hpr.2.2.1, ho_parts.2.2.1]
      have heq : expand bL.fam bR.fam [('V','T'),('N','H')] =
          expand bL.fam bR.fam [('V','N'),('N','H')] := by simp [expand, bR, hvT]
      rw [heq]; exact ⟨fun _ => Iff.rfl, rfl⟩
    · simp only [outFam, show ('N' == '*') = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hoo : outOrd = true
      · simp only [hoo, ↓reduceIte]
        have hup : usePrior = false := by
          unfold outOrd at hoo; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hoo; exact hoo.1.1
        have huOrd : sh_u.ordinary = true := by
          unfold outOrd at hoo; simp only [Bool.and_eq_true] at hoo; exact hoo.1.2
        have hsb : sb = false := by unfold usePrior at hup; simp only [Bool.or_eq_false_iff] at hup; exact hup.1
        have hrb : rb = false := by unfold usePrior at hup; simp only [Bool.or_eq_false_iff] at hup; exact hup.2
        have hT : rulesParts rules 'T' = [('T','T'),('A','G'),('D','G'),('A','I'),('D','I')] := by
          have h := hpr.2.2.2.2.2.1
          change rulesParts (privateRules sb rb renew) 'T' = _
          rw [h, hsb, hrb]; rfl
        rw [hT, ho_parts.2.2.2.1]
        have huT' := la.ordT huOrd
        constructor
        · intro z
          simp only [List.mem_map, mem_expand_iff, List.mem_cons, List.not_mem_nil, or_false, bL, bR]
          constructor
          · rintro ⟨p, ⟨r, hr, x, hx, y, hy, rfl⟩, rfl⟩
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · exact ⟨pair x y, ⟨('N','N'), by simp, x, huT' ▸ hx, y, hvT ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('A','D'), by simp, x, hx, y, hvG ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('D','D'), by simp, x, hx, y, hvG ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('A','A'), by simp, x, hx, y, hvI ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('D','A'), by simp, x, hx, y, hvI ▸ hy, rfl⟩, rfl⟩
          · rintro ⟨p, ⟨r, hr, x, hx, y, hy, rfl⟩, rfl⟩
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · exact ⟨pair x y, ⟨('T','T'), by simp, x, huT'.symm ▸ hx, y, hvT.symm ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('A','I'), by simp, x, hx, y, hvI.symm ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('A','G'), by simp, x, hx, y, hvG.symm ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('D','I'), by simp, x, hx, y, hvI.symm ▸ hy, rfl⟩, rfl⟩
            · exact ⟨pair x y, ⟨('D','G'), by simp, x, hx, y, hvG.symm ▸ hy, rfl⟩, rfl⟩
        · simp only [reindex_mass, mass_expand_cons, mass_expand_nil, add_zero, bL, bR, huT', hvT, hvI, hvG]
          ring
      · simp only [hoo, hvOrd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => trivial, trivial⟩
    · simp only [outFam, show ('A' == '*') = false by decide, show ('A' == 'N') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hoo : outOrd = true
      · simp only [hoo, ↓reduceIte]
        have hup : usePrior = false := by
          unfold outOrd at hoo; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hoo; exact hoo.1.1
        have huOrd : sh_u.ordinary = true := by
          unfold outOrd at hoo; simp only [Bool.and_eq_true] at hoo; exact hoo.1.2
        have hsb : sb = false := by unfold usePrior at hup; simp only [Bool.or_eq_false_iff] at hup; exact hup.1
        have hI : rulesParts rules 'I' = [('I','T'),('N','G')] := by
          have h := hpr.2.2.2.1
          change rulesParts (privateRules sb rb renew) 'I' = _
          rw [h, hsb]; rfl
        rw [hI, ho_parts.2.2.2.2.1]
        have heq : expand bL.fam bR.fam [('I','T'),('N','G')] =
            expand bL.fam bR.fam [('A','N'),('N','D')] := by
          simp [expand, bL, bR, la.ordI huOrd, hvT, hvG]
        rw [heq]; exact ⟨fun _ => Iff.rfl, rfl⟩
      · simp only [hoo, hvOrd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => trivial, trivial⟩
    · simp only [outFam, show ('D' == '*') = false by decide, show ('D' == 'N') = false by decide,
        show ('D' == 'A') = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hoo : outOrd = true
      · simp only [hoo, ↓reduceIte]
        have hup : usePrior = false := by
          unfold outOrd at hoo; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hoo; exact hoo.1.1
        have huOrd : sh_u.ordinary = true := by
          unfold outOrd at hoo; simp only [Bool.and_eq_true] at hoo; exact hoo.1.2
        have hrb : rb = false := by unfold usePrior at hup; simp only [Bool.or_eq_false_iff] at hup; exact hup.2
        have hG : rulesParts rules 'G' = [('G','T'),('N','I')] := by
          have h := hpr.2.2.2.2.1
          change rulesParts (privateRules sb rb renew) 'G' = _
          rw [h, hrb]; rfl
        rw [hG, ho_parts.2.2.2.2.2]
        have heq : expand bL.fam bR.fam [('G','T'),('N','I')] =
            expand bL.fam bR.fam [('D','N'),('N','A')] := by
          simp [expand, bL, bR, la.ordG huOrd, hvT, hvI]
        rw [heq]; exact ⟨fun _ => Iff.rfl, rfl⟩
      · simp only [hoo, hvOrd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => trivial, trivial⟩
  have hord_safe : sh_v.ordinary = true → ∀ c,
      (expand bL.fam bR.fam (rulesParts ordinary c)).Pairwise apart := by
    intro hvOrd c
    let bLp : Bank (Pub sh_u.width ⊕ la.J) plain :=
      ⟨la.fam, la.safe, fun a b h => la.sepAll a b (gap_plain_to_all h)⟩
    let bRp : Bank (Pub sh_v.width ⊕ wv.J) plain :=
      ⟨wv.fam, wv.safe, wv.sepPlain (wv.ordSpine hvOrd)⟩
    exact expand_safe_rules bLp bRp ordinary laws_ordinary c
  refine ⟨{
    J := la.J ⊕ wv.J
    fin := @instFintypeSum _ _ la.fin wv.fin
    nonempty := ⟨.inl la.nonempty.some⟩
    fam := outFam
    wpos := Nat.le_add_right_of_le wu.wpos
    vsize := by unfold join; dsimp only; exact vec15_size ..
    hvEq := by unfold join; dsimp only; rw [vec15_2, vec15_3]
    xEq := by unfold join; dsimp only; rw [vec15_7, vec15_8, vec15_10]
    rkEq := by unfold join; dsimp only; rw [vec15_10, vec15_11]
    wEq := by unfold join; dsimp only; rw [vec15_14, vec15_13, vec15_10]
    starEq := by simp [outFam]
    safe := by
      intro c
      unfold outFam
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      · simp
      · exact reindex_safe e (expand_safe_rules bL bR rules (laws_private sb rb renew) 'T')
      · exact reindex_safe e (hord_safe h4 'N')
      · simp
      · exact reindex_safe e (expand_safe_rules bL bR rules (laws_private sb rb renew) 'I')
      · exact reindex_safe e (hord_safe h7 'A')
      · simp
      · exact reindex_safe e (expand_safe_rules bL bR rules (laws_private sb rb renew) 'G')
      · exact reindex_safe e (hord_safe h10 'D')
      · simp
      · exact reindex_safe e (expand_safe_rules bL bR rules (laws_private sb rb renew) c)
    sepFull := by
      intro a b hab
      obtain ⟨⟨ha1, ha2, ha3, ha4⟩, ⟨hb1, hb2, hb3, hb4⟩⟩ := hfull_ok a b hab
      rw [hout_other a ha1 ha2 ha3 ha4, hout_other b hb1 hb2 hb3 hb4]
      exact reindex_cross e (expand_rules_gap bL bR rules (laws_private sb rb renew) a b hab)
    bound := by
      intro ⟨j, hj⟩
      rw [alphabet_eq]
      match j with
      | 0 =>
        unfold join; dsimp only; rw [vec15_0]
        change lower scale ≤ mass (outFam '*')
        simp [outFam, lower_scale, mass, wt]
      | 1 =>
        unfold join; dsimp only; rw [vec15_1]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        change lower (mul u[1]! v[1]! + mul u[2]! v[6]! + mul u[3]! v[5]! + mul (parity sh_u.width).2 v[2]!) ≤
          mass (outFam 'B')
        rw [hout_other 'B' (by decide) (by decide) (by decide) (by decide), hpr.1, reindex_mass,
          mass_expand_cons, mass_expand_cons, mass_expand_cons, mass_expand_cons, mass_expand_cons,
          mass_expand_nil, add_zero]
        simp only [lower_add]
        have h1 := mul_step huB hvB
        have h2 := mul_step huH hvG
        have h3 := mul_step huV hvI
        have h4 : lower (mul (parity sh_u.width).2 v[2]!) ≤
            mass (la.fam 'D') * mass (wv.fam 'V') + mass (la.fam 'A') * mass (wv.fam 'H') := by
          have hv2V : lower v[2]! ≤ mass (wv.fam 'V') := wv.hvEq ▸ hvV
          have hm := mul_lower (parity sh_u.width).2 v[2]!
          have hmul : lower (parity sh_u.width).2 * lower v[2]! ≤
              (mass (la.fam 'A') + mass (la.fam 'D')) * lower v[2]! :=
            mul_le_mul_of_nonneg_right hbAD (lower_pos _)
          have ha : mass (la.fam 'A') * lower v[2]! ≤ mass (la.fam 'A') * mass (wv.fam 'H') :=
            mul_le_mul_of_nonneg_left hvH (mass_nonneg _)
          have hd : mass (la.fam 'D') * lower v[2]! ≤ mass (la.fam 'D') * mass (wv.fam 'V') :=
            mul_le_mul_of_nonneg_left hv2V (mass_nonneg _)
          linarith
        linarith
      | 2 =>
        unfold join; dsimp only; rw [vec15_2]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        change lower (mul u[2]! v[4]! + mul (parity sh_u.width).1 v[3]!) ≤ mass (outFam 'H')
        rw [hout_other 'H' (by decide) (by decide) (by decide) (by decide), hpr.2.1, reindex_mass,
          mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        exact add_le_add (mul_step huH hvT) (mul_step haN hvV)
      | 3 =>
        unfold join; dsimp only; rw [vec15_3]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        change lower (mul u[2]! v[4]! + mul (parity sh_u.width).1 v[3]!) ≤ mass (outFam 'V')
        rw [hout_other 'V' (by decide) (by decide) (by decide) (by decide), hpr.2.2.1, reindex_mass,
          mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add, wu.hvEq, ← wv.hvEq]
        exact add_le_add (mul_step huV hvT) (mul_step haN hvH)
      | 4 =>
        unfold join; dsimp only; rw [vec15_4]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hhead_sr, hget1_sr]
        change lower (mul u[4]! v[4]! +
          mul (if sb then pq[sh_u.width - 1]! else parity sh_u.width).2 v[6]! +
          mul (if rb then pq[sh_u.width - 1]! else parity sh_u.width).2 v[5]!) ≤ mass (outFam 'T')
        rw [hout_other 'T' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.1, reindex_mass]
        have hsplit : expand bL.fam bR.fam
            (('T','T') :: (if sb then [('Q','G')] else [('A','G'),('D','G')]) ++
                          (if rb then [('Q','I')] else [('A','I'),('D','I')])) =
            box (la.fam 'T') (wv.fam 'T') ++
            expand bL.fam bR.fam (if sb then [('Q','G')] else [('A','G'),('D','G')]) ++
            expand bL.fam bR.fam (if rb then [('Q','I')] else [('A','I'),('D','I')]) := by
          simp [expand, bL, bR, List.append_assoc]
        rw [hsplit, mass_append, mass_append, mass_box, lower_add, lower_add]
        exact add_le_add (add_le_add (mul_step huT hvT)
          (hsnd_mul sb (fun h => by simp [usePrior, h]) v[6]! 'G' hvG))
          (hsnd_mul rb (fun h => by simp [usePrior, h]) v[5]! 'I' hvI)
      | 5 =>
        unfold join; dsimp only; rw [vec15_5]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hhead_sr]
        change lower (mul u[5]! v[4]! +
          mul (if sb then pq[sh_u.width - 1]! else parity sh_u.width).1 v[6]!) ≤ mass (outFam 'I')
        rw [hout_other 'I' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.1, reindex_mass,
          mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        have hp_c : (if sb then ('P','G') else ('N','G')) = (if sb then 'P' else 'N', 'G') := by
          cases sb <;> rfl
        rw [hp_c]
        exact add_le_add (mul_step huI hvT)
          (mul_step (hfst sb (fun h => by simp [usePrior, h])) hvG)
      | 6 =>
        unfold join; dsimp only; rw [vec15_6]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hget1_sr]
        change lower (mul u[6]! v[4]! +
          mul (if rb then pq[sh_u.width - 1]! else parity sh_u.width).1 v[5]!) ≤ mass (outFam 'G')
        rw [hout_other 'G' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.1, reindex_mass,
          mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        have hp_c : (if rb then ('P','I') else ('N','I')) = (if rb then 'P' else 'N', 'I') := by
          cases rb <;> rfl
        rw [hp_c]
        exact add_le_add (mul_step huG hvT)
          (mul_step (hfst rb (fun h => by simp [usePrior, h])) hvI)
      | 7 =>
        unfold join; dsimp only; rw [vec15_7]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hhead_sr]
        change lower ((mul u[8]! v[4]! +
            mul (if sb then pq[sh_u.width - 1]! else parity sh_u.width).2 v[6]!) +
          (mul u[10]! v[4]! + v[5]!)) ≤ mass (outFam 'X')
        rw [hout_other 'X' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.1, reindex_mass]
        have hsplit : expand bL.fam bR.fam
            (('X','T') :: (if sb then [('Q','G')] else [('A','G'),('D','G')]) ++ [('*','I')]) =
            box (la.fam 'X') (wv.fam 'T') ++
            expand bL.fam bR.fam (if sb then [('Q','G')] else [('A','G'),('D','G')]) ++
            box (la.fam '*') (wv.fam 'I') := by
          simp [expand, bL, bR, List.append_assoc]
        rw [hsplit, mass_append, mass_append, mass_box, mass_box, la.starMass, one_mul]
        simp only [lower_add]
        have hXT : lower (mul u[8]! v[4]!) + lower (mul u[10]! v[4]!) ≤
            mass (la.fam 'X') * mass (wv.fam 'T') := by
          have hm1 := mul_lower u[8]! v[4]!
          have hm2 := mul_lower u[10]! v[4]!
          have hsum : lower u[8]! + lower u[10]! ≤ mass (la.fam 'X') := by
            rw [← lower_add, ← wu.xEq]; exact huX
          have hmul := mul_le_mul hsum hvT (lower_pos _) (mass_nonneg _)
          linarith
        have hq := hsnd_mul sb (fun h => by simp [usePrior, h]) v[6]! 'G' hvG
        linarith
      | 8 =>
        unfold join; dsimp only; rw [vec15_8]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hhead_sr]
        change lower (mul u[8]! v[4]! +
          mul (if sb then pq[sh_u.width - 1]! else parity sh_u.width).2 v[6]!) ≤ mass (outFam 'L')
        rw [hout_other 'L' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.2.1, reindex_mass]
        have hsplit : expand bL.fam bR.fam
            (('L','T') :: (if sb then [('Q','G')] else [('A','G'),('D','G')])) =
            box (la.fam 'L') (wv.fam 'T') ++
            expand bL.fam bR.fam (if sb then [('Q','G')] else [('A','G'),('D','G')]) := by
          simp [expand, bL, bR]
        rw [hsplit, mass_append, mass_box, lower_add]
        exact add_le_add (mul_step huL hvT) (hsnd_mul sb (fun h => by simp [usePrior, h]) v[6]! 'G' hvG)
      | 9 =>
        unfold join; dsimp only; rw [vec15_9]
        change lower (mul u[9]! v[4]! + v[6]!) ≤ mass (outFam 'J')
        rw [hout_other 'J' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.2.2.2.1,
          reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero,
          la.starMass, one_mul, lower_add]
        exact add_le_add (mul_step huJ hvT) hvG
      | 10 =>
        unfold join; dsimp only; rw [vec15_10]
        change lower (mul u[10]! v[4]! + v[5]!) ≤ mass (outFam 'R')
        rw [hout_other 'R' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.2.2.1,
          reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero,
          la.starMass, one_mul, lower_add]
        exact add_le_add (mul_step huR hvT) hvI
      | 11 =>
        unfold join; dsimp only; rw [vec15_11]
        change lower (mul u[10]! v[4]! + v[5]!) ≤ mass (outFam 'K')
        rw [hout_other 'K' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.2.2.2.2.1,
          reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero,
          la.starMass, one_mul, lower_add, wu.rkEq]
        exact add_le_add (mul_step huK hvT) hvI
      | 12 =>
        unfold join; dsimp only; rw [vec15_12]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hhead_sr, hpair_yz]
        change lower (mul u[12]! v[4]! +
          mul (if renew then pq[sh_u.width - 1]! else parity sh_u.width).1 v[6]!) ≤ mass (outFam 'Y')
        rw [hout_other 'Y' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.2.2.2.2.2.1,
          reindex_mass, mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, lower_add]
        have hp_c : (if renew then ('P','G') else ('N','G')) = (if renew then 'P' else 'N', 'G') := by
          cases renew <;> rfl
        rw [hp_c]
        have hren : renew = true → usePrior = true := by
          intro hr; unfold renew at hr; simp only [Bool.and_eq_true] at hr; simp [usePrior, hr.2]
        exact add_le_add (mul_step huY hvT) (mul_step (hfst renew hren) hvG)
      | 13 =>
        unfold join; dsimp only; rw [vec15_13]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hhead_sr, hpair_yz]
        change lower (mul u[13]! v[4]! +
          mul (if renew then pq[sh_u.width - 1]! else parity sh_u.width).2 v[6]!) ≤ mass (outFam 'Z')
        rw [hout_other 'Z' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.2.2.2.2.2.2.1,
          reindex_mass]
        have hsplit : expand bL.fam bR.fam
            (('Z','T') :: (if renew then [('Q','G')] else [('A','G'),('D','G')])) =
            box (la.fam 'Z') (wv.fam 'T') ++
            expand bL.fam bR.fam (if renew then [('Q','G')] else [('A','G'),('D','G')]) := by
          simp [expand, bL, bR]
        rw [hsplit, mass_append, mass_box, lower_add]
        have hren : renew = true → usePrior = true := by
          intro hr; unfold renew at hr; simp only [Bool.and_eq_true] at hr; simp [usePrior, hr.2]
        exact add_le_add (mul_step huZ hvT) (hsnd_mul renew hren v[6]! 'G' hvG)
      | 14 =>
        unfold join; dsimp only; rw [vec15_14]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hhead_sr, hpair_yz]
        change lower ((mul u[13]! v[4]! +
            mul (if renew then pq[sh_u.width - 1]! else parity sh_u.width).2 v[6]!) +
          (mul u[10]! v[4]! + v[5]!)) ≤ mass (outFam 'W')
        rw [hout_other 'W' (by decide) (by decide) (by decide) (by decide), hpr.2.2.2.2.2.2.2.2.2.2.2.2.2,
          reindex_mass]
        have hsplit : expand bL.fam bR.fam
            (('Z','T') :: (if renew then [('Q','G')] else [('A','G'),('D','G')]) ++ [('K','T'),('*','I')]) =
            box (la.fam 'Z') (wv.fam 'T') ++
            expand bL.fam bR.fam (if renew then [('Q','G')] else [('A','G'),('D','G')]) ++
            box (la.fam 'K') (wv.fam 'T') ++
            box (la.fam '*') (wv.fam 'I') := by
          simp [expand, bL, bR, List.append_assoc]
        rw [hsplit, mass_append, mass_append, mass_append, mass_box, mass_box, mass_box,
          la.starMass, one_mul]
        simp only [lower_add]
        have hren : renew = true → usePrior = true := by
          intro hr; unfold renew at hr; simp only [Bool.and_eq_true] at hr; simp [usePrior, hr.2]
        have h1 := mul_step huZ hvT
        have h2 := hsnd_mul renew hren v[6]! 'G' hvG
        have h3 : lower (mul u[10]! v[4]!) ≤ mass (la.fam 'K') * mass (wv.fam 'T') := by
          rw [wu.rkEq]; exact mul_step huK hvT
        linarith
    sepPlain := by
      intro hvOrd a b hab
      have hpc : (a = 'B' ∨ a = 'H' ∨ a = 'V' ∨ a = 'N' ∨ a = 'A' ∨ a = 'D') ∧
          (b = 'B' ∨ b = 'H' ∨ b = 'V' ∨ b = 'N' ∨ b = 'A' ∨ b = 'D') := by
        simp only [gap, Bool.or_eq_true, List.contains_iff_mem] at hab
        rcases hab with h1 | h2
        · have h := List.all_eq_true.mp plain_chars_all (a, b) h1
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          exact ⟨by rcases h.1 with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl) <;> simp,
                 by rcases h.2 with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl) <;> simp⟩
        · have h := List.all_eq_true.mp plain_chars_all (b, a) h2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          exact ⟨by rcases h.2 with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl) <;> simp,
                 by rcases h.1 with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl) <;> simp⟩
      let bLp : Bank (Pub sh_u.width ⊕ la.J) plain :=
        ⟨la.fam, la.safe, fun x y h => la.sepAll x y (gap_plain_to_all h)⟩
      let bRp : Bank (Pub sh_v.width ⊕ wv.J) plain :=
        ⟨wv.fam, wv.safe, wv.sepPlain (wv.ordSpine hvOrd)⟩
      have hcr := reindex_cross e (expand_rules_gap bLp bRp ordinary laws_ordinary a b hab)
      intro x hx y hy
      exact hcr x ((hord_equiv hvOrd a hpc.1).1 x |>.mp hx) y ((hord_equiv hvOrd b hpc.2).1 y |>.mp hy)
    evenN := by
      intro hvOrd x hx
      have hx' := ((hord_equiv hvOrd 'N' (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1 x).mp hx
      rw [ho_parts.2.2.2.1] at hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨q, hq, u0, hu0, v0, hv0, rfl⟩ := mem_expand_iff.mp hp
      change EvenSet (sh_u.width + sh_v.width) (restrict (pairMixed u0 v0))
      rw [restrict_pairMixed]
      have hvSp := wv.ordSpine hvOrd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact pairPub_even_even (la.evenN u0 hu0) (wv.evenN hvSp v0 hv0)
      · exact pairPub_odd_odd (la.oddA u0 hu0) (wv.oddA hvSp v0 hv0)
      · exact pairPub_odd_odd (la.oddA u0 hu0) (wv.oddD hvSp v0 hv0)
      · exact pairPub_odd_odd (la.oddD u0 hu0) (wv.oddA hvSp v0 hv0)
      · exact pairPub_odd_odd (la.oddD u0 hu0) (wv.oddD hvSp v0 hv0)
    oddA := by
      intro hvOrd x hx
      have hx' := ((hord_equiv hvOrd 'A' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1 x).mp hx
      rw [ho_parts.2.2.2.2.1] at hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨q, hq, u0, hu0, v0, hv0, rfl⟩ := mem_expand_iff.mp hp
      change OddSet (sh_u.width + sh_v.width) (restrict (pairMixed u0 v0))
      rw [restrict_pairMixed]
      have hvSp := wv.ordSpine hvOrd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact pairPub_odd_even (la.oddA u0 hu0) (wv.evenN hvSp v0 hv0)
      · exact pairPub_even_odd (la.evenN u0 hu0) (wv.oddD hvSp v0 hv0)
    oddD := by
      intro hvOrd x hx
      have hx' := ((hord_equiv hvOrd 'D' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1 x).mp hx
      rw [ho_parts.2.2.2.2.2] at hx'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨q, hq, u0, hu0, v0, hv0, rfl⟩ := mem_expand_iff.mp hp
      change OddSet (sh_u.width + sh_v.width) (restrict (pairMixed u0 v0))
      rw [restrict_pairMixed]
      have hvSp := wv.ordSpine hvOrd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact pairPub_odd_even (la.oddD u0 hu0) (wv.evenN hvSp v0 hv0)
      · exact pairPub_even_odd (la.evenN u0 hu0) (wv.oddA hvSp v0 hv0)
    boundN := by
      intro hvOrd
      have hvSp := wv.ordSpine hvOrd
      rw [(hord_equiv hvOrd 'N' (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2, ho_parts.2.2.2.1, reindex_mass,
        mass_expand_cons, mass_expand_cons, mass_expand_cons, mass_expand_cons, mass_expand_cons,
        mass_expand_nil, add_zero]
      simp only [bL, bR, hL_mass 'N' (by decide) (by decide),
        hL_mass 'A' (by decide) (by decide), hL_mass 'D' (by decide) (by decide)]
      have h1 := wu.boundN hspine
      have h2 := wv.boundN hvSp
      have h3 := wu.boundAD hspine
      have h4 := wv.boundAD hvSp
      have hpos1 : 0 ≤ (((367 : ℝ)^sh_u.width + (277 : ℝ)^sh_u.width) / 2) * ((rate^5)⁻¹)^sh_u.width := by
        have := rate_pos; positivity
      have hpos2 : 0 ≤ (((367 : ℝ)^sh_v.width + (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width := by
        have := rate_pos; positivity
      have hpos3 : 0 ≤ (((367 : ℝ)^sh_u.width - (277 : ℝ)^sh_u.width) / 2) * ((rate^5)⁻¹)^sh_u.width := by
        have hpow : (277 : ℝ)^sh_u.width ≤ (367 : ℝ)^sh_u.width :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have := rate_pos; exact mul_nonneg (by linarith) (by positivity)
      have hpos4 : 0 ≤ (((367 : ℝ)^sh_v.width - (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width := by
        have hpow : (277 : ℝ)^sh_v.width ≤ (367 : ℝ)^sh_v.width :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have := rate_pos; exact mul_nonneg (by linarith) (by positivity)
      have hm1 := mul_le_mul h1 h2 hpos2 (mass_nonneg _)
      have hm2 := mul_le_mul h3 h4 hpos4 (add_nonneg (mass_nonneg _) (mass_nonneg _))
      have hid : (((367 : ℝ)^(sh_u.width + sh_v.width) + (277 : ℝ)^(sh_u.width + sh_v.width)) / 2) *
          ((rate^5)⁻¹)^(sh_u.width + sh_v.width) =
          ((((367 : ℝ)^sh_u.width + (277 : ℝ)^sh_u.width) / 2) * ((rate^5)⁻¹)^sh_u.width) *
          ((((367 : ℝ)^sh_v.width + (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width) +
          ((((367 : ℝ)^sh_u.width - (277 : ℝ)^sh_u.width) / 2) * ((rate^5)⁻¹)^sh_u.width) *
          ((((367 : ℝ)^sh_v.width - (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width) := by
        simp only [pow_add]; ring
      rw [hid]; linarith
    boundAD := by
      intro hvOrd
      have hvSp := wv.ordSpine hvOrd
      rw [(hord_equiv hvOrd 'A' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2,
        (hord_equiv hvOrd 'D' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2,
        ho_parts.2.2.2.2.1, ho_parts.2.2.2.2.2, reindex_mass, reindex_mass,
        mass_expand_cons, mass_expand_cons, mass_expand_nil,
        mass_expand_cons, mass_expand_cons, mass_expand_nil, add_zero, add_zero]
      simp only [bL, bR, hL_mass 'N' (by decide) (by decide),
        hL_mass 'A' (by decide) (by decide), hL_mass 'D' (by decide) (by decide)]
      have h1 := wu.boundN hspine
      have h2 := wv.boundN hvSp
      have h3 := wu.boundAD hspine
      have h4 := wv.boundAD hvSp
      have hpos2 : 0 ≤ (((367 : ℝ)^sh_v.width + (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width := by
        have := rate_pos; positivity
      have hpos4 : 0 ≤ (((367 : ℝ)^sh_v.width - (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width := by
        have hpow : (277 : ℝ)^sh_v.width ≤ (367 : ℝ)^sh_v.width :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have := rate_pos; exact mul_nonneg (by linarith) (by positivity)
      have hm1 := mul_le_mul h3 h2 hpos2 (add_nonneg (mass_nonneg _) (mass_nonneg _))
      have hm2 := mul_le_mul h1 h4 hpos4 (mass_nonneg _)
      have hid : (((367 : ℝ)^(sh_u.width + sh_v.width) - (277 : ℝ)^(sh_u.width + sh_v.width)) / 2) *
          ((rate^5)⁻¹)^(sh_u.width + sh_v.width) =
          ((((367 : ℝ)^sh_u.width - (277 : ℝ)^sh_u.width) / 2) * ((rate^5)⁻¹)^sh_u.width) *
          ((((367 : ℝ)^sh_v.width + (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width) +
          ((((367 : ℝ)^sh_u.width + (277 : ℝ)^sh_u.width) / 2) * ((rate^5)⁻¹)^sh_u.width) *
          ((((367 : ℝ)^sh_v.width - (277 : ℝ)^sh_v.width) / 2) * ((rate^5)⁻¹)^sh_v.width) := by
        simp only [pow_add]; ring
      rw [hid]; linarith
    ordSpine := by
      intro hoo
      simp only [Bool.and_eq_true] at hoo
      exact hoo.2
    ordT := by
      intro hoo
      have hoo' : outOrd = true := hoo
      simp [outFam, hoo']
    ordI := by
      intro hoo
      have hoo' : outOrd = true := hoo
      simp [outFam, hoo']
    ordG := by
      intro hoo
      have hoo' : outOrd = true := hoo
      simp [outFam, hoo']
  }⟩

/-! ## Section 6C: Trees, Round Step, Iteration, and Unconditional Main Theorem -/

theorem restrict_pair {I J : Type} (x : Pattern I) (y : Pattern J) :
    restrict (pair x y) = x := by
  cases x with | mk fx wx =>
  cases y with | mk fy wy =>
  ext i
  · simp [restrict, pair]
  · simp [restrict, pair]

def shapeStep (shs : Array Shape) (v : List N) : Option (Array Shape) :=
  match v with
  | [k] => if k > 1 then none else some (shs.push ⟨1, true, true⟩)
  | 2 :: l :: r :: bits =>
    if l >= shs.size || r >= shs.size then none
    else
      let x := shs[l]!
      let y := shs[r]!
      if bits.isEmpty then some (shs.push ⟨x.width + y.width, false, false⟩)
      else if bits.length != 2 || !bits.all (· ≤ 1) || !x.spine then none
      else
        let usePrior := bits.contains 1
        if usePrior && x.width > 11 then none
        else some (shs.push ⟨x.width + y.width, y.ordinary, !usePrior && x.ordinary && y.ordinary⟩)
  | _ => none

def shapesRun : Option (Array Shape) := (tagged 7).foldlM shapeStep #[]

def schedGeomBool : Bool :=
  match pubRun, shapesRun with
  | some pst, some shs =>
    rows.all (fun r =>
      r.length >= 3 && r[0]! < 11 && r[1]! + 12 < pst.widths.size &&
      pst.widths[r[1]! + 12]! == r[0]! + 1 && (r.drop 2).all (· < 15)) &&
    eachPair (fun a b => a[0]! != b[0]! || separated pst.matrix (a[1]! + 12) (b[1]! + 12) ||
      rowGap (a.drop 2) (b.drop 2)) rows &&
    ((tagged 4).length % 11 == 0) &&
    ((List.range ((tagged 4).length / 11)).all fun j =>
      let tab := ((tagged 4).drop (11 * j)).take 11
      tab.length == 11 &&
      (List.range 11).all fun i =>
        let b := tab[i]!
        b[1]! == i && b.length >= 3 && (b.drop 2).all (· < shs.size) &&
        rows.all (fun r => r[0]! != i || r.length == b.length)) &&
    ((tagged 6).length == 1 && (tagged 6).head!.length == 3 &&
      (tagged 6).head!.all (· < shs.size))
  | _, _ => false

private theorem schedGeom_true : schedGeomBool = true := by native_decide

/-- Soundness of the `trees` loop over any list `ls` of tree instructions. -/
def treesBody (pq : PQ) (l : List N) (st : Array Vec × Array Nat) :
    Id (ForInStep (PProd (Option (Array Vec)) (PProd (Array Vec) (Array Nat)))) :=
  match l with
  | [a] => pure (.yield ⟨none, ⟨st.1.push (base (a == 1)), st.2.push 1⟩⟩)
  | _ :: x :: y :: bs =>
    pure (.yield ⟨none, ⟨st.1.push (join st.1[x]! st.1[y]! st.2[x]! bs pq),
                         st.2.push (st.2[x]! + st.2[y]!)⟩⟩)
  | _ => pure (.done ⟨some #[], ⟨st.1, st.2⟩⟩)

theorem list_forIn_cons_run {α σ : Type} (a : α) (rest : List α) (s0 : σ)
    (f : α → σ → Id (ForInStep σ)) :
    (forIn (a :: rest) s0 f).run =
      match (f a s0).run with
      | .done s' => s'
      | .yield s' => (forIn rest s' f).run := by
  rw [List.forIn_cons, Id.run_bind]
  cases (f a s0).run <;> rfl

theorem trees_loop_sound (pq : PQ) (hpq : PQRealizes pq) :
    ∀ (ls : List (List N)) (shs shs' : Array Shape) (vs : Array Vec) (ks : Array Nat),
    shs.size = vs.size → ks.size = vs.size →
    (∀ i, i < shs.size → ks[i]! = shs[i]!.width ∧ Nonempty (TreeWitness shs[i]! vs[i]!)) →
    ls.foldlM shapeStep shs = some shs' →
    let res := Id.run do
      let mut vs := vs
      let mut ks := ks
      for l in ls do
        match l with
        | [a] => vs := vs.push (base (a == 1)); ks := ks.push 1
        | _ :: x :: y :: bs =>
          vs := vs.push (join vs[x]! vs[y]! ks[x]! bs pq)
          ks := ks.push (ks[x]! + ks[y]!)
        | _ => return #[]
      return vs
    res.size = shs'.size ∧ ∀ i, i < shs'.size → Nonempty (TreeWitness shs'[i]! res[i]!)
  | [], shs, shs', vs, ks, hsz1, _, hwit, hfold => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    subst hfold
    exact ⟨hsz1.symm, fun i hi => (hwit i hi).2⟩
  | l :: rest, shs, shs', vs, ks, hsz1, hsz2, hwit, hfold => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hfold
    obtain ⟨shs1, hstep, hrest⟩ := hfold
    match l with
    | [] => simp [shapeStep] at hstep
    | [a] =>
      dsimp only [shapeStep] at hstep
      split_ifs at hstep with ha
      cases hstep
      have hstep_wit : ∀ i, i < (shs.push ⟨1, true, true⟩).size →
          (ks.push 1)[i]! = (shs.push ⟨1, true, true⟩)[i]!.width ∧
          Nonempty (TreeWitness (shs.push ⟨1, true, true⟩)[i]! (vs.push (base (a == 1)))[i]!) := by
        intro i hi
        simp only [Array.size_push] at hi
        by_cases hlt : i < shs.size
        · rw [getElem!_push_lt _ _ (by omega), getElem!_push_lt _ _ hlt,
              getElem!_push_lt _ _ (by omega)]
          exact hwit i hlt
        · have heq : i = shs.size := by omega
          subst heq
          rw [hsz1, ← hsz2, getElem!_push_eq, hsz2, ← hsz1, getElem!_push_eq, hsz1, getElem!_push_eq]
          exact ⟨rfl, base_realizes (a == 1)⟩
      have ih := trees_loop_sound pq hpq rest (shs.push ⟨1, true, true⟩) shs'
        (vs.push (base (a == 1))) (ks.push 1) (by simp [hsz1]) (by simp [hsz2]) hstep_wit hrest
      simpa only [List.forIn_cons, Id.run_bind, Id.run_pure] using ih
    | [_, _] => simp [shapeStep] at hstep
    | 2 :: x :: y :: bs =>
      simp only [shapeStep] at hstep
      split_ifs at hstep with hxy hempty hbad hprior
      · -- bs.isEmpty = true
        cases hstep
        have hxlt : x < shs.size := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hxy; exact hxy.1
        have hylt : y < shs.size := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hxy; exact hxy.2
        have hbs_nil : bs = [] := List.isEmpty_iff.mp hempty
        subst hbs_nil
        obtain ⟨hkx, ⟨wx⟩⟩ := hwit x hxlt
        obtain ⟨hky, ⟨wy⟩⟩ := hwit y hylt
        have hnew : Nonempty (TreeWitness ⟨shs[x]!.width + shs[y]!.width, false, false⟩
            (join vs[x]! vs[y]! ks[x]! [] pq)) := by
          rw [hkx]; exact join_empty_realizes wx wy
        have hstep_wit : ∀ i, i < (shs.push ⟨shs[x]!.width + shs[y]!.width, false, false⟩).size →
            (ks.push (ks[x]! + ks[y]!))[i]! =
              (shs.push ⟨shs[x]!.width + shs[y]!.width, false, false⟩)[i]!.width ∧
            Nonempty (TreeWitness (shs.push ⟨shs[x]!.width + shs[y]!.width, false, false⟩)[i]!
              (vs.push (join vs[x]! vs[y]! ks[x]! [] pq))[i]!) := by
          intro i hi
          simp only [Array.size_push] at hi
          by_cases hlt : i < shs.size
          · rw [getElem!_push_lt _ _ (by omega), getElem!_push_lt _ _ hlt,
                getElem!_push_lt _ _ (by omega)]
            exact hwit i hlt
          · have heq : i = shs.size := by omega
            subst heq
            rw [hsz1, ← hsz2, getElem!_push_eq, hsz2, ← hsz1, getElem!_push_eq,
                hsz1, getElem!_push_eq]
            exact ⟨by rw [hkx, hky], hnew⟩
        have ih := trees_loop_sound pq hpq rest
          (shs.push ⟨shs[x]!.width + shs[y]!.width, false, false⟩) shs'
          (vs.push (join vs[x]! vs[y]! ks[x]! [] pq)) (ks.push (ks[x]! + ks[y]!))
          (by simp [hsz1]) (by simp [hsz2]) hstep_wit hrest
        simpa only [List.forIn_cons, Id.run_bind, Id.run_pure] using ih
      · -- bs = [s, r]
        cases hstep
        have hxlt : x < shs.size := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hxy; exact hxy.1
        have hylt : y < shs.size := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hxy; exact hxy.2
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
          not_or, not_not, Bool.not_eq_false] at hbad
        have hlen2 : bs.length = 2 := hbad.1.1
        have hsp : shs[x]!.spine = true := hbad.2
        match bs with
        | [s, r] =>
          have hcont : ([s, r].contains 1) = (s == 1 || r == 1) := by
            by_cases hs : s = 1
            · subst hs; simp [List.contains, List.elem]
            · by_cases hr : r = 1
              · subst hr; simp only [List.contains, List.elem, beq_self_eq_true, Bool.or_true]; cases (1 == s) <;> rfl
              · have h1s : (1 == s) = false := beq_false_of_ne (Ne.symm hs)
                have h1r : (1 == r) = false := beq_false_of_ne (Ne.symm hr)
                have hs1 : (s == 1) = false := beq_false_of_ne hs
                have hr1 : (r == 1) = false := beq_false_of_ne hr
                simp only [List.contains, List.elem, h1s, h1r, hs1, hr1]; rfl
          have hpr : (s == 1 || r == 1) = true → shs[x]!.width ≤ 11 := by
            intro hsr
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hprior
            exact hprior (by rw [hcont]; exact hsr)
          obtain ⟨hkx, ⟨wx⟩⟩ := hwit x hxlt
          obtain ⟨hky, ⟨wy⟩⟩ := hwit y hylt
          have hnew : Nonempty (TreeWitness
              ⟨shs[x]!.width + shs[y]!.width, shs[y]!.ordinary,
                !([s, r].contains 1) && shs[x]!.ordinary && shs[y]!.ordinary⟩
              (join vs[x]! vs[y]! ks[x]! [s, r] pq)) := by
            rw [hkx, hcont]; exact join_bits_realizes wx wy hpq hsp hpr
          have hstep_wit : ∀ i, i < (shs.push ⟨shs[x]!.width + shs[y]!.width, shs[y]!.ordinary,
                !([s, r].contains 1) && shs[x]!.ordinary && shs[y]!.ordinary⟩).size →
              (ks.push (ks[x]! + ks[y]!))[i]! =
                (shs.push ⟨shs[x]!.width + shs[y]!.width, shs[y]!.ordinary,
                  !([s, r].contains 1) && shs[x]!.ordinary && shs[y]!.ordinary⟩)[i]!.width ∧
              Nonempty (TreeWitness
                (shs.push ⟨shs[x]!.width + shs[y]!.width, shs[y]!.ordinary,
                  !([s, r].contains 1) && shs[x]!.ordinary && shs[y]!.ordinary⟩)[i]!
                (vs.push (join vs[x]! vs[y]! ks[x]! [s, r] pq))[i]!) := by
            intro i hi
            simp only [Array.size_push] at hi
            by_cases hlt : i < shs.size
            · rw [getElem!_push_lt _ _ (by omega), getElem!_push_lt _ _ hlt,
                  getElem!_push_lt _ _ (by omega)]
              exact hwit i hlt
            · have heq : i = shs.size := by omega
              subst heq
              rw [hsz1, ← hsz2, getElem!_push_eq, hsz2, ← hsz1, getElem!_push_eq,
                  hsz1, getElem!_push_eq]
              exact ⟨by rw [hkx, hky], hnew⟩
          have ih := trees_loop_sound pq hpq rest _ shs'
            (vs.push (join vs[x]! vs[y]! ks[x]! [s, r] pq)) (ks.push (ks[x]! + ks[y]!))
            (by simp [hsz1]) (by simp [hsz2]) hstep_wit hrest
          simpa only [List.forIn_cons, Id.run_bind, Id.run_pure] using ih
        | [] | [_] | _ :: _ :: _ :: _ => simp at hlen2
    | 0 :: _ :: _ :: _ | 1 :: _ :: _ :: _ | (_ + 3) :: _ :: _ :: _ => simp [shapeStep] at hstep

structure TreesRealization (shs : Array Shape) (ts : Array Vec) where
  hsize : ts.size = shs.size
  wit : ∀ i : ℕ, i < shs.size → TreeWitness shs[i]! ts[i]!

theorem trees_realizes {shs : Array Shape} (hshs : shapesRun = some shs)
    {pq : PQ} (hpq : PQRealizes pq) :
    Nonempty (TreesRealization shs (trees pq)) := by
  have h := trees_loop_sound pq hpq (tagged 7) #[] shs #[] #[] rfl rfl (by simp) hshs
  refine ⟨⟨h.1, fun i hi => Classical.choice (h.2 i hi)⟩⟩

/-! ### `termFam`: product of tree families for a row -/

def IdsType {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts) :
    (ids : List N) → (∀ i ∈ ids, i < shs.size) → Type
  | [], _ => PUnit
  | i :: rest, h =>
    (Pub shs[i]!.width ⊕ (tr.wit i (h i List.mem_cons_self)).J) ⊕
      IdsType tr rest (fun j hj => h j (List.mem_cons_of_mem i hj))

@[instance_reducible]
def idsTypeFintype {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts) :
    ∀ (ids : List N) (h : ∀ i ∈ ids, i < shs.size), Fintype (IdsType tr ids h)
  | [], _ => (inferInstance : Fintype PUnit)
  | i :: rest, h =>
    @instFintypeSum _ _
      (@instFintypeSum _ _ inferInstance (tr.wit i (h i List.mem_cons_self)).fin)
      (idsTypeFintype tr rest (fun j hj => h j (List.mem_cons_of_mem i hj)))

theorem idsTypeNonempty {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts) :
    ∀ (ids : List N) (h : ∀ i ∈ ids, i < shs.size), Nonempty (IdsType tr ids h)
  | [], _ => ⟨PUnit.unit⟩
  | i :: rest, h =>
    ⟨.inr (idsTypeNonempty tr rest (fun j hj => h j (List.mem_cons_of_mem i hj))).some⟩

def termFam {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts) :
    ∀ (ids : List N) (h : ∀ i ∈ ids, i < shs.size) (_labels : List N),
      Family (IdsType tr ids h)
  | [], _, [] => [⟨∅, fun _ => 0⟩]
  | i :: is, h, j :: js =>
    box ((tr.wit i (h i List.mem_cons_self)).fam (alphabet[j]?.getD '*'))
        (termFam tr is (fun x hx => h x (List.mem_cons_of_mem i hx)) js)
  | _, _, _ => []

theorem termFam_safe {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts) :
    ∀ (ids : List N) (h : ∀ i ∈ ids, i < shs.size) (labels : List N),
      (termFam tr ids h labels).Pairwise apart
  | [], _, [] => List.Pairwise.cons (fun _ hx => (List.not_mem_nil hx).elim) .nil
  | [], _, _ :: _ => .nil
  | _ :: _, _, [] => .nil
  | i :: is, h, _j :: js =>
    box_code ((tr.wit i (h i List.mem_cons_self)).safe _)
      (termFam_safe tr is (fun x hx => h x (List.mem_cons_of_mem i hx)) js)

private theorem alphabet_getElem!_eq {j : N} (hj : j < 15) :
    alphabet[j]! = alphabet[j]?.getD '*' := by
  have hlt : j < alphabet.length := by rw [alphabet_eq]; exact Nat.lt_trans hj (by decide)
  rw [getElem!_pos alphabet j hlt, List.getElem?_eq_getElem hlt]
  rfl

theorem termFam_cross {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts) :
    ∀ (ids : List N) (h : ∀ i ∈ ids, i < shs.size) (l1 l2 : List N),
      ids.length = l1.length → l1.all (· < 15) = true → l2.all (· < 15) = true →
      rowGap l1 l2 = true →
      cross (termFam tr ids h l1) (termFam tr ids h l2)
  | [], _, [], [], _, _, _, hg => by simp [rowGap] at hg
  | [], _, _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _, _, _ => by simp at hlen
  | i :: is, h, j1 :: js1, [], _, _, _, hg => by simp [rowGap] at hg
  | i :: is, h, j1 :: js1, j2 :: js2, hlen, ha1, ha2, hg => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha1 ha2
    simp only [rowGap, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
      List.any_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
    have hlen' : is.length = js1.length := by simpa using hlen
    rcases hg.2 with hhead | htail
    · rw [alphabet_getElem!_eq ha1.1, alphabet_getElem!_eq ha2.1] at hhead
      exact cross_box (.inl ((tr.wit i (h i List.mem_cons_self)).sepFull _ _ hhead))
    · have hg' : rowGap js1 js2 = true := by
        unfold rowGap
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hg.1, htail⟩
      exact cross_box (.inr (termFam_cross tr is (fun x hx => h x (List.mem_cons_of_mem i hx))
        js1 js2 hlen' ha1.2 ha2.2 hg'))

theorem termFam_bound_aux {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts) :
    ∀ (ids : List N) (h : ∀ i ∈ ids, i < shs.size) (labels : List N) (init : N),
      ids.length = labels.length → labels.all (· < 15) = true →
      lower ((ids.zip labels).foldl (fun acc p => mul acc (ts[p.1]!)[p.2]!) init) ≤
        lower init * mass (termFam tr ids h labels)
  | [], _, [], init, _, _ => by
    have hm : mass (termFam tr [] (fun _ hx => (List.not_mem_nil hx).elim) []) = 1 := by
      change wt (⟨∅, fun _ => 0⟩ : Pattern PUnit) + 0 = 1
      simp [wt]
    have hl : (([] : List N).zip ([] : List N)).foldl (fun acc (p : N × N) => mul acc (ts[p.1]!)[p.2]!) init = init := rfl
    rw [hl, hm, mul_one]
  | [], _, _ :: _, _, hlen, _ => (Nat.noConfusion hlen)
  | _ :: _, _, [], _, hlen, _ => (Nat.noConfusion hlen)
  | i :: is, h, j :: js, init, hlen, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hlen' : is.length = js.length := by simpa using hlen
    have hfold : (((i :: is).zip (j :: js)).foldl (fun acc (p : N × N) => mul acc (ts[p.1]!)[p.2]!) init) =
        ((is.zip js).foldl (fun acc (p : N × N) => mul acc (ts[p.1]!)[p.2]!) (mul init (ts[i]!)[j]!)) := rfl
    have htf : mass (termFam tr (i :: is) h (j :: js)) =
        mass ((tr.wit i (h i List.mem_cons_self)).fam (alphabet[j]?.getD '*')) *
        mass (termFam tr is (fun x hx => h x (List.mem_cons_of_mem i hx)) js) :=
      mass_box _ _
    rw [hfold, htf]
    have ih := termFam_bound_aux tr is (fun x hx => h x (List.mem_cons_of_mem i hx))
      js (mul init (ts[i]!)[j]!) hlen' hall.2
    have hstep : lower (mul init (ts[i]!)[j]!) ≤
        lower init * mass ((tr.wit i (h i List.mem_cons_self)).fam (alphabet[j]?.getD '*')) :=
      mul_step (le_refl _) ((tr.wit i (h i List.mem_cons_self)).bound ⟨j, hall.1⟩)
    have hmul := mul_le_mul_of_nonneg_right hstep
      (mass_nonneg (termFam tr is (fun x hx => h x (List.mem_cons_of_mem i hx)) js))
    linarith [mul_assoc (lower init)
      (mass ((tr.wit i (h i List.mem_cons_self)).fam (alphabet[j]?.getD '*')))
      (mass (termFam tr is (fun x hx => h x (List.mem_cons_of_mem i hx)) js))]

theorem termFam_bound {shs : Array Shape} {ts : Array Vec} (tr : TreesRealization shs ts)
    (ids : List N) (h : ∀ i ∈ ids, i < shs.size) (labels : List N)
    (hlen : ids.length = labels.length) (hall : labels.all (· < 15) = true) :
    lower (term ts ids labels) ≤ mass (termFam tr ids h labels) := by
  have hb := termFam_bound_aux tr ids h labels scale hlen hall
  rw [lower_scale, one_mul] at hb
  exact hb

/-! ### Inner row loop and `step_realizes` -/

private theorem perm_append_pair {α : Type} (P0 Q0 A B : List α) :
    ((P0 ++ A) ++ (Q0 ++ B)).Perm ((P0 ++ Q0) ++ (A ++ B)) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  exact List.perm_append_comm_assoc A Q0 B

private theorem box_pub_split_perm {w : ℕ} {J : Type} (n : PubNode w) (tf : Family J) :
    (box (n.f0 ++ n.f2) tf ++ box n.f1 tf).Perm (box n.all tf) := by
  simp only [PubNode.all, box, List.flatMap_append]
  have h1 : ((n.f0.flatMap fun x => tf.map (pair x)) ++ (n.f2.flatMap fun x => tf.map (pair x)) ++
      (n.f1.flatMap fun x => tf.map (pair x))).Perm
      ((n.f0.flatMap fun x => tf.map (pair x)) ++ (n.f1.flatMap fun x => tf.map (pair x)) ++
      (n.f2.flatMap fun x => tf.map (pair x))) := by
    simp only [List.append_assoc]
    apply List.Perm.append_left
    exact List.perm_append_comm
  exact h1

theorem row_loop_sound {shs : Array Shape} {ts : Array Vec}
    (pub : PubRealization) (tr : TreesRealization shs ts)
    (k : N) (ids : List N) (hids : ∀ i ∈ ids, i < shs.size) :
    ∀ (rs : List (List N)) (a0 b0 : N) (P0 Q0 : Family (Pub (k + 1) ⊕ IdsType tr ids hids)),
    (∀ r ∈ rs, r[0]! = k →
      r[1]! + 12 < pub.ws.size ∧ pub.ws[r[1]! + 12]! = k + 1 ∧
      ids.length = (r.drop 2).length ∧ (r.drop 2).all (· < 15) = true) →
    rs.Pairwise (fun r1 r2 => r1[0]! ≠ k ∨ r2[0]! ≠ k ∨
      separated pub.tab (r1[1]! + 12) (r2[1]! + 12) = true ∨
      rowGap (r1.drop 2) (r2.drop 2) = true) →
    (P0 ++ Q0).Pairwise apart →
    (∀ x ∈ Q0, ∀ y, EvenSet (k + 1) y → apart (restrict x) y) →
    (∀ r ∈ rs, ∀ (_hrk : r[0]! = k) (hw : pub.ws[r[1]! + 12]! = k + 1),
      cross (P0 ++ Q0) (box (castPubNode hw (pub.node (r[1]! + 12))).all (termFam tr ids hids (r.drop 2)))) →
    lower a0 ≤ mass P0 → lower b0 ≤ mass Q0 →
    let ab := Id.run do
      let mut a := a0
      let mut b := b0
      for r in rs do
        if r[0]! == k then
          let f := term ts ids (r.drop 2)
          let w := masses[r[1]! + 12]!
          a := a + mul f (w[0]! + w[2]!)
          b := b + mul f w[1]!
      return (a, b)
    Nonempty (PQEntry (k + 1) ab.1 ab.2)
  | [], a0, b0, P0, Q0, _, _, hsafe, hsepE, _, ha0, hb0 =>
    ⟨{
      J := IdsType tr ids hids
      fin := idsTypeFintype tr ids hids
      nonempty := idsTypeNonempty tr ids hids
      P := P0
      Q := Q0
      safe := hsafe
      sepEven := hsepE
      boundP := ha0
      boundQ := hb0
    }⟩
  | r :: rest, a0, b0, P0, Q0, hinfo, hpw, hsafe, hsepE, hcross0, ha0, hb0 => by
    obtain ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hinfo_tl := fun r' hr' => hinfo r' (List.mem_cons_of_mem r hr')
    by_cases hrk : r[0]! = k
    · have hrk_b : (r[0]! == k) = true := beq_iff_eq.mpr hrk
      obtain ⟨hlt, hwk, hlen, hall15⟩ := hinfo r List.mem_cons_self hrk
      let pNode : PubNode (k + 1) := castPubNode hwk (pub.node (r[1]! + 12))
      let tf := termFam tr ids hids (r.drop 2)
      let P1 := P0 ++ box (pNode.f0 ++ pNode.f2) tf
      let Q1 := Q0 ++ box pNode.f1 tf
      have hreal : pNode.realizes masses[r[1]! + 12]! :=
        (castPubNode_realizes hwk _ _).mpr (pub.real (r[1]! + 12) hlt)
      have hsafe1 : (P1 ++ Q1).Pairwise apart := by
        have hp1 : (P1 ++ Q1).Perm ((P0 ++ Q0) ++ box pNode.all tf) :=
          (perm_append_pair P0 Q0 _ _).trans (List.Perm.append_left _ (box_pub_split_perm pNode tf))
        refine pairwise_apart_perm hp1.symm ?_
        exact List.pairwise_append.mpr
          ⟨hsafe, box_code pNode.safe (termFam_safe tr ids hids (r.drop 2)),
           hcross0 r List.mem_cons_self hrk hwk⟩
      have hsepE1 : ∀ x ∈ Q1, ∀ y, EvenSet (k + 1) y → apart (restrict x) y := by
        intro x hx y hy
        rcases List.mem_append.mp hx with hx0 | hxn
        · exact hsepE x hx0 y hy
        · obtain ⟨u, hu, hxm⟩ := List.mem_flatMap.mp hxn
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hxm
          rw [restrict_pair]
          exact pNode.sepEven u hu y hy
      have hcross1 : ∀ r' ∈ rest, ∀ (hrk' : r'[0]! = k) (hw' : pub.ws[r'[1]! + 12]! = k + 1),
          cross (P1 ++ Q1) (box (castPubNode hw' (pub.node (r'[1]! + 12))).all
            (termFam tr ids hids (r'.drop 2))) := by
        intro r' hr' hrk' hw' x hx y hy
        have hp1 : (P1 ++ Q1).Perm ((P0 ++ Q0) ++ box pNode.all tf) :=
          (perm_append_pair P0 Q0 _ _).trans (List.Perm.append_left _ (box_pub_split_perm pNode tf))
        rcases List.mem_append.mp (hp1.mem_iff.mp hx) with hx0 | hxn
        · exact hcross0 r' (List.mem_cons_of_mem r hr') hrk' hw' x hx0 y hy
        · have hcompat := hpw_hd r' hr'
          rcases hcompat with hne1 | hne2 | hsep_pub | hgap_row
          · exact absurd hrk hne1
          · exact absurd hrk' hne2
          · obtain ⟨hlt', _, _, _⟩ := hinfo_tl r' hr' hrk'
            obtain ⟨heq_w, hcr_pub⟩ := pub.sep (r[1]! + 12) (r'[1]! + 12) hlt hlt' hsep_pub
            apply cross_box (.inl ?_) x hxn y hy
            intro u hu v hv
            rw [castPubNode_all] at hu hv
            obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
            obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
            have h1 := hcr_pub _ (List.mem_map.mpr ⟨u0, hu0, rfl⟩) v0 hv0
            have h2 := (castPub_apart hw').mpr h1
            simpa [castPub_trans] using h2
          · obtain ⟨_, _, _, hall15'⟩ := hinfo_tl r' hr' hrk'
            exact cross_box (.inr (termFam_cross tr ids hids (r.drop 2) (r'.drop 2) hlen hall15 hall15' hgap_row))
              x hxn y hy
      have hf_b : lower (term ts ids (r.drop 2)) ≤ mass tf :=
        termFam_bound tr ids hids (r.drop 2) hlen hall15
      have ha1 : lower (a0 + mul (term ts ids (r.drop 2))
          ((masses[r[1]! + 12]!)[0]! + (masses[r[1]! + 12]!)[2]!)) ≤ mass P1 := by
        rw [lower_add]
        have hP1 : mass P1 = mass P0 + (mass pNode.f0 + mass pNode.f2) * mass tf := by
          simp [P1, mass_append, mass_box]
        rw [hP1]
        have hw02 : lower ((masses[r[1]! + 12]!)[0]! + (masses[r[1]! + 12]!)[2]!) ≤
            mass pNode.f0 + mass pNode.f2 := by
          rw [lower_add]; exact add_le_add hreal.2.1 hreal.2.2.2
        have hmul := mul_step hf_b hw02
        linarith
      have hb1 : lower (b0 + mul (term ts ids (r.drop 2)) (masses[r[1]! + 12]!)[1]!) ≤ mass Q1 := by
        rw [lower_add]
        have hQ1 : mass Q1 = mass Q0 + mass pNode.f1 * mass tf := by
          simp [Q1, mass_append, mass_box]
        rw [hQ1]
        have hmul := mul_step hf_b hreal.2.2.1
        linarith
      have ih := row_loop_sound pub tr k ids hids rest
        (a0 + mul (term ts ids (r.drop 2)) ((masses[r[1]! + 12]!)[0]! + (masses[r[1]! + 12]!)[2]!))
        (b0 + mul (term ts ids (r.drop 2)) (masses[r[1]! + 12]!)[1]!)
        P1 Q1 hinfo_tl hpw_tl hsafe1 hsepE1 hcross1 ha1 hb1
      simpa only [List.forIn_cons, hrk_b, ↓reduceIte, Id.run_bind, Id.run_pure] using ih
    · have hrk_f : (r[0]! == k) = false := beq_false_of_ne hrk
      have ih := row_loop_sound pub tr k ids hids rest a0 b0 P0 Q0
        hinfo_tl hpw_tl hsafe hsepE
        (fun r' hr' => hcross0 r' (List.mem_cons_of_mem r hr')) ha0 hb0
      simpa only [List.forIn_cons, hrk_f, Bool.false_eq_true, ↓reduceIte, Id.run_bind, Id.run_pure] using ih

def ValidBlock (shs : Array Shape) (tab : List (List N)) : Prop :=
  tab.length = 11 ∧ ∀ i : Fin 11,
    let b := tab[i.val]!
    b[1]! = i.val ∧ (b.drop 2).all (· < shs.size) = true ∧
    ∀ r ∈ rows, r[0]! = i.val → r.length = b.length

theorem step_loop_sound {shs : Array Shape} {ts : Array Vec}
    (pub : PubRealization) (tr : TreesRealization shs ts)
    (hrows_info : ∀ r ∈ rows, r.length ≥ 3 ∧ r[0]! < 11 ∧ r[1]! + 12 < pub.ws.size ∧
      pub.ws[r[1]! + 12]! = r[0]! + 1 ∧ (r.drop 2).all (· < 15) = true)
    (hrows_pw : rows.Pairwise (fun a b => a[0]! ≠ b[0]! ∨
      separated pub.tab (a[1]! + 12) (b[1]! + 12) = true ∨ rowGap (a.drop 2) (b.drop 2) = true)) :
    ∀ (tab : List (List N)) (out : PQ),
    (∀ l ∈ tab, l[1]! < 11 ∧ (l.drop 2).all (· < shs.size) = true ∧
      ∀ r ∈ rows, r[0]! = l[1]! → r.length = l.length) →
    (∀ idx, idx < out.size → idx < 11 → Nonempty (PQEntry (idx + 1) out[idx]!.1 out[idx]!.2)) →
    (∀ j : ℕ, j < tab.length → (tab[j]!)[1]! = out.size + j) →
    let res := Id.run do
      let mut out := out
      for l in tab do
        let mut a := 0
        let mut b := 0
        for r in rows do
          if r[0]! == l[1]! then
            let f := term ts (l.drop 2) (r.drop 2)
            let w := masses[r[1]! + 12]!
            a := a + mul f (w[0]! + w[2]!)
            b := b + mul f w[1]!
        out := out.push (a, b)
      return out
    res.size = out.size + tab.length ∧
    ∀ idx, idx < res.size → idx < 11 → Nonempty (PQEntry (idx + 1) res[idx]!.1 res[idx]!.2)
  | [], out, _, hout, _ => ⟨by simp, hout⟩
  | l :: rest, out, htab, hout, hidx => by
    have hl := htab l List.mem_cons_self
    have hl1 : l[1]! = out.size := by
      have h0 := hidx 0 (by simp)
      simpa using h0
    have hids : ∀ i ∈ l.drop 2, i < shs.size := by
      intro i hi
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hl.2.1 i hi)
    have hinfo_k : ∀ r ∈ rows, r[0]! = l[1]! →
        r[1]! + 12 < pub.ws.size ∧ pub.ws[r[1]! + 12]! = l[1]! + 1 ∧
        (l.drop 2).length = (r.drop 2).length ∧ (r.drop 2).all (· < 15) = true := by
      intro r hr hrk
      obtain ⟨_, _, hlt, hw, h15⟩ := hrows_info r hr
      have hlen := hl.2.2 r hr hrk
      refine ⟨hlt, by rw [← hrk]; exact hw, ?_, h15⟩
      simp [hlen]
    have hpw_k : rows.Pairwise (fun r1 r2 => r1[0]! ≠ l[1]! ∨ r2[0]! ≠ l[1]! ∨
        separated pub.tab (r1[1]! + 12) (r2[1]! + 12) = true ∨
        rowGap (r1.drop 2) (r2.drop 2) = true) :=
      hrows_pw.imp fun {a b} h => by
        rcases h with hne | hsep | hgap
        · by_cases ha : a[0]! = l[1]!
          · exact Or.inr (Or.inl (fun hb => hne (ha.trans hb.symm)))
          · exact Or.inl ha
        · exact Or.inr (Or.inr (Or.inl hsep))
        · exact Or.inr (Or.inr (Or.inr hgap))
    have hentry := row_loop_sound pub tr l[1]! (l.drop 2) hids rows 0 0 [] []
      hinfo_k hpw_k (by simp) (by simp) (by simp [cross])
      (by simp [lower_zero, mass]) (by simp [lower_zero, mass])
    let ab := Id.run do
      let mut a := 0
      let mut b := 0
      for r in rows do
        if r[0]! == l[1]! then
          let f := term ts (l.drop 2) (r.drop 2)
          let w := masses[r[1]! + 12]!
          a := a + mul f (w[0]! + w[2]!)
          b := b + mul f w[1]!
      return (a, b)
    have hout1 : ∀ idx, idx < (out.push ab).size → idx < 11 →
        Nonempty (PQEntry (idx + 1) (out.push ab)[idx]!.1 (out.push ab)[idx]!.2) := by
      intro idx hlt1 hlt11
      simp only [Array.size_push] at hlt1
      by_cases hlt : idx < out.size
      · rw [getElem!_push_lt _ _ hlt]; exact hout idx hlt hlt11
      · have heq : idx = out.size := by omega
        subst heq
        rw [getElem!_push_eq, ← hl1]
        exact hentry
    have hidx1 : ∀ j, j < rest.length → (rest[j]!)[1]! = (out.push ab).size + j := by
      intro j hj
      have h := hidx (j + 1) (by simp; omega)
      have hget : (l :: rest)[j + 1]! = rest[j]! := by
        rw [getElem!_pos (l :: rest) (j + 1) (by simp; omega), getElem!_pos rest j hj]; rfl
      rw [hget] at h
      rw [h, Array.size_push, Nat.add_assoc, Nat.add_comm 1 j]
    have ih := step_loop_sound pub tr hrows_info hrows_pw rest (out.push ab)
      (fun l' hl' => htab l' (List.mem_cons_of_mem l hl')) hout1 hidx1
    have hstep_eq :
        (Id.run do
          let mut out := out
          for l in l :: rest do
            let mut a := 0
            let mut b := 0
            for r in rows do
              if r[0]! == l[1]! then
                let f := term ts (l.drop 2) (r.drop 2)
                let w := masses[r[1]! + 12]!
                a := a + mul f (w[0]! + w[2]!)
                b := b + mul f w[1]!
            out := out.push (a, b)
          return out) =
        (Id.run do
          let mut out := out.push ab
          for l in rest do
            let mut a := 0
            let mut b := 0
            for r in rows do
              if r[0]! == l[1]! then
                let f := term ts (l.drop 2) (r.drop 2)
                let w := masses[r[1]! + 12]!
                a := a + mul f (w[0]! + w[2]!)
                b := b + mul f w[1]!
            out := out.push (a, b)
          return out) := by
      simp only [List.forIn_cons, Id.run_bind, Id.run_pure, ab]
    dsimp only
    rw [hstep_eq]
    refine ⟨?_, ih.2⟩
    have hsz := ih.1
    rw [hsz, Array.size_push, List.length_cons]
    omega

theorem step_realizes {shs : Array Shape} (hshs : shapesRun = some shs)
    (pub : PubRealization)
    (hrows_info : ∀ r ∈ rows, r.length ≥ 3 ∧ r[0]! < 11 ∧ r[1]! + 12 < pub.ws.size ∧
      pub.ws[r[1]! + 12]! = r[0]! + 1 ∧ (r.drop 2).all (· < 15) = true)
    (hrows_pw : rows.Pairwise (fun a b => a[0]! ≠ b[0]! ∨
      separated pub.tab (a[1]! + 12) (b[1]! + 12) = true ∨ rowGap (a.drop 2) (b.drop 2) = true))
    {pq : PQ} (hpq : PQRealizes pq) {tab : List (List N)} (hvb : ValidBlock shs tab) :
    PQRealizes (step pq tab) := by
  obtain ⟨tr⟩ := trees_realizes hshs hpq
  have hlen11 : tab.length = 11 := hvb.1
  have htab : ∀ l ∈ tab, l[1]! < 11 ∧ (l.drop 2).all (· < shs.size) = true ∧
      ∀ r ∈ rows, r[0]! = l[1]! → r.length = l.length := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hj11 : j < 11 := by omega
    have hgj : tab[j]! = tab[j]'hj := getElem!_pos tab j hj
    have hb := hvb.2 ⟨j, hj11⟩
    dsimp only at hb
    rw [hgj] at hb
    rw [hb.1]
    exact ⟨hj11, hb.2.1, hb.2.2⟩
  have hidx : ∀ j, j < tab.length → (tab[j]!)[1]! = (#[] : PQ).size + j := by
    intro j hj
    have hj11 : j < 11 := by omega
    simpa using (hvb.2 ⟨j, hj11⟩).1
  have hres := step_loop_sound pub tr hrows_info hrows_pw tab #[] htab (by simp) hidx
  refine ⟨?_, ?_⟩
  · unfold step; dsimp only; exact hres.1.trans (by simp [hvb.1])
  · intro ⟨k, hk⟩
    unfold step; dsimp only
    exact hres.2 k (by rw [hres.1]; simp [hvb.1]; exact hk) hk

/-! ### `Std.Legacy.Range` invariant and `iterate_realizes` -/

theorem list_forIn_preserves {α σ : Type} (P : σ → Prop) :
    ∀ (l : List α) (s0 : σ) (f : α → σ → Id (ForInStep σ)),
    (∀ a ∈ l, ∀ s, P s →
      match (f a s).run with | .yield s' => P s' | .done s' => P s') →
    P s0 → P (Id.run (forIn l s0 f))
  | [], s0, _, _, h0 => h0
  | a :: rest, s0, f, hstep, h0 => by
    have ha := hstep a List.mem_cons_self s0 h0
    rw [show Id.run (forIn (a :: rest) s0 f) = (forIn (a :: rest) s0 f).run from rfl,
        list_forIn_cons_run]
    cases hfa : (f a s0).run with
    | done s' => rw [hfa] at ha; exact ha
    | yield s' =>
      rw [hfa] at ha
      exact list_forIn_preserves P rest s' f
        (fun x hx => hstep x (List.mem_cons_of_mem a hx)) ha

theorem range_forIn_preserves {σ : Type} (P : σ → Prop) (n : ℕ)
    (f : ℕ → σ → Id (ForInStep σ))
    (hstep : ∀ i, i < n → ∀ s, P s →
      match (f i s).run with | .yield s' => P s' | .done s' => P s')
    (s0 : σ) (h0 : P s0) : P (Id.run (forIn [:n] s0 f)) := by
  have heq : forIn [:n] s0 f = forIn (List.range' 0 n 1) s0 f := by
    have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) [:n] s0 f
    have hsz : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
    simpa only [hsz] using h
  rw [heq]
  apply list_forIn_preserves P (List.range' 0 n 1) s0 f
  · intro i hi s hs
    have hlt : i < n := by
      have hm := List.mem_range'.mp hi
      omega
    exact hstep i hlt s hs
  · exact h0

theorem iterate_realizes :
    ∃ shs, shapesRun = some shs ∧ PQRealizes iterate.2 := by
  have hsg := schedGeom_true
  unfold schedGeomBool at hsg
  have hm := pubRun_matches
  cases hpr : pubRun with
  | none => simp [hpr] at hm
  | some pst =>
    cases hsh : shapesRun with
    | none => simp [hpr, hsh] at hsg
    | some shs =>
      refine ⟨shs, rfl, ?_⟩
      simp only [hpr, hsh, Bool.and_eq_true] at hsg
      obtain ⟨⟨⟨⟨hrows_all, hrows_pair⟩, _⟩, hblocks_all⟩, _⟩ := hsg
      simp only [hpr, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨wit0⟩ := pubInit_sound
      obtain ⟨wit⟩ := pubFold_sound publicData pubInitState pst wit0 hpr
      have hsz306 : pst.widths.size = 4069 := by
        have hrc := row_check
        unfold geometryOK at hrc
        rw [← hm.1] at hrc; dsimp only at hrc
        split_ifs at hrc with hbad
        · simp at hrc
        · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad; exact hbad.1.1
      let pub : PubRealization := {
        tab := pst.matrix
        ws := pst.widths
        htest := hm.1.symm
        hsize := hsz306
        node := wit.node
        real := fun i hi => hm.2 ▸ wit.real i hi
        sep := wit.sep
      }
      have hrows_info : ∀ r ∈ rows, r.length ≥ 3 ∧ r[0]! < 11 ∧ r[1]! + 12 < pub.ws.size ∧
          pub.ws[r[1]! + 12]! = r[0]! + 1 ∧ (r.drop 2).all (· < 15) = true := by
        intro r hr
        have h := List.all_eq_true.mp hrows_all r hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      have hrows_pw : rows.Pairwise (fun a b => a[0]! ≠ b[0]! ∨
          separated pub.tab (a[1]! + 12) (b[1]! + 12) = true ∨
          rowGap (a.drop 2) (b.drop 2) = true) :=
        (sound_pairs _ rows hrows_pair).imp fun {a b} h => by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
          rcases h with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
      have hblock_valid : ∀ j, j < (tagged 4).length / 11 →
          ValidBlock shs (((tagged 4).drop (11 * j)).take 11) := by
        intro j hj
        have h := List.all_eq_true.mp hblocks_all j (List.mem_range.mpr hj)
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨h.1, ?_⟩
        intro ⟨i, hi⟩
        have hi' := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi'
        refine ⟨hi'.1.1.1, hi'.1.2, ?_⟩
        intro r hr hr0
        have hrr := List.all_eq_true.mp hi'.2 r hr
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hrr
        rcases hrr with hne | heq
        · exact absurd hr0 hne
        · exact heq
      let P : PQ × N → Prop := fun s => PQRealizes s.1
      have houter := range_forIn_preserves P ((tagged 4).length / 11)
        (fun i s =>
          let tab := ((tagged 4).drop (11 * i)).take 11
          do
            let s' ← forIn [:tab.head![0]!] s (fun _ s' => pure (ForInStep.yield (step s'.1 tab, s'.2 + 1)))
            pure (ForInStep.yield (s'.1, s'.2)))
        (fun i hlt s hs => by
          have hvb := hblock_valid i hlt
          exact range_forIn_preserves P _ _
            (fun _ _ s' hs' => step_realizes hsh pub hrows_info hrows_pw hs' hvb) s hs)
        (((List.range 11).map (fun k => parity (k + 1))).toArray, 0)
        q0_realizes
      exact houter

/-! ### Final Unconditional Capacity Theorem -/

def mkRealizes_of_tree {shs : Array Shape} {idx : N}
    (tr : TreesRealization shs terminal)
    (hidx : (tagged 6).head![idx]! < shs.size) :
    let k := (tagged 6).head![idx]!
    let wit := tr.wit k hidx
    Realizes (Pub shs[k]!.width ⊕ wit.J) idx := by
  let k := (tagged 6).head![idx]!
  let wit := tr.wit k hidx
  exact {
    fam := fun j => if j < 15 then wit.fam (alphabet[j]?.getD '*') else []
    safe := fun j => by
      split_ifs
      · exact wit.safe _
      · exact .nil
    separated := fun a b hab => by
      split_ifs with ha hb
      · exact wit.sepFull _ _ hab
      · simp [cross]
      · simp [cross]
      · simp [cross]
    bound := fun j => by
      by_cases hj : j < 15
      · simp only [hj, ↓reduceIte]
        have hsz : (terminal[k]!).size = 15 := wit.vsize
        have hlt : j < (terminal[k]!).size := by rw [hsz]; exact hj
        have hval : value idx j = (terminal[k]!)[j]! := by
          unfold value
          change (terminal[k]!)[j]?.getD 0 = (terminal[k]!)[j]!
          rw [getElem!_pos (terminal[k]!) j hlt, Array.getElem?_eq_getElem hlt]
          rfl
        rw [hval]
        exact wit.bound ⟨j, hj⟩
      · simp only [hj, ↓reduceIte]
        have hsz : (terminal[k]!).size = 15 := wit.vsize
        have hge : (terminal[k]!).size ≤ j := by rw [hsz]; exact Nat.le_of_not_lt hj
        have hval : value idx j = 0 := by
          unfold value
          change (terminal[k]!)[j]?.getD 0 = 0
          simp [Array.getElem?_eq_none hge]
        rw [hval, lower_zero]
        simp [mass]
  }

/-- **Unconditional Shannon capacity lower bound for `C₇`**:
`3.25885758539609 < Θ(C₇)` with zero realization hypotheses and zero `sorry`. -/
theorem unconditional_c7_capacity_gt :
    (325885758539609 : ℝ) / 100000000000000 < Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  obtain ⟨shs, hsh, hpq⟩ := iterate_realizes
  obtain ⟨tr⟩ := trees_realizes hsh hpq
  have hsg := schedGeom_true
  unfold schedGeomBool at hsg
  have hm := pubRun_matches
  cases hpr : pubRun with
  | none => simp [hpr] at hm
  | some pst =>
    rw [hpr, hsh] at hsg
    simp only [Bool.and_eq_true, beq_iff_eq] at hsg
    have hlast := hsg.2
    have hlen3 : (tagged 6).head!.length = 3 := hlast.1.2
    have hall := hlast.2
    have hk0 : (tagged 6).head![0]! < shs.size := by
      have hmem : (tagged 6).head![0]! ∈ (tagged 6).head! := by
        rw [getElem!_pos _ 0 (by omega)]; exact List.getElem_mem _
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hmem)
    have hk1 : (tagged 6).head![1]! < shs.size := by
      have hmem : (tagged 6).head![1]! ∈ (tagged 6).head! := by
        rw [getElem!_pos _ 1 (by omega)]; exact List.getElem_mem _
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hmem)
    have hk2 : (tagged 6).head![2]! < shs.size := by
      have hmem : (tagged 6).head![2]! ∈ (tagged 6).head! := by
        rw [getElem!_pos _ 2 (by omega)]; exact List.getElem_mem _
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hmem)
    let w0 := tr.wit _ hk0
    let w1 := tr.wit _ hk1
    let w2 := tr.wit _ hk2
    have : Fintype (Pub shs[(tagged 6).head![0]!]!.width ⊕ w0.J) :=
      @instFintypeSum _ _ inferInstance w0.fin
    have : Fintype (Pub shs[(tagged 6).head![1]!]!.width ⊕ w1.J) :=
      @instFintypeSum _ _ inferInstance w1.fin
    have : Fintype (Pub shs[(tagged 6).head![2]!]!.width ⊕ w2.J) :=
      @instFintypeSum _ _ inferInstance w2.fin
    have : Nonempty (Pub shs[(tagged 6).head![0]!]!.width ⊕ w0.J) := ⟨.inr w0.nonempty.some⟩
    have : Nonempty (Pub shs[(tagged 6).head![1]!]!.width ⊕ w1.J) := ⟨.inr w1.nonempty.some⟩
    have : Nonempty (Pub shs[(tagged 6).head![2]!]!.width ⊕ w2.J) := ⟨.inr w2.nonempty.some⟩
    exact assemble (mkRealizes_of_tree tr hk0) (mkRealizes_of_tree tr hk1) (mkRealizes_of_tree tr hk2)

end Iter52
