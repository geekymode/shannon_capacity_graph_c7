import Seven.RoleMatching
import Mathlib.Data.Nat.Choose.Multinomial

/-!
Exact one-pool law, with denominators cleared. The source of a label is
a *rank*, and its destination is a physical place. The class of spare
places can be included as an additional group, with a separate unused label.
-/
open Finset
open scoped Classical
noncomputable section

namespace Seven.PoolLaw
open Seven.RoleMatching
variable {R T : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

def hist (r : R → T) (t : T) := Fintype.card (Fiber r t)

omit [DecidableEq R] in
theorem sum_hist (r : R → T) : ∑ t, hist r t = Fintype.card R := by
  unfold hist
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv r)

def draw (r : R → T) (e : Equiv.Perm R) : R → T := r ∘ e.symm

omit [DecidableEq R] [Fintype T] in
theorem hist_draw (r : R → T) (e : Equiv.Perm R) : hist (draw r e) = hist r := by
  funext t
  exact Fintype.card_congr
    (Equiv.subtypeEquiv e.symm fun _ => Iff.rfl)

theorem one_word (r c : R → T) (hc : hist c = hist r) :
    (univ.filter fun e : Equiv.Perm R => draw r e = c).card =
      ∏ t, (hist r t).factorial := by
  have hs : (univ.filter fun e : Equiv.Perm R => draw r e = c) =
      univ.filter fun e : Equiv.Perm R => ∀ i, c (e i) = r i := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl i
      simp [draw]
    · intro h
      funext i
      simpa [draw] using (h (e.symm i)).symm
  rw [hs, ← Fintype.card_subtype]
  exact exactCount r c (fun t => congrFun hc.symm t)

/-- Any set of admissible destination words. Every word has the same
multiplicity, even if a role occurs repeatedly. -/
theorem accepted (r : R → T) (B : Finset (R → T))
    (ok : ∀ c ∈ B, hist c = hist r) :
    (univ.filter fun e : Equiv.Perm R => draw r e ∈ B).card =
      (∏ t, (hist r t).factorial) * B.card := by
  let S := univ.filter fun e : Equiv.Perm R => draw r e ∈ B
  have h : ∀ e ∈ S, draw r e ∈ B := fun e he => (mem_filter.mp he).2
  have count := sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
  change S.card = _
  calc
    _ = ∑ c ∈ B, (S.filter fun e => draw r e = c).card := by simpa using count.symm
    _ = ∑ _c ∈ B, ∏ t, (hist r t).factorial := by
      apply sum_congr rfl
      intro c hc
      have he : (S.filter fun e => draw r e = c) =
          (univ.filter fun e => draw r e = c) := by
        ext e
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun eq => ⟨eq.symm ▸ hc, eq⟩⟩
      rw [he, one_word r c (ok c hc)]
    _ = _ := by simp [Nat.mul_comm]

def words (r : R → T) := univ.filter fun c : R → T => hist c = hist r

theorem words_card (r : R → T) :
    (words r).card = Nat.multinomial univ (hist r) := by
  have h := accepted r (words r) (fun c hc => (mem_filter.mp hc).2)
  have hu : (univ.filter fun e : Equiv.Perm R => draw r e ∈ words r) = univ := by
    ext e
    simp [words, hist_draw]
  rw [hu, card_univ, Fintype.card_perm] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos univ (hist r))
  rw [← h, Nat.multinomial_spec, sum_hist]

variable {G : Type} [Fintype G] [DecidableEq G]
def part (g : R → G) (c : R → T) (j : G) : Fiber g j → T := fun x => c x.val

def grouped (g : R → G) (c : R → T) :=
  univ.filter fun w : R → T => ∀ j, part g w j ∈ words (part g c j)

def split (g : R → G) (c : R → T) :
    ↥(grouped g c) ≃ (∀ j, ↥(words (part g c j))) where
  toFun w j := ⟨part g w.val j, (mem_filter.mp w.property).2 j⟩
  invFun a := ⟨fun i => (a (g i)).val ⟨i, rfl⟩, mem_filter.mpr ⟨mem_univ _, by
    intro j
    have hx : part g (fun i => (a (g i)).val ⟨i, rfl⟩) j = (a j).val := by
      funext ⟨i, hi⟩
      subst j
      rfl
    rw [hx]
    exact (a j).property⟩⟩
  left_inv _ := rfl
  right_inv a := by
    funext j
    apply Subtype.ext
    funext ⟨i, hi⟩
    subst j
    rfl

theorem grouped_card (g : R → G) (c : R → T) :
    (grouped g c).card = ∏ j, Nat.multinomial univ (hist (part g c j)) := by
  simpa only [Fintype.card_coe, Fintype.card_pi, words_card] using
    Fintype.card_congr (split g c)

end Seven.PoolLaw

namespace Seven.PoolLaw
open Seven.RoleMatching
variable {R T G : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  [Fintype G] [DecidableEq G]

omit [DecidableEq R] [Fintype T] in
theorem hist_parts (g : R → G) (c : R → T) (t : T) :
    hist c t = ∑ j, hist (part g c j) t := by
  unfold hist
  rw [← Fintype.card_sigma]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨g x.val, ⟨⟨x.val, rfl⟩, x.property⟩⟩
    invFun := fun x => ⟨x.2.val.val, x.2.property⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨j, ⟨⟨i, hi⟩, _⟩⟩
      subst j
      rfl }

def good (r : R → T) (g : R → G) (c : R → T) :=
  univ.filter fun e : Equiv.Perm R => draw r e ∈ grouped g c

/-- With a uniform full permutation, successful outcomes divided by all
permutations have probability (product of within-group multinomials) divided
by the aggregate multinomial. No independence of individual ranks is used. -/
theorem hypergeometric (r : R → T) (g : R → G) (c : R → T)
    (balance : hist c = hist r) :
    (good r g c).card * Nat.multinomial univ (hist r) =
      (Fintype.card R).factorial * ∏ j, Nat.multinomial univ (hist (part g c j)) := by
  have ok : ∀ w ∈ grouped g c, hist w = hist r := by
    intro w hw
    rw [← balance]
    funext t
    rw [hist_parts g w, hist_parts g c]
    exact sum_congr rfl fun j _ =>
      congrFun (mem_filter.mp ((mem_filter.mp hw).2 j)).2 t
  unfold good
  rw [accepted r _ ok, grouped_card, mul_right_comm,
    Nat.multinomial_spec, sum_hist]

omit [DecidableEq R] in
/-- The unused role contributes exactly the binomial denominator for the spares.
Use a dedicated group containing only this role in the destination profile. -/
theorem spare_split (r : R → Option T) :
    Nat.multinomial univ (hist r) =
      (Fintype.card R).choose (hist r none) *
        Nat.multinomial univ (fun t => hist r (some t)) := by
  let a := fun t : T => hist r (some t)
  let m := hist r none
  have he : Fintype.card R = (∑ t, a t) + m := by
    rw [← sum_hist r, Fintype.sum_option, add_comm]
  apply Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos univ (hist r))
  rw [Nat.multinomial_spec, sum_hist, Fintype.prod_option]
  change (Fintype.card R).factorial =
    (m.factorial * ∏ i, (a i).factorial) *
      ((Fintype.card R).choose m * Nat.multinomial univ a)
  rw [he]
  conv_lhs => rw [← Nat.add_choose_mul_factorial_mul_factorial, ← Nat.multinomial_spec univ a]
  ac_rfl

#print axioms hypergeometric
#print axioms spare_split
end Seven.PoolLaw
