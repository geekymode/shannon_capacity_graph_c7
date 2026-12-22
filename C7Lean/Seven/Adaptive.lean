import Seven.StepLaw
open Finset
noncomputable section
namespace Seven.Reservations
open Seven.PoolLaw

abbrev Draw {n : ℕ} (a : Step n) := ∀ i, Equiv.Perm (Space a i)

variable {n : ℕ} (a : Step n) (r : ∀ i, Fin (loads a i) → Fin 2)
  {G : Type} [Fintype G] [DecidableEq G]
  (g : ∀ i, Space a i → G) (c : ∀ i, Space a i → Option (Fin 2))

def pass : Finset (Draw a) := Fintype.piFinset fun i =>
  good (label (placement a i) (r i)) (g i) (c i)

def denom : ℕ := ∏ i, (loads a i + n * 4096).choose (n * 4096) *
  Nat.multinomial univ (hist (r i))

def numer : ℕ := ∏ i, ∏ j, Nat.multinomial univ (hist (part (g i) (c i) j))
def chance : ℝ := (numer a g c : ℝ) / denom a r

theorem positive : 0 < denom a r := by
  unfold denom
  apply prod_pos
  intro i _
  apply Nat.mul_pos (Nat.choose_pos (Nat.le_add_left _ _))
  rw [← words_card]
  exact card_pos.mpr ⟨r i,by simp [words]⟩

theorem probability (balance : ∀ i t, hist (c i) (some t) = hist (r i) t) :
    chance a r g c = ((pass a r g c).card : ℝ) / Fintype.card (Draw a) := by
  have h : (pass a r g c).card * denom a r = Fintype.card (Draw a) * numer a g c := by
    unfold Draw
    rw [Fintype.card_pi]
    simp only [Fintype.card_perm,Space,Places,Fintype.card_fin]
    exact step_count a r g c balance
  unfold chance
  rw [div_eq_div_iff (by exact_mod_cast (positive a r).ne')
      (by exact_mod_cast (Fintype.card_pos (α := Draw a)).ne'), mul_comm]
  exact_mod_cast h.symm

theorem lower (balance : ∀ i t, hist (c i) (some t) = hist (r i) t)
    (f : Draw a → ℝ) (b : ℝ) (h : ∀ e ∈ pass a r g c, b ≤ f e) :
    chance a r g c * b ≤ (∑ e ∈ pass a r g c, f e) / Fintype.card (Draw a) := by
  rw [probability a r g c balance, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using (sum_le_sum h : (∑ _e ∈ pass a r g c, b) ≤ ∑ e ∈ pass a r g c, f e)

/-- A finite tree of conditional expectations. A descendant can use a
different trace, grouping and destination profile for each passing outcome.
The list gives a uniform lower bound per remaining level. A failed draw
contributes zero. No condition is imposed on its descendants. -/
inductive Tree (b : ℝ) : List ℝ → ℝ → Prop
  | leaf (x : ℝ) (h : b ≤ x) : Tree b [] x
  | node {n : ℕ} (a : Step n) (r : ∀ i, Fin (loads a i) → Fin 2)
      {G : Type} [Fintype G] [DecidableEq G]
      (g : ∀ i, Space a i → G) (c : ∀ i, Space a i → Option (Fin 2))
      (balance : ∀ i t, hist (c i) (some t) = hist (r i) t)
      (q : ℝ) (qs : List ℝ) (hq : 0 ≤ q) (bound : q ≤ chance a r g c)
      (f : Draw a → ℝ) (sub : ∀ e ∈ pass a r g c, Tree b qs (f e)) :
      Tree b (q :: qs) ((∑ e ∈ pass a r g c, f e) / Fintype.card (Draw a))

theorem feasible (bal : ∀ i t, hist (c i) (some t) = hist (r i) t) :
    (pass a r g c).Nonempty := by
      have h : 0 < chance a r g c := by
        apply div_pos _ (by exact_mod_cast positive a r)
        apply Nat.cast_pos.mpr
        unfold numer
        apply prod_pos
        intro i _
        apply prod_pos
        intro j _
        rw [← words_card]
        exact card_pos.mpr ⟨part (g i) (c i) j,by simp [words]⟩
      rw [probability a r g c bal] at h
      apply card_pos.mp
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_div] at h
      exact lt_irrefl _ h

theorem adaptive {b x : ℝ} {qs : List ℝ} (hb : 0 ≤ b) (tr : Tree b qs x) :
    0 ≤ qs.prod * b ∧ qs.prod * b ≤ x := by
  induction tr with
  | leaf x h => simpa using And.intro hb h
  | @node n a r G inst dec g c bal q qs hq bound f sub ih =>
    have pos := feasible a r g c bal
    obtain ⟨e,he⟩ := pos
    have h0 := (ih e he).1
    rw [List.prod_cons,mul_assoc]
    exact ⟨mul_nonneg hq h0, (mul_le_mul_of_nonneg_right bound h0).trans
      (lower a r g c bal f _ (fun z hz => (ih z hz).2))⟩

#print axioms probability
#print axioms adaptive
end Seven.Reservations
