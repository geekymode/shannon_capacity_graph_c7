import Seven.Capacity

noncomputable section
namespace Shannon.Partial
variable {V I : Type} [Fintype I] {G : SimpleGraph V} {n : ℕ}
variable (P : Partial G I n) {t : ℝ}

theorem size_pos (hw : 1 < P.weight t) (i : I) : 0 < P.size i := by
  classical
  by_contra! h
  have he : P.size i = 0 := Nat.eq_zero_of_le_zero h
  have h0 := Finset.card_eq_zero.mp he
  have only (j : I) (hj : j ≠ i) : False := by
    obtain ⟨k, hk, _⟩ := P.apart i j (Ne.symm hj)
    simp [h0] at hk
  have : P.weight t = 1 := by
    unfold weight
    rw [Fintype.sum_eq_single i (fun j hj => (only j hj).elim), he, pow_zero, inv_one]
  exact hw.ne this.symm

/-- All lengths admit an ordinary code with the recursive growth guarantee.
The proof constructs a separate continuation code for each possible first member. -/
theorem realize [Nonempty V] (hn : 0 < n) (ht : 1 ≤ t) (hw : 1 < P.weight t)
    (j : ℕ) : ∃ M : ℕ, HasCode G j M ∧ t^j * P.weight t ^ (j/n) ≤ (M : ℝ) * t^n := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < n
    · obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨1, ⟨fun _ _ => v, fun i l ne => (ne (Subsingleton.elim _ _)).elim⟩, ?_⟩
      simpa [Nat.div_eq_of_lt hj] using pow_le_pow_right₀ ht hj.le
    have hnj := Nat.le_of_not_gt hj
    have recs (i : I) := ih (j-P.size i) (Nat.sub_lt (by omega) (P.size_pos hw i))
    choose m hc hb using recs
    refine ⟨∑ i, m i, P.fill hnj m hc, ?_⟩
    have hdiv : 1 ≤ j/n := (Nat.le_div_iff_mul_le hn).mpr (by simpa)
    have split : P.weight t ^ (j/n) = P.weight t ^ (j/n-1) * P.weight t := by
      rw [← pow_succ, Nat.sub_add_cancel hdiv]
    rw [split, ← mul_assoc]
    let B := t^j * P.weight t ^ (j/n-1)
    change B * (∑ i, (t ^ P.size i)⁻¹) ≤ _
    rw [Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have ha := (P.size_le i).trans hnj
    have divle : j/n-1 ≤ (j-P.size i)/n := by
      rw [← Nat.sub_mul_div j n 1, mul_one]
      exact Nat.div_le_div_right (Nat.sub_le_sub_left (P.size_le i) j)
    calc
      B * (t ^ P.size i)⁻¹ = t^(j-P.size i) * P.weight t ^ (j/n-1) := by
        unfold B
        rw [mul_right_comm, ← div_eq_mul_inv]
        congr 1
        rw [div_eq_iff (by positivity), ← pow_add,
          Nat.sub_add_cancel ha]
      _ ≤ t^(j-P.size i) * P.weight t ^ ((j-P.size i)/n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw.le divle) (by positivity)
      _ ≤ (m i : ℝ) * t^n := hb i

theorem capacity_gt [Fintype V] [Nonempty V] (hn : 0 < n) (ht : 1 ≤ t)
    (hw : 1 < P.weight t) : t < capacity G := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t^n) hw
  have kpos : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hk
    exact hk.not_ge (one_le_pow₀ ht)
  obtain ⟨M,code,bound⟩ := P.realize hn ht hw (k*n)
  rw [Nat.mul_div_cancel k hn] at bound
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  apply lower G ht0.le (Nat.mul_pos kpos hn) code
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hk (by positivity : 0 < t^(k*n))).trans_le
    bound) (by positivity : 0 ≤ t^n)

end Shannon.Partial
#print axioms Shannon.Partial.capacity_gt
