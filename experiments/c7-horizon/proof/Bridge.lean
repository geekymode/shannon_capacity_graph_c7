import Seven.Capacity

/-- Eliminate the custom capacity definition. The conclusion uses only a
finite set of words and the coordinatewise strong-product adjacency test. -/
theorem extract_words {t : ℝ} (h : t < Shannon.capacity (SimpleGraph.cycleGraph 7)) :
    ∃ n : ℕ, 0 < n ∧ ∃ S : Finset (Fin n → Fin 7),
      t < (S.card : ℝ) ^ (n : ℝ)⁻¹ ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ¬ ∀ k, x k = y k ∨ (SimpleGraph.cycleGraph 7).Adj (x k) (y k) := by
  classical
  have ne : (Shannon.rates (SimpleGraph.cycleGraph 7)).Nonempty :=
    ⟨_, 1, 1, by decide, ⟨fun _ _ => 0, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩, rfl⟩
  obtain ⟨r, ⟨n, m, hn, ⟨f, hf⟩, rfl⟩, hr⟩ := exists_lt_of_lt_csSup ne h
  have inj : Function.Injective f := by
    intro i j e
    by_contra hij
    obtain ⟨k, hk, _⟩ := hf i j hij
    exact hk (congrFun e k)
  refine ⟨n, hn, Finset.univ.image f, ?_, ?_⟩
  · simpa only [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] using hr
  · intro x hx y hy diff adj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, hk, ha⟩ := hf i j (fun e => diff (congrArg f e))
    exact (adj k).elim hk ha

#print axioms extract_words
