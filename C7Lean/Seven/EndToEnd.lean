import Seven.AdaptiveCapacity
import Seven.TernarySoundness

/-!
Capstone end-to-end bridge connecting:
1. Compiled coupled-request traces (`Seven.Coupled.Marked`) with exact role histograms
   and non-asymptotic Stirling/entropy bounds (`Seven.StirlingBridge.log_chance_ge`)
   into multi-layer adaptive reservation trees (`Seven.Reservations.Tree`) and directly
   to `Shannon.capacity (SimpleGraph.cycleGraph 7)`.
2. Ternary box-packing soundness (`Seven.TernarySoundness.disjoint_boxes_iff_sep`)
   directly to `Shannon.Partial (SimpleGraph.cycleGraph 7)`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Seven.EndToEnd

open Seven.Reservations Seven.LayerBound Seven.StirlingBridge Seven.Coupled
open Seven.AdaptiveCapacity Seven.TernarySoundness

/-- Non-asymptotic Stirling entropy lower bound for a compiled marked coupled-request
step `(xs, g, c)`. By `Seven.StirlingBridge.log_chance_ge`, this quantity is always
`≤ Real.log (Seven.Reservations.chance (layout xs) (roles xs) g c)`. -/
def entropyLower {n : ℕ} (xs : List (Marked n))
    {G : Type} [Fintype G] [DecidableEq G]
    (g : ∀ i, Space (layout xs) i → G)
    (c : ∀ i, Space (layout xs) i → Option (Fin 2)) : ℝ :=
  ∑ i : Pool,
    ((∑ j : G,
      (empEntropy univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j))
        - (Fintype.card (Option (Fin 2)) : ℝ) *
            (log ((∑ t : Option (Fin 2),
              Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j) t : ℕ) + 1) + 1)))
    - ((((loads (layout xs) i + n * 4096 : ℕ) : ℝ) *
          log ((loads (layout xs) i + n * 4096 : ℕ) : ℝ)
        - (loads (layout xs) i : ℝ) * log (loads (layout xs) i : ℝ)
        - (n * 4096 : ℕ) * log ((n * 4096 : ℕ) : ℝ)
        + log (((loads (layout xs) i + n * 4096 : ℕ) : ℝ) + 1) + 1)
      + (empEntropy univ (Seven.PoolLaw.hist (roles xs i))
        + log (((∑ t : Fin 2, Seven.PoolLaw.hist (roles xs i) t : ℕ) : ℝ) + 1) + 1)))

/-- An adaptive multi-layer tree where every internal step is a compiled coupled-request
trace `xs : List (Marked n)` verified by its exact role histogram and Stirling entropy
lower bound `entropyLower xs g c`. -/
inductive CoupledTree (b : ℝ) : List ℝ → ℝ → Prop
  | leaf (x : ℝ) (h : b ≤ x) : CoupledTree b [] x
  | step {n : ℕ} (xs : List (Marked n))
      {G : Type} [Fintype G] [DecidableEq G]
      (g : ∀ i, Space (layout xs) i → G)
      (c : ∀ i, Space (layout xs) i → Option (Fin 2))
      (counts : ∀ i t, Seven.PoolLaw.hist (c i) (some t) =
        (xs.map fun x => (labels x i).count t).sum)
      (q : ℝ) (qs : List ℝ) (hq : 0 < q)
      (hent : log q ≤ entropyLower xs g c)
      (f : Draw (layout xs) → ℝ)
      (sub : ∀ e ∈ pass (layout xs) (roles xs) g c, CoupledTree b qs (f e)) :
      CoupledTree b (q :: qs)
        ((∑ e ∈ pass (layout xs) (roles xs) g c, f e) / Fintype.card (Draw (layout xs)))

/-- Every Stirling-entropy-verified `CoupledTree` compiles directly into a
`Seven.Reservations.Tree` by discharging role balance via `Seven.Coupled.histogram`
and step probability bounds via `Seven.StirlingBridge.log_chance_ge`. -/
theorem CoupledTree.to_tree {b x : ℝ} {qs : List ℝ} (ct : CoupledTree b qs x) :
    Seven.Reservations.Tree b qs x := by
  induction ct with
  | leaf x h => exact Seven.Reservations.Tree.leaf x h
  | @step n xs G inst dec g c counts q qs hq hent f sub ih =>
    have hbal : ∀ i t, Seven.PoolLaw.hist (c i) (some t) =
        Seven.PoolLaw.hist (roles xs i) t := fun i t => by
      rw [counts i t, histogram xs i t]
    have hch_pos : 0 < chance (layout xs) (roles xs) g c := by
      unfold chance numer
      apply div_pos _ (by exact_mod_cast positive (layout xs) (roles xs))
      apply Nat.cast_pos.mpr
      apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j _
      rw [← Seven.PoolLaw.words_card]
      exact Finset.card_pos.mpr ⟨Seven.PoolLaw.part (g i) (c i) j, by simp [Seven.PoolLaw.words]⟩
    have hbound : q ≤ chance (layout xs) (roles xs) g c :=
      (Real.log_le_log_iff hq hch_pos).mp (hent.trans (log_chance_ge (layout xs) (roles xs) g c))
    exact Seven.Reservations.Tree.node (layout xs) (roles xs) g c hbal q qs hq.le hbound f ih

/-- End-to-end capacity theorem from an `L = 10^24 - 1` layer `CoupledTree`:
connects compiled coupled-request traces + exact role histograms + non-asymptotic
Stirling entropy bounds + 36-pool layer constants directly to `Shannon.capacity C_7`. -/
theorem capacity_of_coupled_layers
    {n : ℕ} {Ω : Type} [Fintype Ω] {I : Ω → Type} [∀ ω, Fintype (I ω)]
    (P : ∀ ω, Shannon.Partial (SimpleGraph.cycleGraph 7) (I ω) n)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {t S : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (hS : 0 < S)
    {L : ℕ} (hL : (L : ℝ) = 10^24 - 1)
    {x : ℝ}
    (ct : CoupledTree (exp (-(S * boundary)))
      (List.replicate L (exp (S * (log (1 + 1 / 10^12) - loss36)))) x)
    (hrealize : x ≤ ∑ ω, p ω * (P ω).weight t) :
    t < Shannon.capacity (SimpleGraph.cycleGraph 7) :=
  capacity_of_adaptive_layers P p hp h1 hn ht hS hL ct.to_tree hrealize

/-- Bridges ternary box-packing soundness (`Seven.TernarySoundness`) to
`Shannon.Partial (SimpleGraph.cycleGraph 7)`:
given a block encoding of non-wildcard ternary letters into `C_7^d` where separated
ternary letter pairs (`sepLetter a b = true`) map to non-adjacent `C_7^d` words, any
pairwise box-disjoint family of ternary words of length `m` yields a valid
`Shannon.Partial (SimpleGraph.cycleGraph 7)` of length `m * d` fixing exactly the
non-wildcard blocks. -/
def partial_of_ternary_boxes {I : Type} {m d : ℕ} (hd : 0 < d)
    (W : I → Fin m → Letter)
    (disj : ∀ i j, i ≠ j → ∃ k : Fin m, ∀ q : QClass,
      inBox q (W i k) = true → inBox q (W j k) = false)
    (enc : Fin m → Letter → Fin d → Fin 7)
    (sep_sound : ∀ (k : Fin m) (a b : Letter), sepLetter a b = true →
      ∃ r : Fin d, enc k a r ≠ enc k b r ∧
        ¬ (SimpleGraph.cycleGraph 7).Adj (enc k a r) (enc k b r)) :
    Shannon.Partial (SimpleGraph.cycleGraph 7) I (m * d) where
  fixed i := univ.filter fun p : Fin (m * d) =>
    W i ⟨p.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm m d))⟩ ≠ Letter.Star
  word i p := enc ⟨p.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm m d))⟩
    (W i ⟨p.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm m d))⟩)
    ⟨p.val % d, Nat.mod_lt p.val hd⟩
  apart i j hij := by
    obtain ⟨k, hk⟩ := disj i j hij
    have hsep : sepLetter (W i k) (W j k) = true :=
      (disjoint_boxes_iff_sep (W i k) (W j k)).mp hk
    have hni : W i k ≠ Letter.Star := by
      intro hstar
      rw [hstar] at hsep
      cases W j k <;> simp [sepLetter] at hsep
    have hnj : W j k ≠ Letter.Star := by
      intro hstar
      rw [hstar] at hsep
      cases W i k <;> simp [sepLetter] at hsep
    obtain ⟨r, hne, hnadj⟩ := sep_sound k (W i k) (W j k) hsep
    have hlt : k.val * d + r.val < m * d := by
      calc k.val * d + r.val
          < k.val * d + d := Nat.add_lt_add_left r.isLt _
        _ = (k.val + 1) * d := by ring
        _ ≤ m * d := Nat.mul_le_mul_right d k.isLt
    refine ⟨⟨k.val * d + r.val, hlt⟩, ?_, ?_, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have hdiv : (k.val * d + r.val) / d = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      simpa [hdiv] using hni
    · simp only [mem_filter, mem_univ, true_and]
      have hdiv : (k.val * d + r.val) / d = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      simpa [hdiv] using hnj
    · have hdiv : (k.val * d + r.val) / d = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : (k.val * d + r.val) % d = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      simpa [hdiv, hmod] using hne
    · have hdiv : (k.val * d + r.val) / d = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : (k.val * d + r.val) % d = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      simpa [hdiv, hmod] using hnadj

#print axioms CoupledTree.to_tree
#print axioms capacity_of_coupled_layers
#print axioms partial_of_ternary_boxes
end Seven.EndToEnd
