import Seven.Adaptive
import Seven.LayerBound
import Seven.StirlingBridge
import Seven.RoleTrace

/-!
Bridges the adaptive 36-pool reservation process (`Seven.Reservations.Tree` /
`Seven.Reservations.adaptive`) and compiled coupled-request traces
(`Seven.Coupled.extension_mass`) directly to `Shannon.capacity (SimpleGraph.cycleGraph 7)`
and to non-asymptotic Stirling/entropy bounds (`Seven.StirlingBridge.log_chance_ge`).
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Seven.AdaptiveCapacity
open Seven.Reservations Seven.LayerBound Seven.Alignment Seven.StirlingBridge Seven.Coupled

/-- An adaptive 36-pool reservation tree whose expected realized partial-code
weight exceeds `1` directly implies `t < Shannon.capacity (SimpleGraph.cycleGraph 7)`. -/
theorem capacity_of_adaptive_tree
    {n : ℕ} {Ω : Type} [Fintype Ω] {I : Ω → Type} [∀ ω, Fintype (I ω)]
    (P : ∀ ω, Shannon.Partial (SimpleGraph.cycleGraph 7) (I ω) n)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {t : ℝ} (hn : 0 < n) (ht : 1 ≤ t)
    {b x : ℝ} {qs : List ℝ} (hb : 0 ≤ b)
    (tr : Tree b qs x)
    (hgain : 1 < qs.prod * b)
    (hrealize : x ≤ ∑ ω, p ω * (P ω).weight t) :
    t < Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  have hx : 1 < x := hgain.trans_le (adaptive hb tr).2
  apply Shannon.by_average P p hp h1 hn ht
  exact Real.log_pos (hx.trans_le hrealize)

/-- Specializes `capacity_of_adaptive_tree` to the 36-pool layer parameters
(`L = 10^24 - 1`, per-layer rate `log(1 + 1/10^12) - loss36`, boundary charge
`boundary`), closing the endpoint comparison in Lean. -/
theorem capacity_of_adaptive_layers
    {n : ℕ} {Ω : Type} [Fintype Ω] {I : Ω → Type} [∀ ω, Fintype (I ω)]
    (P : ∀ ω, Shannon.Partial (SimpleGraph.cycleGraph 7) (I ω) n)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    {t S : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (hS : 0 < S)
    {L : ℕ} (hL : (L : ℝ) = 10^24 - 1)
    {x : ℝ}
    (tr : Tree (exp (-(S * boundary)))
      (List.replicate L (exp (S * (log (1 + 1 / 10^12) - loss36)))) x)
    (hrealize : x ≤ ∑ ω, p ω * (P ω).weight t) :
    t < Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  apply capacity_of_adaptive_tree P p hp h1 hn ht (exp_pos _).le tr _ hrealize
  rw [List.prod_replicate, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [Real.one_lt_exp_iff]
  have hend := endpoint hL
  have hpos : (0 : ℝ) < S * (L * (log (1 + 1 / 10^12) - loss36) - boundary) :=
    mul_pos hS (lt_trans (by norm_num) hend)
  linarith

/-- Connects a compiled marked coupled-request trace (`Seven.Coupled.Marked`) directly to
its non-asymptotic Stirling entropy lower bound: whenever the empirical entropy sum minus
the explicit `O(log(N+1))` finite-sample slack is at least `log q` (for `0 < q`), every
continuation bounded below by `b ≥ 0` on passing draws has expected value at least `q * b`. -/
theorem coupled_entropy_step {n : ℕ} (xs : List (Marked n))
    {G : Type} [Fintype G] [DecidableEq G]
    (g : ∀ i, Space (layout xs) i → G)
    (c : ∀ i, Space (layout xs) i → Option (Fin 2))
    (counts : ∀ i t, Seven.PoolLaw.hist (c i) (some t) =
      (xs.map fun x => (labels x i).count t).sum)
    (f : Draw (layout xs) → ℝ) {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (hent : log q ≤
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
            + log (((∑ t : Fin 2, Seven.PoolLaw.hist (roles xs i) t : ℕ) : ℝ) + 1) + 1))))
    (cont : ∀ e ∈ pass (layout xs) (roles xs) g c, b ≤ f e) :
    q * b ≤
      (∑ e ∈ pass (layout xs) (roles xs) g c, f e) /
        Fintype.card (Draw (layout xs)) := by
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
  have hq_le : q ≤ chance (layout xs) (roles xs) g c :=
    (Real.log_le_log_iff hq hch_pos).mp (hent.trans (log_chance_ge (layout xs) (roles xs) g c))
  exact (mul_le_mul_of_nonneg_right hq_le hb).trans
    (extension_mass xs g c counts f b cont)

#print axioms capacity_of_adaptive_tree
#print axioms capacity_of_adaptive_layers
#print axioms coupled_entropy_step
end Seven.AdaptiveCapacity
