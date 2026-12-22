import Seven.MatchedSchedule
import Seven.Loss

/-!
A local-to-global bound for a tree of partial proposals. Each child is counted
under one parent only. The transition inequalities may depend on the prefix,
so the argument does not multiply unconditional success probabilities.
-/
open Finset Real
open scoped Classical
noncomputable section
namespace Seven.LayerBound
open Seven.MatchedSchedule Seven.GlobalMatching Seven.Alignment

/-- Prefix sets may differ at each level. The sum at level zero already
includes any charges that are paid once at the boundary. -/
theorem telescope {I : ℕ → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (parent : ∀ k, I (k+1) → I k) (w : ∀ k, I k → ℝ)
    (a b : ℝ) (L : ℕ) (seed : exp b ≤ ∑ x, w 0 x)
    (grow : ∀ k, k < L → ∀ x, exp a * w k x ≤
      ∑ y ∈ univ.filter (fun y => parent k y = x), w (k+1) y) :
    exp (L * a + b) ≤ ∑ y, w L y := by
  induction L with
  | zero => simpa using seed
  | succ l ih =>
    have hl := ih (fun k hk => grow k (Nat.lt_succ_of_lt hk))
    rw [Nat.cast_succ, show (↑l + 1) * a + b = a + (↑l * a + b) by ring, exp_add]
    refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans ?_
    rw [mul_sum, ← sum_fiberwise univ (parent l) (w (l+1))]
    exact sum_le_sum fun x _ => grow l l.lt_succ_self x

/-- The conservative per-layer loss used by the 36-pool replay. -/
def loss36 : ℝ :=
  (4 + 2100 * (2 + 294912) * (7/5) + 294912 * 124) / 10^40

/-- This includes the extra unit allowed for the finite rounding cost. -/
def boundary : ℝ := 12 + 4 * 2100 * (7/5) + 1

theorem endpoint {L : ℕ} (hL : (L : ℝ) = 10^24 - 1) :
    (10:ℝ)^10 < L * (log (1 + 1 / 10^12) - loss36) - boundary := by
  rw [hL]
  have m := mul_lt_mul_of_pos_left Seven.Loss.rho
    (show (0:ℝ) < 10^24 - 1 by norm_num)
  unfold loss36 boundary
  linarith only [m]

/-- A local extension criterion for the seven-cycle.
This does not assert that the exported numerical schedule satisfies the
prefix, terminal or comparison hypotheses. -/
theorem capacity_of_layers
    {D H T G : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    {A R : D → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (p : ∀ i, A i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (h1 : ∀ i, ∑ a, p i a = 1)
    (U : H → ∀ i, Finset (A i)) (X : H → ∀ i, A i → Profile (R i) T G)
    {n : ℕ} (f : H → Word (Fin 7) (Fin n))
    (compare : ∀ a b, Compatible (tests U X a) (tests U X b) →
      Replay (SimpleGraph.cycleGraph 7) (f a) (f b) (a = b))
    {t : ℝ} (hn : 0 < n) (ht : 1 ≤ t)
    {I : ℕ → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (parent : ∀ k, I (k+1) → I k) (w : ∀ k, I k → ℝ)
    {S : ℝ} (hs : 0 < S) {L : ℕ} (hL : (L : ℝ) = 10^24 - 1)
    (seed : exp (-(S * boundary)) ≤ ∑ x, w 0 x)
    (grow : ∀ k, k < L → ∀ x,
      exp (S * (log (1 + 1 / 10^12) - loss36)) * w k x ≤
        ∑ y ∈ univ.filter (fun y => parent k y = x), w (k+1) y)
    (leaves : I L ≃ H)
    (terminal : ∀ y, w L y ≤
      (∏ i, ∑ a ∈ U (leaves y) i, p i a * ratio (X (leaves y) i a)) *
        wordWeight t (f (leaves y))) :
    t < Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  apply capacity_of_profiles p hp h1 U X f compare hn ht
  have pos := mul_pos hs (lt_trans (by norm_num : (0:ℝ) < 10^10) (endpoint hL))
  have bound := telescope parent w _ _ L seed grow
  refine lt_of_lt_of_le (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr ?_) bound) ?_
  · convert pos using 1; ring
  · unfold score
    rw [← Equiv.sum_comp leaves]
    exact sum_le_sum fun y _ => terminal y

#print axioms telescope
#print axioms endpoint
#print axioms capacity_of_layers
end Seven.LayerBound
