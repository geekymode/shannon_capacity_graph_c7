import Seven.Front
import Seven.LayerBound
open Finset Real
open scoped Classical
noncomputable section
namespace Seven.Front
open Seven.MatchedSchedule Seven.GlobalMatching Seven.Alignment Seven.LayerBound

def rate : ℝ := 325885255925 / 100000000000

/-- The rate used in this conditional theorem is the exact schedule threshold. -/
theorem rate_eq : rate = 3258852559250000000000000000000 / (10 : ℝ)^30 := by
  norm_num [rate]

/-- Conditional interface for addresses sampled from the exported menus.
The history model and its growth and comparison bounds are still required. -/
theorem capacity_of_front
    {D H T G : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
    (menu : D → {m : Menu // m ∈ menus}) {R : D → Type}
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (U : H → ∀ i, Finset (Action (menu i).val)) (X : H → ∀ i, Action (menu i).val → Profile (R i) T G)
    {n : ℕ} (f : H → Word (Fin 7) (Fin n))
    (compare : ∀ a b, Compatible (tests U X a) (tests U X b) →
      Replay (SimpleGraph.cycleGraph 7) (f a) (f b) (a = b))
    (hn : 0 < n)
    {I : ℕ → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (parent : ∀ k, I (k+1) → I k) (w : ∀ k, I k → ℝ)
    {S : ℝ} (hs : 0 < S) {L : ℕ} (hL : (L : ℝ) = 10^24 - 1)
    (seed : exp (-(S * boundary)) ≤ ∑ x, w 0 x)
    (grow : ∀ k, k < L → ∀ x,
      exp (S * (log (1 + 1 / 10^12) - loss36)) * w k x ≤
        ∑ y ∈ univ.filter (fun y => parent k y = x), w (k+1) y)
    (leaves : I L ≃ H)
    (terminal : ∀ y, w L y ≤
      (∏ i, ∑ a ∈ U (leaves y) i, prob (menu i).val a * ratio (X (leaves y) i a)) *
        wordWeight rate (f (leaves y))) :
    rate < Shannon.capacity (SimpleGraph.cycleGraph 7) := by
  exact capacity_of_layers (fun i => prob (menu i).val)
    (fun i a => ((normalized (menu i).property).1 a).le)
    (fun i => (normalized (menu i).property).2)
    U X f compare hn (by norm_num [rate]) parent w hs hL seed grow leaves terminal

#print axioms capacity_of_front
end Seven.Front
