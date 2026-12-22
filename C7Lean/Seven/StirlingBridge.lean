import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Seven.StepLaw
import Seven.Adaptive

/-!
Non-asymptotic Stirling and multinomial entropy bounds bridging the exact
finite permutation counts in `Seven.PoolLaw` and `Seven.Reservations` to
continuous Shannon entropy (`n log n`) with explicit `O(log(N + 1))` error.
All proofs use pure kernel reasoning and standard axioms only.
-/

open Finset Real
noncomputable section
namespace Seven.StirlingBridge

/-- Elementary non-asymptotic lower bound: `n log n - n ≤ log(n!)` for all `n : ℕ`.
With Lean's convention `log 0 = 0`, this holds at `n = 0` with equality. -/
theorem log_factorial_ge (n : ℕ) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
    by_cases hk : k = 0
    · subst hk; simp
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hratio : log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
      rw [Real.log_div hk1pos.ne' hkpos.ne'] at hratio
      have hmul : (k : ℝ) * (log ((k : ℝ) + 1) - log k) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hratio hkpos.le
        have h2 : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by
          field_simp [hkpos.ne']
          ring
        linarith
      push_cast
      linarith

/-- Elementary non-asymptotic upper bound: `log(n!) ≤ (n + 1) log(n + 1) - n` for all `n : ℕ`. -/
theorem log_factorial_le (n : ℕ) :
    log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * log ((n : ℝ) + 1) - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlow : 1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ ≤
        log (((k : ℝ) + 2) / ((k : ℝ) + 1)) :=
      Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
    rw [Real.log_div hk2.ne' hk1.ne'] at hlow
    have hmul : 1 ≤ ((k : ℝ) + 2) * (log ((k : ℝ) + 2) - log ((k : ℝ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hlow hk2.le
      have h2 : ((k : ℝ) + 2) * (1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹) = 1 := by
        field_simp [hk1.ne', hk2.ne']
        ring
      linarith
    have h2eq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    push_cast
    rw [h2eq]
    linarith

/-- Useful corollary with explicit `log(n + 1)` slack at `n log n - n`. -/
theorem log_factorial_le_slack (n : ℕ) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + log ((n : ℝ) + 1) + 1 := by
  have h := log_factorial_le n
  by_cases hn : n = 0
  · subst hn; simp
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hratio : log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn1 hnpos)
    rw [Real.log_div hn1.ne' hnpos.ne'] at hratio
    have hmul : (n : ℝ) * (log ((n : ℝ) + 1) - log n) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hratio hnpos.le
      have h2 : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by
        field_simp [hnpos.ne']
        ring
      linarith
    linarith

/-- Empirical unnormalized Shannon entropy of a nonnegative count vector `f` on `s`. -/
def empEntropy {ι : Type*} (s : Finset ι) (f : ι → ℕ) : ℝ :=
  (∑ i ∈ s, (f i : ℝ)) * log (∑ i ∈ s, (f i : ℝ)) -
    ∑ i ∈ s, (f i : ℝ) * log (f i : ℝ)

/-- Exact identity relating `log(multinomial s f)` to factorials. -/
theorem log_multinomial_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    log (Nat.multinomial s f : ℝ) =
      log ((∑ i ∈ s, f i).factorial : ℝ) - ∑ i ∈ s, log ((f i).factorial : ℝ) := by
  have hprod_pos : (0 : ℝ) < ∏ i ∈ s, ((f i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hspec : (Nat.multinomial s f : ℝ) * (∏ i ∈ s, ((f i).factorial : ℝ)) =
      ((∑ i ∈ s, f i).factorial : ℝ) := by
    have hm := Nat.multinomial_spec s f
    exact_mod_cast (by rw [mul_comm]; exact hm :
      Nat.multinomial s f * ∏ i ∈ s, (f i).factorial = (∑ i ∈ s, f i).factorial)
  have hmul_pos : (0 : ℝ) < (Nat.multinomial s f : ℝ) := by
    have hne : (Nat.multinomial s f : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hspec
      exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' hspec.symm
    exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
  have hlog := congrArg Real.log hspec
  rw [Real.log_mul hmul_pos.ne' hprod_pos.ne',
      Real.log_prod (fun i _ => (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')] at hlog
  linarith

/-- Non-asymptotic lower bound on `log(Nat.multinomial s f)` in terms of `empEntropy`. -/
theorem log_multinomial_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    empEntropy s f - (s.card : ℝ) * (log ((∑ i ∈ s, f i : ℕ) + 1) + 1) ≤
      log (Nat.multinomial s f : ℝ) := by
  rw [log_multinomial_eq]
  have hnum := log_factorial_ge (∑ i ∈ s, f i)
  have hden : ∑ i ∈ s, log ((f i).factorial : ℝ) ≤
      ∑ i ∈ s, ((f i : ℝ) * log (f i : ℝ) - (f i : ℝ) + log ((∑ j ∈ s, f j : ℕ) + 1) + 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := log_factorial_le_slack (f i)
    have hle : (f i : ℝ) + 1 ≤ ((∑ j ∈ s, f j : ℕ) : ℝ) + 1 := by
      have : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      exact_mod_cast Nat.add_le_add_right this 1
    have hlogle : log ((f i : ℝ) + 1) ≤ log (((∑ j ∈ s, f j : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) hle
    linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hden
  unfold empEntropy
  have hcast : ((∑ i ∈ s, f i : ℕ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by push_cast; rfl
  rw [hcast] at hnum hden ⊢
  linarith

/-- Non-asymptotic upper bound on `log(Nat.multinomial s f)` in terms of `empEntropy`. -/
theorem log_multinomial_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    log (Nat.multinomial s f : ℝ) ≤
      empEntropy s f + log (((∑ i ∈ s, f i : ℕ) : ℝ) + 1) + 1 := by
  rw [log_multinomial_eq]
  have hnum := log_factorial_le_slack (∑ i ∈ s, f i)
  have hden : ∑ i ∈ s, ((f i : ℝ) * log (f i : ℝ) - (f i : ℝ)) ≤
      ∑ i ∈ s, log ((f i).factorial : ℝ) :=
    Finset.sum_le_sum fun i _ => log_factorial_ge (f i)
  rw [Finset.sum_sub_distrib] at hden
  unfold empEntropy
  have hcast : ((∑ i ∈ s, f i : ℕ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by push_cast; rfl
  rw [hcast] at hnum ⊢
  linarith

/-- Non-asymptotic upper bound on `log(Nat.choose (d + s) s)` (the spare-position factor). -/
theorem log_choose_le (d s : ℕ) :
    log ((d + s).choose s : ℝ) ≤
      ((d + s : ℕ) : ℝ) * log ((d + s : ℕ) : ℝ)
        - (d : ℝ) * log (d : ℝ) - (s : ℝ) * log (s : ℝ)
        + log (((d + s : ℕ) : ℝ) + 1) + 1 := by
  have hspec : ((d + s).choose s : ℝ) * ((d.factorial : ℝ) * (s.factorial : ℝ)) =
      ((d + s).factorial : ℝ) := by
    have h1 : (d + s).choose s * (s.factorial * d.factorial) = (d + s).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left s d)
      rw [mul_assoc] at this
      simpa [Nat.add_sub_cancel] using this
    exact_mod_cast (by linarith : (d + s).choose s * (d.factorial * s.factorial) = (d + s).factorial)
  have hpos : (0 : ℝ) < ((d + s).choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left s d))
  have hlog := congrArg Real.log hspec
  rw [Real.log_mul hpos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
  have hnum := log_factorial_le_slack (d + s)
  have hd := log_factorial_ge d
  have hs := log_factorial_ge s
  have hcast : ((d + s : ℕ) : ℝ) = (d : ℝ) + (s : ℝ) := by push_cast; rfl
  linarith

/-- Exact logarithmic lower bound on `Seven.Reservations.chance a r g c` for one 36-pool
reservation step, bridging exact finite multinomials to continuous empirical entropies
with explicit logarithmic slack. -/
theorem log_chance_ge {n : ℕ} (a : Seven.Reservations.Step n)
    (r : ∀ i, Fin (Seven.Reservations.loads a i) → Fin 2)
    {G : Type} [Fintype G] [DecidableEq G]
    (g : ∀ i, Seven.Reservations.Space a i → G)
    (c : ∀ i, Seven.Reservations.Space a i → Option (Fin 2)) :
    (∑ i : Seven.Reservations.Pool,
      ((∑ j : G,
        (empEntropy univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j))
          - (Fintype.card (Option (Fin 2)) : ℝ) *
              (log ((∑ t : Option (Fin 2),
                Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j) t : ℕ) + 1) + 1)))
      - ((((Seven.Reservations.loads a i + n * 4096 : ℕ) : ℝ) *
            log ((Seven.Reservations.loads a i + n * 4096 : ℕ) : ℝ)
          - (Seven.Reservations.loads a i : ℝ) * log (Seven.Reservations.loads a i : ℝ)
          - (n * 4096 : ℕ) * log ((n * 4096 : ℕ) : ℝ)
          + log (((Seven.Reservations.loads a i + n * 4096 : ℕ) : ℝ) + 1) + 1)
        + (empEntropy univ (Seven.PoolLaw.hist (r i))
          + log (((∑ t : Fin 2, Seven.PoolLaw.hist (r i) t : ℕ) : ℝ) + 1) + 1))))
    ≤ log (Seven.Reservations.chance a r g c) := by
  unfold Seven.Reservations.chance Seven.Reservations.numer Seven.Reservations.denom
  have hnum_pos : ∀ i : Seven.Reservations.Pool,
      (0 : ℝ) < ∏ j : G, (Nat.multinomial univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j)) : ℝ) := by
    intro i
    apply Finset.prod_pos
    intro j _
    have hpos : 0 < Nat.multinomial univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j)) := by
      rw [← Seven.PoolLaw.words_card]
      exact Finset.card_pos.mpr ⟨Seven.PoolLaw.part (g i) (c i) j, by simp [Seven.PoolLaw.words]⟩
    exact_mod_cast hpos
  have hden_pos : ∀ i : Seven.Reservations.Pool,
      (0 : ℝ) < ((Seven.Reservations.loads a i + n * 4096).choose (n * 4096) : ℝ) *
        (Nat.multinomial univ (Seven.PoolLaw.hist (r i)) : ℝ) := by
    intro i
    apply mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _)))
    have hpos : 0 < Nat.multinomial univ (Seven.PoolLaw.hist (r i)) := by
      rw [← Seven.PoolLaw.words_card]
      exact Finset.card_pos.mpr ⟨r i, by simp [Seven.PoolLaw.words]⟩
    exact_mod_cast hpos
  have hne : (∏ i : Seven.Reservations.Pool,
      ∏ j : G, (Nat.multinomial univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j)) : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ => hnum_pos i).ne'
  have hDne : (∏ i : Seven.Reservations.Pool,
      ((Seven.Reservations.loads a i + n * 4096).choose (n * 4096) : ℝ) *
        (Nat.multinomial univ (Seven.PoolLaw.hist (r i)) : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ => hden_pos i).ne'
  simp only [Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_div hne hDne,
      Real.log_prod (fun i _ => (hnum_pos i).ne'),
      Real.log_prod (fun i _ => (hden_pos i).ne'),
      ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1 : log (∏ j : G, (Nat.multinomial univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j)) : ℝ)) =
      ∑ j : G, log (Nat.multinomial univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j)) : ℝ) :=
    Real.log_prod fun j _ => by
      have hpos : 0 < Nat.multinomial univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j)) := by
        rw [← Seven.PoolLaw.words_card]
        exact Finset.card_pos.mpr ⟨Seven.PoolLaw.part (g i) (c i) j, by simp [Seven.PoolLaw.words]⟩
      exact (Nat.cast_pos.mpr hpos).ne'
  have h2 : log (((Seven.Reservations.loads a i + n * 4096).choose (n * 4096) : ℝ) *
      (Nat.multinomial univ (Seven.PoolLaw.hist (r i)) : ℝ)) =
      log ((Seven.Reservations.loads a i + n * 4096).choose (n * 4096) : ℝ) +
      log (Nat.multinomial univ (Seven.PoolLaw.hist (r i)) : ℝ) := by
    have hc : (0 : ℝ) < ((Seven.Reservations.loads a i + n * 4096).choose (n * 4096) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
    have hm : (0 : ℝ) < (Nat.multinomial univ (Seven.PoolLaw.hist (r i)) : ℝ) := by
      have hpos : 0 < Nat.multinomial univ (Seven.PoolLaw.hist (r i)) := by
        rw [← Seven.PoolLaw.words_card]
        exact Finset.card_pos.mpr ⟨r i, by simp [Seven.PoolLaw.words]⟩
      exact_mod_cast hpos
    exact Real.log_mul hc.ne' hm.ne'
  rw [h1, h2]
  have hnum_ge : ∑ j : G,
      (empEntropy univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j))
        - (Fintype.card (Option (Fin 2)) : ℝ) *
            (log ((∑ t : Option (Fin 2),
              Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j) t : ℕ) + 1) + 1)) ≤
      ∑ j : G, log (Nat.multinomial univ (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j)) : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    simpa only [Finset.card_univ] using
      log_multinomial_ge (univ : Finset (Option (Fin 2)))
        (Seven.PoolLaw.hist (Seven.PoolLaw.part (g i) (c i) j))
  have hch_le := log_choose_le (Seven.Reservations.loads a i) (n * 4096)
  simp only [Nat.cast_mul] at hch_le
  have hmn_le := log_multinomial_le (univ : Finset (Fin 2)) (Seven.PoolLaw.hist (r i))
  linarith

#print axioms log_factorial_ge
#print axioms log_factorial_le
#print axioms log_multinomial_ge
#print axioms log_multinomial_le
#print axioms log_chance_ge
end Seven.StirlingBridge
