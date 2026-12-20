import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Shannon
variable {V : Type} (G : SimpleGraph V)

/-- A zero-error code indexed by messages. This is independence in the strong power. -/
def Safe {I : Type} {n : ℕ} (f : I → Fin n → V) : Prop :=
  ∀ i j, i ≠ j → ∃ k, f i k ≠ f j k ∧ ¬ G.Adj (f i k) (f j k)

def HasCode (n m : ℕ) : Prop := ∃ f : Fin m → Fin n → V, Safe G f

def rates : Set ℝ :=
  {r | ∃ n m : ℕ, 0 < n ∧ HasCode G n m ∧ r = (m : ℝ) ^ (n : ℝ)⁻¹}

def capacity : ℝ := sSup (rates G)

theorem safe_hasCode {n : ℕ} {I : Type} [Fintype I] {f : I → Fin n → V}
    (h : Safe G f) : HasCode G n (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  exact ⟨fun i => f (e i), fun i j hij => h _ _ (e.injective.ne hij)⟩

theorem rates_bounded [Fintype V] : BddAbove (rates G) := by
  classical
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨n,m,hn,⟨f,h⟩,rfl⟩
  have inj : Function.Injective f := by
    intro i j he
    by_contra ne
    obtain ⟨k,hk,_⟩ := h i j ne
    exact hk (congrFun he k)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at bound
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  exact_mod_cast bound

theorem rate_le [Fintype V] {n m : ℕ} (hn : 0 < n) (h : HasCode G n m) :
    (m : ℝ) ^ (n : ℝ)⁻¹ ≤ capacity G :=
  le_csSup (rates_bounded G) ⟨n,m,hn,h,rfl⟩

theorem lower [Fintype V] {n m : ℕ} {t : ℝ} (_ht : 0 ≤ t)
    (hn : 0 < n) (h : HasCode G n m) (hm : t^n < m) : t < capacity G := by
  refine lt_of_lt_of_le ?_ (rate_le G hn h)
  by_contra! hh
  have hp := pow_le_pow_left₀ (by positivity) hh n
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at hp
  exact hm.not_ge hp

structure Partial (I : Type) (n : ℕ) where
  fixed : I → Finset (Fin n)
  word : I → Fin n → V
  apart : ∀ i j, i ≠ j → ∃ k, k ∈ fixed i ∧ k ∈ fixed j ∧
    word i k ≠ word j k ∧ ¬ G.Adj (word i k) (word j k)

variable {G} {I : Type} [Fintype I] {n : ℕ}
namespace Partial
variable (P : Partial G I n)
def size (i : I) := (P.fixed i).card
def weight (t : ℝ) := ∑ i, (t ^ P.size i)⁻¹

omit [Fintype I] in
theorem size_le (i : I) : P.size i ≤ n := by
  simpa [size] using Finset.card_le_univ (P.fixed i)

theorem fill {j : ℕ} (hj : n ≤ j) (m : I → ℕ)
    (hc : ∀ i, HasCode G (j - P.size i) (m i)) : HasCode G j (∑ i, m i) := by
  classical
  choose enc good using hc
  let A (i : I) := (P.fixed i).map (Fin.castLEEmb hj)
  let e (i : I) : ↥((A i)ᶜ) ≃ Fin (j - P.size i) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Finset.card_map]; rfl)
  let f (a : Σ i, Fin (m i)) (k : Fin j) :=
    if h : k ∈ (A a.1)ᶜ then enc a.1 a.2 (e a.1 ⟨k,h⟩)
    else P.word a.1 ⟨k.val % n, by
      have hk := Finset.notMem_compl.mp h
      obtain ⟨r,_,_⟩ := Finset.mem_map.mp hk
      exact Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
  have onFixed (i : I) (b : Fin (m i)) (k : Fin n) (hk : k ∈ P.fixed i) :
      f ⟨i,b⟩ (Fin.castLE hj k) = P.word i k := by
    have h : Fin.castLE hj k ∈ A i := Finset.mem_map.mpr ⟨k,hk,rfl⟩
    simp [f, h, Nat.mod_eq_of_lt k.isLt]
  have safe : Safe G f := by
    rintro ⟨i,a⟩ ⟨l,b⟩ ne
    by_cases h : i = l
    · subst l
      obtain ⟨k,hk,ha⟩ := good i a b (by intro eq; subst b; exact ne rfl)
      obtain ⟨⟨z,hz⟩,he⟩ := (e i).surjective k
      refine ⟨z, ?_⟩
      simp only [f, dite_eq_left hz, he]
      exact ⟨hk,ha⟩
    · obtain ⟨k,h1,h2,h3,h4⟩ := P.apart i l h
      exact ⟨Fin.castLE hj k, by rw [onFixed i a k h1, onFixed l b k h2]; exact ⟨h3,h4⟩⟩
  simpa [Fintype.card_sigma] using safe_hasCode G safe

end Partial
end Shannon
