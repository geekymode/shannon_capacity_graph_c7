import Rules52
namespace Iter52
def letter (x : ℕ) (k : Fin 5) : Fin 7 := ⟨(x / 7^k.val)%7, Nat.mod_lt _ (by decide)⟩
def atom (x : ℕ) : Pattern (Fin 5) := ⟨Finset.univ,letter x⟩
theorem adjtest : ∀ a b : Fin 7, a=b ∨ (SimpleGraph.cycleGraph 7).Adj a b →
    let r := (a.val+7-b.val)%7
    (r==0 || r==1 || r==6) = true := by decide
theorem sep5_apart {x y : ℕ} (h : sep5 x y = true) : apart (atom x) (atom y) := by
  by_contra bad
  have nearK (k : Fin 5) :
      let r := (x / 7^k.val + 7 - (y / 7^k.val)%7)%7
      (r==0 || r==1 || r==6) = true := by
    have a : letter x k = letter y k ∨ graph.Adj (letter x k) (letter y k) := by
      by_contra! hn
      exact bad ⟨k,Finset.mem_univ _,Finset.mem_univ _,hn.1,hn.2⟩
    have e := adjtest _ _ a
    dsimp [letter] at e ⊢
    have eq : (x / 7^k.val + 7 - (y / 7^k.val)%7)%7 =
        ((x / 7^k.val)%7 + 7 - (y / 7^k.val)%7)%7 := by
      have ht : (y / 7^k.val)%7 ≤ 7 := (Nat.mod_lt _ (by decide : 0 < 7)).le
      rw [Nat.add_sub_assoc ht (x / 7^k.val), Nat.add_sub_assoc ht ((x / 7^k.val)%7), Nat.add_mod (x / 7^k.val),
        Nat.add_mod ((x / 7^k.val)%7) (7 - (y / 7^k.val)%7), Nat.mod_mod]
    rw [eq]
    exact e
  have good : near x y = true := by
    simp only [near,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
    exact ⟨nearK 0,nearK 1,nearK 2,nearK 3,nearK 4⟩
  simp [sep5,good] at h

theorem atom_safe {l : List N} (ok : valid5 l = true) :
    (l.map atom).Pairwise apart := by
  simp only [valid5,Bool.and_eq_true] at ok
  exact List.pairwise_map.mpr ((sound_pairs _ _ ok.2).imp (fun h => sep5_apart h))

theorem atom_cross {l r : List N} (ok : l.all (fun a => r.all (sep5 a)) = true) :
    cross (l.map atom) (r.map atom) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact sep5_apart (List.all_eq_true.mp (List.all_eq_true.mp ok u hu) v hv)

theorem unit_lower : lower unit5 ≤ (rate^5)⁻¹ := by
  have h : (↑unit5 : ℝ) * (↑num : ℝ)^5 ≤ (scale : ℝ) * (↑den : ℝ)^5 := by
    exact_mod_cast Nat.div_mul_le_self (scale*den^5) (num^5)
  have e : rate = (num : ℝ) / den := by norm_num [rate,num,den]
  have hs := scale_pos
  have hn : 0 < (num : ℝ) := by norm_num [num]
  have hd : 0 < (den : ℝ) := by norm_num [den]
  rw [e, div_pow, inv_div]
  exact (div_le_div_iff₀ hs (by positivity)).mpr (by rw [mul_comm _ (scale : ℝ)]; exact h)
theorem atom_weight (l : List N) : lower (l.length*unit5) ≤ mass (l.map atom) := by
  have eq : mass (l.map atom) = (l.length:ℝ)*(rate^5)⁻¹ := by
    induction l with
    | nil => simp [mass]
    | cons x l ih =>
      change wt (atom x) + mass (l.map atom) = _
      rw [ih]
      simp [wt,atom,add_mul,add_comm]
  rw [eq,lower,Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left unit_lower (by positivity)
end Iter52
#print axioms Iter52.sep5_apart
#print axioms Iter52.atom_weight
