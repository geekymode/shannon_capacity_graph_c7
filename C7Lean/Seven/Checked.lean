import Seven.Tables
import Seven.Margin
namespace Shannon.Balance
theorem weighted_margin :
    (total : ℝ) * (1 / 10^13) ≤
      (rows.map fun r => (weight r : ℝ) * Real.log ((top r : ℝ) / bottom r)).sum := by
  have h := Seven.weighted weight top bottom rows (by
    intro r hr
    obtain ⟨_,_,_,_,hw,hb,_,_,_,hg⟩ := gains r hr
    exact ⟨hw,hb,hg⟩)
  rw [mass_checked] at h
  exact h
end Shannon.Balance
#print axioms Shannon.Balance.weighted_margin
