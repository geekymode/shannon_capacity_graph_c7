import Seven.MatchedSchedule
import Seven.Reservations
import Seven.Coupled

/-! Small checks for a spare rank, a reused instruction and a released rank. -/
namespace Seven.MatchingExamples
open Seven.PoolLaw Seven.GlobalMatching
open Finset

def labels (i : Fin 5) : Option Bool :=
  if i.val = 4 then none else some (decide (i.val % 2 = 0))

def groups (i : Fin 5) : Fin 3 := ⟨i.val / 2, by omega⟩

/-- Two active groups each require one true and one false. The fifth place is
a spare. Exactly 16 of the 120 permutations work, with probability 2/15. -/
theorem two_groups : (good labels groups labels).card = 16 := by
  have h := hypergeometric labels groups labels rfl
  have a : Nat.multinomial univ (hist labels) = 30 := by decide +kernel
  have b : (∏ j, Nat.multinomial univ (hist (part groups labels j))) = 4 := by
    decide +kernel
  rw [a, b, Fintype.card_fin] at h
  norm_num at h
  omega

/-- A repeated read of a single fair Boolean instruction has mass 1/2.
Charging independent draws would give the erroneous value 1/4. -/
theorem shared :
    mass (D := Unit) (A := fun _ => Bool) (fun _ _ => 1/2)
      (fun _ => ({true} : Finset Bool) ∩ {true}) = 1/2 := by
  simp [mass]

theorem conflict :
    mass (D := Unit) (A := fun _ => Bool) (fun _ _ => 1/2)
      (fun _ => ({true} : Finset Bool) ∩ {false}) = 0 := by
  simp [mass]

/-- Two children each use the first and third of four reserved ranks.
The second child receives rank 1, which the first child released. -/
theorem reuse_released :
    Seven.Reservations.run [[true, false, true, false], [true, false, true, false]]
      (List.range 8) = ([0, 2, 1, 4], [3, 5, 6, 7]) := by
  decide +kernel

/-- The second ordinary choice in menu 6 requests pool 110 twice. -/
theorem repeated_pool :
    (Seven.Front.menu6.rows[1]?).map Seven.Coupled.ordinary = some [110, 110] := by
  decide +kernel

/-- Paired query 32 removes both distinguished factors and private tree 23. -/
theorem paired_parent :
    (Seven.Coupled.pairs[32]?).map Seven.Coupled.paired = some [2] := by
  decide +kernel

#print axioms repeated_pool
#print axioms paired_parent
#print axioms reuse_released
#print axioms two_groups
#print axioms shared
#print axioms conflict
end Seven.MatchingExamples
