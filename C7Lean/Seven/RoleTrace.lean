import Seven.ModeLaw
open Seven.Reservations Seven.PoolLaw
namespace Seven.Coupled

/-- A role for each consumed occurrence, in its order within the pool.
Only the extracted needs are constrained here, not legality of the chosen word. -/
structure Marked (n : ℕ) where
  child : Child n
  role : ∀ a s i, Fin (need (child a s) i) → Fin 2

variable {n : ℕ}
def labels (x : Marked n) (i : Pool) :=
  (List.ofFn fun a => (List.ofFn fun s => List.ofFn (x.role a s i)).flatten).flatten

def output (xs : List (Marked n)) (i : Pool) :=
  (xs.map fun x => labels x i).flatten

def layout (xs : List (Marked n)) := trace (xs.map Marked.child)

theorem length_labels (x : Marked n) (i : Pool) :
    (labels x i).length = ∑ a, ∑ s, need (x.child a s) i := by
  simp only [labels,List.length_flatten,List.map_ofFn,Function.comp_def,
    List.length_ofFn,List.sum_ofFn]

theorem length_output (xs : List (Marked n)) (i : Pool) :
    (output xs i).length = loads (layout xs) i := by
  simp only [output,List.length_flatten,List.map_map,Function.comp_def,
    length_labels,layout,demand_eq,requested]

def roles (xs : List (Marked n)) (i : Pool) (k : Fin (loads (layout xs) i)) :=
  (output xs i).get (Fin.cast (length_output xs i).symm k)

theorem unpack (xs : List (Marked n)) (i : Pool) :
    List.ofFn (roles xs i) = output xs i := by
  apply List.ext_getElem
  · rw [List.length_ofFn,length_output]
  · intro k h h'
    rw [List.getElem_ofFn]
    rfl

theorem histogram (xs : List (Marked n)) (i : Pool) (t : Fin 2) :
    hist (roles xs i) t =
    (xs.map fun x => (labels x i).count t).sum := by
  have e : (output xs i).count t = hist (roles xs i) t := by
    rw [← unpack,List.count_eq_countP,List.countP_ofFn]
    unfold hist Seven.RoleMatching.Fiber
    rw [Fintype.card_subtype]
    simp
  rw [← e,output,List.count_flatten,List.map_map]
  rfl

/-- A sufficient per-role condition in terms of list counts, without
requiring a rank injection or supplying a successful permutation. -/
theorem realizable (xs : List (Marked n)) {G : Type} [Fintype G] [DecidableEq G]
    (g : ∀ i, Space (layout xs) i → G)
    (c : ∀ i, Space (layout xs) i → Option (Fin 2))
    (counts : ∀ i t, hist (c i) (some t) =
      (xs.map fun x => (labels x i).count t).sum) :
    (pass (layout xs) (roles xs) g c).Nonempty := by
  apply feasible
  intro i t
  exact (counts i t).trans (histogram xs i t).symm

#print axioms realizable

theorem extension_mass (xs : List (Marked n)) {G : Type} [Fintype G] [DecidableEq G]
    (g : ∀ i, Space (layout xs) i → G)
    (c : ∀ i, Space (layout xs) i → Option (Fin 2))
    (counts : ∀ i t, hist (c i) (some t) =
      (xs.map fun x => (labels x i).count t).sum)
    (f : Draw (layout xs) → ℝ) (b : ℝ)
    (cont : ∀ e ∈ pass (layout xs) (roles xs) g c, b ≤ f e) :
    chance (layout xs) (roles xs) g c * b ≤
      (∑ e ∈ pass (layout xs) (roles xs) g c, f e) /
        Fintype.card (Draw (layout xs)) :=
  lower _ _ _ _ (fun i t => (counts i t).trans (histogram xs i t).symm) _ _ cont

#print axioms extension_mass
end Seven.Coupled
