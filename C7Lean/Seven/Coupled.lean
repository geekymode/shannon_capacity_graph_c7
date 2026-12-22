import Seven.CoupledData
import Seven.Adaptive
open Seven.Front Seven.Reservations
namespace Seven.Coupled

def publicPool (k : ℤ) := decide ((1 ≤ k ∧ k ≤ 18) ∨ (101 ≤ k ∧ k ≤ 118))
def key (i : Pool) : ℤ := if i.val < 18 then i.val + 1 else (i.val : ℤ) + 83

def ordinary (r : Row) : List ℤ :=
  if r.slot < 0 then [] else (parents r).filter publicPool

def paired (p : Pair) : List ℤ :=
  ((p.pools.eraseIdx (max p.j p.k)).eraseIdx (min p.j p.k)).filter publicPool

def variant (r : Row) (w : String) : List ℤ :=
  ((r.pools.zipIdx.filter fun (_,i) =>
    i != r.slot.toNat && w.toList[i]? != some '*').map Prod.fst).filter publicPool

def requests (m : Menu) : List (List ℤ) :=
  m.rows.map ordinary ++ m.vars.flatMap fun v =>
    match m.rows[v.row]? with
    | none => []
    | some r => v.words.map (variant r)

def catalog := menus.map requests ++ pairs.map (fun p => [paired p])

def switches (l : Local) := modes.filter fun v => v.key == l.key

def spent (l : Local) (r : Row) :=
  (((switches l).filter fun v => r.pools == [v.src]).map Mode.mass).sum

def weights (l : Local) (m : Menu) :=
  (m.rows.map fun r => r.mass - spent l r) ++ (switches l).map Mode.mass

def goodLocal (l : Local) : Bool :=
  match menus[l.policy]? with
  | none => false
  | some m =>
    m.rows.all (fun r => r.slot == -1 && decide (spent l r ≤ r.mass)) &&
    (switches l).all (fun v => publicPool v.dst && decide (0 < v.mass) &&
      m.rows.any (fun r => r.pools == [v.src])) &&
    decide ((weights l m).sum = budget) && l.rows.contains l.singleton

def goodPair (p : Pair) : Bool :=
  decide (p.j ≠ p.k ∧ p.j < p.pools.length ∧ p.k < p.pools.length ∧
    p.pools.length ≤ 4 ∧ p.sites.length = 2 ∧ p.sites.Nodup ∧ (paired p).length ≤ 2)

def goodRequest (ks : List ℤ) : Bool :=
  decide (ks.length ≤ 3) && ks.all fun k => (List.finRange 36).any fun i => key i == k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem manifest :
    pairs.length = 43 ∧ localsData.length = 24 ∧ modes.length = 46 ∧
    (localsData.map Local.key).Nodup ∧
    (localsData.flatMap Local.rows).Nodup ∧ (pairs.flatMap Pair.rows).Nodup ∧
    modes.all (fun v => localsData.any (fun l => l.key == v.key)) = true ∧
    localsData.all goodLocal = true ∧ pairs.all goodPair = true ∧
    catalog.length + localsData.length ≤ 192 ∧
    (catalog.flatten).all goodRequest = true := by decide +kernel

theorem mode_budget {l : Local} (hl : l ∈ localsData) {m : Menu}
    (hm : menus[l.policy]? = some m) :
    (weights l m).sum = budget ∧ ∀ r ∈ m.rows, spent l r ≤ r.mass := by
  have h := List.all_eq_true.mp manifest.2.2.2.2.2.2.2.1 l hl
  simp only [goodLocal,hm,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.2,fun r hr => (h.1.1.1 r hr).2⟩

#print axioms mode_budget
end Seven.Coupled
