import Seven.Coupled
open Seven.Reservations
namespace Seven.Coupled

/-- One instruction at a site, or no request. A pair is one instruction.
The assignment of physical sites is external to this type. -/
structure Request where
  policy : Fin 192
  pools : List ℤ
  valid : ∃ options, catalog[policy.val]? = some options ∧ pools ∈ options

def need (q : Option Request) (i : Pool) : ℕ :=
  match q with
  | none => 0
  | some r => r.pools.count (key i)

theorem small (q : Option Request) (i : Pool) : need q i ≤ 3 := by
  cases q with
  | none => simp [need]
  | some r =>
    obtain ⟨os,h,hr⟩ := r.valid
    have hm : r.pools ∈ catalog.flatten :=
      List.mem_flatten.mpr ⟨os,List.mem_of_getElem? h,hr⟩
    have hv := List.all_eq_true.mp manifest.2.2.2.2.2.2.2.2.2.2 _ hm
    exact le_trans (List.count_le_length) (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1)

abbrev Address := (Fin 6 × Fin 192) × Fin 3
abbrev Child (n : ℕ) := Fin n → Fin 6 → Option Request

def encode (n : ℕ) : (Fin n × Address) ≃ Fin (n * (6 * 192 * 3)) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans
      finProdFinEquiv

def bit (q : Option Request) (i : Pool) (p : Fin 192) (j : Fin 3) : Bool :=
  match q with
  | none => false
  | some r => decide (p = r.policy ∧ j.val < need (some r) i)

def compile {n : ℕ} (x : Child n) (i : Pool) : Template n := fun k =>
  let (a, (site,p), j) := (encode n).symm k
  bit (x a site) i p j

theorem bit_count (q : Option Request) (i : Pool) :
    (∑ p, ∑ j, if bit q i p j then 1 else 0 : ℕ) = need q i := by
  cases q with
  | none => simp [bit,need]
  | some r =>
    rw [Finset.sum_eq_single r.policy]
    · simp only [bit, true_and, decide_eq_true_eq, Fin.sum_univ_three]
      have h := small (some r) i
      simp only [Fin.val_zero,Fin.val_one]
      change (if 0 < need (some r) i then 1 else 0) +
        (if 1 < need (some r) i then 1 else 0) +
        (if 2 < need (some r) i then 1 else 0) = _
      split_ifs <;> omega
    · intro p _ hp
      simp [bit,hp]
    · simp

theorem count_bits (xs : List Bool) :
    xs.countP id = (xs.map fun b => if b then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih,Nat.add_comm]

theorem exact_load {n : ℕ} (x : Child n) (i : Pool) :
    (mask (compile x i)).countP id = ∑ a, ∑ s, need (x a s) i := by
  simp only [mask,List.countP_append,List.countP_replicate,id_eq,Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  rw [count_bits,List.map_ofFn,List.sum_ofFn,← Equiv.sum_comp (encode n)]
  simp only [Function.comp_apply, compile, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp_rw [bit_count]

def trace {n : ℕ} (xs : List (Child n)) : Step n := xs.map compile

def requested {n : ℕ} (xs : List (Child n)) (i : Pool) :=
  (xs.map fun x => ∑ a, ∑ s, need (x a s) i).sum

theorem demand_eq {n : ℕ} (xs : List (Child n)) (i : Pool) :
    loads (trace xs) i = requested xs i := by
  simp [loads,masks,trace,demand,requested,Function.comp_def,exact_load]

/-- Physical supply may be specified separately. Equality of counts is
enough to run every child without rank collisions. -/
theorem reserve {n : ℕ} (xs : List (Child n)) (i : Pool) :
    let free := List.finRange (requested xs i + n * 4096)
    let ms := masks (trace xs) i
    Fits ms free ∧ (run ms free).1.Nodup ∧
    (run ms free).1.length = requested xs i ∧ (run ms free).2.length = n * 4096 := by
  intro free ms
  have size : free.length = demand ms + n * 4096 := by
    rw [List.length_finRange,← demand_eq]; rfl
  obtain ⟨fit,len,spare,p⟩ := allocation ms free _ (widths (trace xs) i) size
  exact ⟨fit,(p.nodup_iff.mpr (List.nodup_finRange _)).of_append_left,
    len.trans (demand_eq xs i),spare⟩

#print axioms exact_load
#print axioms reserve
end Seven.Coupled
