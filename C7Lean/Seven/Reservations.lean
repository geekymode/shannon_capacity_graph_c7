import Seven.Front
namespace Seven.Reservations
variable {R : Type}

/-- Read the reserved prefix in order. A false bit returns that place
to the queue, ahead of the untouched suffix. -/
def release : List Bool → List R → List R × List R
  | [], xs => ([],xs)
  | _ :: _, [] => ([],[])
  | b :: bs, x :: xs =>
    let (used,free) := release bs xs
    if b then (x :: used,free) else (used,x :: free)

theorem split (bs : List Bool) (xs : List R) (h : bs.length ≤ xs.length) :
    (release bs xs).1.length = bs.countP id ∧
    ((release bs xs).1 ++ (release bs xs).2).Perm xs := by
  induction bs generalizing xs with
  | nil => simp [release]
  | cons b bs ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      obtain ⟨len,perm⟩ := ih xs (by simpa using h)
      cases b
      · simp only [release, Bool.false_eq_true, ↓reduceIte, List.countP_cons, id_eq,
          Nat.add_zero, len, true_and]
        exact List.perm_middle.trans (perm.cons x)
      · simp [release, len, perm.cons x]

def demand (ms : List (List Bool)) := (ms.map (List.countP id)).sum

def run : List (List Bool) → List R → List R × List R
  | [],xs => ([],xs)
  | b :: bs,xs =>
    let (now,free) := release b xs
    let (later,spare) := run bs free
    (now ++ later,spare)

/-- Every child can reserve the full prefix, even after earlier releases. -/
def Fits : List (List Bool) → List R → Prop
  | [],_ => True
  | b :: bs,xs => b.length ≤ xs.length ∧ Fits bs (release b xs).2

theorem allocation (ms : List (List Bool)) (xs : List R) (s : ℕ)
    (width : ∀ b ∈ ms, b.length ≤ s)
    (size : xs.length = demand ms + s) :
    Fits ms xs ∧ (run ms xs).1.length = demand ms ∧
    (run ms xs).2.length = s ∧ ((run ms xs).1 ++ (run ms xs).2).Perm xs := by
  induction ms generalizing xs with
  | nil => simpa [Fits,run,demand] using size
  | cons b bs ih =>
    have hw := width b (by simp)
    have hb : b.length ≤ xs.length := by omega
    obtain ⟨len,perm⟩ := split b xs hb
    have hc := perm.length_eq
    rw [List.length_append, len, size] at hc
    have d : demand (b :: bs) = b.countP id + demand bs := by simp [demand]
    obtain ⟨fit,used,spare,rest⟩ := ih (release b xs).2
      (fun a ha => width a (by simp [ha])) (by omega)
    simp only [Fits,run,List.length_append,len,used,d,List.append_assoc]
    exact ⟨⟨hb,fit⟩,True.intro,spare,(rest.append_left _).trans perm⟩

def ranks (ms : List (List Bool)) (s : ℕ) :=
  (run ms (List.finRange (demand ms + s))).1

theorem ranks_ok (ms : List (List Bool)) (s : ℕ)
    (h : ∀ b ∈ ms, b.length ≤ s) :
    (ranks ms s).length = demand ms ∧ (ranks ms s).Nodup := by
  obtain ⟨_,l,_,p⟩ := allocation ms (List.finRange (demand ms + s)) s h
    List.length_finRange
  exact ⟨l,(p.nodup_iff.mpr (List.nodup_finRange _)).of_append_left⟩

def used (ms : List (List Bool)) (s : ℕ) (h : ∀ b ∈ ms, b.length ≤ s) :
    Fin (demand ms) ↪ Fin (demand ms + s) where
  toFun i := (ranks ms s).get (Fin.cast (ranks_ok ms s h).1.symm i)
  inj' := by
    intro i j he
    have e := (ranks_ok ms s h).2.get_inj_iff.mp he
    exact Fin.ext (congrArg (fun k : Fin (ranks ms s).length => k.val) e)

abbrev Pool := Fin 36
abbrev Places (d : Pool → ℕ) (s : ℕ) (i : Pool) := Fin (d i + s)

/-- One reindexing per pool, for an arbitrary payoff on all pools together. -/
theorem joint (d : Pool → ℕ) (s : ℕ)
    (u v : ∀ i, Fin (d i) ↪ Places d s i)
    (pay : (∀ i, Fin (d i) → Places d s i) → ℝ) :
    ∑ σ : (∀ i, Equiv.Perm (Places d s i)), pay (fun i => σ i ∘ u i) =
    ∑ σ : (∀ i, Equiv.Perm (Places d s i)), pay (fun i => σ i ∘ v i) := by
  have extn := fun i => Equiv.Perm.exists_extending_pair (v i) (u i)
    (v i).injective (u i).injective
  choose τ hτ using extn
  let shift (i : Pool) : Equiv.Perm (Equiv.Perm (Places d s i)) :=
    { toFun := fun σ => (τ i).trans σ
      invFun := fun σ => (τ i).symm.trans σ
      left_inv := by intro σ; ext x; simp
      right_inv := by intro σ; ext x; simp }
  apply Fintype.sum_equiv (Equiv.piCongrRight shift)
  intro σ
  apply congrArg pay
  funext i k
  change σ i (u i k) = σ i (τ i (v i k))
  rw [hτ]

/-- Each child has n copies, six request sites per copy, up to 192
policies per site, and three assigned ranks per policy in a given pool.
Unused positions are false, including all padding. -/
abbrev Template (n : ℕ) := Fin (n * (6 * 192 * 3)) → Bool

def mask {n : ℕ} (t : Template n) :=
  List.ofFn t ++ List.replicate (n * 4096 - n * (6 * 192 * 3)) false

theorem width {n : ℕ} (t : Template n) : (mask t).length = n * 4096 := by
  simp only [mask,List.length_append,List.length_ofFn,List.length_replicate]
  omega

abbrev Step (n : ℕ) := List (Pool → Template n)

def masks {n : ℕ} (a : Step n) (i : Pool) := a.map fun t => mask (t i)
def loads {n : ℕ} (a : Step n) (i : Pool) := demand (masks a i)

theorem widths {n : ℕ} (a : Step n) (i : Pool) :
    ∀ b ∈ masks a i, b.length ≤ n * 4096 := by
  intro b hb
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  exact (width _).le

def placement {n : ℕ} (a : Step n) (i : Pool) :
    Fin (loads a i) ↪ Places (loads a) (n * 4096) i :=
  used (masks a i) _ (widths a i)

theorem enough {n : ℕ} (a : Step n) (i : Pool) :
    Fits (masks a i) (List.finRange (loads a i + n * 4096)) ∧
    (run (masks a i) (List.finRange (loads a i + n * 4096))).2.length = n * 4096 := by
  have h := allocation (masks a i) (List.finRange (loads a i + n * 4096))
    _ (widths a i) List.length_finRange
  exact ⟨h.1,h.2.2.1⟩

theorem compress {n : ℕ} (a : Step n)
    (pay : (∀ i, Fin (loads a i) → Places (loads a) (n * 4096) i) → ℝ) :
    ∑ σ : (∀ i, Equiv.Perm (Places (loads a) (n * 4096) i)),
      pay (fun i => σ i ∘ placement a i) =
    ∑ σ : (∀ i, Equiv.Perm (Places (loads a) (n * 4096) i)),
      pay (fun i => σ i ∘ Fin.castLE (Nat.le_add_right (loads a i) (n * 4096))) :=
  joint _ _ (placement a)
    (fun i => ⟨_, Fin.castLE_injective (Nat.le_add_right (loads a i) (n * 4096))⟩) pay

#print axioms enough
#print axioms compress
end Seven.Reservations
