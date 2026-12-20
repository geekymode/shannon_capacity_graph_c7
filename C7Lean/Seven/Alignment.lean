import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Seven.Capacity

set_option autoImplicit false
namespace Seven.Alignment
variable {V I J A B L R C : Type} {G : SimpleGraph V}

abbrev Word (V I : Type) := I → Option V

def Apart (G : SimpleGraph V) (x y : Word V I) : Prop :=
  ∃ i a b, x i = some a ∧ y i = some b ∧ a ≠ b ∧ ¬ G.Adj a b

def Code (G : SimpleGraph V) (f : A → Word V I) : Prop :=
  ∀ a b, a ≠ b → Apart G (f a) (f b)

def Writes (x : Word V I) (p : J → I) (w : Word V J) : Prop :=
  ∀ j a, w j = some a → x (p j) = some a

variable {x y : Word V I}

theorem transport {p : J → I} {u v : Word V J}
    (h : Apart G u v) (a : Writes x p u) (b : Writes y p v) : Apart G x y := by
  obtain ⟨j,r,s,hr,hs,ne,na⟩ := h
  exact ⟨p j,r,s,a j r hr,b j s hs,ne,na⟩

theorem productCode {f : A → Word V I} {g : B → Word V J}
    (hf : Code G f) (hg : Code G g) :
    Code G (fun z : A × B => Sum.elim (f z.1) (g z.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  by_cases e : a = c
  · subst c
    obtain ⟨i,hi⟩ := hg b d (fun s => h (by rw [s]))
    exact ⟨Sum.inr i,hi⟩
  · obtain ⟨i,hi⟩ := hf a c e
    exact ⟨Sum.inl i,hi⟩

theorem unionCode {D : A → Type} {f : ∀ a, D a → Word V I}
    (inside : ∀ a, Code G (f a))
    (cross : ∀ a b, a ≠ b → ∀ r s, Apart G (f a r) (f b s)) :
    Code G (fun z : Sigma D => f z.1 z.2) := by
  rintro ⟨a,r⟩ ⟨b,s⟩ h
  by_cases e : a = b
  · subst b
    exact inside a r s (fun t => h (by rw [t]))
  · exact cross a b e r s

def toPartial {n : ℕ} [Inhabited V] {f : A → Word V (Fin n)}
    (h : Code G f) : Shannon.Partial G A n where
  fixed a := Finset.univ.filter (fun i => (f a i).isSome)
  word a i := (f a i).getD default
  apart a b ne := by
    obtain ⟨i,r,s,hr,hs,d,t⟩ := h a b ne
    exact ⟨i, by simp [hr], by simp [hs], by simpa [hr,hs] using d,
      by simpa [hr,hs] using t⟩

theorem complete {n : ℕ} {f : A → Word V (Fin n)}
    (h : Code G f) (u : A → Fin n → V)
    (fill : ∀ a i r, f a i = some r → u a i = r) : Shannon.Safe G u := by
  intro a b ne
  obtain ⟨i,r,s,hr,hs,d,t⟩ := h a b ne
  exact ⟨i, by rw [fill a i r hr,fill b i s hs]; exact ⟨d,t⟩⟩

inductive Witness (G : SimpleGraph V) (x y : Word V I) : Prop where
  | fixed (h : Apart G x y)
  | joint {D K : Type} {f : D → Word V K} {a b : D} {p : K → I}
      (h : Code G f) (ne : a ≠ b) (u : Writes x p (f a)) (v : Writes y p (f b))

theorem Witness.apart (w : Witness G x y) : Apart G x y := by
  cases w with
  | fixed h => exact h
  | joint h ne u v => exact transport (h _ _ ne) u v

def kind (p q : Bool) : Fin 3 := if p then (if q then 2 else 1) else 0

theorem coupled {f : A → Word V J} {a b : A} {p : J → I}
    (h : Code G f) (u : Writes x p (f a)) (v : Writes y p (f b))
    (s t : A → Bool) (diff : s a ≠ s b ∨ (s a = true ∧ s b = true ∧ t a ≠ t b)) :
    Witness G x y := by
  have e : kind (s a) (t a) ≠ kind (s b) (t b) := by
    revert diff
    generalize s a = i, s b = j, t a = k, t b = l
    cases i <;> cases j <;> cases k <;> cases l <;> decide
  exact .joint h (fun z => e (by rw [z])) u v

abbrev Tags (L R : Type) := ℕ → Option (L × R)

def First (a b : Tags L R) : Prop :=
  ∃ i l r s, (∀ j, j < i → a j = b j) ∧
    a i = some (l,r) ∧ b i = some (l,s) ∧ r ≠ s

theorem location {a b : Tags L R} (h : a = b ∨ First a b)
    (i : ℕ) (prior : ∀ j, j < i → a j = b j) :
    (a i).map Prod.fst = (b i).map Prod.fst := by
  rcases h with h | ⟨j,l,r,s,pre,u,v,ne⟩
  · rw [h]
  rcases lt_trichotomy i j with lt | eq | gt
  · rw [pre i lt]
  · subst j
    rw [u,v]
    rfl
  · have t := prior j gt
    rw [u,v] at t
    exact (ne (congrArg Prod.snd (Option.some.inj t))).elim

def AtStep {D : Type} (time : C → ℕ → ℕ) (a b : C → ℕ → D) (t : ℕ) :=
  ∀ c i, time c i = t → a c i = b c i

def places {K : Type} (schedule : C → ℕ → L → K) (a : C → Tags L R)
    (c : C) (i : ℕ) : Option (L × K) :=
  ((a c i).map Prod.fst).map (fun l => (l, schedule c i l))

/-- A finite comparison derivation. P records the data returned to the caller.
The sequence state can include the remaining pool order and consumed places.
At a node the clock orders the supply marks of each copy. -/
inductive Replay (G : SimpleGraph V) (x y : Word V I) : Prop → Prop where
  | done {P : Prop} (h : P) : Replay G x y P
  | witness {P : Prop} (h : Witness G x y) : Replay G x y P
  | bind {P Q : Prop} (p : Replay G x y P)
      (q : P → Replay G x y Q) : Replay G x y Q
  | children {D K : Type} (n : ℕ) (a b : ℕ → D) (reserve : ℕ → D → K)
      (start : a 0 = b 0)
      (child : ∀ i, i < n → a i = b i → reserve i (a i) = reserve i (b i) →
        Replay G x y (a (i+1) = b (i+1))) :
      Replay G x y (a n = b n)
  | node {C L R K : Type} (a b : C → Tags L R) (time : C → ℕ → ℕ)
      (order : ∀ c, StrictMono (time c)) (schedule : C → ℕ → L → K)
      (test : ∀ c, a c = b c ∨ Witness G x y ∨ First (a c) (b c))
      (batch : ∀ t, (∀ s, s < t → AtStep time a b s) →
        AtStep time (places schedule a) (places schedule b) t →
        Replay G x y (AtStep time a b t)) : Replay G x y (a = b)

theorem Replay.agree {P : Prop} (d : Replay G x y P) (hn : ¬ Apart G x y) : P := by
  induction d with
  | done h => exact h
  | witness h => exact (hn h.apart).elim
  | bind _ _ ih next => exact next ih
  | children n a b reserve start _ ih =>
    have go : ∀ i, i ≤ n → a i = b i := by
      intro i
      induction i with
      | zero => exact fun _ => start
      | succ i step =>
        intro h
        have e := step (Nat.le_of_succ_le h)
        exact ih i h e (congrArg (reserve i) e)
    exact go n le_rfl
  | node a b time order schedule test _ ih =>
    have go : ∀ t, AtStep time a b t := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t past =>
        apply ih t past
        intro c i hi
        have ok : a c = b c ∨ First (a c) (b c) := by
          rcases test c with e | w | f
          · exact .inl e
          · exact (hn w.apart).elim
          · exact .inr f
        have prev : ∀ j, j < i → a c j = b c j := by
          intro j hj
          exact past (time c j) (hi ▸ order c hj) c j rfl
        unfold places
        rw [location ok i prev]
    funext c i
    exact go (time c i) c i rfl

theorem readJoint {f : A → Word V J} {a b : A} {p : J → I}
    (h : Code G f) (u : Writes x p (f a)) (v : Writes y p (f b)) :
    Replay G x y (a = b) := by
  by_cases e : a = b
  · exact .done e
  · exact .witness (.joint h e u v)

theorem rows {D K : Type} (a b : C → D) (tags : D → Tags L R)
    (time : C → ℕ → ℕ) (order : ∀ c, StrictMono (time c))
    (schedule : C → ℕ → L → K)
    (test : ∀ c, a c ≠ b c → Witness G x y ∨ First (tags (a c)) (tags (b c)))
    (batch : ∀ t, (∀ s, s < t → AtStep time (tags ∘ a) (tags ∘ b) s) →
      AtStep time (places schedule (tags ∘ a)) (places schedule (tags ∘ b)) t →
      Replay G x y (AtStep time (tags ∘ a) (tags ∘ b) t)) :
    Replay G x y (a = b) := by
  have cmp : ∀ c, tags (a c) = tags (b c) ∨ Witness G x y ∨
      First (tags (a c)) (tags (b c)) := by
    intro c
    by_cases e : a c = b c
    · exact .inl (congrArg tags e)
    · exact .inr (test c e)
  apply Replay.bind (.node (tags ∘ a) (tags ∘ b) time order schedule cmp batch)
  intro he
  by_cases e : a = b
  · exact .done e
  obtain ⟨c,hc⟩ := Function.ne_iff.mp e
  rcases test c hc with w | ⟨i,l,r,s,_,u,v,ne⟩
  · exact .witness w
  · have eq : tags (a c) i = tags (b c) i := congrFun (congrFun he c) i
    rw [u,v] at eq
    exact (ne (congrArg Prod.snd (Option.some.inj eq))).elim

theorem alignment {f : A → Word V I}
    (compare : ∀ a b, Replay G (f a) (f b) (a = b)) : Code G f := by
  intro a b ne
  by_contra h
  exact ne ((compare a b).agree h)

def c7Partial {n : ℕ} {f : A → Word (Fin 7) (Fin n)}
    (d : ∀ a b, Replay (SimpleGraph.cycleGraph 7) (f a) (f b) (a = b)) :
    Shannon.Partial (SimpleGraph.cycleGraph 7) A n := toPartial (alignment d)

end Seven.Alignment
