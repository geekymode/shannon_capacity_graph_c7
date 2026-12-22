/-
  Kernel-checked soundness theorems for ternary box packing, exact leaf dominance,
  and zero-loss binary lifting in the C7 matching-framework construction.

  Self-contained in pure Lean 4 (no Mathlib, no `sorry`, no `native_decide`).
-/

namespace Seven.TernarySoundness

/-- The three ternary cell classes Q = {A, D, N}. -/
inductive QClass where
  | A | D | N
  deriving DecidableEq, Repr

/-- The six ternary packing letters {A, D, N, X, Y, *}. -/
inductive Letter where
  | A | D | N | X | Y | Star
  deriving DecidableEq, Repr

/-- Champagne's full 11-label alphabet on private trees. -/
inductive FullLabel where
  | A | B | D | F | H | N | V | W | X | Y | Z
  deriving DecidableEq, Repr

/-- Embed the five non-wildcard ternary letters into FullLabel. -/
def Letter.toFull? : Letter → Option FullLabel
  | .A => some .A
  | .D => some .D
  | .N => some .N
  | .X => some .X
  | .Y => some .Y
  | .Star => none

/-- Membership of a ternary cell class q ∈ Q in the box S_c of letter c. -/
def inBox (q : QClass) : Letter → Bool
  | .A => q == .A
  | .D => q == .D
  | .N => q == .N
  | .X => q == .D || q == .N
  | .Y => q == .A || q == .N
  | .Star => true

/-- The five unordered separating pairs {AD, AN, DN, AX, DY} on ternary letters. -/
def sepLetter (a b : Letter) : Bool :=
  match a, b with
  | .A, .D | .D, .A => true
  | .A, .N | .N, .A => true
  | .D, .N | .N, .D => true
  | .A, .X | .X, .A => true
  | .D, .Y | .Y, .D => true
  | _, _ => false

/-- Theorem 1: Two ternary letters have disjoint boxes iff they form a separating pair. -/
theorem disjoint_boxes_iff_sep (a b : Letter) :
    (∀ q : QClass, inBox q a = true → inBox q b = false) ↔ sepLetter a b = true := by
  constructor
  · intro h
    cases a <;> cases b <;> first
      | rfl
      | (have := h .A rfl; contradiction)
      | (have := h .D rfl; contradiction)
      | (have := h .N rfl; contradiction)
  · intro h q
    cases a <;> cases b <;> cases q <;> simp_all [inBox, sepLetter]

/-- Non-associative binary join ∘ : Q × Q → Q matching `Core.txt`. -/
def joinQ (a b : QClass) : QClass :=
  match a, b with
  | .A, .N | .N, .D => .A
  | .D, .N | .N, .A => .D
  | _, _ => .N

/-- Map QClass to Core.txt's Nat encoding (A=0, D=1, N=2). -/
def QClass.toNat : QClass → Nat
  | .A => 0
  | .D => 1
  | .N => 2

/-- Core.txt's Nat join function. -/
def coreJoin (a b : Nat) : Nat :=
  if b == 2 then a else if a == 2 then 1 - b else 2

/-- `joinQ` agrees identically with `Core.txt`'s `join` on all 9 pairs. -/
theorem joinQ_eq_coreJoin (a b : QClass) :
    (joinQ a b).toNat = coreJoin a.toNat b.toNat := by
  cases a <;> cases b <;> decide

/-! ### Part 1: Box-disjointness implies coordinatewise separation -/

/-- Membership of a cell word `z : List QClass` in the product box of `w : List Letter`. -/
def inWordBox : List QClass → List Letter → Prop
  | [], [] => True
  | q :: zs, c :: ws => inBox q c = true ∧ inWordBox zs ws
  | _, _ => False

/-- Two letter words are separated if they form a separating pair at some coordinate. -/
def sepWords : List Letter → List Letter → Prop
  | a :: ws₁, b :: ws₂ => sepLetter a b = true ∨ sepWords ws₁ ws₂
  | _, _ => False

/-- Every letter's box is nonempty; in fact, if two letters are not separated,
    they share a common cell class q ∈ Q. -/
theorem not_sep_exists_common (a b : Letter) (h : sepLetter a b = false) :
    ∃ q : QClass, inBox q a = true ∧ inBox q b = true := by
  cases a <;> cases b <;> first | contradiction | exact ⟨.A, rfl, rfl⟩ | exact ⟨.D, rfl, rfl⟩ | exact ⟨.N, rfl, rfl⟩

/-- Theorem 2: Equal-length ternary words with disjoint product boxes must be separated
    at some coordinate by one of the five separating pairs {AD, AN, DN, AX, DY}. -/
theorem disjoint_word_boxes_sep :
    ∀ {w₁ w₂ : List Letter}, w₁.length = w₂.length →
      (∀ z : List QClass, inWordBox z w₁ → ¬ inWordBox z w₂) →
      sepWords w₁ w₂
  | [], [], _, hdisj => absurd trivial (hdisj [] trivial)
  | a :: ws₁, b :: ws₂, hlen, hdisj => by
    cases hsep : sepLetter a b with
    | true => exact Or.inl hsep
    | false =>
      right
      obtain ⟨q, ha, hb⟩ := not_sep_exists_common a b hsep
      have hlen' : ws₁.length = ws₂.length := Nat.succ.inj hlen
      apply disjoint_word_boxes_sep hlen'
      intro zs hz₁ hz₂
      exact hdisj (q :: zs) ⟨ha, hz₁⟩ ⟨hb, hz₂⟩

/-! ### Part 2: Champagne's 11-label universal edge invariant and external soundness -/

/-- Universal separation relation `univEdge` holding at both leaves `a` and `b`
    and preserved inductively by Champagne's 11-label binary rules. -/
def univEdge (x y : FullLabel) : Bool :=
  match x, y with
  | .A, .D | .A, .F | .A, .H | .A, .N | .A, .W | .A, .X | .A, .Z => true
  | .B, .H | .B, .V => true
  | .D, .A | .D, .F | .D, .N | .D, .V | .D, .W | .D, .Y | .D, .Z => true
  | .F, .A | .F, .D => true
  | .H, .A | .H, .B | .H, .N | .H, .Y | .H, .Z => true
  | .N, .A | .N, .D | .N, .H | .N, .V => true
  | .V, .B | .V, .D | .V, .N | .V, .W | .V, .X => true
  | .W, .A | .W, .D | .W, .V => true
  | .X, .A | .X, .V => true
  | .Y, .D | .Y, .H => true
  | .Z, .A | .Z, .D | .Z, .H => true
  | _, _ => false

theorem univEdge_symm (x y : FullLabel) : univEdge x y = univEdge y x := by
  cases x <;> cases y <;> decide

/-- Every separating ternary letter pair embeds into `univEdge`. -/
theorem sepLetter_implies_univEdge (a b : Letter) (h : sepLetter a b = true) :
    ∃ x y : FullLabel, a.toFull? = some x ∧ b.toFull? = some y ∧ univEdge x y = true := by
  cases a <;> cases b <;> first | contradiction | exact ⟨_, _, rfl, rfl, rfl⟩

/-- Champagne's exact 11-label binary product rules from `geometry.py`
    (using `Option FullLabel`, where `none` represents wildcard `*`). -/
def binRules : FullLabel → List (Option FullLabel × Option FullLabel)
  | .A => [(some .A, some .F), (some .F, some .D)]
  | .B => [(some .B, some .B), (some .H, some .D), (some .V, some .A),
           (some .D, some .V), (some .A, some .H)]
  | .D => [(some .D, some .F), (some .F, some .A)]
  | .F => [(some .F, some .F), (some .A, some .A), (some .A, some .D),
           (some .D, some .A), (some .D, some .D)]
  | .H => [(some .H, some .W), (some .W, some .V)]
  | .N => [(some .N, some .N), (some .A, some .A), (some .A, some .D),
           (some .D, some .A), (some .D, some .D)]
  | .V => [(some .V, some .Z), (some .Z, some .H)]
  | .W => [(some .W, some .Z), (some .A, some .A), (some .A, some .D),
           (some .D, some .A), (some .D, some .D)]
  | .X => [(some .X, some .Z), (some .A, some .D), (some .D, some .D), (none, some .A)]
  | .Y => [(some .Y, some .W), (some .A, some .A), (some .D, some .A), (none, some .D)]
  | .Z => [(some .Z, some .W), (some .A, some .A), (some .A, some .D),
           (some .D, some .A), (some .D, some .D)]

def optEdge : Option FullLabel → Option FullLabel → Bool
  | some x, some y => univEdge x y
  | _, _ => false

/-- Theorem 3: Champagne's binary rules preserve `univEdge` across every pair of labels. -/
theorem binRules_preserves_univEdge (x y : FullLabel) (h : univEdge x y = true) :
    ∀ p ∈ binRules x, ∀ q ∈ binRules y,
      optEdge p.1 q.1 = true ∨ optEdge p.2 q.2 = true := by
  revert h; cases x <;> cases y <;> decide

/-- Binary frontier tree (matching `Core.txt`'s `Tree`). -/
inductive FTree where
  | leaf
  | fork (l r : FTree)
  deriving DecidableEq, Repr

/-- A word on the frontier of `t`, shaped directly along the tree. -/
inductive TWord : FTree → Type where
  | leaf (c : Letter) : TWord .leaf
  | fork {l r : FTree} (wl : TWord l) (wr : TWord r) : TWord (.fork l r)

/-- A ternary cell assignment on the frontier of `t`. -/
inductive TCell : FTree → Type where
  | leaf (q : QClass) : TCell .leaf
  | fork {l r : FTree} (zl : TCell l) (zr : TCell r) : TCell (.fork l r)

def TCell.eval : {t : FTree} → TCell t → QClass
  | .leaf, .leaf q => q
  | .fork _ _, .fork zl zr => joinQ zl.eval zr.eval

def TWord.inBox : {t : FTree} → TCell t → TWord t → Prop
  | .leaf, .leaf q, .leaf c => Seven.TernarySoundness.inBox q c = true
  | .fork _ _, .fork zl zr, .fork wl wr => wl.inBox zl ∧ wr.inBox zr

/-- Exact recursive separation of a frontier word `w` from Champagne's binary expansion
    of external label `ext : Option FullLabel` along tree `t` (matching `geometry.py`'s `gap`). -/
def sepFromExt : {t : FTree} → TWord t → Option FullLabel → Prop
  | _, _, none => False
  | .leaf, .leaf c, some ext => optEdge c.toFull? (some ext) = true
  | .fork _ _, .fork wl wr, some ext =>
      ∀ p ∈ binRules ext, sepFromExt wl p.1 ∨ sepFromExt wr p.2

/-- Which ternary class is forbidden by each of the 8 external labels appearing in
    the closure of `{A, V, D, H}` under `binRules`. -/
def extForbids : FullLabel → Option QClass
  | .A | .V => some .A
  | .D | .H => some .D
  | .F | .W | .Z | .N => some .N
  | _ => none

/-- Base case: at a single frontier part, avoiding `extForbids ext` implies `univEdge`. -/
theorem leaf_ext_sound (c : Letter) (ext : FullLabel) (qForb : QClass)
    (hext : extForbids ext = some qForb)
    (havoid : ∀ q : QClass, inBox q c = true → q ≠ qForb) :
    optEdge c.toFull? (some ext) = true := by
  cases c <;> cases ext <;> cases qForb <;>
    simp_all [extForbids, optEdge, Letter.toFull?, univEdge, inBox]

/-- Inductive key: every binary pair `(p₁, p₂) ∈ binRules ext` maps back to classes
    whose `joinQ` equals `extForbids ext`. -/
theorem binRules_forbids_closure (ext : FullLabel) (qForb : QClass)
    (hext : extForbids ext = some qForb) :
    ∀ p ∈ binRules ext,
      ∃ l₁ l₂ q₁ q₂,
        p = (some l₁, some l₂) ∧
        extForbids l₁ = some q₁ ∧
        extForbids l₂ = some q₂ ∧
        joinQ q₁ q₂ = qForb := by
  intro p hp
  cases ext <;> cases qForb <;> simp only [extForbids, binRules, List.mem_cons, List.not_mem_nil, or_false] at hext hp
  all_goals first
    | contradiction
    | (rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)
    | (rcases hp with rfl | rfl <;> exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)

/-- Theorem 4 (External soundness of the ternary join):
    For any tree `t` and any frontier word `w`, if every cell `z` in the box of `w`
    satisfies `z.eval ≠ qForb`, then `w` is separated from Champagne's full binary expansion
    of every external label `ext` with `extForbids ext = some qForb`. -/
theorem ternary_external_sound :
    ∀ {t : FTree} (w : TWord t) (ext : FullLabel) (qForb : QClass),
      extForbids ext = some qForb →
      (∀ z : TCell t, w.inBox z → z.eval ≠ qForb) →
      sepFromExt w (some ext)
  | .leaf, .leaf c, ext, qForb, hext, havoid =>
      leaf_ext_sound c ext qForb hext (fun q hq => havoid (.leaf q) hq)
  | .fork l r, .fork wl wr, ext, qForb, hext, havoid => by
      intro p hp
      obtain ⟨l₁, l₂, q₁, q₂, rfl, hl₁, hl₂, hjoin⟩ :=
        binRules_forbids_closure ext qForb hext p hp
      by_cases hL : ∀ zl : TCell l, wl.inBox zl → zl.eval ≠ q₁
      · exact Or.inl (ternary_external_sound wl l₁ q₁ hl₁ hL)
      · right
        apply ternary_external_sound wr l₂ q₂ hl₂
        intro zr hzr hzq
        apply hL
        intro zl hzl hzlq
        exact havoid (.fork zl zr) ⟨hzl, hzr⟩ (by simp [TCell.eval, hzlq, hzq, hjoin])

/-- Corollary 4a (`X` admissibility): avoiding `A` certifies separation from both `A` and `V`. -/
theorem X_admissible_sep_AV {t : FTree} (w : TWord t)
    (h : ∀ z : TCell t, w.inBox z → z.eval ≠ .A) :
    sepFromExt w (some .A) ∧ sepFromExt w (some .V) :=
  ⟨ternary_external_sound w .A .A rfl h, ternary_external_sound w .V .A rfl h⟩

/-- Corollary 4b (`Y` admissibility): avoiding `D` certifies separation from both `D` and `H`. -/
theorem Y_admissible_sep_DH {t : FTree} (w : TWord t)
    (h : ∀ z : TCell t, w.inBox z → z.eval ≠ .D) :
    sepFromExt w (some .D) ∧ sepFromExt w (some .H) :=
  ⟨ternary_external_sound w .D .D rfl h, ternary_external_sound w .H .D rfl h⟩

/-! ### Part 3: Exact leaf dominance elimination (`ADN*` on leaves) -/

/-- Exact product weight of a word over integer (or scaled rational) coordinate weights. -/
def wordWeight : List (Letter → Int) → List Letter → Int
  | [], [] => 1
  | f :: fs, c :: cs => f c * wordWeight fs cs
  | _, _ => 0

/-- Replace the `i`-th element of a list. -/
def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setAt xs n v

/-- Exact cell-partition identity for splitting letter `X` into `{D, N}` at position `i`. -/
theorem split_X_cells :
    ∀ (w : List Letter) (i : Nat) (z : List QClass),
      w[i]? = some .X →
      (inWordBox z w ↔ inWordBox z (setAt w i .D) ∨ inWordBox z (setAt w i .N)) ∧
      ¬ (inWordBox z (setAt w i .D) ∧ inWordBox z (setAt w i .N))
  | [], _, _, h => by simp at h
  | c :: ws, 0, z, h => by
      simp at h; subst h
      cases z with
      | nil => simp [inWordBox, setAt]
      | cons q zs =>
        cases q <;> simp [inWordBox, setAt, inBox]
  | c :: ws, n + 1, z, h => by
      cases z with
      | nil => simp [inWordBox, setAt]
      | cons q zs =>
        have ih := split_X_cells ws n zs h
        simp only [setAt, inWordBox]
        constructor
        · constructor
          · rintro ⟨hq, hw⟩
            rcases ih.1.mp hw with hD | hN
            · exact Or.inl ⟨hq, hD⟩
            · exact Or.inr ⟨hq, hN⟩
          · rintro (⟨hq, hD⟩ | ⟨hq, hN⟩)
            · exact ⟨hq, ih.1.mpr (Or.inl hD)⟩
            · exact ⟨hq, ih.1.mpr (Or.inr hN)⟩
        · rintro ⟨⟨_, hD⟩, ⟨_, hN⟩⟩
          exact ih.2 ⟨hD, hN⟩

/-- Theorem 5a (Exact leaf dominance for `X`):
    If coordinate `i` satisfies `W_i(X) = W_i(D) + W_i(N)`, splitting `X` into `{D, N}`
    preserves exact product weight. -/
theorem leaf_dominance_X_weight :
    ∀ (fs : List (Letter → Int)) (w : List Letter) (i : Nat),
      w[i]? = some .X →
      (∀ f, fs[i]? = some f → f .X = f .D + f .N) →
      wordWeight fs w = wordWeight fs (setAt w i .D) + wordWeight fs (setAt w i .N)
  | [], [], _, hw, _ => by simp at hw
  | [], _ :: _, i, _, _ => by cases i <;> simp [wordWeight, setAt]
  | _ :: _, [], _, h, _ => by simp at h
  | f :: fs, c :: ws, 0, hw, hf => by
      simp at hw; subst hw
      have hfx : f .X = f .D + f .N := hf f rfl
      simp only [wordWeight, setAt, hfx, Int.add_mul]
  | f :: fs, c :: ws, n + 1, hw, hf => by
      have ih := leaf_dominance_X_weight fs ws n hw (fun g hg => hf g hg)
      change f c * wordWeight fs ws = f c * wordWeight fs (setAt ws n .D) + f c * wordWeight fs (setAt ws n .N)
      rw [ih, Int.mul_add]

/-- Exact cell-partition identity for splitting letter `Y` into `{A, N}` at position `i`. -/
theorem split_Y_cells :
    ∀ (w : List Letter) (i : Nat) (z : List QClass),
      w[i]? = some .Y →
      (inWordBox z w ↔ inWordBox z (setAt w i .A) ∨ inWordBox z (setAt w i .N)) ∧
      ¬ (inWordBox z (setAt w i .A) ∧ inWordBox z (setAt w i .N))
  | [], _, _, h => by simp at h
  | c :: ws, 0, z, h => by
      simp at h; subst h
      cases z with
      | nil => simp [inWordBox, setAt]
      | cons q zs =>
        cases q <;> simp [inWordBox, setAt, inBox]
  | c :: ws, n + 1, z, h => by
      cases z with
      | nil => simp [inWordBox, setAt]
      | cons q zs =>
        have ih := split_Y_cells ws n zs h
        simp only [setAt, inWordBox]
        constructor
        · constructor
          · rintro ⟨hq, hw⟩
            rcases ih.1.mp hw with hA | hN
            · exact Or.inl ⟨hq, hA⟩
            · exact Or.inr ⟨hq, hN⟩
          · rintro (⟨hq, hA⟩ | ⟨hq, hN⟩)
            · exact ⟨hq, ih.1.mpr (Or.inl hA)⟩
            · exact ⟨hq, ih.1.mpr (Or.inr hN)⟩
        · rintro ⟨⟨_, hA⟩, ⟨_, hN⟩⟩
          exact ih.2 ⟨hA, hN⟩

/-- Theorem 5b (Exact leaf dominance for `Y`):
    If coordinate `i` satisfies `W_i(Y) = W_i(A) + W_i(N)`, splitting `Y` into `{A, N}`
    preserves exact product weight. -/
theorem leaf_dominance_Y_weight :
    ∀ (fs : List (Letter → Int)) (w : List Letter) (i : Nat),
      w[i]? = some .Y →
      (∀ f, fs[i]? = some f → f .Y = f .A + f .N) →
      wordWeight fs w = wordWeight fs (setAt w i .A) + wordWeight fs (setAt w i .N)
  | [], [], _, hw, _ => by simp at hw
  | [], _ :: _, i, _, _ => by cases i <;> simp [wordWeight, setAt]
  | _ :: _, [], _, h, _ => by simp at h
  | f :: fs, c :: ws, 0, hw, hf => by
      simp at hw; subst hw
      have hfy : f .Y = f .A + f .N := hf f rfl
      simp only [wordWeight, setAt, hfy, Int.add_mul]
  | f :: fs, c :: ws, n + 1, hw, hf => by
      have ih := leaf_dominance_Y_weight fs ws n hw (fun g hg => hf g hg)
      change f c * wordWeight fs ws = f c * wordWeight fs (setAt ws n .A) + f c * wordWeight fs (setAt ws n .N)
      rw [ih, Int.mul_add]

/-! ### Part 4: Exact zero-loss binary lifting -/

/-- Exact binary expansion of each ternary letter across a child split `S = (S_L, S_R)`. -/
def liftLetter : Letter → List (Letter × Letter)
  | .Star => [(.Star, .Star)]
  | .X => [(.Star, .A), (.X, .N), (.A, .D), (.D, .D)]
  | .Y => [(.Star, .D), (.Y, .N), (.A, .A), (.D, .A)]
  | .A => [(.A, .N), (.N, .D)]
  | .D => [(.D, .N), (.N, .A)]
  | .N => [(.N, .N), (.A, .A), (.A, .D), (.D, .A), (.D, .D)]

/-- Theorem 6a (Exact cell-partition preservation under binary lifting):
    For every letter `c` and pair `(q₁, q₂) ∈ Q × Q`, `joinQ q₁ q₂ ∈ S_c`
    iff `(q₁, q₂)` belongs to the box of a unique pair `(a, b) ∈ liftLetter c`. -/
theorem liftLetter_exact_partition (c : Letter) (q₁ q₂ : QClass) :
    ((liftLetter c).filter (fun p => inBox q₁ p.1 && inBox q₂ p.2)).length =
      if inBox (joinQ q₁ q₂) c then 1 else 0 := by
  cases c <;> cases q₁ <;> cases q₂ <;> decide

/-- Theorem 6b (Pairwise separation of lifted pairs):
    Every two distinct pairs in `liftLetter c` are separated at one of the two coordinates. -/
theorem liftLetter_pairwise_sep (c : Letter) :
    (liftLetter c).Pairwise (fun p q => sepLetter p.1 q.1 = true ∨ sepLetter p.2 q.2 = true) := by
  cases c <;> decide

/-- Theorem 6c (Zero-loss weight preservation):
    Whenever parent weights `wP` are given by Champagne's binary rules over child weights
    `wL, wR` with `w(F) = w(W) = w(Z) = w(N)` (and `w(*) = 1`), the sum of weights of
    `liftLetter c` equals `wP c` identically for all six ternary letters `c`. -/
theorem liftLetter_zero_loss (wL wR : Letter → Int)
    (hStarL : wL .Star = 1) (hStarR : wR .Star = 1)
    (wP : Letter → Int)
    (hStar : wP .Star = 1)
    (hA : wP .A = wL .A * wR .N + wL .N * wR .D)
    (hD : wP .D = wL .D * wR .N + wL .N * wR .A)
    (hN : wP .N = wL .N * wR .N + wL .A * wR .A + wL .A * wR .D + wL .D * wR .A + wL .D * wR .D)
    (hX : wP .X = wL .X * wR .N + wL .A * wR .D + wL .D * wR .D + wL .Star * wR .A)
    (hY : wP .Y = wL .Y * wR .N + wL .A * wR .A + wL .D * wR .A + wL .Star * wR .D)
    (c : Letter) :
    ((liftLetter c).map (fun p => wL p.1 * wR p.2)).sum = wP c := by
  cases c <;> simp [liftLetter, hStar, hStarL, hStarR, hA, hD, hN, hX, hY] <;> omega

/-! ### Part 5: Inductive dominance of F, W, Z by N across all subtrees -/

/-- Theorem 7a: Under `univEdge`, every separation edge of `F`, `W`, or `Z` is already
    a separation edge of `N`. -/
theorem FWZ_edges_sub_N (y : FullLabel) :
    (univEdge .F y = true → univEdge .N y = true) ∧
    (univEdge .W y = true → univEdge .N y = true) ∧
    (univEdge .Z y = true → univEdge .N y = true) := by
  cases y <;> decide

/-- Exact binary-rule weight evaluation for the 11 full labels (with `*` weight 1). -/
def optWeight (w : FullLabel → Int) : Option FullLabel → Int
  | some l => w l
  | none => 1

def evalBinWeight (wL wR : FullLabel → Int) (l : FullLabel) : Int :=
  ((binRules l).map (fun p => optWeight wL p.1 * optWeight wR p.2)).sum

/-- Theorem 7b: If both children satisfy `W(F) = W(W) = W(Z) = W(N)`, then so does
    their binary product under Champagne's rules (`binRules`). -/
theorem FWZ_weights_eq_N_step (wL wR : FullLabel → Int)
    (hL : wL .F = wL .N ∧ wL .W = wL .N ∧ wL .Z = wL .N)
    (hR : wR .F = wR .N ∧ wR .W = wR .N ∧ wR .Z = wR .N) :
    evalBinWeight wL wR .F = evalBinWeight wL wR .N ∧
    evalBinWeight wL wR .W = evalBinWeight wL wR .N ∧
    evalBinWeight wL wR .Z = evalBinWeight wL wR .N := by
  simp [evalBinWeight, binRules, optWeight, hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2]

#print axioms disjoint_boxes_iff_sep
#print axioms disjoint_word_boxes_sep
#print axioms binRules_preserves_univEdge
#print axioms X_admissible_sep_AV
#print axioms Y_admissible_sep_DH
#print axioms leaf_dominance_X_weight
#print axioms leaf_dominance_Y_weight
#print axioms liftLetter_exact_partition
#print axioms liftLetter_pairwise_sep
#print axioms liftLetter_zero_loss
#print axioms FWZ_edges_sub_N
#print axioms FWZ_weights_eq_N_step

end Seven.TernarySoundness
