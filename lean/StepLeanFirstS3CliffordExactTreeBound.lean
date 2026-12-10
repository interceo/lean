/-!
# Exact `S₃`-Clifford Binary Affine Decomposition Tree (`2^k = 2^{e/2}`)
# and Universal Classical Affine Cover Lower Bound (`≥ 2^k` for all `k : Nat`)

Self-contained, zero-Mathlib Lean 4.36.0 formalization (**0 `sorry`**, **0 `axiom`**,
**0 `native_decide`**, **0 `bv_decide`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`) establishing:

1. **Exact Non-Affineness of the `co ≠ t` Branch (`fullAdd_co_ne_t_card_six_not_affine`)**:
   - The full-adder relation `fullAddCell` has exactly `8` valid 5-bit tuples, split as
     `2` with `co = t` and `6` with `co ≠ t`.
   - Concrete triple-XOR counterexample `(1,0,0,1,0) ⊕ (0,1,0,1,0) ⊕ (0,0,1,1,0) = (1,1,1,1,0)`
     (not even a valid `fullAddCell`) shows `{p | fullAddCell p ∧ p.co ≠ p.t}` is NOT affine.
   - Universal power-of-2 theorem (`affine_subspace_card_zero_or_pow2`): every affine subset
     of `𝔽₂^n` has cardinality `0` or `2^d` (`d ≤ n`), so NO affine subspace of `𝔽₂^5`
     has cardinality `6`.
   - Every one of the 6 `S₃`-Clifford parity axes (`a ⊕ b`, `a ⊕ t`, `b ⊕ t`, `ci ⊕ t`,
     `ci ⊕ a`, `ci ⊕ b`) splits `fullAddCell` into `4 + 4` genuine affine subspaces.

2. **Formal `S₃`-Clifford Binary Affine Decomposition Tree (`CliffordTree`) & Exact `2^k = 2^{e/2}` Bound**:
   - `buildS3CliffordTree k axes` builds a binary decomposition tree for `k` consecutive
     full-adder cells under ANY schedule `axes : Fin k → CliffordAxis`.
   - `s3_clifford_tree_exact_partition_and_leaves`: exact leaf count `2^k = 2^{(2k)/2}`,
     soundness, completeness & uniqueness (exact partition of all valid `k`-bit adder tuples),
     and every leaf is an affine subspace on which all sum bits `t_i` and carries `c_{i+1}`
     are explicit `𝔽₂`-linear functions of `(a, b, c0)` with exact size `2^{k+1}`.
   - `s3_clifford_beats_3way_var_bound`: exact discrete milestones for `var3WayBound`
     (`87 · 2^{32} < var3WayBound 64 = 374,652,288,208 < 88 · 2^{32}`, crossing `> 100×` at
     `e = 66` and `> 900×` at `e = 96`).

3. **Universal Remark 5 Classical Affine Cover Lower Bound (`classical_affine_cover_k_adders_lower_bound`)**:
   - For ALL `k : Nat`, every affine subset `A ⊆ 𝔽₂^{2k+1}` on which all carries `c_1, …, c_k`
     are `𝔽₂`-affine (equivalently, whose lifted graph in `𝔽₂^{2k+1} × 𝔽₂^{k} × 𝔽₂^{k+1}` is
     affine) satisfies `|A| ≤ 2^{k+1}`.
   - Hence any finite classical affine cover of `k` consecutive full-adder cells requires
     at least `2^k` leaves, proving Theorem 4 is **exact and universally optimal** for all `k`.
-/

namespace WordRecurrences.StepLeanFirstS3CliffordExactTreeBound

/-! ## Section 1: Single Full-Adder Cell, `𝔽₂^n` Affine Cardinality, and `co ≠ t` Non-Affineness -/

/-- Exact single-bit full-adder cell `a + b + ci = t + 2 * co` (`Bool` arithmetic).
Definitionally identical to `WordRecurrences.StepLeanFirstRadicalPlanes3DTensorAndStabilizerRank.fullAddCell`. -/
abbrev fullAddCell (a b ci t co : Bool) : Prop :=
  a.toNat + b.toNat + ci.toNat = t.toNat + 2 * co.toNat

/-- Majority carry function `maj(a, b, ci)`. -/
def maj (a b ci : Bool) : Bool :=
  (a && b) || (ci && (a ^^ b))

theorem fullAddCell_iff_xor_maj (a b ci t co : Bool) :
    fullAddCell a b ci t co ↔ (t = (a ^^ b ^^ ci) ∧ co = maj a b ci) := by
  cases a <;> cases b <;> cases ci <;> cases t <;> cases co <;> decide

/-- A 5-bit cell tuple `(a, b, ci, t, co) ∈ 𝔽₂⁵`. -/
abbrev CellTuple := Bool × Bool × Bool × Bool × Bool

/-- Coordinatewise XOR on `𝔽₂⁵`. -/
def cellXor (p q : CellTuple) : CellTuple :=
  (p.1 ^^ q.1, p.2.1 ^^ q.2.1, p.2.2.1 ^^ q.2.2.1,
    p.2.2.2.1 ^^ q.2.2.2.1, p.2.2.2.2 ^^ q.2.2.2.2)

/-- Triple XOR `p ⊕ q ⊕ r` on `𝔽₂⁵` (affine closure operation over `𝔽₂`). -/
def cellTripleXor (p q r : CellTuple) : CellTuple :=
  cellXor (cellXor p q) r

/-- A subset `S ⊆ 𝔽₂⁵` is an affine subspace (or empty) iff it is closed under triple XOR. -/
def IsAffineCellSet (S : CellTuple → Prop) : Prop :=
  ∀ p q r, S p → S q → S r → S (cellTripleXor p q r)

/-- Predicate `fullAddCell` on a packed `CellTuple`. -/
abbrev cellValid (p : CellTuple) : Prop :=
  fullAddCell p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

/-- Decidable `Bool` check for `cellValid`. -/
def cellValidB (p : CellTuple) : Bool :=
  decide (p.1.toNat + p.2.1.toNat + p.2.2.1.toNat = p.2.2.2.1.toNat + 2 * p.2.2.2.2.toNat)

theorem cellValidB_eq_true_iff (p : CellTuple) :
    cellValidB p = true ↔ cellValid p := by
  rcases p with ⟨a, b, ci, t, co⟩
  simp only [cellValidB, cellValid, fullAddCell, decide_eq_true_eq]

/-- Complete list of all `32` tuples in `𝔽₂⁵`. -/
def allCellTuples : List CellTuple :=
  let bs := [false, true]
  bs.flatMap fun a =>
    bs.flatMap fun b =>
      bs.flatMap fun ci =>
        bs.flatMap fun t =>
          bs.map fun co => (a, b, ci, t, co)

/-- All `8` valid `fullAddCell` tuples. -/
def validCellTuples : List CellTuple :=
  allCellTuples.filter cellValidB

/-- All `2` valid `fullAddCell` tuples with `co = t`. -/
def coEqTTuples : List CellTuple :=
  validCellTuples.filter fun p => decide (p.2.2.2.2 = p.2.2.2.1)

/-- All `6` valid `fullAddCell` tuples with `co ≠ t`. -/
def coNeTTuples : List CellTuple :=
  validCellTuples.filter fun p => decide (p.2.2.2.2 ≠ p.2.2.2.1)

theorem allCellTuples_length : allCellTuples.length = 32 := by decide

theorem allCellTuples_nodup : allCellTuples.Nodup := by decide

theorem mem_allCellTuples (p : CellTuple) : p ∈ allCellTuples := by
  rcases p with ⟨a, b, ci, t, co⟩
  cases a <;> cases b <;> cases ci <;> cases t <;> cases co <;> decide

theorem mem_validCellTuples_iff (p : CellTuple) :
    p ∈ validCellTuples ↔ cellValid p := by
  rw [validCellTuples, List.mem_filter, cellValidB_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_allCellTuples p, h⟩⟩

theorem mem_coEqTTuples_iff (p : CellTuple) :
    p ∈ coEqTTuples ↔ (cellValid p ∧ p.2.2.2.2 = p.2.2.2.1) := by
  rw [coEqTTuples, List.mem_filter, mem_validCellTuples_iff]
  simp only [decide_eq_true_eq]

theorem mem_coNeTTuples_iff (p : CellTuple) :
    p ∈ coNeTTuples ↔ (cellValid p ∧ p.2.2.2.2 ≠ p.2.2.2.1) := by
  rw [coNeTTuples, List.mem_filter, mem_validCellTuples_iff]
  simp only [decide_eq_true_eq]

theorem cellTuple_counts :
    validCellTuples.length = 8 ∧
    coEqTTuples.length = 2 ∧
    coNeTTuples.length = 6 := by
  decide

/-! ### Universal Power-of-2 Cardinality Theorem for Affine Subspaces of `𝔽₂^n` -/

/-- Inductive bitvector `𝔽₂^n` for elementary dimension-free induction without Mathlib. -/
inductive BoolVec : Nat → Type where
  | nil : BoolVec 0
  | cons {n : Nat} (hd : Bool) (tl : BoolVec n) : BoolVec (n + 1)
  deriving DecidableEq

def BoolVec.xor {n : Nat} : BoolVec n → BoolVec n → BoolVec n
  | .nil, .nil => .nil
  | .cons a u, .cons b v => .cons (a ^^ b) (u.xor v)

def BoolVec.tripleXor {n : Nat} (u v w : BoolVec n) : BoolVec n :=
  (u.xor v).xor w

theorem BoolVec.tripleXor_same_left {n : Nat} :
    ∀ (u v : BoolVec n), u.tripleXor u v = v
  | .nil, .nil => rfl
  | .cons a u, .cons b v => by
    simp only [BoolVec.tripleXor, BoolVec.xor, Bool.xor_self, Bool.false_xor]
    exact congrArg (BoolVec.cons b) (BoolVec.tripleXor_same_left u v)

/-- Complete enumeration of `𝔽₂^n`. -/
def allBoolVecs : (n : Nat) → List (BoolVec n)
  | 0 => [.nil]
  | n + 1 =>
    (allBoolVecs n).flatMap fun v => [.cons false v, .cons true v]

/-- Cardinality of a decidable subset `S : BoolVec n → Bool` of `𝔽₂^n`. -/
def cardBoolVec {n : Nat} (S : BoolVec n → Bool) : Nat :=
  (allBoolVecs n).countP S

/-- Affine closure (`u ⊕ v ⊕ w ∈ S`) on `𝔽₂^n`. -/
def IsAffineBoolVec {n : Nat} (S : BoolVec n → Prop) : Prop :=
  ∀ u v w, S u → S v → S w → S (u.tripleXor v w)

private theorem countP_flatMap_pair {α β : Type} (l : List α) (f g : α → β) (P : β → Bool) :
    (l.flatMap fun x => [f x, g x]).countP P =
      l.countP (fun x => P (f x)) + l.countP (fun x => P (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.countP_cons, ih]
    cases P (f x) <;> cases P (g x) <;> omega

private theorem countP_eq_of_forall {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem countP_or_disjoint {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hdisj x List.mem_cons_self
    have ih' := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
    simp only [List.countP_cons, ih']
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- **Universal Power-of-2 Cardinality Theorem for Affine Subspaces of `𝔽₂^n`**:
Every subset `S ⊆ 𝔽₂^n` closed under triple XOR has cardinality `0` or `2^d` for some `d ≤ n`. -/
theorem affine_subspace_card_zero_or_pow2 :
    ∀ (n : Nat) (S : BoolVec n → Bool),
      IsAffineBoolVec (fun v => S v = true) →
      cardBoolVec S = 0 ∨ ∃ d, d ≤ n ∧ cardBoolVec S = 2 ^ d
  | 0, S, _ => by
    unfold cardBoolVec allBoolVecs
    cases h : S .nil
    · left; simp [h]
    · right; exact ⟨0, Nat.le_refl 0, by simp [h]⟩
  | n + 1, S, haff => by
    let π : BoolVec n → Bool := fun v => S (.cons false v) || S (.cons true v)
    have hπ_aff : IsAffineBoolVec (fun v => π v = true) := by
      intro u v w hu hv hw
      have ex : ∀ x, π x = true → ∃ b : Bool, S (.cons b x) = true := by
        intro x hx
        simp only [π, Bool.or_eq_true] at hx
        rcases hx with h0 | h1
        · exact ⟨false, h0⟩
        · exact ⟨true, h1⟩
      obtain ⟨b1, h1⟩ := ex u hu
      obtain ⟨b2, h2⟩ := ex v hv
      obtain ⟨b3, h3⟩ := ex w hw
      have htri := haff (.cons b1 u) (.cons b2 v) (.cons b3 w) h1 h2 h3
      simp only [BoolVec.tripleXor, BoolVec.xor] at htri
      simp only [π, Bool.or_eq_true]
      cases hbb : (b1 ^^ b2 ^^ b3)
      · left; simpa [BoolVec.tripleXor, hbb] using htri
      · right; simpa [BoolVec.tripleXor, hbb] using htri
    have hsum : cardBoolVec S =
        (allBoolVecs n).countP (fun v => S (.cons false v)) +
        (allBoolVecs n).countP (fun v => S (.cons true v)) := by
      change (allBoolVecs (n + 1)).countP S = _
      rw [allBoolVecs]
      exact countP_flatMap_pair (allBoolVecs n) (BoolVec.cons false) (BoolVec.cons true) S
    by_cases hboth : ∃ v0 : BoolVec n, S (.cons false v0) = true ∧ S (.cons true v0) = true
    · obtain ⟨v0, hv0f, hv0t⟩ := hboth
      -- Every fiber over `π` has size 2: `S (.cons false v) = π v` and `S (.cons true v) = π v`.
      have hflip : ∀ (v : BoolVec n) (b : Bool), S (.cons b v) = true → S (.cons (!b) v) = true := by
        intro v b hbv
        have htri := haff (.cons false v0) (.cons true v0) (.cons b v) hv0f hv0t hbv
        have htriv : (BoolVec.cons false v0).tripleXor (BoolVec.cons true v0) (BoolVec.cons b v) =
            BoolVec.cons (!b) v := by
          simp only [BoolVec.tripleXor, BoolVec.xor]
          rw [show (false ^^ true ^^ b) = !b by cases b <;> rfl]
          have hv : v0.tripleXor v0 v = v := BoolVec.tripleXor_same_left v0 v
          simpa [BoolVec.tripleXor] using congrArg (BoolVec.cons (!b)) hv
        rw [htriv] at htri
        exact htri
      have hf_eq : ∀ v ∈ allBoolVecs n, S (.cons false v) = π v := by
        intro v _
        simp only [π]
        cases h0 : S (.cons false v) <;> cases h1 : S (.cons true v)
        · rfl
        · have := hflip v true h1; simp [h0] at this
        · rfl
        · rfl
      have ht_eq : ∀ v ∈ allBoolVecs n, S (.cons true v) = π v := by
        intro v _
        simp only [π]
        cases h0 : S (.cons false v) <;> cases h1 : S (.cons true v)
        · rfl
        · rfl
        · have := hflip v false h0; simp [h1] at this
        · rfl
      have hcard : cardBoolVec S = 2 * cardBoolVec π := by
        rw [hsum, countP_eq_of_forall _ _ π hf_eq, countP_eq_of_forall _ _ π ht_eq]
        unfold cardBoolVec; omega
      rcases affine_subspace_card_zero_or_pow2 n π hπ_aff with h0 | ⟨d, hd, hpow⟩
      · left; omega
      · right
        refine ⟨d + 1, Nat.succ_le_succ hd, ?_⟩
        rw [hcard, hpow, Nat.pow_succ]; omega
    · -- No `v` has both `false` and `true` in `S`, so fibers are disjoint (`size ≤ 1`).
      have hdisj : ∀ v ∈ allBoolVecs n, !(S (.cons false v) && S (.cons true v)) = true := by
        intro v _
        cases h0 : S (.cons false v) <;> cases h1 : S (.cons true v)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨v, h0, h1⟩ hboth
      have hcard : cardBoolVec S = cardBoolVec π := by
        rw [hsum]
        exact (countP_or_disjoint (allBoolVecs n) (fun v => S (.cons false v))
          (fun v => S (.cons true v)) hdisj).symm
      rcases affine_subspace_card_zero_or_pow2 n π hπ_aff with h0 | ⟨d, hd, hpow⟩
      · left; omega
      · right; exact ⟨d, Nat.le_succ_of_le hd, by omega⟩

theorem pow2_ne_six (d : Nat) : 2 ^ d ≠ 6 := by
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | d + 3 =>
    have hge : 8 ≤ 2 ^ (d + 3) := by
      rw [Nat.pow_add]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have h8 : 2 ^ 3 = 8 := rfl
      rw [h8]; omega
    omega

/-- Embedding `𝔽₂⁵ ≃ CellTuple` matching the traversal order of `allCellTuples`. -/
def boolVec5ToCell : BoolVec 5 → CellTuple
  | .cons co (.cons t (.cons ci (.cons b (.cons a .nil)))) => (a, b, ci, t, co)

theorem boolVec5ToCell_tripleXor :
    ∀ (u v w : BoolVec 5),
      boolVec5ToCell (u.tripleXor v w) =
        cellTripleXor (boolVec5ToCell u) (boolVec5ToCell v) (boolVec5ToCell w)
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))),
    .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))),
    .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => rfl

theorem allCellTuples_eq_map_boolVec5 :
    allCellTuples = (allBoolVecs 5).map boolVec5ToCell := by
  decide

theorem filter_length_eq_cardBoolVec5 (S : CellTuple → Bool) :
    (allCellTuples.filter S).length = cardBoolVec (fun v => S (boolVec5ToCell v)) := by
  rw [allCellTuples_eq_map_boolVec5, cardBoolVec]
  have hlen : ∀ (l : List (BoolVec 5)),
      ((l.map boolVec5ToCell).filter S).length = l.countP (fun v => S (boolVec5ToCell v)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons, List.countP_cons]
      cases S (boolVec5ToCell x) <;> simp [ih]
  exact hlen (allBoolVecs 5)

/-- **No Affine Subspace of `𝔽₂⁵` Has Cardinality 6**:
Immediate corollary of `affine_subspace_card_zero_or_pow2`. -/
theorem no_affine_cell_set_card_six (S : CellTuple → Bool)
    (haff : IsAffineCellSet (fun p => S p = true)) :
    (allCellTuples.filter S).length ≠ 6 := by
  rw [filter_length_eq_cardBoolVec5]
  have haff5 : IsAffineBoolVec (fun v => S (boolVec5ToCell v) = true) := by
    intro u v w hu hv hw
    rw [boolVec5ToCell_tripleXor]
    exact haff _ _ _ hu hv hw
  rcases affine_subspace_card_zero_or_pow2 5 (fun v => S (boolVec5ToCell v)) haff5 with
    h0 | ⟨d, _, hd⟩
  · omega
  · rw [hd]; exact pow2_ne_six d

/-- **Theorem (Part 1): Exact Non-Affineness of the `co ≠ t` Branch**:
1. `validCellTuples.length = 8`, `coEqTTuples.length = 2`, `coNeTTuples.length = 6`.
2. Concrete witness: `(1,0,0,1,0)`, `(0,1,0,1,0)`, `(0,0,1,1,0)` all satisfy `fullAddCell ∧ co ≠ t`,
   yet their triple XOR `(1,1,1,1,0)` is NOT even a valid `fullAddCell`.
3. Consequently `{p | fullAddCell p ∧ p.co ≠ p.t}` is NOT an affine subspace of `𝔽₂⁵`.
4. More generally, NO affine subspace of `𝔽₂⁵` can have cardinality `6`. -/
theorem fullAdd_co_ne_t_card_six_not_affine :
    validCellTuples.length = 8 ∧
    coEqTTuples.length = 2 ∧
    coNeTTuples.length = 6 ∧
    (let p1 : CellTuple := (true, false, false, true, false)
     let p2 : CellTuple := (false, true, false, true, false)
     let p3 : CellTuple := (false, false, true, true, false)
     (cellValid p1 ∧ p1.2.2.2.2 ≠ p1.2.2.2.1) ∧
     (cellValid p2 ∧ p2.2.2.2.2 ≠ p2.2.2.2.1) ∧
     (cellValid p3 ∧ p3.2.2.2.2 ≠ p3.2.2.2.1) ∧
     cellTripleXor p1 p2 p3 = (true, true, true, true, false) ∧
     ¬ cellValid (cellTripleXor p1 p2 p3)) ∧
    ¬ IsAffineCellSet (fun p => cellValid p ∧ p.2.2.2.2 ≠ p.2.2.2.1) ∧
    (∀ S : CellTuple → Bool, IsAffineCellSet (fun p => S p = true) →
      (allCellTuples.filter S).length ≠ 6) := by
  refine ⟨cellTuple_counts.1, cellTuple_counts.2.1, cellTuple_counts.2.2, ?_, ?_,
    no_affine_cell_set_card_six⟩
  · decide
  · intro haff
    let p1 : CellTuple := (true, false, false, true, false)
    let p2 : CellTuple := (false, true, false, true, false)
    let p3 : CellTuple := (false, false, true, true, false)
    have h1 : cellValid p1 ∧ p1.2.2.2.2 ≠ p1.2.2.2.1 := by decide
    have h2 : cellValid p2 ∧ p2.2.2.2.2 ≠ p2.2.2.2.1 := by decide
    have h3 : cellValid p3 ∧ p3.2.2.2.2 ≠ p3.2.2.2.1 := by decide
    have htri := haff p1 p2 p3 h1 h2 h3
    have hnot : ¬ cellValid (cellTripleXor p1 p2 p3) := by decide
    exact hnot htri.1

/-! ### The 6 `S₃`-Clifford Parity Axes (`4 + 4` Exact Affine Split) -/

/-- The 6 `S₃`-Clifford parity axes of a full-adder cell `(a, b, ci, t, co)`. -/
inductive CliffordAxis where
  | ab   -- `a ⊕ b`
  | at_  -- `a ⊕ t`
  | bt   -- `b ⊕ t`
  | cit  -- `ci ⊕ t`
  | cia  -- `ci ⊕ a`
  | cib  -- `ci ⊕ b`
  deriving DecidableEq, Repr

/-- The parity bit selected by a `CliffordAxis` on `(a, b, ci, t)`. -/
def CliffordAxis.parity : CliffordAxis → Bool → Bool → Bool → Bool → Bool
  | .ab,  a, b, _,  _ => a ^^ b
  | .at_, a, _, _,  t => a ^^ t
  | .bt,  _, b, _,  t => b ^^ t
  | .cit, _, _, ci, t => ci ^^ t
  | .cia, a, _, ci, _ => ci ^^ a
  | .cib, _, b, ci, _ => ci ^^ b

/-- Explicit carry-out linear coordinate induced by `(axis, branch)` on `(a, b, ci)`.
In ALL 12 `(axis, branch)` combinations, `co` collapses to a SINGLE unnegated bit in `{a, b, ci}`! -/
def CliffordAxis.carryOut : CliffordAxis → Bool → Bool → Bool → Bool → Bool
  | .ab,  false, a, _, _  => a
  | .ab,  true,  _, _, ci => ci
  | .at_, false, _, b, _  => b
  | .at_, true,  a, _, _  => a
  | .bt,  false, a, _, _  => a
  | .bt,  true,  _, b, _  => b
  | .cit, false, a, _, _  => a
  | .cit, true,  _, _, ci => ci
  | .cia, false, a, _, _  => a
  | .cia, true,  _, b, _  => b
  | .cib, false, _, b, _  => b
  | .cib, true,  a, _, _  => a

/-- **Exact Single-Cell `S₃`-Clifford Equivalence**:
Fixing `axis.parity = d` is equivalent on `fullAddCell` to three pure `𝔽₂`-linear equations:
1. `axis.parity a b ci t = d`
2. `t = a ^^ b ^^ ci`
3. `co = axis.carryOut d a b ci`. -/
theorem cliffordAxis_cell_linear_iff (ax : CliffordAxis) (d a b ci t co : Bool) :
    (fullAddCell a b ci t co ∧ ax.parity a b ci t = d) ↔
      (ax.parity a b ci t = d ∧ t = (a ^^ b ^^ ci) ∧ co = ax.carryOut d a b ci) := by
  cases ax <;> cases d <;> cases a <;> cases b <;> cases ci <;> cases t <;> cases co <;> decide

private theorem bool_xor_swap4 (p q r s : Bool) :
    ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

private theorem bool_xor2_triple {x1 y1 x2 y2 x3 y3 d : Bool}
    (h1 : (x1 ^^ y1) = d) (h2 : (x2 ^^ y2) = d) (h3 : (x3 ^^ y3) = d) :
    ((x1 ^^ x2 ^^ x3) ^^ (y1 ^^ y2 ^^ y3)) = d := by
  rw [bool_xor_swap4 (x1 ^^ x2) x3 (y1 ^^ y2) y3, bool_xor_swap4 x1 x2 y1 y2, h1, h2, h3]
  cases d <;> decide

private theorem bool_xor3_triple (a1 b1 c1 a2 b2 c2 a3 b3 c3 : Bool) :
    ((a1 ^^ b1 ^^ c1) ^^ (a2 ^^ b2 ^^ c2) ^^ (a3 ^^ b3 ^^ c3)) =
      ((a1 ^^ a2 ^^ a3) ^^ (b1 ^^ b2 ^^ b3) ^^ (c1 ^^ c2 ^^ c3)) := by
  rw [bool_xor_swap4 (a1 ^^ b1) c1 (a2 ^^ b2) c2,
      bool_xor_swap4 a1 b1 a2 b2,
      bool_xor_swap4 ((a1 ^^ a2) ^^ (b1 ^^ b2)) (c1 ^^ c2) (a3 ^^ b3) c3,
      bool_xor_swap4 (a1 ^^ a2) (b1 ^^ b2) a3 b3]

/-- **All 6 `S₃`-Clifford Parity Axes Produce Exact `4 + 4` Affine Splits**:
Unlike `co = t` / `co ≠ t` (`2 + 6`, non-affine), every one of the 6 `CliffordAxis` splits
partitions the 8 valid tuples into `4 + 4`, and BOTH halves are genuine affine subspaces of `𝔽₂⁵`. -/
theorem s3_clifford_six_axes_exact_four_plus_four (ax : CliffordAxis) :
    (validCellTuples.filter fun p => decide (ax.parity p.1 p.2.1 p.2.2.1 p.2.2.2.1 = false)).length = 4 ∧
    (validCellTuples.filter fun p => decide (ax.parity p.1 p.2.1 p.2.2.1 p.2.2.2.1 = true)).length = 4 ∧
    (∀ d : Bool, IsAffineCellSet fun p =>
      cellValid p ∧ ax.parity p.1 p.2.1 p.2.2.1 p.2.2.2.1 = d) := by
  refine ⟨?_, ?_, ?_⟩
  · cases ax <;> decide
  · cases ax <;> decide
  · intro d p q r hp hq hr
    rw [cellValid, cliffordAxis_cell_linear_iff] at hp hq hr ⊢
    rcases p with ⟨a1, b1, c1, t1, o1⟩
    rcases q with ⟨a2, b2, c2, t2, o2⟩
    rcases r with ⟨a3, b3, c3, t3, o3⟩
    rcases hp with ⟨hp1, hp2, hp3⟩
    rcases hq with ⟨hq1, hq2, hq3⟩
    rcases hr with ⟨hr1, hr2, hr3⟩
    dsimp only at hp1 hp2 hp3 hq1 hq2 hq3 hr1 hr2 hr3
    simp only [cellTripleXor, cellXor]
    refine ⟨?_, ?_, ?_⟩
    · cases ax <;> simp only [CliffordAxis.parity] at hp1 hq1 hr1 ⊢ <;>
        exact bool_xor2_triple hp1 hq1 hr1
    · rw [hp2, hq2, hr2]
      exact bool_xor3_triple a1 b1 c1 a2 b2 c2 a3 b3 c3
    · rw [hp3, hq3, hr3]
      cases ax <;> cases d <;> rfl

/-! ## Section 2: Formal `S₃`-Clifford Binary Affine Decomposition Tree (`CliffordTree`) & Exact `2^k = 2^{e/2}` Bound -/

/-- A full `k`-bit ripple-adder tuple `(a, b, c0, t, c)` representing `k` consecutive full-adder cells. -/
structure AddChainTuple (k : Nat) where
  a  : Fin k → Bool
  b  : Fin k → Bool
  c0 : Bool
  t  : Fin k → Bool
  c  : Fin (k + 1) → Bool

/-- Coordinatewise XOR on `AddChainTuple k`. -/
def AddChainTuple.xor {k : Nat} (x y : AddChainTuple k) : AddChainTuple k where
  a  := fun i => x.a i ^^ y.a i
  b  := fun i => x.b i ^^ y.b i
  c0 := x.c0 ^^ y.c0
  t  := fun i => x.t i ^^ y.t i
  c  := fun i => x.c i ^^ y.c i

/-- Triple XOR `x ⊕ y ⊕ z` on `AddChainTuple k`. -/
def AddChainTuple.tripleXor {k : Nat} (x y z : AddChainTuple k) : AddChainTuple k :=
  (x.xor y).xor z

/-- A subset of `AddChainTuple k` is affine iff closed under triple XOR. -/
def IsAffineTupleSet {k : Nat} (S : AddChainTuple k → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → S (x.tripleXor y z)

/-- Exact `k`-cell full-adder chain relation `a + b + c0 = t + 2^k * c_k`. -/
def ValidAddChain (k : Nat) (x : AddChainTuple k) : Prop :=
  x.c ⟨0, Nat.zero_lt_succ k⟩ = x.c0 ∧
  ∀ i : Fin k,
    fullAddCell (x.a i) (x.b i) (x.c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (x.t i) (x.c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Explicit single-cell `𝔽₂`-linear specification at bit index `idx`:
represents the 3 pure `𝔽₂`-linear equations induced by splitting `axis` with branch value `branch`. -/
structure CellLeafEq (k : Nat) where
  idx    : Fin k
  axis   : CliffordAxis
  branch : Bool
  deriving DecidableEq

/-- The 3 explicit `𝔽₂`-linear equations enforced at cell `eq.idx`. -/
def CellLeafEq.holds {k : Nat} (eq : CellLeafEq k) (x : AddChainTuple k) : Prop :=
  let i := eq.idx
  let ci := x.c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let co := x.c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  eq.axis.parity (x.a i) (x.b i) ci (x.t i) = eq.branch ∧
  x.t i = (x.a i ^^ x.b i ^^ ci) ∧
  co = eq.axis.carryOut eq.branch (x.a i) (x.b i) ci

/-- Explicit leaf affine specification: `c 0 = c0` together with a list of cell-level
`𝔽₂`-linear equation triples. -/
abbrev LeafAffineSpec (k : Nat) := List (CellLeafEq k)

def LeafAffineSpec.holds {k : Nat} (spec : LeafAffineSpec k) (x : AddChainTuple k) : Prop :=
  x.c ⟨0, Nat.zero_lt_succ k⟩ = x.c0 ∧ ∀ eq ∈ spec, eq.holds x

/-- Formal binary `S₃`-Clifford affine decomposition tree over `k` consecutive full-adder cells.
Each internal node splits cell `cell : Fin k` along one of the 6 `CliffordAxis` parity axes into
`left` (`parity = false`) and `right` (`parity = true`); each leaf stores an explicit affine
specification `spec : LeafAffineSpec k`. -/
inductive CliffordTree (k : Nat) where
  | leaf (spec : LeafAffineSpec k) : CliffordTree k
  | node (cell : Fin k) (axis : CliffordAxis)
      (left right : CliffordTree k) : CliffordTree k

/-- Number of leaves in a `CliffordTree`. -/
def CliffordTree.leaves {k : Nat} : CliffordTree k → Nat
  | .leaf _ => 1
  | .node _ _ l r => l.leaves + r.leaves

/-- List of all leaf affine specifications in left-to-right order. -/
def CliffordTree.leafSpecs {k : Nat} : CliffordTree k → List (LeafAffineSpec k)
  | .leaf spec => [spec]
  | .node _ _ l r => l.leafSpecs ++ r.leafSpecs

theorem CliffordTree.leafSpecs_length {k : Nat} (T : CliffordTree k) :
    T.leafSpecs.length = T.leaves := by
  induction T with
  | leaf _ => rfl
  | node _ _ l r ihl ihr =>
    simp only [CliffordTree.leafSpecs, CliffordTree.leaves, List.length_append, ihl, ihr]

/-- Auxiliary builder splitting cells `k - m, …, k - 1` along `axes`. -/
def buildS3CliffordTreeAux (k : Nat) (axes : Fin k → CliffordAxis) :
    (m : Nat) → m ≤ k → LeafAffineSpec k → CliffordTree k
  | 0, _, pref => .leaf pref
  | m + 1, hm, pref =>
    let idx : Fin k := ⟨k - (m + 1), by omega⟩
    let ax := axes idx
    .node idx ax
      (buildS3CliffordTreeAux k axes m (by omega)
        (pref ++ [{ idx := idx, axis := ax, branch := false }]))
      (buildS3CliffordTreeAux k axes m (by omega)
        (pref ++ [{ idx := idx, axis := ax, branch := true }]))

/-- **General `S₃`-Clifford Binary Affine Decomposition Tree Builder**:
Builds a binary affine decomposition tree for `k` consecutive full-adder cells allowing ANY choice
of one of the 6 `S₃`-Clifford axes `axes : Fin k → CliffordAxis` at each bit position. -/
def buildS3CliffordTree (k : Nat) (axes : Fin k → CliffordAxis) : CliffordTree k :=
  buildS3CliffordTreeAux k axes k (Nat.le_refl k) []

/-- Exact binary recurrence bound `2^{e / 2}` for `e` remaining linear rank equations (`+2` per branch). -/
def s3BinaryBound (e : Nat) : Nat :=
  2 ^ (e / 2)

theorem s3BinaryBound_recurrence (e : Nat) :
    s3BinaryBound (e + 2) = 2 * s3BinaryBound e := by
  unfold s3BinaryBound
  have hdiv : (e + 2) / 2 = e / 2 + 1 := by omega
  rw [hdiv, Nat.pow_succ]; omega

theorem buildS3CliffordTreeAux_leaves (k : Nat) (axes : Fin k → CliffordAxis) :
    ∀ (m : Nat) (hm : m ≤ k) (pref : LeafAffineSpec k),
      (buildS3CliffordTreeAux k axes m hm pref).leaves = 2 ^ m
  | 0, _, _ => rfl
  | m + 1, hm, pref => by
    simp only [buildS3CliffordTreeAux, CliffordTree.leaves,
      buildS3CliffordTreeAux_leaves k axes m (by omega)]
    rw [Nat.pow_succ]; omega

theorem buildS3CliffordTree_leaves (k : Nat) (axes : Fin k → CliffordAxis) :
    (buildS3CliffordTree k axes).leaves = 2 ^ k :=
  buildS3CliffordTreeAux_leaves k axes k (Nat.le_refl k) []

/-- Canonical suffix leaf specification determined by `axes` and branch bits `branches`. -/
def tailSpec (k : Nat) (axes : Fin k → CliffordAxis) (branches : Fin k → Bool) :
    (m : Nat) → m ≤ k → LeafAffineSpec k
  | 0, _ => []
  | m + 1, hm =>
    let idx : Fin k := ⟨k - (m + 1), by omega⟩
    { idx := idx, axis := axes idx, branch := branches idx } ::
      tailSpec k axes branches m (by omega)

/-- Complete leaf specification determined by `axes` and branch vector `branches : Fin k → Bool`. -/
def specOfBranches (k : Nat) (axes : Fin k → CliffordAxis) (branches : Fin k → Bool) :
    LeafAffineSpec k :=
  tailSpec k axes branches k (Nat.le_refl k)

private theorem tailSpec_congr_ge (k : Nat) (axes : Fin k → CliffordAxis)
    (b1 b2 : Fin k → Bool) :
    ∀ (m : Nat) (hm : m ≤ k),
      (∀ i : Fin k, k - m ≤ i.val → b1 i = b2 i) →
      tailSpec k axes b1 m hm = tailSpec k axes b2 m hm
  | 0, _, _ => rfl
  | m + 1, hm, h => by
    simp only [tailSpec]
    have hhd : b1 ⟨k - (m + 1), by omega⟩ = b2 ⟨k - (m + 1), by omega⟩ :=
      h ⟨k - (m + 1), by omega⟩ (Nat.le_refl _)
    rw [hhd]
    congr 1
    exact tailSpec_congr_ge k axes b1 b2 m (by omega) (fun i hi => h i (by omega))

private theorem mem_tailSpec_of_ge (k : Nat) (axes : Fin k → CliffordAxis)
    (branches : Fin k → Bool) :
    ∀ (m : Nat) (hm : m ≤ k) (i : Fin k), k - m ≤ i.val →
      { idx := i, axis := axes i, branch := branches i } ∈ tailSpec k axes branches m hm
  | 0, _, i, hi => by omega
  | m + 1, hm, i, hi => by
    simp only [tailSpec, List.mem_cons]
    by_cases heq : i.val = k - (m + 1)
    · left
      rcases i with ⟨iv, ilt⟩
      dsimp only at heq
      subst heq; rfl
    · right
      exact mem_tailSpec_of_ge k axes branches m (by omega) i (by omega)

private theorem eq_of_mem_tailSpec (k : Nat) (axes : Fin k → CliffordAxis)
    (branches : Fin k → Bool) :
    ∀ (m : Nat) (hm : m ≤ k) (eq : CellLeafEq k),
      eq ∈ tailSpec k axes branches m hm →
      eq = { idx := eq.idx, axis := axes eq.idx, branch := branches eq.idx } ∧ k - m ≤ eq.idx.val
  | 0, _, _, h => by simp [tailSpec] at h
  | m + 1, hm, eq, h => by
    simp only [tailSpec, List.mem_cons] at h
    rcases h with rfl | htail
    · exact ⟨rfl, Nat.le_refl _⟩
    · obtain ⟨heq, hge⟩ := eq_of_mem_tailSpec k axes branches m (by omega) eq htail
      exact ⟨heq, by omega⟩

theorem mem_specOfBranches_iff (k : Nat) (axes : Fin k → CliffordAxis)
    (branches : Fin k → Bool) (eq : CellLeafEq k) :
    eq ∈ specOfBranches k axes branches ↔
      eq = { idx := eq.idx, axis := axes eq.idx, branch := branches eq.idx } := by
  constructor
  · intro h
    exact (eq_of_mem_tailSpec k axes branches k (Nat.le_refl k) eq h).1
  · intro h
    rw [h]
    exact mem_tailSpec_of_ge k axes branches k (Nat.le_refl k) eq.idx (by omega)

theorem specOfBranches_injective (k : Nat) (axes : Fin k → CliffordAxis)
    {b1 b2 : Fin k → Bool}
    (h : specOfBranches k axes b1 = specOfBranches k axes b2) : b1 = b2 := by
  funext i
  have hmem : { idx := i, axis := axes i, branch := b1 i } ∈ specOfBranches k axes b2 := by
    rw [← h, mem_specOfBranches_iff]
  have heq := (mem_specOfBranches_iff k axes b2 _).mp hmem
  exact congrArg CellLeafEq.branch heq

private theorem mem_leafSpecs_buildAux_iff (k : Nat) (axes : Fin k → CliffordAxis) :
    ∀ (m : Nat) (hm : m ≤ k) (pref : LeafAffineSpec k) (spec : LeafAffineSpec k),
      spec ∈ (buildS3CliffordTreeAux k axes m hm pref).leafSpecs ↔
        ∃ branches : Fin k → Bool, spec = pref ++ tailSpec k axes branches m hm
  | 0, _, pref, spec => by
    simp only [buildS3CliffordTreeAux, CliffordTree.leafSpecs, List.mem_singleton, tailSpec,
      List.append_nil]
    exact ⟨fun h => ⟨fun _ => false, h⟩, fun ⟨_, h⟩ => h⟩
  | m + 1, hm, pref, spec => by
    simp only [buildS3CliffordTreeAux, CliffordTree.leafSpecs, List.mem_append,
      mem_leafSpecs_buildAux_iff k axes m (by omega)]
    constructor
    · rintro (⟨b, h⟩ | ⟨b, h⟩)
      · let b' : Fin k → Bool := fun i => if i.val = k - (m + 1) then false else b i
        refine ⟨b', ?_⟩
        rw [h, List.append_assoc, List.singleton_append]
        have htail : tailSpec k axes b m (by omega) = tailSpec k axes b' m (by omega) :=
          tailSpec_congr_ge k axes b b' m (by omega) (fun i hi => by
            have hne : i.val ≠ k - (m + 1) := by omega
            simp [b', hne])
        simp only [tailSpec, ← htail, b', ite_true]
      · let b' : Fin k → Bool := fun i => if i.val = k - (m + 1) then true else b i
        refine ⟨b', ?_⟩
        rw [h, List.append_assoc, List.singleton_append]
        have htail : tailSpec k axes b m (by omega) = tailSpec k axes b' m (by omega) :=
          tailSpec_congr_ge k axes b b' m (by omega) (fun i hi => by
            have hne : i.val ≠ k - (m + 1) := by omega
            simp [b', hne])
        simp only [tailSpec, ← htail, b', ite_true]
    · rintro ⟨b, h⟩
      cases hbi : b ⟨k - (m + 1), by omega⟩
      · left
        refine ⟨b, ?_⟩
        rw [h, List.append_assoc, List.singleton_append]
        simp only [tailSpec]
        rw [hbi]
      · right
        refine ⟨b, ?_⟩
        rw [h, List.append_assoc, List.singleton_append]
        simp only [tailSpec]
        rw [hbi]

theorem mem_leafSpecs_build_iff (k : Nat) (axes : Fin k → CliffordAxis) (spec : LeafAffineSpec k) :
    spec ∈ (buildS3CliffordTree k axes).leafSpecs ↔
      ∃ branches : Fin k → Bool, spec = specOfBranches k axes branches := by
  simpa [buildS3CliffordTree, specOfBranches] using
    mem_leafSpecs_buildAux_iff k axes k (Nat.le_refl k) [] spec

private theorem nodup_leafSpecs_buildAux (k : Nat) (axes : Fin k → CliffordAxis) :
    ∀ (m : Nat) (hm : m ≤ k) (pref : LeafAffineSpec k),
      (buildS3CliffordTreeAux k axes m hm pref).leafSpecs.Nodup
  | 0, _, pref => by
    simp [buildS3CliffordTreeAux, CliffordTree.leafSpecs]
  | m + 1, hm, pref => by
    simp only [buildS3CliffordTreeAux, CliffordTree.leafSpecs]
    rw [List.nodup_append]
    refine ⟨nodup_leafSpecs_buildAux k axes m (by omega) _,
            nodup_leafSpecs_buildAux k axes m (by omega) _, ?_⟩
    intro s hsL s2 hsR heq
    subst heq
    rw [mem_leafSpecs_buildAux_iff] at hsL hsR
    obtain ⟨b1, h1⟩ := hsL
    obtain ⟨b2, h2⟩ := hsR
    let e0 : CellLeafEq k := { idx := ⟨k - (m + 1), by omega⟩, axis := axes ⟨k - (m + 1), by omega⟩, branch := false }
    let e1 : CellLeafEq k := { idx := ⟨k - (m + 1), by omega⟩, axis := axes ⟨k - (m + 1), by omega⟩, branch := true }
    have hcat : pref ++ (e0 :: tailSpec k axes b1 m (by omega)) =
        pref ++ (e1 :: tailSpec k axes b2 m (by omega)) := by
      rw [← List.singleton_append, ← List.append_assoc, ← h1, h2, List.append_assoc,
        List.singleton_append]
    have htail := List.append_cancel_left hcat
    have hhd := List.cons.inj htail
    have hbr : false = true := congrArg CellLeafEq.branch hhd.1
    exact Bool.false_ne_true hbr

theorem nodup_leafSpecs_build (k : Nat) (axes : Fin k → CliffordAxis) :
    (buildS3CliffordTree k axes).leafSpecs.Nodup :=
  nodup_leafSpecs_buildAux k axes k (Nat.le_refl k) []

/-- **Every `CellLeafEq` is Affine (Closed Under Triple XOR)**. -/
theorem cellLeafEq_isAffine {k : Nat} (eq : CellLeafEq k) :
    IsAffineTupleSet eq.holds := by
  intro x y z hx hy hz
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  rcases hz with ⟨hz1, hz2, hz3⟩
  simp only [CellLeafEq.holds, AddChainTuple.tripleXor, AddChainTuple.xor]
  refine ⟨?_, ?_, ?_⟩
  · cases hax : eq.axis <;> simp only [hax, CliffordAxis.parity] at hx1 hy1 hz1 ⊢ <;>
      exact bool_xor2_triple hx1 hy1 hz1
  · rw [hx2, hy2, hz2]
    exact bool_xor3_triple _ _ _ _ _ _ _ _ _
  · rw [hx3, hy3, hz3]
    cases eq.axis <;> cases eq.branch <;> rfl

/-- **Every Leaf Specification Defines a Genuine Affine Subspace of `AddChainTuple k`**. -/
theorem leafAffineSpec_isAffine {k : Nat} (spec : LeafAffineSpec k) :
    IsAffineTupleSet spec.holds := by
  intro x y z hx hy hz
  refine ⟨?_, ?_⟩
  · simp only [AddChainTuple.tripleXor, AddChainTuple.xor, hx.1, hy.1, hz.1]
  · intro eq heq
    exact cellLeafEq_isAffine eq x y z (hx.2 eq heq) (hy.2 eq heq) (hz.2 eq heq)

/-- **Explicit `𝔽₂`-Linear Carry Function on Any Leaf `(axes, branches)`**:
At every position `j ≤ k`, `c_j` is a pure `𝔽₂`-linear function (in fact a single coordinate
projection) of `(a, b, c0)`. -/
def leafCarryFn {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (a b : Fin k → Bool) (c0 : Bool) : (j : Nat) → j ≤ k → Bool
  | 0, _ => c0
  | j + 1, hj =>
    let i : Fin k := ⟨j, by omega⟩
    (axes i).carryOut (branches i) (a i) (b i) (leafCarryFn axes branches a b c0 j (by omega))

/-- **Explicit `𝔽₂`-Linear Sum Function on Any Leaf `(axes, branches)`**:
At every bit `i : Fin k`, `t_i = a_i ⊕ b_i ⊕ c_i` is a pure `𝔽₂`-linear function of `(a, b, c0)`. -/
def leafSumFn {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (a b : Fin k → Bool) (c0 : Bool) (i : Fin k) : Bool :=
  a i ^^ b i ^^ leafCarryFn axes branches a b c0 i.val (Nat.le_of_lt i.isLt)

theorem leafCarryFn_linear {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (a1 b1 a2 b2 : Fin k → Bool) (c0_1 c0_2 : Bool) :
    ∀ (j : Nat) (hj : j ≤ k),
      leafCarryFn axes branches (fun i => a1 i ^^ a2 i) (fun i => b1 i ^^ b2 i) (c0_1 ^^ c0_2) j hj =
        (leafCarryFn axes branches a1 b1 c0_1 j hj ^^ leafCarryFn axes branches a2 b2 c0_2 j hj)
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [leafCarryFn]
    have ih := leafCarryFn_linear axes branches a1 b1 a2 b2 c0_1 c0_2 j (by omega)
    rw [ih]
    cases axes ⟨j, by omega⟩ <;> cases branches ⟨j, by omega⟩ <;> rfl

theorem leafSumFn_linear {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (a1 b1 a2 b2 : Fin k → Bool) (c0_1 c0_2 : Bool) (i : Fin k) :
    leafSumFn axes branches (fun r => a1 r ^^ a2 r) (fun r => b1 r ^^ b2 r) (c0_1 ^^ c0_2) i =
      (leafSumFn axes branches a1 b1 c0_1 i ^^ leafSumFn axes branches a2 b2 c0_2 i) := by
  simp only [leafSumFn, leafCarryFn_linear]
  rw [bool_xor_swap4 (a1 i ^^ b1 i) _ (a2 i ^^ b2 i) _, bool_xor_swap4 (a1 i) (b1 i) (a2 i) (b2 i)]

theorem specOfBranches_holds_carries_and_sums {k : Nat}
    (axes : Fin k → CliffordAxis) (branches : Fin k → Bool) (x : AddChainTuple k)
    (hx : (specOfBranches k axes branches).holds x) :
    (∀ j : Fin (k + 1),
      x.c j = leafCarryFn axes branches x.a x.b x.c0 j.val (Nat.le_of_lt_succ j.isLt)) ∧
    (∀ i : Fin k,
      x.t i = leafSumFn axes branches x.a x.b x.c0 i) := by
  have hc : ∀ (j : Nat) (hj : j ≤ k),
      x.c ⟨j, Nat.lt_succ_of_le hj⟩ = leafCarryFn axes branches x.a x.b x.c0 j hj := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hx.1
    | succ j ih =>
      intro hj
      let i : Fin k := ⟨j, by omega⟩
      have hmem : { idx := i, axis := axes i, branch := branches i } ∈
          specOfBranches k axes branches := (mem_specOfBranches_iff k axes branches _).mpr rfl
      have heq := hx.2 _ hmem
      simp only [CellLeafEq.holds] at heq
      simp only [leafCarryFn]
      rw [heq.2.2, ih (by omega)]
  refine ⟨fun j => hc j.val (Nat.le_of_lt_succ j.isLt), fun i => ?_⟩
  have hmem : { idx := i, axis := axes i, branch := branches i } ∈
      specOfBranches k axes branches := (mem_specOfBranches_iff k axes branches _).mpr rfl
  have heq := hx.2 _ hmem
  simp only [CellLeafEq.holds] at heq
  simp only [leafSumFn]
  rw [heq.2.1, hc i.val (Nat.le_of_lt i.isLt)]

/-! ### Exact Bijection Between Every Leaf and `Bool × (Fin k → Bool)` (Exact Leaf Size `2^{k+1}`) -/

/-- Decode `(a_i, b_i)` from incoming carry `ci`, branch bit `d`, and the single free bit `u`. -/
def CliffordAxis.decodePair (ax : CliffordAxis) (d ci u : Bool) : Bool × Bool :=
  match ax with
  | .ab  | .cit => (u, u ^^ d)
  | .at_ | .cib => (u, ci ^^ d)
  | .bt  | .cia => (ci ^^ d, u)

/-- Extract the single free bit `u` from `(a_i, b_i)`. -/
def CliffordAxis.encodeFree (ax : CliffordAxis) (a b : Bool) : Bool :=
  match ax with
  | .bt | .cia => b
  | _          => a

private theorem cliffordAxis_encode_decode (ax : CliffordAxis) (d ci u : Bool) :
    let ab := ax.decodePair d ci u
    ax.encodeFree ab.1 ab.2 = u := by
  cases ax <;> rfl

private theorem cliffordAxis_decode_parity (ax : CliffordAxis) (d ci u : Bool) :
    let ab := ax.decodePair d ci u
    ax.parity ab.1 ab.2 ci (ab.1 ^^ ab.2 ^^ ci) = d := by
  cases ax <;> cases d <;> cases ci <;> cases u <;> decide

private theorem cliffordAxis_decode_encode (ax : CliffordAxis) (d a b ci t : Bool)
    (hp : ax.parity a b ci t = d) (ht : t = (a ^^ b ^^ ci)) :
    ax.decodePair d ci (ax.encodeFree a b) = (a, b) := by
  subst ht
  cases ax <;> cases d <;> cases a <;> cases b <;> cases ci <;> simp_all [
    CliffordAxis.parity, CliffordAxis.decodePair, CliffordAxis.encodeFree]

/-- Recursive carry recovery from `(c0, u)` on leaf `(axes, branches)`. -/
def carryFromFree {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (c0 : Bool) (u : Fin k → Bool) : (j : Nat) → j ≤ k → Bool
  | 0, _ => c0
  | j + 1, hj =>
    let i : Fin k := ⟨j, by omega⟩
    let ci := carryFromFree axes branches c0 u j (by omega)
    let ab := (axes i).decodePair (branches i) ci (u i)
    (axes i).carryOut (branches i) ab.1 ab.2 ci

/-- Construct the unique `AddChainTuple k` in leaf `(axes, branches)` from `(c0, u)`. -/
def leafDecode {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (cu : Bool × (Fin k → Bool)) : AddChainTuple k where
  a  := fun i => ((axes i).decodePair (branches i)
          (carryFromFree axes branches cu.1 cu.2 i.val (Nat.le_of_lt i.isLt)) (cu.2 i)).1
  b  := fun i => ((axes i).decodePair (branches i)
          (carryFromFree axes branches cu.1 cu.2 i.val (Nat.le_of_lt i.isLt)) (cu.2 i)).2
  c0 := cu.1
  t  := fun i =>
          let ci := carryFromFree axes branches cu.1 cu.2 i.val (Nat.le_of_lt i.isLt)
          let ab := (axes i).decodePair (branches i) ci (cu.2 i)
          ab.1 ^^ ab.2 ^^ ci
  c  := fun j => carryFromFree axes branches cu.1 cu.2 j.val (Nat.le_of_lt_succ j.isLt)

/-- Extract the `k + 1` free bits `(c0, u)` from any tuple `x` in leaf `(axes, branches)`. -/
def leafEncode {k : Nat} (axes : Fin k → CliffordAxis) (x : AddChainTuple k) :
    Bool × (Fin k → Bool) :=
  (x.c0, fun i => (axes i).encodeFree (x.a i) (x.b i))

theorem leafDecode_holds {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (cu : Bool × (Fin k → Bool)) :
    (specOfBranches k axes branches).holds (leafDecode axes branches cu) := by
  refine ⟨rfl, ?_⟩
  intro eq heq
  rw [mem_specOfBranches_iff] at heq
  rw [heq]
  simp only [CellLeafEq.holds, leafDecode]
  exact ⟨cliffordAxis_decode_parity _ _ _ _, trivial, rfl⟩

theorem leafEncode_leafDecode {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (cu : Bool × (Fin k → Bool)) :
    leafEncode axes (leafDecode axes branches cu) = cu := by
  rcases cu with ⟨c0, u⟩
  simp only [leafEncode, leafDecode]
  congr 1
  funext i
  exact cliffordAxis_encode_decode _ _ _ _

theorem leafDecode_leafEncode {k : Nat} (axes : Fin k → CliffordAxis) (branches : Fin k → Bool)
    (x : AddChainTuple k) (hx : (specOfBranches k axes branches).holds x) :
    leafDecode axes branches (leafEncode axes x) = x := by
  have hc : ∀ (j : Nat) (hj : j ≤ k),
      carryFromFree axes branches x.c0 (fun i => (axes i).encodeFree (x.a i) (x.b i)) j hj =
        x.c ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hx.1.symm
    | succ j ih =>
      intro hj
      let i : Fin k := ⟨j, by omega⟩
      have hmem : { idx := i, axis := axes i, branch := branches i } ∈
          specOfBranches k axes branches := (mem_specOfBranches_iff k axes branches _).mpr rfl
      have heq := hx.2 _ hmem
      simp only [CellLeafEq.holds] at heq
      simp only [carryFromFree, ih (by omega)]
      have hpair := cliffordAxis_decode_encode (axes i) (branches i) (x.a i) (x.b i)
        (x.c ⟨j, by omega⟩) (x.t i) heq.1 heq.2.1
      rw [hpair]
      exact heq.2.2.symm
  have hab : ∀ i : Fin k,
      (axes i).decodePair (branches i)
        (carryFromFree axes branches x.c0 (fun r => (axes r).encodeFree (x.a r) (x.b r))
          i.val (Nat.le_of_lt i.isLt))
        ((axes i).encodeFree (x.a i) (x.b i)) = (x.a i, x.b i) := by
    intro i
    rw [hc i.val (Nat.le_of_lt i.isLt)]
    have hmem : { idx := i, axis := axes i, branch := branches i } ∈
        specOfBranches k axes branches := (mem_specOfBranches_iff k axes branches _).mpr rfl
    have heq := hx.2 _ hmem
    exact cliffordAxis_decode_encode _ _ _ _ _ _ heq.1 heq.2.1
  rcases x with ⟨xa, xb, xc0, xt, xc⟩
  simp only [leafDecode, leafEncode]
  congr 1
  · funext i; exact congrArg Prod.fst (hab i)
  · funext i; exact congrArg Prod.snd (hab i)
  · funext i
    have hmem : { idx := i, axis := axes i, branch := branches i } ∈
        specOfBranches k axes branches := (mem_specOfBranches_iff k axes branches _).mpr rfl
    have heq := hx.2 _ hmem
    simp only [CellLeafEq.holds] at heq
    have hp := hab i
    dsimp only at hp
    rw [hp, hc i.val (Nat.le_of_lt i.isLt)]
    exact heq.2.1.symm
  · funext j
    exact hc j.val (Nat.le_of_lt_succ j.isLt)

/-- **Theorem 4 (`s3_clifford_tree_exact_partition_and_leaves`)**:
For EVERY `k : Nat` and EVERY schedule of `S₃`-Clifford axes `axes : Fin k → CliffordAxis`,
the binary affine decomposition tree `T := buildS3CliffordTree k axes` satisfies:
1. **Exact leaf count**: `T.leaves = 2 ^ k` (equivalently `T.leaves = s3BinaryBound (2 * k) = 2 ^ ((2 * k) / 2)`
   for remaining linear rank `e = 2 * k`), and `T.leafSpecs.length = 2 ^ k` with `T.leafSpecs.Nodup`.
2. **Soundness**: Every tuple satisfying any leaf specification `spec ∈ T.leafSpecs` is a valid
   `k`-bit full-adder chain (`ValidAddChain k x`).
3. **Completeness & Uniqueness (Exact Partition)**: Every valid `k`-bit full-adder chain
   `ValidAddChain k x` lies in a **unique** leaf `spec ∈ T.leafSpecs`.
4. **Affineness, Explicit Linear Forms, & Exact Size `2^{k+1}`**: Every leaf `spec ∈ T.leafSpecs`:
   - is a genuine affine subspace of `AddChainTuple k` (closed under triple XOR),
   - admits explicit `𝔽₂`-linear functions `carryFn` and `sumFn` of `(a, b, c0)` computing all
     carries `c_j` and sum bits `t_i`, and
   - is in explicit bijection with `Bool × (Fin k → Bool)` (exact leaf cardinality `2^{k+1}`). -/
theorem s3_clifford_tree_exact_partition_and_leaves (k : Nat) (axes : Fin k → CliffordAxis) :
    let T := buildS3CliffordTree k axes
    T.leaves = 2 ^ k ∧
    T.leaves = s3BinaryBound (2 * k) ∧
    T.leafSpecs.length = 2 ^ k ∧
    T.leafSpecs.Nodup ∧
    (∀ spec ∈ T.leafSpecs, ∀ x : AddChainTuple k, spec.holds x → ValidAddChain k x) ∧
    (∀ x : AddChainTuple k, ValidAddChain k x →
      ∃ spec, spec ∈ T.leafSpecs ∧ spec.holds x ∧
        ∀ spec', spec' ∈ T.leafSpecs → spec'.holds x → spec' = spec) ∧
    (∀ spec ∈ T.leafSpecs,
      IsAffineTupleSet spec.holds ∧
      (∃ (carryFn : (Fin k → Bool) → (Fin k → Bool) → Bool → Fin (k + 1) → Bool)
         (sumFn : (Fin k → Bool) → (Fin k → Bool) → Bool → Fin k → Bool),
         (∀ a1 b1 c1 a2 b2 c2 j,
           carryFn (fun i => a1 i ^^ a2 i) (fun i => b1 i ^^ b2 i) (c1 ^^ c2) j =
             (carryFn a1 b1 c1 j ^^ carryFn a2 b2 c2 j)) ∧
         (∀ a1 b1 c1 a2 b2 c2 i,
           sumFn (fun r => a1 r ^^ a2 r) (fun r => b1 r ^^ b2 r) (c1 ^^ c2) i =
             (sumFn a1 b1 c1 i ^^ sumFn a2 b2 c2 i)) ∧
         (∀ x : AddChainTuple k, spec.holds x →
           (∀ j, x.c j = carryFn x.a x.b x.c0 j) ∧
           (∀ i, x.t i = sumFn x.a x.b x.c0 i))) ∧
      (∃ (dec : Bool × (Fin k → Bool) → AddChainTuple k)
         (enc : AddChainTuple k → Bool × (Fin k → Bool)),
         (∀ cu, spec.holds (dec cu)) ∧
         (∀ cu, enc (dec cu) = cu) ∧
         (∀ x, spec.holds x → dec (enc x) = x))) := by
  intro T
  have hleaves : T.leaves = 2 ^ k := buildS3CliffordTree_leaves k axes
  have hbin : T.leaves = s3BinaryBound (2 * k) := by
    rw [hleaves, s3BinaryBound]
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
  refine ⟨hleaves, hbin, ?_, nodup_leafSpecs_build k axes, ?_, ?_, ?_⟩
  · rw [CliffordTree.leafSpecs_length, hleaves]
  · -- Soundness
    intro spec hspec x hx
    rw [mem_leafSpecs_build_iff] at hspec
    obtain ⟨branches, rfl⟩ := hspec
    refine ⟨hx.1, fun i => ?_⟩
    have hmem : { idx := i, axis := axes i, branch := branches i } ∈
        specOfBranches k axes branches := (mem_specOfBranches_iff k axes branches _).mpr rfl
    have heq := hx.2 _ hmem
    exact ((cliffordAxis_cell_linear_iff (axes i) (branches i)
      (x.a i) (x.b i) (x.c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (x.t i) (x.c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).mpr heq).1
  · -- Completeness & Uniqueness
    intro x hvalid
    let branches : Fin k → Bool := fun i =>
      (axes i).parity (x.a i) (x.b i) (x.c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (x.t i)
    refine ⟨specOfBranches k axes branches,
      (mem_leafSpecs_build_iff k axes _).mpr ⟨branches, rfl⟩, ?_, ?_⟩
    · refine ⟨hvalid.1, ?_⟩
      intro eq heq
      rw [mem_specOfBranches_iff] at heq
      rw [heq]
      exact (cliffordAxis_cell_linear_iff (axes eq.idx) (branches eq.idx)
        (x.a eq.idx) (x.b eq.idx) (x.c ⟨eq.idx.val, Nat.lt_succ_of_lt eq.idx.isLt⟩)
        (x.t eq.idx) (x.c ⟨eq.idx.val + 1, Nat.succ_lt_succ eq.idx.isLt⟩)).mp
        ⟨hvalid.2 eq.idx, rfl⟩
    · intro spec' hspec' hx'
      rw [mem_leafSpecs_build_iff] at hspec'
      obtain ⟨branches', rfl⟩ := hspec'
      congr 1
      funext i
      have hmem : { idx := i, axis := axes i, branch := branches' i } ∈
          specOfBranches k axes branches' := (mem_specOfBranches_iff k axes branches' _).mpr rfl
      have heq := hx'.2 _ hmem
      exact heq.1.symm
  · -- Affineness, Explicit Linear Forms, and Exact Size `2^{k+1}` Bijection
    intro spec hspec
    rw [mem_leafSpecs_build_iff] at hspec
    obtain ⟨branches, rfl⟩ := hspec
    refine ⟨leafAffineSpec_isAffine _, ?_, ?_⟩
    · refine ⟨fun a b c0 j => leafCarryFn axes branches a b c0 j.val (Nat.le_of_lt_succ j.isLt),
              fun a b c0 i => leafSumFn axes branches a b c0 i,
              fun a1 b1 c1 a2 b2 c2 j =>
                leafCarryFn_linear axes branches a1 b1 a2 b2 c1 c2 j.val (Nat.le_of_lt_succ j.isLt),
              fun a1 b1 c1 a2 b2 c2 i =>
                leafSumFn_linear axes branches a1 b1 a2 b2 c1 c2 i,
              fun x hx => specOfBranches_holds_carries_and_sums axes branches x hx⟩
    · exact ⟨leafDecode axes branches, leafEncode axes,
        leafDecode_holds axes branches,
        leafEncode_leafDecode axes branches,
        leafDecode_leafEncode axes branches⟩

/-! ### Exact Quantitative Comparison Against Prior 3-Way Variable-Target Recurrence (`> 100×` at `e = 64`) -/

/-- Prior 3-way variable-target recurrence `T₃(e) = T₃(e - 2) + 2 · T₃(e - 3)`. -/
def var3WayBound : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n + 3 => var3WayBound (n + 1) + 2 * var3WayBound n

private def var3WayStep (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (st.2.1, st.2.2, st.2.1 + 2 * st.1)

private def var3WayIter : Nat → Nat × Nat × Nat
  | 0 => (1, 1, 2)
  | n + 1 => var3WayStep (var3WayIter n)

private theorem var3WayIter_spec (n : Nat) :
    var3WayIter n = (var3WayBound n, var3WayBound (n + 1), var3WayBound (n + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [var3WayIter, var3WayStep, ih, var3WayBound]

private theorem var3WayBound_eq_iter (n : Nat) :
    var3WayBound n = (var3WayIter n).1 := by
  rw [var3WayIter_spec]

/-- **Exact Quantitative Comparison Against Prior 3-Way Variable-Target Recurrence**:
For `var3WayBound` (`T₃(0)=1, T₃(1)=1, T₃(2)=2, T₃(e) = T₃(e-2) + 2·T₃(e-3)`):
- At `e = 32` (`k = 16`): `var3WayBound 32 = 552,112 > 8 · 2^{16}` (`8.42×`).
- At `e = 64` (`k = 32`): `var3WayBound 64 = 374,652,288,208`, strictly between `87 · 2^{32}`
  and `88 · 2^{32}` (`87.23×`; note the asymptotic root ratio `r^{64}/2^{32} ≈ 107.3` has a
  leading constant `c ≈ 0.813`, so the exact discrete ratio crosses `100×` at `e = 66`!).
- At `e = 66` (`k = 33`): `var3WayBound 66 = 867,168,770,846 > 100 · 2^{33}` (`100.95×`).
- At `e = 96` (`k = 48`): `var3WayBound 96 = 254,233,162,808,351,984 > 900 · 2^{48}` (`903.22×`). -/
theorem s3_clifford_beats_3way_var_bound :
    var3WayBound 32 = 552112 ∧
    8 * (2 ^ 16) < var3WayBound 32 ∧
    var3WayBound 64 = 374652288208 ∧
    87 * (2 ^ 32) < var3WayBound 64 ∧
    var3WayBound 64 < 88 * (2 ^ 32) ∧
    87 * s3BinaryBound 64 < var3WayBound 64 ∧
    100 * (2 ^ 33) < var3WayBound 66 ∧
    900 * (2 ^ 48) < var3WayBound 96 := by
  rw [var3WayBound_eq_iter 32, var3WayBound_eq_iter 64,
      var3WayBound_eq_iter 66, var3WayBound_eq_iter 96]
  decide

/-! ## Section 3: Universal Remark 5 Classical Affine Cover Lower Bound (`≥ 2^k` for All `k : Nat`) -/

/-- Inductive representation of the `2k + 1` input bits `(a, b, c0)` of `k` consecutive full-adder cells,
structured from LSB (`c0`) up to MSB `(a_{k-1}, b_{k-1})` for clean induction on `k`. -/
inductive AddInput : Nat → Type where
  | base (c0 : Bool) : AddInput 0
  | snoc {k : Nat} (lo : AddInput k) (a b : Bool) : AddInput (k + 1)
  deriving DecidableEq

/-- Coordinatewise XOR on `AddInput k`. -/
def AddInput.xor {k : Nat} : AddInput k → AddInput k → AddInput k
  | .base c1, .base c2 => .base (c1 ^^ c2)
  | .snoc lo1 a1 b1, .snoc lo2 a2 b2 => .snoc (lo1.xor lo2) (a1 ^^ a2) (b1 ^^ b2)

/-- Triple XOR `x ⊕ y ⊕ z` on `AddInput k`. -/
def AddInput.tripleXor {k : Nat} (x y z : AddInput k) : AddInput k :=
  (x.xor y).xor z

theorem AddInput.tripleXor_same {k : Nat} : ∀ x : AddInput k, x.tripleXor x x = x
  | .base c0 => by
    simp only [AddInput.tripleXor, AddInput.xor, Bool.xor_self, Bool.false_xor]
  | .snoc lo a b => by
    simp only [AddInput.tripleXor, AddInput.xor, Bool.xor_self, Bool.false_xor]
    exact congrArg (fun u => AddInput.snoc u a b) (AddInput.tripleXor_same lo)

/-- Top carry-out `c_k` of `k` consecutive full-adder cells. -/
def AddInput.carryOut : {k : Nat} → AddInput k → Bool
  | 0, .base c0 => c0
  | _ + 1, .snoc lo a b => maj a b lo.carryOut

/-- Carry `c_j` (`0 ≤ j ≤ k`) of `k` consecutive full-adder cells. -/
def AddInput.carryAt : {k : Nat} → AddInput k → (j : Nat) → j ≤ k → Bool
  | 0, .base c0, 0, _ => c0
  | k + 1, .snoc lo a b, j, _ =>
    if h : j ≤ k then lo.carryAt j h else maj a b lo.carryOut

theorem AddInput.carryAt_top {k : Nat} (x : AddInput k) :
    x.carryAt k (Nat.le_refl k) = x.carryOut := by
  cases x with
  | base c0 => rfl
  | @snoc k' lo a b =>
    simp only [AddInput.carryAt, AddInput.carryOut]
    have hnot : ¬ (k' + 1 ≤ k') := Nat.not_succ_le_self k'
    simp [hnot]

theorem AddInput.carryAt_snoc_le {k : Nat} (lo : AddInput k) (a b : Bool)
    (j : Nat) (hj : j ≤ k) :
    (AddInput.snoc lo a b).carryAt j (Nat.le_succ_of_le hj) = lo.carryAt j hj := by
  simp only [AddInput.carryAt, hj, dite_true]

/-- Affine subset predicate (closed under triple XOR) on `AddInput k`. -/
def IsAffineInput {k : Nat} (A : AddInput k → Prop) : Prop :=
  ∀ x y z, A x → A y → A z → A (x.tripleXor y z)

/-- Predicate asserting that all carries `c_0, …, c_k` are `𝔽₂`-affine on `A ⊆ AddInput k`. -/
def CarriesAffineOn {k : Nat} (A : AddInput k → Prop) : Prop :=
  ∀ (j : Nat) (hj : j ≤ k) (x y z : AddInput k),
    A x → A y → A z →
    (x.tripleXor y z).carryAt j hj = (x.carryAt j hj ^^ y.carryAt j hj ^^ z.carryAt j hj)

/-- Complete enumeration of all `2^{2k+1}` inputs in `AddInput k`. -/
def allInputs : (k : Nat) → List (AddInput k)
  | 0 => [.base false, .base true]
  | k + 1 =>
    (allInputs k).flatMap fun lo =>
      [.snoc lo false false, .snoc lo false true, .snoc lo true false, .snoc lo true true]

/-- Cardinality of a decidable subset `P : AddInput k → Bool`. -/
def cardInput {k : Nat} (P : AddInput k → Bool) : Nat :=
  (allInputs k).countP P

private theorem length_flatMap_quad {α β : Type} (l : List α) (f1 f2 f3 f4 : α → β) :
    (l.flatMap fun x => [f1 x, f2 x, f3 x, f4 x]).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

theorem allInputs_length : ∀ k : Nat, (allInputs k).length = 2 ^ (2 * k + 1)
  | 0 => rfl
  | k + 1 => by
    rw [allInputs, length_flatMap_quad, allInputs_length k]
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, Nat.pow_add]
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h4]; omega
    omega

theorem mem_allInputs {k : Nat} (x : AddInput k) : x ∈ allInputs k := by
  induction x with
  | base c0 =>
    cases c0 <;> decide
  | snoc lo a b ih =>
    rw [allInputs, List.mem_flatMap]
    refine ⟨lo, ih, ?_⟩
    cases a <;> cases b <;> simp

private theorem countP_flatMap_quad_le_two_mul {α β : Type} (l : List α)
    (f1 f2 f3 f4 : α → β) (P : β → Bool) (Q : α → Bool)
    (h : ∀ x ∈ l,
      (if P (f1 x) then 1 else 0) + (if P (f2 x) then 1 else 0) +
      (if P (f3 x) then 1 else 0) + (if P (f4 x) then 1 else 0) ≤
        2 * (if Q x then 1 else 0)) :
    (l.flatMap fun x => [f1 x, f2 x, f3 x, f4 x]).countP P ≤ 2 * l.countP Q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.countP_cons]
    cases h1 : P (f1 x) <;> cases h2 : P (f2 x) <;>
    cases h3 : P (f3 x) <;> cases h4 : P (f4 x) <;>
    cases hq : Q x <;> simp only [h1, h2, h3, h4, hq] at hx ⊢ <;> omega

/-- **Fundamental Non-Affineness of Majority**:
For ANY fixed incoming carry `ci ∈ {0, 1}`, the XOR of `maj(a, b, ci)` over all four pairs
`(a, b) ∈ 𝔽₂²` is `1 ≠ 0` — hence no affine subset containing a full `(a, b)` fiber can keep
`maj(a, b, ci)` affine! -/
theorem maj_quad_xor_eq_true (ci : Bool) :
    (maj false false ci ^^ maj false true ci ^^ maj true false ci ^^ maj true true ci) = true := by
  cases ci <;> decide

/-- Projection of `A : AddInput (k + 1) → Bool` onto `AddInput k` dropping the top pair `(a_k, b_k)`. -/
def projInputPred {k : Nat} (A : AddInput (k + 1) → Bool) (lo : AddInput k) : Bool :=
  A (.snoc lo false false) || A (.snoc lo false true) ||
  A (.snoc lo true false)  || A (.snoc lo true true)

private theorem fiber_le_two_of_affine_carry {k : Nat} (A : AddInput (k + 1) → Bool)
    (haff : IsAffineInput (fun x => A x = true))
    (hcar : CarriesAffineOn (fun x => A x = true))
    (lo : AddInput k) :
    (if A (.snoc lo false false) then 1 else 0) +
    (if A (.snoc lo false true)  then 1 else 0) +
    (if A (.snoc lo true false)  then 1 else 0) +
    (if A (.snoc lo true true)   then 1 else 0) ≤
      2 * (if projInputPred A lo then 1 else 0) := by
  have hlo : lo.tripleXor lo lo = lo := AddInput.tripleXor_same lo
  have htri_eq : ∀ a1 b1 a2 b2 a3 b3 : Bool,
      (AddInput.snoc lo a1 b1).tripleXor (AddInput.snoc lo a2 b2) (AddInput.snoc lo a3 b3) =
        AddInput.snoc lo (a1 ^^ a2 ^^ a3) (b1 ^^ b2 ^^ b3) := by
    intro a1 b1 a2 b2 a3 b3
    simp only [AddInput.tripleXor, AddInput.xor]
    exact congrArg (fun u => AddInput.snoc u (a1 ^^ a2 ^^ a3) (b1 ^^ b2 ^^ b3)) hlo
  have hno4 : ¬ (A (.snoc lo false false) = true ∧ A (.snoc lo false true) = true ∧
      A (.snoc lo true false) = true ∧ A (.snoc lo true true) = true) := by
    rintro ⟨h00, h01, h10, _⟩
    have hc := hcar (k + 1) (Nat.le_refl (k + 1))
      (.snoc lo false false) (.snoc lo false true) (.snoc lo true false) h00 h01 h10
    rw [htri_eq] at hc
    simp only [AddInput.carryAt_top, AddInput.carryOut] at hc
    revert hc
    cases lo.carryOut <;> decide
  cases h00 : A (.snoc lo false false) <;> cases h01 : A (.snoc lo false true) <;>
  cases h10 : A (.snoc lo true false)  <;> cases h11 : A (.snoc lo true true)
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · -- 3 trues (01, 10, 11) ⇒ triple XOR gives 00 = true, contradiction
    have h := haff (.snoc lo false true) (.snoc lo true false) (.snoc lo true true) h01 h10 h11
    rw [htri_eq] at h
    simp [h00] at h
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · simp [projInputPred, h00, h01, h10, h11]
  · -- 3 trues (00, 10, 11) ⇒ triple XOR gives 01 = true, contradiction
    have h := haff (.snoc lo false false) (.snoc lo true false) (.snoc lo true true) h00 h10 h11
    rw [htri_eq] at h
    simp [h01] at h
  · simp [projInputPred, h00, h01, h10, h11]
  · -- 3 trues (00, 01, 11) ⇒ triple XOR gives 10 = true, contradiction
    have h := haff (.snoc lo false false) (.snoc lo false true) (.snoc lo true true) h00 h01 h11
    rw [htri_eq] at h
    simp [h10] at h
  · -- 3 trues (00, 01, 10) ⇒ triple XOR gives 11 = true, contradiction
    have h := haff (.snoc lo false false) (.snoc lo false true) (.snoc lo true false) h00 h01 h10
    rw [htri_eq] at h
    simp [h11] at h
  · -- 4 trues ⇒ impossible by `hno4`
    exact False.elim (hno4 ⟨h00, h01, h10, h11⟩)

private theorem projInputPred_exists {k : Nat} (A : AddInput (k + 1) → Bool) (lo : AddInput k)
    (h : projInputPred A lo = true) : ∃ a b : Bool, A (.snoc lo a b) = true := by
  simp only [projInputPred, Bool.or_eq_true] at h
  rcases h with ((h00 | h01) | h10) | h11
  · exact ⟨false, false, h00⟩
  · exact ⟨false, true, h01⟩
  · exact ⟨true, false, h10⟩
  · exact ⟨true, true, h11⟩

private theorem projInputPred_of_snoc {k : Nat} (A : AddInput (k + 1) → Bool)
    (lo : AddInput k) (a b : Bool) (h : A (.snoc lo a b) = true) :
    projInputPred A lo = true := by
  simp only [projInputPred, Bool.or_eq_true]
  cases a <;> cases b
  · left; left; left; exact h
  · left; left; right; exact h
  · left; right; exact h
  · right; exact h

/-- **Universal Affine-Carry Subspace Cardinality Bound (All `k : Nat`)**:
For EVERY `k : Nat`, if `A ⊆ 𝔽₂^{2k+1}` is an affine subset (closed under triple XOR) on which
all carries `c_0, …, c_k` of `k` consecutive full-adder cells are `𝔽₂`-affine, then:
`|A| ≤ 2^{k + 1}`. -/
theorem affine_carry_subset_card_le :
    ∀ (k : Nat) (A : AddInput k → Bool),
      IsAffineInput (fun x => A x = true) →
      CarriesAffineOn (fun x => A x = true) →
      cardInput A ≤ 2 ^ (k + 1)
  | 0, A, _, _ => by
    have hle : (allInputs 0).countP A ≤ (allInputs 0).length := List.countP_le_length
    simpa [cardInput, allInputs] using hle
  | k + 1, A, haff, hcar => by
    let Q := projInputPred A
    have hQ_aff : IsAffineInput (fun lo => Q lo = true) := by
      intro x y z hx hy hz
      obtain ⟨a1, b1, h1⟩ := projInputPred_exists A x hx
      obtain ⟨a2, b2, h2⟩ := projInputPred_exists A y hy
      obtain ⟨a3, b3, h3⟩ := projInputPred_exists A z hz
      have htri := haff (.snoc x a1 b1) (.snoc y a2 b2) (.snoc z a3 b3) h1 h2 h3
      exact projInputPred_of_snoc A (x.tripleXor y z) (a1 ^^ a2 ^^ a3) (b1 ^^ b2 ^^ b3) htri
    have hQ_car : CarriesAffineOn (fun lo => Q lo = true) := by
      intro j hj x y z hx hy hz
      obtain ⟨a1, b1, h1⟩ := projInputPred_exists A x hx
      obtain ⟨a2, b2, h2⟩ := projInputPred_exists A y hy
      obtain ⟨a3, b3, h3⟩ := projInputPred_exists A z hz
      have hc := hcar j (Nat.le_succ_of_le hj) (.snoc x a1 b1) (.snoc y a2 b2) (.snoc z a3 b3)
        h1 h2 h3
      simpa only [AddInput.tripleXor, AddInput.xor, AddInput.carryAt_snoc_le _ _ _ j hj] using hc
    have hstep : cardInput A ≤ 2 * cardInput Q := by
      change (allInputs (k + 1)).countP A ≤ 2 * (allInputs k).countP Q
      rw [allInputs]
      exact countP_flatMap_quad_le_two_mul (allInputs k)
        (fun lo => .snoc lo false false) (fun lo => .snoc lo false true)
        (fun lo => .snoc lo true false)  (fun lo => .snoc lo true true)
        A Q (fun lo _ => fiber_le_two_of_affine_carry A haff hcar lo)
    have hih : cardInput Q ≤ 2 ^ (k + 1) :=
      affine_carry_subset_card_le k Q hQ_aff hQ_car
    calc cardInput A ≤ 2 * cardInput Q := hstep
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ (k + 2) := by rw [Nat.pow_succ 2 (k + 1)]; omega

private theorem sum_countP_cons_ge {α : Type} (x : α) (xs : List α)
    (cover : List (α → Bool)) (hcov : ∃ A ∈ cover, A x = true) :
    1 + (cover.map fun A => xs.countP A).sum ≤ (cover.map fun A => (x :: xs).countP A).sum := by
  induction cover with
  | nil =>
    rcases hcov with ⟨_, hmem, _⟩
    cases hmem
  | cons A As ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.countP_cons]
    cases hAx : A x
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rcases hcov with ⟨B, hB, hBx⟩
      simp only [List.mem_cons] at hB
      rcases hB with rfl | hBAs
      · rw [hAx] at hBx; cases hBx
      · have ih' := ih ⟨B, hBAs, hBx⟩
        omega
    · simp only [ite_true]
      have hmono : ∀ (cs : List (α → Bool)),
          (cs.map fun B => xs.countP B).sum ≤ (cs.map fun B => (x :: xs).countP B).sum := by
        intro cs
        induction cs with
        | nil => simp
        | cons B Bs ihB =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.countP_cons]
          cases B x <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have hAs := hmono As
      omega

private theorem length_le_sum_countP_of_cover {α : Type} (l : List α)
    (cover : List (α → Bool)) (hcov : ∀ x ∈ l, ∃ A ∈ cover, A x = true) :
    l.length ≤ (cover.map fun A => l.countP A).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := sum_countP_cons_ge x xs cover (hcov x List.mem_cons_self)
    have h2 := ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons]
    omega

private theorem sum_map_le_mul {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- **Remark 5 Lower Bound on `AddInput k` (Constructive Decidable-Cover Form)**:
Any finite family of affine subsets `A_1, …, A_N ⊆ 𝔽₂^{2k+1}` covering all `2^{2k+1}` inputs
on each of which all carries `c_0, …, c_k` are `𝔽₂`-affine satisfies `2^k ≤ N`. -/
theorem classical_affine_cover_k_adders_lower_bound_input (k : Nat)
    (cover : List (AddInput k → Bool))
    (haff : ∀ A ∈ cover, IsAffineInput (fun x => A x = true))
    (hcar : ∀ A ∈ cover, CarriesAffineOn (fun x => A x = true))
    (hcov : ∀ x : AddInput k, ∃ A ∈ cover, A x = true) :
    2 ^ k ≤ cover.length := by
  have h1 : 2 ^ (2 * k + 1) ≤ (cover.map cardInput).sum := by
    rw [← allInputs_length k]
    exact length_le_sum_countP_of_cover (allInputs k) cover (fun x _ => hcov x)
  have h2 : (cover.map cardInput).sum ≤ cover.length * 2 ^ (k + 1) :=
    sum_map_le_mul cover cardInput (2 ^ (k + 1))
      (fun A hA => affine_carry_subset_card_le k A (haff A hA) (hcar A hA))
  have hpow : 2 ^ (2 * k + 1) = 2 ^ k * 2 ^ (k + 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have hmul : 2 ^ k * 2 ^ (k + 1) ≤ cover.length * 2 ^ (k + 1) := by
    rw [← hpow]; exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 2))

/-! ### Exact Bridge to Standard `(Fin k → Bool) × (Fin k → Bool) × Bool` & Lifted Graph `ValidAddChain k` -/

/-- Standard input tuple `(a, b, c0) ∈ (Fin k → Bool) × (Fin k → Bool) × Bool`. -/
abbrev StdInput (k : Nat) := (Fin k → Bool) × (Fin k → Bool) × Bool

def StdInput.xor {k : Nat} (x y : StdInput k) : StdInput k :=
  (fun i => x.1 i ^^ y.1 i, fun i => x.2.1 i ^^ y.2.1 i, x.2.2 ^^ y.2.2)

def StdInput.tripleXor {k : Nat} (x y z : StdInput k) : StdInput k :=
  (x.xor y).xor z

def IsAffineStdInput {k : Nat} (A : StdInput k → Prop) : Prop :=
  ∀ x y z, A x → A y → A z → A (x.tripleXor y z)

/-- Deterministic carry `c_j` (`0 ≤ j ≤ k`) computed by `k` consecutive full-adder cells on `StdInput k`. -/
def stdCarry {k : Nat} (x : StdInput k) : (j : Nat) → j ≤ k → Bool
  | 0, _ => x.2.2
  | j + 1, hj => maj (x.1 ⟨j, by omega⟩) (x.2.1 ⟨j, by omega⟩) (stdCarry x j (by omega))

/-- Deterministic sum bit `t_i` (`i : Fin k`) on `StdInput k`. -/
def stdSum {k : Nat} (x : StdInput k) (i : Fin k) : Bool :=
  x.1 i ^^ x.2.1 i ^^ stdCarry x i.val (Nat.le_of_lt i.isLt)

/-- Lifted graph point `(a, b, c0, t(a,b,c0), c(a,b,c0)) ∈ AddChainTuple k`. -/
def stdLift {k : Nat} (x : StdInput k) : AddChainTuple k where
  a  := x.1
  b  := x.2.1
  c0 := x.2.2
  t  := stdSum x
  c  := fun j => stdCarry x j.val (Nat.le_of_lt_succ j.isLt)

/-- Predicate asserting all carries `c_0, …, c_k` are `𝔽₂`-affine on `A ⊆ StdInput k`. -/
def StdCarriesAffineOn {k : Nat} (A : StdInput k → Prop) : Prop :=
  ∀ (j : Nat) (hj : j ≤ k) (x y z : StdInput k),
    A x → A y → A z →
    stdCarry (x.tripleXor y z) j hj = (stdCarry x j hj ^^ stdCarry y j hj ^^ stdCarry z j hj)

theorem stdLift_validAddChain {k : Nat} (x : StdInput k) :
    ValidAddChain k (stdLift x) := by
  refine ⟨rfl, fun i => ?_⟩
  rw [fullAddCell_iff_xor_maj]
  exact ⟨rfl, rfl⟩

theorem validAddChain_eq_stdLift {k : Nat} (y : AddChainTuple k) (h : ValidAddChain k y) :
    y = stdLift (y.a, y.b, y.c0) := by
  have hc : ∀ (j : Nat) (hj : j ≤ k),
      y.c ⟨j, Nat.lt_succ_of_le hj⟩ = stdCarry (y.a, y.b, y.c0) j hj := by
    intro j
    induction j with
    | zero => intro _; exact h.1
    | succ j ih =>
      intro hj
      have hcell := (fullAddCell_iff_xor_maj _ _ _ _ _).mp (h.2 ⟨j, by omega⟩)
      simp only [stdCarry]
      rw [hcell.2, ih (by omega)]
  rcases y with ⟨ya, yb, yc0, yt, yc⟩
  simp only [stdLift]
  congr 1
  · funext i
    have hcell := (fullAddCell_iff_xor_maj _ _ _ _ _).mp (h.2 i)
    dsimp only at hcell hc
    simp only [stdSum]
    rw [hcell.1, hc i.val (Nat.le_of_lt i.isLt)]
  · funext j
    exact hc j.val (Nat.le_of_lt_succ j.isLt)

/-- **Exact Graph-Affineness Equivalence**:
A subset `A ⊆ StdInput k` has an affine lifted graph `{(x, t(x), c(x)) | x ∈ A} ⊆ AddChainTuple k`
if and only if `A` is affine in `𝔽₂^{2k+1}` AND all carries `c_0, …, c_k` are `𝔽₂`-affine on `A`. -/
theorem liftedGraph_affine_iff (k : Nat) (A : StdInput k → Prop) :
    IsAffineTupleSet (fun y => ∃ x, A x ∧ y = stdLift x) ↔
      (IsAffineStdInput A ∧ StdCarriesAffineOn A) := by
  constructor
  · intro hgraph
    refine ⟨?_, ?_⟩
    · intro x y z hx hy hz
      have htri := hgraph (stdLift x) (stdLift y) (stdLift z)
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      rcases htri with ⟨w, hw, heq⟩
      have hwx : w = x.tripleXor y z := by
        have ha : (stdLift w).a = ((stdLift x).tripleXor (stdLift y) (stdLift z)).a :=
          congrArg AddChainTuple.a heq.symm
        have hb : (stdLift w).b = ((stdLift x).tripleXor (stdLift y) (stdLift z)).b :=
          congrArg AddChainTuple.b heq.symm
        have hc0 : (stdLift w).c0 = ((stdLift x).tripleXor (stdLift y) (stdLift z)).c0 :=
          congrArg AddChainTuple.c0 heq.symm
        rcases w with ⟨wa, wb, wc0⟩
        rcases x with ⟨xa, xb, xc0⟩
        rcases y with ⟨ya, yb, yc0⟩
        rcases z with ⟨za, zb, zc0⟩
        simp only [stdLift, AddChainTuple.tripleXor, AddChainTuple.xor] at ha hb hc0
        simp only [StdInput.tripleXor, StdInput.xor, ha, hb, hc0]
      rwa [← hwx]
    · intro j hj x y z hx hy hz
      have htri := hgraph (stdLift x) (stdLift y) (stdLift z)
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      rcases htri with ⟨w, _, heq⟩
      have hwx : w = x.tripleXor y z := by
        have ha : (stdLift w).a = ((stdLift x).tripleXor (stdLift y) (stdLift z)).a :=
          congrArg AddChainTuple.a heq.symm
        have hb : (stdLift w).b = ((stdLift x).tripleXor (stdLift y) (stdLift z)).b :=
          congrArg AddChainTuple.b heq.symm
        have hc0 : (stdLift w).c0 = ((stdLift x).tripleXor (stdLift y) (stdLift z)).c0 :=
          congrArg AddChainTuple.c0 heq.symm
        rcases w with ⟨wa, wb, wc0⟩
        rcases x with ⟨xa, xb, xc0⟩
        rcases y with ⟨ya, yb, yc0⟩
        rcases z with ⟨za, zb, zc0⟩
        simp only [stdLift, AddChainTuple.tripleXor, AddChainTuple.xor] at ha hb hc0
        simp only [StdInput.tripleXor, StdInput.xor, ha, hb, hc0]
      subst hwx
      have hc := congrArg (fun u : AddChainTuple k => u.c ⟨j, Nat.lt_succ_of_le hj⟩) heq
      exact hc.symm
  · rintro ⟨haff, hcar⟩ y1 y2 y3 ⟨x1, hx1, rfl⟩ ⟨x2, hx2, rfl⟩ ⟨x3, hx3, rfl⟩
    refine ⟨x1.tripleXor x2 x3, haff x1 x2 x3 hx1 hx2 hx3, ?_⟩
    simp only [stdLift, AddChainTuple.tripleXor, AddChainTuple.xor]
    congr 1
    · funext i
      simp only [stdSum]
      rw [hcar i.val (Nat.le_of_lt i.isLt) x1 x2 x3 hx1 hx2 hx3]
      exact bool_xor3_triple _ _ _ _ _ _ _ _ _
    · funext j
      exact (hcar j.val (Nat.le_of_lt_succ j.isLt) x1 x2 x3 hx1 hx2 hx3).symm

/-- Canonical conversion `AddInput k → StdInput k`. -/
def toStdInput : {k : Nat} → AddInput k → StdInput k
  | 0, .base c0 =>
    (fun i => False.elim (Nat.not_lt_zero i.val i.isLt),
     fun i => False.elim (Nat.not_lt_zero i.val i.isLt),
     c0)
  | k + 1, .snoc lo ak bk =>
    let p := toStdInput lo
    (fun i => if h : i.val < k then p.1 ⟨i.val, h⟩ else ak,
     fun i => if h : i.val < k then p.2.1 ⟨i.val, h⟩ else bk,
     p.2.2)

/-- Canonical inverse `StdInput k → AddInput k`. -/
def ofStdInput : {k : Nat} → StdInput k → AddInput k
  | 0, (_, _, c0) => .base c0
  | k + 1, (a, b, c0) =>
    .snoc (ofStdInput (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                       fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, c0))
          (a ⟨k, Nat.lt_succ_self k⟩) (b ⟨k, Nat.lt_succ_self k⟩)

theorem toStdInput_ofStdInput : ∀ {k : Nat} (x : StdInput k), toStdInput (ofStdInput x) = x
  | 0, (a, b, c0) => by
    simp only [ofStdInput, toStdInput]
    congr 1
    · funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
    · congr 1
      funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | k + 1, (a, b, c0) => by
    simp only [ofStdInput, toStdInput, toStdInput_ofStdInput]
    congr 1
    · funext i
      by_cases h : i.val < k
      · simp [h]
      · have heq : i.val = k := by omega
        have hfin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
        simp [hfin]
    · congr 1
      funext i
      by_cases h : i.val < k
      · simp [h]
      · have heq : i.val = k := by omega
        have hfin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
        simp [hfin]

theorem toStdInput_xor :
    ∀ {k : Nat} (x y : AddInput k),
      toStdInput (x.xor y) = (toStdInput x).xor (toStdInput y)
  | 0, .base c1, .base c2 => by
    simp only [AddInput.xor, toStdInput, StdInput.xor]
    congr 1
    · funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
    · congr 1
      funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | k + 1, .snoc lo1 a1 b1, .snoc lo2 a2 b2 => by
    simp only [AddInput.xor, toStdInput, StdInput.xor, toStdInput_xor lo1 lo2]
    congr 1
    · funext i; by_cases h : i.val < k <;> simp [h]
    · congr 1
      funext i; by_cases h : i.val < k <;> simp [h]

theorem toStdInput_tripleXor {k : Nat} (x y z : AddInput k) :
    toStdInput (x.tripleXor y z) = (toStdInput x).tripleXor (toStdInput y) (toStdInput z) := by
  simp only [AddInput.tripleXor, StdInput.tripleXor, toStdInput_xor]

private theorem stdCarry_snoc_le {k : Nat} (lo : AddInput k) (ak bk : Bool) :
    ∀ (j : Nat) (hj : j ≤ k),
      stdCarry (toStdInput (AddInput.snoc lo ak bk)) j (Nat.le_succ_of_le hj) =
        stdCarry (toStdInput lo) j hj
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [stdCarry]
    rw [stdCarry_snoc_le lo ak bk j (by omega)]
    have hlt : j < k := by omega
    have h1 : (toStdInput (AddInput.snoc lo ak bk)).1 ⟨j, by omega⟩ = (toStdInput lo).1 ⟨j, hlt⟩ := by
      simp [toStdInput, hlt]
    have h2 : (toStdInput (AddInput.snoc lo ak bk)).2.1 ⟨j, by omega⟩ = (toStdInput lo).2.1 ⟨j, hlt⟩ := by
      simp [toStdInput, hlt]
    rw [h1, h2]

theorem carryAt_eq_stdCarry :
    ∀ {k : Nat} (x : AddInput k) (j : Nat) (hj : j ≤ k),
      x.carryAt j hj = stdCarry (toStdInput x) j hj
  | 0, .base c0, 0, _ => rfl
  | k + 1, .snoc lo ak bk, j, hj => by
    by_cases hle : j ≤ k
    · rw [AddInput.carryAt_snoc_le lo ak bk j hle, stdCarry_snoc_le lo ak bk j hle]
      exact carryAt_eq_stdCarry lo j hle
    · have hjk : j = k + 1 := by omega
      subst hjk
      rw [AddInput.carryAt_top, AddInput.carryOut]
      simp only [stdCarry]
      have hnot : ¬ (k < k) := Nat.lt_irrefl k
      have h1 : (toStdInput (AddInput.snoc lo ak bk)).1 ⟨k, Nat.lt_succ_self k⟩ = ak := by
        simp [toStdInput, hnot]
      have h2 : (toStdInput (AddInput.snoc lo ak bk)).2.1 ⟨k, Nat.lt_succ_self k⟩ = bk := by
        simp [toStdInput, hnot]
      rw [h1, h2, stdCarry_snoc_le lo ak bk k (Nat.le_refl k),
        ← carryAt_eq_stdCarry lo k (Nat.le_refl k), AddInput.carryAt_top]

/-- **Remark 5 (`classical_affine_cover_k_adders_lower_bound`) — Universal for ALL `k : Nat`**:
For EVERY `k N : Nat` and EVERY family of `N` subsets `cover : Fin N → (StdInput k → Prop)`:
if each `cover m` is an affine subset of `𝔽₂^{2k+1}` on which all carries `c_0, …, c_k` are
`𝔽₂`-affine, and `cover` covers all `2^{2k+1}` inputs `(a, b, c0)`, then:
**`2 ^ k ≤ N`**! -/
theorem classical_affine_cover_k_adders_lower_bound (k N : Nat)
    (cover : Fin N → (StdInput k → Prop))
    (haff : ∀ m : Fin N, IsAffineStdInput (cover m))
    (hcar : ∀ m : Fin N, StdCarriesAffineOn (cover m))
    (hcov : ∀ x : StdInput k, ∃ m : Fin N, cover m x) :
    2 ^ k ≤ N := by
  open Classical in
  let coverList : List (AddInput k → Bool) :=
    (List.finRange N).map fun m x => decide (cover m (toStdInput x))
  have hlen : coverList.length = N := by
    simp [coverList]
  rw [← hlen]
  apply classical_affine_cover_k_adders_lower_bound_input k coverList
  · intro A hA
    rw [List.mem_map] at hA
    obtain ⟨m, _, rfl⟩ := hA
    intro x y z hx hy hz
    simp only [decide_eq_true_eq] at hx hy hz ⊢
    rw [toStdInput_tripleXor]
    exact haff m _ _ _ hx hy hz
  · intro A hA
    rw [List.mem_map] at hA
    obtain ⟨m, _, rfl⟩ := hA
    intro j hj x y z hx hy hz
    simp only [decide_eq_true_eq] at hx hy hz
    rw [carryAt_eq_stdCarry, carryAt_eq_stdCarry, carryAt_eq_stdCarry, carryAt_eq_stdCarry,
      toStdInput_tripleXor]
    exact hcar m j hj _ _ _ hx hy hz
  · intro x
    obtain ⟨m, hm⟩ := hcov (toStdInput x)
    refine ⟨fun u => decide (cover m (toStdInput u)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩
    · simp only [decide_eq_true_eq]; exact hm

/-- **Remark 5 (Graph-Cover Form, Directly Comparable to Theorem 4)**:
Any finite family of `N` affine subsets `G : Fin N → (AddChainTuple k → Prop)` of the full
`k`-bit adder graph `ValidAddChain k` (sound and covering all valid tuples) MUST satisfy
**`2 ^ k ≤ N`**! -/
theorem classical_affine_graph_cover_k_adders_lower_bound (k N : Nat)
    (G : Fin N → (AddChainTuple k → Prop))
    (haff : ∀ m : Fin N, IsAffineTupleSet (G m))
    (hsound : ∀ m : Fin N, ∀ y, G m y → ValidAddChain k y)
    (hcov : ∀ y : AddChainTuple k, ValidAddChain k y → ∃ m : Fin N, G m y) :
    2 ^ k ≤ N := by
  let cover : Fin N → (StdInput k → Prop) := fun m x => G m (stdLift x)
  have hgraph_of : ∀ m : Fin N, IsAffineTupleSet (fun y => ∃ x, cover m x ∧ y = stdLift x) := by
    intro m
    rintro y1 y2 y3 ⟨x1, hx1, rfl⟩ ⟨x2, hx2, rfl⟩ ⟨x3, hx3, rfl⟩
    have htri : G m ((stdLift x1).tripleXor (stdLift x2) (stdLift x3)) :=
      haff m _ _ _ hx1 hx2 hx3
    have hval := hsound m _ htri
    have heq : ((stdLift x1).tripleXor (stdLift x2) (stdLift x3)) = stdLift (x1.tripleXor x2 x3) :=
      validAddChain_eq_stdLift _ hval
    refine ⟨x1.tripleXor x2 x3, ?_, heq⟩
    change G m (stdLift (x1.tripleXor x2 x3))
    rwa [← heq]
  apply classical_affine_cover_k_adders_lower_bound k N cover
  · intro m; exact ((liftedGraph_affine_iff k (cover m)).mp (hgraph_of m)).1
  · intro m; exact ((liftedGraph_affine_iff k (cover m)).mp (hgraph_of m)).2
  · intro x
    exact hcov (stdLift x) (stdLift_validAddChain x)

/-- **Exact Optimality / Tightness Theorem (Theorem 4 + Remark 5 Combined)**:
For EVERY `k : Nat`, the `S₃`-Clifford binary affine decomposition achieves `2^k` affine leaves
covering `ValidAddChain k` (for ANY axis schedule `axes`), and NO classical affine cover of
`ValidAddChain k` can have fewer than `2^k` leaves. -/
theorem s3_clifford_exact_optimality_tight (k : Nat) (axes : Fin k → CliffordAxis) :
    (buildS3CliffordTree k axes).leaves = 2 ^ k ∧
    (∀ N : Nat, ∀ G : Fin N → (AddChainTuple k → Prop),
      (∀ m, IsAffineTupleSet (G m)) →
      (∀ m y, G m y → ValidAddChain k y) →
      (∀ y, ValidAddChain k y → ∃ m, G m y) →
      (buildS3CliffordTree k axes).leaves ≤ N) := by
  refine ⟨buildS3CliffordTree_leaves k axes, ?_⟩
  intro N G haff hsound hcov
  rw [buildS3CliffordTree_leaves k axes]
  exact classical_affine_graph_cover_k_adders_lower_bound k N G haff hsound hcov

end WordRecurrences.StepLeanFirstS3CliffordExactTreeBound
