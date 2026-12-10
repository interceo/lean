import Trajectory

namespace WordRecurrences.Step21UniversalObstruction

/-!
# Universal Combinatorial Obstructions, Middle-Word Basis Invariance,
# Fermat-Prime Rotation Homomorphism, and Nonlinear Boolean/ARX Identities

This module formalizes in pure Lean 4 (**zero `sorry`**, **zero `bv_decide`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Single-Word & `SCC ≤ 2` Combinatorial Obstructions (R=20, R=21, DM20 Circle, 3-Way Bridge):**
   - `r20_unique_three_eq_pivot`: `a6` is the unique variable in `a1..a12` killable in `≥ 3` of `{E16..E19}`.
   - `r20_no_four_of_four_triangular`: no 4-of-4 triangular elimination chain exists on R=20.
   - `r21_only_a6_a7_three_eq_pivots`: only `a6` and `a7` in `a1..a13` are killable in `≥ 3` of `{E16..E20}`.
   - `r21_no_four_of_five_triangular`: no 4-of-5 triangular elimination chain exists on R=21.
   - `r20_no_scc2_four_of_four` and `r21_no_scc2_four_of_five`: no `SCC ≤ 2` block-triangular
     2-cycle upgrade exists on R=20 (`4/4`) or R=21 (`4/5`).
   - `r21_no_three_way_bridge`: no pair of disjoint width-6 bridges fits inside `a1..a13` to
     produce 3-way additive separation `A × B × C`.
   - `dm20_circle_unique_pivot_a6` & `dm20_circle_no_second_var_in_16_18_19`: on the 20-variable
     Davies–Meyer cyclic circle, `a6` remains unique at `≥ 3` kills and `0` of the other 19
     variables can be killed in `≥ 2` of `{E16, E18, E19}`.
2. **Blind Spot #11 — Unique Middle-Word Equation-Basis Invariance:**
   - `middle_word_unique_to_eq`: `W[i - 7]` appears in `eqWords i` and in no other `eqWords j`
     (`i, j ∈ {16..20}, j ≠ i`).
   - `subst_basis_preserves_middle_word`: no combination/substitution of equations in `{E16..E20}`
     can cancel `W[i - 7]` (and thus its unkillable `d = 4` offset `a_{i-11}`).
3. **World 13A Fermat-Prime Rotation Homomorphism & Nonlinear Boolean/ARX Identities:**
   - `rotr_mod_allOnes` and corollaries for all five Fermat primes `p ∈ {3, 5, 17, 257, 65537}`.
   - `choose_xor_right`, `choose_and_mid`, `choose_not_or_mid`, `choose_xor_mid`.
   - `maj_add_maj_not`: `majority a x b + majority (~~~b) a x = a + x`.
   - `impliedWord_lawA_d2_linear` and `impliedWord_lawB_d3_kill`.
-/

/-! ## Section 1: Single-Word Killability and Universal R=20 / R=21 / DM20 Obstructions -/

/-- The 5 schedule-word indices appearing in local recurrence equation `E_i` (`i ≥ 16`). -/
def eqWords (i : Nat) : List Nat :=
  [i, i - 2, i - 7, i - 15, i - 16]

/-- Single-word killable offsets `d = j - k ∈ {3, 5, 6}` inside `W[j]`
(proven tight across all scalar and bitwise `Ch`/`Maj` modes). -/
def isKillableOffset (d : Int) : Bool :=
  d == 3 || d == 5 || d == 6

/-- Whether variable `a_k` can be eliminated from schedule word `W[j]` in single-word mode:
either `a_k` is outside the 9-word window `j - k ∈ [-1, 7]` of `W[j]`, or `j - k ∈ {3, 5, 6}`. -/
def canKillVarInWord (k j : Nat) : Bool :=
  let d : Int := (j : Int) - (k : Int)
  if -1 ≤ d && d ≤ 7 then isKillableOffset d else true

/-- Whether variable `a_k` can be eliminated from every schedule word appearing in equation `E_i`. -/
def canKillVarInEq (k i : Nat) : Bool :=
  (eqWords i).all (fun j => canKillVarInWord k j)

/-- Number of equations in `{E16..E19}` (Round 20) from which `a_k` is killable. -/
def killCountR20 (k : Nat) : Nat :=
  ([16, 17, 18, 19].filter (fun i => canKillVarInEq k i)).length

/-- Number of equations in `{E16..E20}` (Round 21) from which `a_k` is killable. -/
def killCountR21 (k : Nat) : Nat :=
  ([16, 17, 18, 19, 20].filter (fun i => canKillVarInEq k i)).length

private theorem r20_unique_pivot_fin :
    ∀ k : Fin 12, (3 ≤ killCountR20 (k.val + 1)) ↔ (k.val + 1 = 6) := by
  decide

/-- On Round 20 (`a1..a12`, `{E16..E19}`), `a6` is the UNIQUE variable killable in `≥ 3` equations. -/
theorem r20_unique_three_eq_pivot (k : Nat) (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    3 ≤ killCountR20 k ↔ k = 6 := by
  have h := r20_unique_pivot_fin ⟨k - 1, by omega⟩
  simpa [Nat.sub_add_cancel hk1] using h

private theorem r20_no_pair_two_kills_fin :
    ∀ e0 e1 : Fin 4, e0 ≠ e1 →
      ∀ v1 v2 : Fin 12, v1 ≠ v2 →
        ¬ (canKillVarInEq (v1.val + 1) (e0.val + 16) = true ∧
           canKillVarInEq (v1.val + 1) (e1.val + 16) = true ∧
           canKillVarInEq (v2.val + 1) (e0.val + 16) = true ∧
           canKillVarInEq (v2.val + 1) (e1.val + 16) = true) := by
  decide

/-- On Round 20, no two distinct variables in `a1..a12` can both be killed from the same pair
of distinct equations in `{E16..E19}`. -/
theorem r20_no_pair_with_two_kills (e0 e1 v1 v2 : Nat)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 19) (he1 : 16 ≤ e1 ∧ e1 ≤ 19) (hne_e : e0 ≠ e1)
    (hv1 : 1 ≤ v1 ∧ v1 ≤ 12) (hv2 : 1 ≤ v2 ∧ v2 ≤ 12) (hne_v : v1 ≠ v2) :
    ¬ (canKillVarInEq v1 e0 = true ∧ canKillVarInEq v1 e1 = true ∧
       canKillVarInEq v2 e0 = true ∧ canKillVarInEq v2 e1 = true) := by
  have h := r20_no_pair_two_kills_fin
    ⟨e0 - 16, by omega⟩ ⟨e1 - 16, by omega⟩ (by intro heq; apply hne_e; have := congrArg Fin.val heq; dsimp at this; omega)
    ⟨v1 - 1, by omega⟩ ⟨v2 - 1, by omega⟩ (by intro heq; apply hne_v; have := congrArg Fin.val heq; dsimp at this; omega)
  simpa [Nat.sub_add_cancel he0.1, Nat.sub_add_cancel he1.1,
    Nat.sub_add_cancel hv1.1, Nat.sub_add_cancel hv2.1] using h

/-- A 4-equation triangular elimination chain on equations `(e0, e1, e2, e3)` and variables
`(v0, v1, v2, v3)` requires `v1` killed in `e0`, `v2` killed in `{e0, e1}`, and `v3` killed in `{e0, e1, e2}`. -/
def IsTriangular4 (e0 e1 e2 e3 v0 v1 v2 v3 : Nat) : Prop :=
  e0 ≠ e1 ∧ e0 ≠ e2 ∧ e0 ≠ e3 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
  v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
  canKillVarInEq v1 e0 = true ∧
  canKillVarInEq v2 e0 = true ∧ canKillVarInEq v2 e1 = true ∧
  canKillVarInEq v3 e0 = true ∧ canKillVarInEq v3 e1 = true ∧ canKillVarInEq v3 e2 = true

/-- **Round-20 4-of-4 Triangular Obstruction:** No 4-of-4 single-word triangular elimination chain
exists in any of the 24 permutations of `(E16..E19)`. -/
theorem r20_no_four_of_four_triangular (e0 e1 e2 e3 v0 v1 v2 v3 : Nat)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 19) (he1 : 16 ≤ e1 ∧ e1 ≤ 19)
    (_he2 : 16 ≤ e2 ∧ e2 ≤ 19) (_he3 : 16 ≤ e3 ∧ e3 ≤ 19)
    (_hv0 : 1 ≤ v0 ∧ v0 ≤ 12) (_hv1 : 1 ≤ v1 ∧ v1 ≤ 12)
    (hv2 : 1 ≤ v2 ∧ v2 ≤ 12) (hv3 : 1 ≤ v3 ∧ v3 ≤ 12) :
    ¬ IsTriangular4 e0 e1 e2 e3 v0 v1 v2 v3 := by
  intro h
  rcases h with ⟨he01, _, _, _, _, _, _, _, _, _, _, hv23, _, h20, h21, h30, h31, _⟩
  exact r20_no_pair_with_two_kills e0 e1 v2 v3 he0 he1 he01 hv2 hv3 hv23 ⟨h20, h21, h30, h31⟩

private theorem r21_pivots_fin :
    ∀ k : Fin 13, (3 ≤ killCountR21 (k.val + 1)) ↔ (k.val + 1 = 6 ∨ k.val + 1 = 7) := by
  decide

/-- On Round 21 (`a1..a13`, `{E16..E20}`), ONLY `a6` and `a7` are killable in `≥ 3` equations. -/
theorem r21_only_a6_a7_three_eq_pivots (k : Nat) (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    3 ≤ killCountR21 k ↔ k = 6 ∨ k = 7 := by
  have h := r21_pivots_fin ⟨k - 1, by omega⟩
  simpa [Nat.sub_add_cancel hk1] using h

private theorem r21_no_pair_two_kills_fin :
    ∀ e0 e1 : Fin 5, e0 ≠ e1 →
      ∀ v1 v2 : Fin 13, v1 ≠ v2 →
        ¬ (canKillVarInEq (v1.val + 1) (e0.val + 16) = true ∧
           canKillVarInEq (v1.val + 1) (e1.val + 16) = true ∧
           canKillVarInEq (v2.val + 1) (e0.val + 16) = true ∧
           canKillVarInEq (v2.val + 1) (e1.val + 16) = true) := by
  decide

/-- On Round 21, no two distinct variables in `a1..a13` can both be killed from the same pair
of distinct equations in `{E16..E20}`. -/
theorem r21_no_pair_with_two_kills (e0 e1 v1 v2 : Nat)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 20) (he1 : 16 ≤ e1 ∧ e1 ≤ 20) (hne_e : e0 ≠ e1)
    (hv1 : 1 ≤ v1 ∧ v1 ≤ 13) (hv2 : 1 ≤ v2 ∧ v2 ≤ 13) (hne_v : v1 ≠ v2) :
    ¬ (canKillVarInEq v1 e0 = true ∧ canKillVarInEq v1 e1 = true ∧
       canKillVarInEq v2 e0 = true ∧ canKillVarInEq v2 e1 = true) := by
  have h := r21_no_pair_two_kills_fin
    ⟨e0 - 16, by omega⟩ ⟨e1 - 16, by omega⟩ (by intro heq; apply hne_e; have := congrArg Fin.val heq; dsimp at this; omega)
    ⟨v1 - 1, by omega⟩ ⟨v2 - 1, by omega⟩ (by intro heq; apply hne_v; have := congrArg Fin.val heq; dsimp at this; omega)
  simpa [Nat.sub_add_cancel he0.1, Nat.sub_add_cancel he1.1,
    Nat.sub_add_cancel hv1.1, Nat.sub_add_cancel hv2.1] using h

/-- **Round-21 4-of-5 Triangular Obstruction:** No 4-of-5 single-word triangular elimination chain
exists in any of the 120 ordered 4-tuples of `(E16..E20)`. -/
theorem r21_no_four_of_five_triangular (e0 e1 e2 e3 v0 v1 v2 v3 : Nat)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 20) (he1 : 16 ≤ e1 ∧ e1 ≤ 20)
    (_he2 : 16 ≤ e2 ∧ e2 ≤ 20) (_he3 : 16 ≤ e3 ∧ e3 ≤ 20)
    (_hv0 : 1 ≤ v0 ∧ v0 ≤ 13) (_hv1 : 1 ≤ v1 ∧ v1 ≤ 13)
    (hv2 : 1 ≤ v2 ∧ v2 ≤ 13) (hv3 : 1 ≤ v3 ∧ v3 ≤ 13) :
    ¬ IsTriangular4 e0 e1 e2 e3 v0 v1 v2 v3 := by
  intro h
  rcases h with ⟨he01, _, _, _, _, _, _, _, _, _, _, hv23, _, h20, h21, h30, h31, _⟩
  exact r21_no_pair_with_two_kills e0 e1 v2 v3 he0 he1 he01 hv2 hv3 hv23 ⟨h20, h21, h30, h31⟩

/-! ### `SCC ≤ 2` 2-Cycle Block-Triangular Obstructions (R=20 `4/4` and R=21 `4/5`) -/

/-- Variables strictly pinned by killing a 3-equation pivot `a_p` at offsets `d ∈ {3, 5, 6}` in
`W[p+3], W[p+5], W[p+6]`: namely `a_{p-3}, a_{p-1}, a_{p+1}, a_{p+2}, a_{p+3}, a_{p+5}`
(e.g., for `p = 6`: `{a3, a5, a7, a8, a9, a11}`; for `p = 7`: `{a4, a6, a8, a9, a10, a12}`). -/
def isPivotPinned (p v : Nat) : Bool :=
  v == p - 3 || v == p - 1 || v == p + 1 || v == p + 2 || v == p + 3 || v == p + 5

/-- A 4-equation `SCC ≤ 2` block-triangular decomposition with distinct equations `(e0, e1, e2, e3)`
and distinct free variables `(v0, v1, v2, v3)` takes one of the 5 ordered block-size profiles:
- `(1,1,1,1)`, `(2,1,1)`, `(1,1,2)`, or `(2,2)`: ALL require two distinct variables `(v2, v3)`
  both killable in `{e0, e1}` (size-2 tail or last two size-1 blocks);
- `(1,2,1)`: `v3` is killable in `{e0, e1, e2}` (so `v3` is a 3-eq pivot, pinning `isPivotPinned v3`),
  and two distinct unpinned variables `(v1, v2)` are both killable in `e0`. -/
def IsSCC2Decomp4 (e0 e1 e2 e3 v0 v1 v2 v3 : Nat) : Prop :=
  e0 ≠ e1 ∧ e0 ≠ e2 ∧ e0 ≠ e3 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
  v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
  ((canKillVarInEq v2 e0 = true ∧ canKillVarInEq v2 e1 = true ∧
    canKillVarInEq v3 e0 = true ∧ canKillVarInEq v3 e1 = true) ∨
   (canKillVarInEq v3 e0 = true ∧ canKillVarInEq v3 e1 = true ∧ canKillVarInEq v3 e2 = true ∧
    isPivotPinned v3 v1 = false ∧ isPivotPinned v3 v2 = false ∧
    canKillVarInEq v1 e0 = true ∧ canKillVarInEq v2 e0 = true))

private theorem r21_triple_kill_pivot_fin :
    ∀ e0 e1 e2 : Fin 5, ∀ v3 : Fin 13,
      (e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 ∧
        canKillVarInEq (v3.val + 1) (e0.val + 16) = true ∧
        canKillVarInEq (v3.val + 1) (e1.val + 16) = true ∧
        canKillVarInEq (v3.val + 1) (e2.val + 16) = true) →
      ((v3.val + 1 = 6 ∧ (e0.val + 16 = 16 ∨ e0.val + 16 = 18 ∨ e0.val + 16 = 19)) ∨
       (v3.val + 1 = 7 ∧ (e0.val + 16 = 17 ∨ e0.val + 16 = 19 ∨ e0.val + 16 = 20))) := by
  decide

private theorem r21_pivot6_at_most_one_unpinned :
    ∀ e0 : Fin 5, ∀ v1 v2 : Fin 13,
      ((e0.val + 16 = 16 ∨ e0.val + 16 = 18 ∨ e0.val + 16 = 19) ∧
        v1 ≠ v2 ∧ v1.val + 1 ≠ 6 ∧ v2.val + 1 ≠ 6 ∧
        isPivotPinned 6 (v1.val + 1) = false ∧ isPivotPinned 6 (v2.val + 1) = false ∧
        canKillVarInEq (v1.val + 1) (e0.val + 16) = true ∧
        canKillVarInEq (v2.val + 1) (e0.val + 16) = true) → False := by
  decide

private theorem r21_pivot7_at_most_one_unpinned :
    ∀ e0 : Fin 5, ∀ v1 v2 : Fin 13,
      ((e0.val + 16 = 17 ∨ e0.val + 16 = 19 ∨ e0.val + 16 = 20) ∧
        v1 ≠ v2 ∧ v1.val + 1 ≠ 7 ∧ v2.val + 1 ≠ 7 ∧
        isPivotPinned 7 (v1.val + 1) = false ∧ isPivotPinned 7 (v2.val + 1) = false ∧
        canKillVarInEq (v1.val + 1) (e0.val + 16) = true ∧
        canKillVarInEq (v2.val + 1) (e0.val + 16) = true) → False := by
  decide

/-- **Round-21 `SCC ≤ 2` (`4/5`) Obstruction:** No `SCC ≤ 2` block-triangular 2-cycle decomposition
exists on any 4 of the 5 Round-21 equations `{E16..E20}`. -/
theorem r21_no_scc2_four_of_five (e0 e1 e2 e3 v0 v1 v2 v3 : Nat)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 20) (he1 : 16 ≤ e1 ∧ e1 ≤ 20)
    (he2 : 16 ≤ e2 ∧ e2 ≤ 20) (_he3 : 16 ≤ e3 ∧ e3 ≤ 20)
    (_hv0 : 1 ≤ v0 ∧ v0 ≤ 13) (hv1 : 1 ≤ v1 ∧ v1 ≤ 13)
    (hv2 : 1 ≤ v2 ∧ v2 ≤ 13) (hv3 : 1 ≤ v3 ∧ v3 ≤ 13) :
    ¬ IsSCC2Decomp4 e0 e1 e2 e3 v0 v1 v2 v3 := by
  intro h
  rcases h with ⟨he01, he02, _, he12, _, _, _, _, _, hv12, hv13, hv23, hbranch⟩
  rcases hbranch with ⟨h20, h21, h30, h31⟩ | ⟨h30, h31, h32, hp1, hp2, h10, h20⟩
  · exact r21_no_pair_with_two_kills e0 e1 v2 v3 he0 he1 he01 hv2 hv3 hv23 ⟨h20, h21, h30, h31⟩
  · have hpiv := r21_triple_kill_pivot_fin
      ⟨e0 - 16, by omega⟩ ⟨e1 - 16, by omega⟩ ⟨e2 - 16, by omega⟩ ⟨v3 - 1, by omega⟩
      ⟨by intro heq; apply he01; have := congrArg Fin.val heq; dsimp at this; omega,
       by intro heq; apply he02; have := congrArg Fin.val heq; dsimp at this; omega,
       by intro heq; apply he12; have := congrArg Fin.val heq; dsimp at this; omega,
       by simpa [Nat.sub_add_cancel he0.1, Nat.sub_add_cancel hv3.1] using h30,
       by simpa [Nat.sub_add_cancel he1.1, Nat.sub_add_cancel hv3.1] using h31,
       by simpa [Nat.sub_add_cancel he2.1, Nat.sub_add_cancel hv3.1] using h32⟩
    have hv12' : (⟨v1 - 1, by omega⟩ : Fin 13) ≠ ⟨v2 - 1, by omega⟩ := by
      intro heq; apply hv12; have := congrArg Fin.val heq; dsimp at this; omega
    rcases hpiv with ⟨hv3_6, he0_6⟩ | ⟨hv3_7, he0_7⟩
    · dsimp only at hv3_6
      have hv3eq : v3 = 6 := by omega
      subst hv3eq
      exact r21_pivot6_at_most_one_unpinned ⟨e0 - 16, by omega⟩ ⟨v1 - 1, by omega⟩ ⟨v2 - 1, by omega⟩
        ⟨he0_6, hv12', by dsimp; omega, by dsimp; omega,
         by simpa [Nat.sub_add_cancel hv1.1] using hp1,
         by simpa [Nat.sub_add_cancel hv2.1] using hp2,
         by simpa [Nat.sub_add_cancel hv1.1, Nat.sub_add_cancel he0.1] using h10,
         by simpa [Nat.sub_add_cancel hv2.1, Nat.sub_add_cancel he0.1] using h20⟩
    · dsimp only at hv3_7
      have hv3eq : v3 = 7 := by omega
      subst hv3eq
      exact r21_pivot7_at_most_one_unpinned ⟨e0 - 16, by omega⟩ ⟨v1 - 1, by omega⟩ ⟨v2 - 1, by omega⟩
        ⟨he0_7, hv12', by dsimp; omega, by dsimp; omega,
         by simpa [Nat.sub_add_cancel hv1.1] using hp1,
         by simpa [Nat.sub_add_cancel hv2.1] using hp2,
         by simpa [Nat.sub_add_cancel hv1.1, Nat.sub_add_cancel he0.1] using h10,
         by simpa [Nat.sub_add_cancel hv2.1, Nat.sub_add_cancel he0.1] using h20⟩

/-- **Round-20 `SCC ≤ 2` (`4/4`) Obstruction:** Immediate specialization of `r21_no_scc2_four_of_five`
to `{E16..E19}` and `a1..a12`. -/
theorem r20_no_scc2_four_of_four (e0 e1 e2 e3 v0 v1 v2 v3 : Nat)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 19) (he1 : 16 ≤ e1 ∧ e1 ≤ 19)
    (he2 : 16 ≤ e2 ∧ e2 ≤ 19) (he3 : 16 ≤ e3 ∧ e3 ≤ 19)
    (hv0 : 1 ≤ v0 ∧ v0 ≤ 12) (hv1 : 1 ≤ v1 ∧ v1 ≤ 12)
    (hv2 : 1 ≤ v2 ∧ v2 ≤ 12) (hv3 : 1 ≤ v3 ∧ v3 ≤ 12) :
    ¬ IsSCC2Decomp4 e0 e1 e2 e3 v0 v1 v2 v3 :=
  r21_no_scc2_four_of_five e0 e1 e2 e3 v0 v1 v2 v3
    ⟨he0.1, by omega⟩ ⟨he1.1, by omega⟩ ⟨he2.1, by omega⟩ ⟨he3.1, by omega⟩
    ⟨hv0.1, by omega⟩ ⟨hv1.1, by omega⟩ ⟨hv2.1, by omega⟩ ⟨hv3.1, by omega⟩

/-! ### Round-21 3-Way Additive Bridge Width Obstruction -/

/-- **Round-21 3-Way Bridge Obstruction:** Separating `a1..a13` into three non-empty additive
variable groups `A < B < C` via two disjoint width-6 bridges `[m1, m1+5]` and `[m2, m2+5]`
requires `aA < m1`, `m1 + 6 ≤ aB < m2`, and `m2 + 6 ≤ aC ≤ 13` (`1 ≤ aA, aB, aC ≤ 13`),
which is impossible by slot counting (`2 + 6 + 1 + 6 = 15 > 13`). -/
theorem r21_no_three_way_bridge (m1 m2 aA aB aC : Nat)
    (hA : 1 ≤ aA ∧ aA < m1)
    (hB : m1 + 6 ≤ aB ∧ aB < m2)
    (hC : m2 + 6 ≤ aC ∧ aC ≤ 13) : False := by
  omega

/-! ### Davies–Meyer Round-20 Cyclic 20-Variable Circle Obstruction -/

/-- On the 20-variable Davies–Meyer cyclic circle (`k ∈ Fin 20`), offset `d = (j - k) mod 20`
enters `W[j]` iff `d ∈ {19, 0, 1, 2, 3, 4, 5, 6, 7}`, and is killable iff `d ∈ {3, 5, 6}`. -/
def canKillVarInWordDM20 (k j : Nat) : Bool :=
  let d := (j + 20 - (k % 20)) % 20
  if d == 19 || d ≤ 7 then (d == 3 || d == 5 || d == 6) else true

def canKillVarInEqDM20 (k i : Nat) : Bool :=
  (eqWords i).all (fun j => canKillVarInWordDM20 k j)

def killCountDM20 (k : Nat) : Nat :=
  ([16, 17, 18, 19].filter (fun i => canKillVarInEqDM20 k i)).length

def killCountDM20_16_18_19 (k : Nat) : Nat :=
  ([16, 18, 19].filter (fun i => canKillVarInEqDM20 k i)).length

/-- **DM20 Cyclic Circle Obstruction (Part 1):** Even with `IV` completely free on the 20-variable
Davies–Meyer circle `Fin 20`, `a6` remains the UNIQUE variable killable in `≥ 3` of `{E16..E19}`. -/
theorem dm20_circle_unique_pivot_a6 :
    ∀ k : Fin 20, (3 ≤ killCountDM20 k.val) ↔ (k.val = 6) := by
  decide

/-- **DM20 Cyclic Circle Obstruction (Part 2):** Zero of the other 19 variables (`k ≠ 6`) on the
20-variable Davies–Meyer circle can be killed in `≥ 2` of `{E16, E18, E19}`. -/
theorem dm20_circle_no_second_var_in_16_18_19 :
    ∀ k : Fin 20, k.val ≠ 6 → killCountDM20_16_18_19 k.val ≤ 1 := by
  decide

/-! ## Section 2: Blind Spot #11 — Unique Middle-Word Equation-Basis Invariance -/

private theorem middle_word_unique_fin :
    ∀ i j : Fin 5, ((i.val + 16) - 7 ∈ eqWords (j.val + 16)) ↔ (j = i) := by
  decide

/-- **Middle-Word Uniqueness (`W[9..13]`):** For every `i, j ∈ {16..20}`, the middle schedule
word `W[i - 7]` appears in `eqWords j` if and only if `j = i`. -/
theorem middle_word_unique_to_eq (i j : Nat)
    (hi : 16 ≤ i ∧ i ≤ 20) (hj : 16 ≤ j ∧ j ≤ 20) :
    (i - 7) ∈ eqWords j ↔ j = i := by
  have h := middle_word_unique_fin ⟨i - 16, by omega⟩ ⟨j - 16, by omega⟩
  have h1 : (i - 16) + 16 = i := by omega
  have h2 : (j - 16) + 16 = j := by omega
  rw [h1, h2] at h
  rw [h]
  constructor
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · intro heq; subst heq; rfl

/-- **Equation-Basis Invariance Corollary:** For any combination/substitution subset `S ⊆ {16..20}`
containing `i`, the middle word `W[i - 7]` occurs in `eqWords i` and in NO other equation `j ∈ S`
(`j ≠ i`), so no substitution or linear/nonlinear combination of equations in `S \ {i}` can cancel
`W[i - 7]` (nor its unkillable `d = 4` variable `a_{i-11}`). -/
theorem subst_basis_preserves_middle_word (S : List Nat)
    (hS : ∀ j ∈ S, 16 ≤ j ∧ j ≤ 20) (i : Nat) (hiS : i ∈ S) :
    (i - 7) ∈ eqWords i ∧ ∀ j ∈ S, j ≠ i → (i - 7) ∉ eqWords j := by
  have hi := hS i hiS
  refine ⟨(middle_word_unique_to_eq i i hi hi).mpr rfl, ?_⟩
  intro j hjS hne hmem
  exact hne ((middle_word_unique_to_eq i j hi (hS j hjS)).mp hmem)

/-! ## Section 3: World 13A Exact Fermat-Prime Rotation Homomorphism (`mod 2^32 - 1`) -/

private theorem testBit_mul_two_pow_add (a b k i : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k + b).testBit i = if i < k then b.testBit i else a.testBit (i - k) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  by_cases hi : i < k
  · simp only [hi, ite_true]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hmul : a * 2 ^ k = 2 ^ i * (a * 2 ^ (k - i)) := by
      rw [hpow]; ac_rfl
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a * 2 ^ (k - i) + b / 2 ^ i := by
      rw [hmul, Nat.mul_add_div (Nat.two_pow_pos i)]
    have h2 : 2 ∣ 2 ^ (k - i) := by
      have hk : k - i = (k - i - 1) + 1 := by omega
      rw [hk, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    rcases h2 with ⟨t, ht⟩
    have h2mul : a * 2 ^ (k - i) = 2 * (a * t) := by rw [ht]; ac_rfl
    rw [hdiv, h2mul, Nat.mul_add_mod]
  · simp only [hi, ite_false]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ k),
        Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hdiv]

private theorem bit_of_split (x : Word) (r : Nat) (hr : r < 32) (i : Nat) (hi : i < 32) :
    ((x.toNat % 2 ^ r) * 2 ^ (32 - r) + x.toNat / 2 ^ r).testBit i =
      (BitVec.rotateRight x r).getLsbD i := by
  have hlt_hi : x.toNat / 2 ^ r < 2 ^ (32 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact x.isLt
  rw [testBit_mul_two_pow_add _ _ (32 - r) i hlt_hi, BitVec.getLsbD_rotateRight]
  have hrmod : r % 32 = r := Nat.mod_eq_of_lt hr
  rw [hrmod, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hcmp : i < 32 - r
  · simp only [hcmp, ite_true, hi, decide_true, Bool.true_and]
    rw [Nat.add_comm]
    rfl
  · have hlt_sub : i - (32 - r) < r := by omega
    simp only [hcmp, ite_false, hi, decide_true, hlt_sub, Bool.true_and]
    rfl

/-- Exact unsigned value of `BitVec.rotateRight x r` for `r < 32`. -/
theorem rotr_toNat (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat = (x.toNat % 2 ^ r) * 2 ^ (32 - r) + x.toNat / 2 ^ r := by
  have hlt : (x.toNat % 2 ^ r) * 2 ^ (32 - r) + x.toNat / 2 ^ r < 2 ^ 32 := by
    have h1 : x.toNat % 2 ^ r ≤ 2 ^ r - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos r))
    have h2 : x.toNat / 2 ^ r < 2 ^ (32 - r) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact x.isLt
    have h3 : (2 ^ r - 1) * 2 ^ (32 - r) + 2 ^ (32 - r) = 2 ^ 32 := by
      have hp : 1 ≤ 2 ^ r := Nat.two_pow_pos r
      calc
        (2 ^ r - 1) * 2 ^ (32 - r) + 2 ^ (32 - r)
            = (2 ^ r - 1 + 1) * 2 ^ (32 - r) := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 ^ r * 2 ^ (32 - r) := by rw [Nat.sub_add_cancel hp]
        _ = 2 ^ (r + (32 - r)) := (Nat.pow_add 2 r (32 - r)).symm
        _ = 2 ^ 32 := by rw [Nat.add_sub_of_le (by omega)]
    have hmul : (x.toNat % 2 ^ r) * 2 ^ (32 - r) ≤ (2 ^ r - 1) * 2 ^ (32 - r) :=
      Nat.mul_le_mul_right _ h1
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · exact (bit_of_split x r hr i hi).symm
  · have h1 : (BitVec.rotateRight x r).toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.rotateRight x r).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : ((x.toNat % 2 ^ r) * 2 ^ (32 - r) + x.toNat / 2 ^ r).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

/-- **World 13A Exact Rotation Homomorphism (`mod 2^32 - 1`):**
For every 32-bit word `x` and rotation `r < 32`, cyclic right-rotation is exact multiplication
by `2^(32 - r) ≡ 2^(-r)` modulo `2^32 - 1 = 3 · 5 · 17 · 257 · 65537`. -/
theorem rotr_mod_allOnes (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat % (2 ^ 32 - 1) = (2 ^ (32 - r) * x.toNat) % (2 ^ 32 - 1) := by
  rw [rotr_toNat x r hr]
  have hdiv : x.toNat = 2 ^ r * (x.toNat / 2 ^ r) + x.toNat % 2 ^ r := (Nat.div_add_mod x.toNat (2 ^ r)).symm
  have hpow : 2 ^ (32 - r) * 2 ^ r = 2 ^ 32 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hsplit : 2 ^ 32 = (2 ^ 32 - 1) + 1 := by decide
  have hid :
      2 ^ (32 - r) * x.toNat =
        ((x.toNat % 2 ^ r) * 2 ^ (32 - r) + x.toNat / 2 ^ r) +
          (2 ^ 32 - 1) * (x.toNat / 2 ^ r) := by
    calc
      2 ^ (32 - r) * x.toNat
          = 2 ^ (32 - r) * (2 ^ r * (x.toNat / 2 ^ r) + x.toNat % 2 ^ r) := by rw [← hdiv]
      _ = (2 ^ (32 - r) * 2 ^ r) * (x.toNat / 2 ^ r) + 2 ^ (32 - r) * (x.toNat % 2 ^ r) := by
            rw [Nat.mul_add, Nat.mul_assoc]
      _ = ((2 ^ 32 - 1) + 1) * (x.toNat / 2 ^ r) + (x.toNat % 2 ^ r) * 2 ^ (32 - r) := by
            rw [hpow, hsplit, Nat.mul_comm (2 ^ (32 - r))]
      _ = (2 ^ 32 - 1) * (x.toNat / 2 ^ r) + (x.toNat / 2 ^ r) +
            (x.toNat % 2 ^ r) * 2 ^ (32 - r) := by
            rw [Nat.add_mul, Nat.one_mul]
      _ = ((x.toNat % 2 ^ r) * 2 ^ (32 - r) + x.toNat / 2 ^ r) +
            (2 ^ 32 - 1) * (x.toNat / 2 ^ r) := by omega
  rw [hid, Nat.add_mul_mod_self_left]

private theorem rotr_mod_of_dvd (p : Nat) (hdvd : p ∣ (2 ^ 32 - 1))
    (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat % p = (2 ^ (32 - r) * x.toNat) % p := by
  rw [← Nat.mod_mod_of_dvd _ hdvd, rotr_mod_allOnes x r hr, Nat.mod_mod_of_dvd _ hdvd]

theorem rotr_mod_3 (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat % 3 = (2 ^ (32 - r) * x.toNat) % 3 :=
  rotr_mod_of_dvd 3 (by decide) x r hr

theorem rotr_mod_5 (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat % 5 = (2 ^ (32 - r) * x.toNat) % 5 :=
  rotr_mod_of_dvd 5 (by decide) x r hr

theorem rotr_mod_17 (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat % 17 = (2 ^ (32 - r) * x.toNat) % 17 :=
  rotr_mod_of_dvd 17 (by decide) x r hr

theorem rotr_mod_257 (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat % 257 = (2 ^ (32 - r) * x.toNat) % 257 :=
  rotr_mod_of_dvd 257 (by decide) x r hr

theorem rotr_mod_65537 (x : Word) (r : Nat) (hr : r < 32) :
    (BitVec.rotateRight x r).toNat % 65537 = (2 ^ (32 - r) * x.toNat) % 65537 :=
  rotr_mod_of_dvd 65537 (by decide) x r hr

/-! ## Section 4: Nonlinear Boolean `Ch`/`Maj` Identities and Laws A & B -/

theorem choose_xor_right (x y : Word) : choose x y (x ^^^ y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem choose_and_mid (x y : Word) : choose x (x &&& y) y = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem choose_not_or_mid (x y : Word) : choose x (~~~x ||| y) y = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem choose_xor_mid (x z : Word) : choose x (x ^^^ z) z = x ^^^ z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases z.getLsbD i <;> rfl

/-- **Exact `L5` Majority-Complement Addition Law:**
`majority a x b + majority (~~~b) a x = a + x` modulo `2^32`.
Proof: at every bit `i < 32`, the unordered bit-pair `{maj(a_i, x_i, b_i), maj(!b_i, a_i, x_i)}`
equals `{a_i, x_i}`, so both XOR and AND (and hence every addition carry) coincide identically. -/
theorem maj_add_maj_not (a x b : Word) :
    majority a x b + majority (~~~b) a x = a + x := by
  have hxor : ∀ i, i < 32 →
      ((majority a x b).getLsbD i ^^ (majority (~~~b) a x).getLsbD i) =
        (a.getLsbD i ^^ x.getLsbD i) := by
    intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    cases a.getLsbD i <;> cases x.getLsbD i <;> cases b.getLsbD i <;> rfl
  have hcarry : ∀ n, n ≤ 32 →
      BitVec.carry n (majority a x b) (majority (~~~b) a x) false =
        BitVec.carry n a x false := by
    intro n hn
    induction n with
    | zero => simp only [BitVec.carry_zero]
    | succ k ih =>
      have hk : k < 32 := by omega
      rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega)]
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hk,
        decide_true, Bool.true_and]
      cases a.getLsbD k <;> cases x.getLsbD k <;> cases b.getLsbD k <;>
        cases BitVec.carry k a x false <;> rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, hcarry i (by omega),
    ← Bool.xor_assoc, ← Bool.xor_assoc, hxor i hi]

/-! ### Exact Local `impliedWord` Laws A (`d = 2` linear) and B (`d = 3` kill) -/

private theorem majority_eq_left_local (c x : Word) : majority c c x = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_eq_outer_local (c x : Word) : majority c x c = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_comp_right_local (c x : Word) : majority c x (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem choose_zero_local (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false,
    Bool.true_and]

private theorem choose_allOnes_local (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

/-- **Law A (`d = 2` Strictly Linear Collapse):**
When `x0 = x1 = x3 = c` and `x4 = bigSigma0 c` (forcing `e_j = 0#32` identically for all `x2`),
`impliedWord` is strictly affine in `x2` with exact slope `-1`. -/
theorem impliedWord_lawA_d2_linear (k c x2 x5 x6 x7 nxt : Word) :
    impliedWord k ⟨c, c, x2, c, bigSigma0 c, x5, x6, x7⟩ nxt =
      impliedWord k ⟨c, c, 0#32, c, bigSigma0 c, x5, x6, x7⟩ nxt - x2 := by
  have he : ∀ y : Word, bigSigma0 c + (c - temp2 c y c) = 0#32 := by
    intro y
    rw [temp2, majority_eq_outer_local]
    calc
      bigSigma0 c + (c - (bigSigma0 c + c))
          = (bigSigma0 c + -(bigSigma0 c)) + (c + -c) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]
  have ht0 : ∀ y : Word, temp2 c c y = bigSigma0 c + c := by
    intro y; rw [temp2, majority_eq_left_local]
  have hs0 : bigSigma1 0#32 = 0#32 := by decide
  change nxt - temp2 c c x2 -
      ((x7 + (c - temp2 (bigSigma0 c) x5 x6)) +
        (bigSigma1 (bigSigma0 c + (c - temp2 c x2 c)) +
          choose (bigSigma0 c + (c - temp2 c x2 c))
            (x5 + (c - temp2 x2 c (bigSigma0 c)))
            (x6 + (x2 - temp2 c (bigSigma0 c) x5)) + k)) =
    nxt - temp2 c c 0#32 -
      ((x7 + (c - temp2 (bigSigma0 c) x5 x6)) +
        (bigSigma1 (bigSigma0 c + (c - temp2 c 0#32 c)) +
          choose (bigSigma0 c + (c - temp2 c 0#32 c))
            (x5 + (c - temp2 0#32 c (bigSigma0 c)))
            (x6 + (0#32 - temp2 c (bigSigma0 c) x5)) + k)) - x2
  rw [he x2, he 0#32, ht0 x2, ht0 0#32, choose_zero_local, choose_zero_local, hs0]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- **Law B (`d = 3` Exact Kill):**
When `x1 = x2 = c`, `x4 = ~~~c`, and `e_j = 0xffffffff#32` (`(~~~c) + (x0 - (bigSigma0 c + c)) = 0xffffffff#32`),
`x3` cancels identically between `h_j` (`+x3`) and `choose 0xffffffff f g = f` (`-x3`), making
`impliedWord` 100% independent of `x3`. -/
theorem impliedWord_lawB_d3_kill (k x0 c x3 x5 x6 x7 nxt : Word)
    (he : (~~~c) + (x0 - (bigSigma0 c + c)) = 0xffffffff#32) :
    impliedWord k ⟨x0, c, c, x3, ~~~c, x5, x6, x7⟩ nxt =
      impliedWord k ⟨x0, c, c, 0#32, ~~~c, x5, x6, x7⟩ nxt := by
  have ht1 : ∀ y : Word, temp2 c c y = bigSigma0 c + c := by
    intro y; rw [temp2, majority_eq_left_local]
  have ht2 : ∀ y : Word, temp2 c y (~~~c) = bigSigma0 c + y := by
    intro y; rw [temp2, majority_comp_right_local]
  change nxt - temp2 x0 c c -
      ((x7 + (x3 - temp2 (~~~c) x5 x6)) +
        (bigSigma1 ((~~~c) + (x0 - temp2 c c x3)) +
          choose ((~~~c) + (x0 - temp2 c c x3))
            (x5 + (c - temp2 c x3 (~~~c)))
            (x6 + (c - temp2 x3 (~~~c) x5)) + k)) =
    nxt - temp2 x0 c c -
      ((x7 + (0#32 - temp2 (~~~c) x5 x6)) +
        (bigSigma1 ((~~~c) + (x0 - temp2 c c 0#32)) +
          choose ((~~~c) + (x0 - temp2 c c 0#32))
            (x5 + (c - temp2 c 0#32 (~~~c)))
            (x6 + (c - temp2 0#32 (~~~c) x5)) + k))
  rw [ht1 x3, ht1 0#32, he, choose_allOnes_local, choose_allOnes_local, ht2 x3, ht2 0#32]
  have hcancel :
      (x7 + (x3 - temp2 (~~~c) x5 x6)) +
        (bigSigma1 0xffffffff#32 + (x5 + (c - (bigSigma0 c + x3))) + k) =
      (x7 + (0#32 - temp2 (~~~c) x5 x6)) +
        (bigSigma1 0xffffffff#32 + (x5 + (c - (bigSigma0 c + 0#32))) + k) := by
    calc
      (x7 + (x3 - temp2 (~~~c) x5 x6)) +
          (bigSigma1 0xffffffff#32 + (x5 + (c - (bigSigma0 c + x3))) + k)
          = (x3 + -x3) +
              ((x7 + (0#32 - temp2 (~~~c) x5 x6)) +
                (bigSigma1 0xffffffff#32 + (x5 + (c - (bigSigma0 c + 0#32))) + k)) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add, BitVec.add_zero]
            ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [hcancel]

end WordRecurrences.Step21UniversalObstruction
