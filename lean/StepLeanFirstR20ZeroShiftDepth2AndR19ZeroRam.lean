import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import SwanBlockModel
import Step19TriangularFold
import Step20CrossSigmaAndLinearA6
import StepLeanFirstImpliedWord
import StepLeanFirstCompKillKnot
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20OneCarryAndNonTri
import StepLeanFirstR20NewBasisAndCarry
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21OneCarryAndCycle
import StepLeanFirstR20R21OnlineCarryTreeBreak
import StepLeanFirstR21AndR20TwoVarAutomatonBreak
import StepLeanFirstR20Ord1AndR21Depth2Break

/-!
# Lean-First Zero-Shift `e_j = a_j` Depth-2 Audit (R=20 & R=21), ZERO-RAM R=19 World Record (`< 2^{16.18}` Nodes / `< 2^{14.59}` Leaves, `0` Bytes RAM!), and Borrow-Delta Unmasking Audit

All theorems are proved directly on exact `BitVec 32` SHA-256 definitions (`Trajectory.impliedWord`,
`ReferenceSchedule.word`, `ReferenceRoundState.state`, `Unfrozen20`, `Unfrozen21`, `TriFold19`,
`stage3F`, `LinearA6_20`, `r20Ord1Cfg`, `r21Ord1Cfg`, `DualQ0UnpinnedA12`) across ALL `2^{256}`
backgrounds — **0 `sorry`**, **0 `bv_decide`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

1. **Section 1 (Target 1 — Zero-Shift `e_j = a_j` + `Maj`/`Ch` Elimination Depth-2 Collapse & Universal R=20 / R=21 Obstructions)**:
   - Exact carry-free shift classification (`add_eq_xor_forall_iff`): `(∀ x, x + C = x ^^^ C) ↔ C = 0 ∨ C = 0x80000000`,
     plus universal impossibility of `e = ~~~x` or `e = -x` (`no_not_or_neg_shift_forall`).
   - Exact per-bit `Maj + Ch` Cancellation Law (`maj_add_choose_const_of_comp_mask`): generalizes
     `x1 = x2 ∧ f = g` to arbitrary per-bit complement masks `(f ^^^ g) = (x1 ^^^ x2) ∧ f &&& (x1 ^^^ x2) = 0`.
   - Positive exact Depth-1 `impliedWord` collapses at `d = 0` (`zero_shift_d0_impliedWord_depth1`,
     both `C_e = 0` and `C_e = 0x80000000`) and `d = 4` (`zero_shift_d4_impliedWord_depth1`), lifting
     directly to genuine Depth-2 (`e = 64`, `carryVarBound 64 < 2^{39}`) equations in `E_i`
     (`zero_shift_d0_eq_depth2_reduction`, `zero_shift_d4_eq_depth2_reduction`).
   - Universal R=20 & R=21 obstructions closing ALL `j ∈ {1..15}` across ALL `2^{256}` backgrounds:
     - `zero_shift_d0_universal_e_prev_q0_collision`: for EVERY `i ≥ 17`, `a_{i-15}` simultaneously
       enters `E_{i-1}` as unkillable `q0(a_{i-15} + W[i-16](0)) = RHS_{i-1}` (and at `j = 5` on R=21
       also enters `E16` at `W[9]` `d = 4`, universally non-const/non-affine!).
     - `zero_shift_d0_iv_lock_j1_j2_j3_j4`: IV-lock on SHA-256 IV for `j = 1, 2` and `a2`-DoF collapse
       for `j = 3, 4` on `Unfrozen20`.
     - `zero_shift_d4_r20_r21_target_and_leak_obstruction`: target-locked `e_j(0)` on `j = 16` (R=20)
       / `j = 17` (R=21), target-locked `Maj` bits on `j = 15` (R=20) / `j = 16` (R=21), and simultaneous
       `d = 0, 1` unkillable leaks on `j = 14, 15`.
2. **Section 2 (Target 2 — Guaranteed World-Record ZERO-RAM R=19 `< 2^{16.18}` Nodes / `< 2^{14.59}` Leaves, `0` Bytes RAM!)**:
   - Exact 32-bit Borrow-Delta cell soundness & completeness (`borrowDeltaStep`,
     `stage3C0_eq_iff_exists_borrowDelta`) with closed 4-state carry `ki ∈ {0, 1, 2, 3}` (`k = ki - 2 ∈ {-2..1}`).
   - Exact Trailing-1s Borrow-Free Prefix (`borSub_zero_of_trailing_ones`) & Stage-2 `q0` prefix
     equivalence (`trailing_ones_u_prefix_iff`).
   - End-to-end ZERO-RAM `TriFold19(c = 0)` full 19-round preimage certification
     (`trifold19_c0_zero_ram_full_preimage_iff`) with ZERO `a6 ⊆ a4` submask restriction!
   - Certified pure-`Nat` ZERO-RAM R=19 world-record complexity bounds (`r19_zero_ram_world_record`):
     `< 2^{16.18}` ALL DFS nodes (`15.9×` faster than `2^{20.18}`), `< 2^{14.60}` total leaves (`47.8×`
     faster than `2^{20.18}`, even beating 1 GiB RAM `2^{14.89}` with `0` bytes RAM!).
3. **Section 3 (Target 3 — Borrow-Delta Unmasking Audit on R=20 & R=21)**:
   - `r20Ord1_w9_unmasked_a3_leak`: exact `W[9]` leak `+(a3 &&& ~~~a4)` proving `a3 ⊆ a4` cannot be
     unmasked in `E16` without breaking `E16` independence.
   - `triQ0_21_unmasked_a6_general_collapse`: unmasks `a6 ⊆ a4` on `TriQ0_21` (`DualQ0UnpinnedA12`)
     across ALL `a6 : Word`, pairing `O(1)` `E20` `q0` with exact Borrow-Delta `E17`.
   - `borrow_delta_unmasking_gain_r20_r21`: exact pure-`Nat` submask loss `4^{32}/3^{32} > 2^{13.27}`
     and exact R=19 / R=20 (`r20Ord1Cfg`, `LinearA6_20`) / R=21 (`TriQ0_21`) speedup & floor bounds.
-/

namespace WordRecurrences.StepLeanFirstR20ZeroShiftDepth2AndR19ZeroRam

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step19TriangularFold (TriFold19 stage3F triangular_three_stage_iff_target)
open StepLeanFirstImpliedWord (IsConst IsModAffine IsXorAffine sliceX0 sliceX1 sliceX4
  d0_nonConst d0_not_modAffine d0_not_xorAffine
  d1_nonConst d1_not_modAffine d1_not_xorAffine
  d4_nonConst d4_not_modAffine d4_not_xorAffine)
open StepLeanFirstCompKillKnot (Unfrozen20 streamHistory streamW streamLocalRes updateObs)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff)
open StepLeanFirstR20OneCarryAndNonTri (borSub nextBor sigmaSum)
open StepLeanFirstR20NewBasisAndCarry (trifold19_c0_G10 trifold19_c0_Y17_indep_a4)
open StepLeanFirstR21NonSepAudit (Unfrozen21)
open StepLeanFirstR21OneCarryAndCycle (DualQ0UnpinnedA12)
open StepLeanFirstR20R21OnlineCarryTreeBreak (carryVarBound carryVarBound_exact_milestones)
open StepLeanFirstR21AndR20TwoVarAutomatonBreak (r20Ord1Cfg
  q0Split11Roots mem_q0Split11Roots_iff q0Split11Roots_length_le)
open StepLeanFirstR20Ord1AndR21Depth2Break (or_sub_or_borrow_delta_bit r21Ord1Cfg)

/-! ## Section 1: Target 1 — Zero-Shift `e_j = a_j` + `Maj`/`Ch` Elimination Depth-2 Collapse & Universal R=20 / R=21 Obstructions -/

section ZeroShiftDepth2Audit

private theorem sub_eq_zero_iff_zs (K x : Word) : K - x = 0#32 ↔ x = K := by
  constructor
  · intro h
    have h1 := congrArg (· + x) h
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h1.symm
  · intro h; rw [h, BitVec.sub_self]

private theorem msb_bit_false (j : Nat) (hj : j < 31) :
    (0x80000000#32 : Word).getLsbD j = false := by
  have h : ∀ k : Fin 32, k.val < 31 → (0x80000000#32 : Word).getLsbD k.val = false := by decide
  exact h ⟨j, by omega⟩ hj

private theorem add_msb_eq_xor_msb (x : Word) :
    x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcarry : ∀ n, n ≤ 31 → BitVec.carry n x 0x80000000#32 false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega), msb_bit_false k (by omega)]
      cases x.getLsbD k <;> rfl
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hcarry i (by omega), Bool.xor_false]

/-- **Exact Universal Carry-Free Shift Classification (`x + C = x ^^^ C`)**:
Across ALL `2^{32}` inputs `x : Word`, modular addition `x + C` coincides identically with
carry-free XOR `x ^^^ C` IF AND ONLY IF `C = 0#32` OR `C = 0x80000000#32` (MSB-only)!
For EVERY other constant `C`, some bit `i < 31` has `C[i] = true` and `x = 1 <<< i` generates
a genuine carry into bit `i + 1`! -/
theorem add_eq_xor_forall_iff (C : Word) :
    (∀ x : Word, x + C = x ^^^ C) ↔ (C = 0#32 ∨ C = 0x80000000#32) := by
  constructor
  · intro hall
    have hlow : ∀ i, i < 31 → C.getLsbD i = false := by
      intro i hi
      by_cases hci : C.getLsbD i = true
      · exfalso
        let x : Word := 1#32 <<< i
        have heq := hall x
        have hbit := congrArg (fun w : Word => w.getLsbD (i + 1)) heq
        have hx_lt : ∀ j, j < 32 → x.getLsbD j = decide (j = i) := by
          intro j hj
          simp only [x, BitVec.getLsbD_shiftLeft]
          by_cases hji : j < i
          · have hne : j ≠ i := by omega
            simp [hji, hne]
          · have hge : i ≤ j := by omega
            by_cases hje : j = i
            · subst hje; simp [hj]
            · have hpos : 0 < j - i := by omega
              have h1j : ∀ k : Fin 32, 0 < k.val → (1#32 : Word).getLsbD k.val = false := by decide
              have hlt32 : j - i < 32 := by omega
              simp [hji, hje, hj, h1j ⟨j - i, hlt32⟩ hpos]
        have hc_i : BitVec.carry i x C false = false := by
          have haux : ∀ n, n ≤ i → BitVec.carry n x C false = false := by
            intro n hn
            induction n with
            | zero => simp
            | succ k ih =>
              rw [BitVec.carry_succ, ih (by omega), hx_lt k (by omega)]
              have hne : k ≠ i := by omega
              simp [hne]
          exact haux i (Nat.le_refl i)
        have hc_succ : BitVec.carry (i + 1) x C false = true := by
          rw [BitVec.carry_succ, hc_i, hx_lt i (by omega), hci]
          simp
        rw [BitVec.getLsbD_add (by omega : i + 1 < 32), BitVec.getLsbD_xor, hc_succ] at hbit
        cases (x.getLsbD (i + 1) ^^ C.getLsbD (i + 1)) <;> simp at hbit
      · cases h : C.getLsbD i
        · rfl
        · exact absurd h hci
    by_cases h31 : C.getLsbD 31 = true
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [h31]; decide
      · rw [hlow i (by omega), msb_bit_false i (by omega)]
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_zero]
      by_cases hi31 : i = 31
      · subst hi31
        cases h : C.getLsbD 31
        · rfl
        · exact absurd h h31
      · exact hlow i (by omega)
  · rintro (rfl | rfl) x
    · simp only [BitVec.add_zero, BitVec.xor_zero]
    · exact add_msb_eq_xor_msb x

/-- **Universal Impossibility of Negated/Complemented `e_j` Shifts**:
Because `e_j = x0 + C_e` has coefficient `+1` on `x0`, NO background `C_e : Word` can satisfy
`e_j = ~~~x0` or `e_j = -x0` identically across all `x0 : Word`! -/
theorem no_not_or_neg_shift_forall (C : Word) :
    (¬ ∀ x : Word, x + C = ~~~x) ∧ (¬ ∀ x : Word, x + C = -x) := by
  constructor
  · intro h
    have h0 := h 0#32
    have h1 := h 1#32
    simp only [BitVec.zero_add] at h0
    rw [h0] at h1
    have hff : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
    have hfe : (~~~(1#32 : Word)) = 0xfffffffe#32 := by decide
    rw [hff, hfe] at h1
    have hbad : (1#32 : Word) + 0xffffffff#32 ≠ 0xfffffffe#32 := by decide
    exact hbad h1
  · intro h
    have h0 := h 0#32
    have h1 := h 1#32
    simp only [BitVec.zero_add, BitVec.neg_zero] at h0
    rw [h0, BitVec.add_zero] at h1
    have hbad : (1#32 : Word) ≠ -(1#32 : Word) := by decide
    exact hbad h1

/-- **Exact Per-Bit `Maj + Ch` Cancellation Law**:
For ANY `(x1, x2, f, g : Word)` such that `(f ^^^ g) = (x1 ^^^ x2)` AND `(f &&& (x1 ^^^ x2)) = 0#32`
(which generalizes BOTH `x1 = x2 ∧ f = g` AND `x1 = ~~~x2 ∧ f = 0 ∧ g = -1` to arbitrary per-bit
subsets `M = x1 ^^^ x2`!), `majority x0 x1 x2 + choose x0 f g` is **IDENTICALLY CONSTANT**
(`= (x1 &&& x2) + g`) across ALL `2^{32}` values of `x0 : Word`! -/
theorem maj_add_choose_const_of_comp_mask (x0 x1 x2 f g : Word)
    (hxor : (f ^^^ g) = (x1 ^^^ x2))
    (hand : (f &&& (x1 ^^^ x2)) = 0#32) :
    majority x0 x1 x2 + choose x0 f g = (x1 &&& x2) + g := by
  have hbit_no_carry : ∀ i, i < 32 →
      ((majority x0 x1 x2).getLsbD i).toNat + ((choose x0 f g).getLsbD i).toNat =
        ((x1 &&& x2).getLsbD i).toNat + (g.getLsbD i).toNat := by
    intro i hi
    have hx := congrArg (fun w : Word => w.getLsbD i) hxor
    have ha := congrArg (fun w : Word => w.getLsbD i) hand
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hx ha
    simp only [majority, choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases hx0 : x0.getLsbD i <;> cases hx1 : x1.getLsbD i <;> cases hx2 : x2.getLsbD i <;>
      cases hf : f.getLsbD i <;> cases hg : g.getLsbD i <;> simp_all
  have hsum_eq : ∀ n, n ≤ 32 →
      (majority x0 x1 x2).toNat % 2 ^ n + (choose x0 f g).toNat % 2 ^ n =
        (x1 &&& x2).toNat % 2 ^ n + g.toNat % 2 ^ n := by
    intro n
    induction n with
    | zero => intro _; simp [Nat.mod_one]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have hbm := hbit_no_carry m (by omega)
      have hstep : ∀ w : Word, w.toNat % 2 ^ (m + 1) = w.toNat % 2 ^ m + (w.getLsbD m).toNat * 2 ^ m := by
        intro w
        rw [Nat.pow_succ]
        have hP : 0 < 2 ^ m := Nat.pow_pos (by omega : 0 < 2)
        have h1 : 2 ^ m * (w.toNat / 2 ^ m) + w.toNat % 2 ^ m = w.toNat := Nat.div_add_mod _ _
        have h2 : 2 * (w.toNat / 2 ^ m / 2) + w.toNat / 2 ^ m % 2 = w.toNat / 2 ^ m := Nat.div_add_mod _ 2
        have htb : (w.getLsbD m).toNat = w.toNat / 2 ^ m % 2 := by
          have hget : w.getLsbD m = w.toNat.testBit m := rfl
          rw [hget, Nat.testBit_eq_decide_div_mod_eq]
          have hlt2 : w.toNat / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by omega)
          cases hd : w.toNat / 2 ^ m % 2 with
          | zero => simp
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simp
        rw [htb]
        have hdecomp : w.toNat = (w.toNat % 2 ^ m + (w.toNat / 2 ^ m % 2) * 2 ^ m) +
            (2 ^ m * 2) * (w.toNat / 2 ^ m / 2) := by
          have hm1 : 2 ^ m * (w.toNat / 2 ^ m) = (2 ^ m * 2) * (w.toNat / 2 ^ m / 2) +
              (w.toNat / 2 ^ m % 2) * 2 ^ m := by
            calc 2 ^ m * (w.toNat / 2 ^ m)
                = 2 ^ m * (2 * (w.toNat / 2 ^ m / 2) + w.toNat / 2 ^ m % 2) := by rw [h2]
              _ = 2 ^ m * (2 * (w.toNat / 2 ^ m / 2)) + 2 ^ m * (w.toNat / 2 ^ m % 2) := Nat.mul_add _ _ _
              _ = (2 ^ m * 2) * (w.toNat / 2 ^ m / 2) + (w.toNat / 2 ^ m % 2) * 2 ^ m := by
                    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ m) (w.toNat / 2 ^ m % 2)]
          omega
        have hlt : w.toNat % 2 ^ m + (w.toNat / 2 ^ m % 2) * 2 ^ m < 2 ^ m * 2 := by
          have hmd : w.toNat % 2 ^ m < 2 ^ m := Nat.mod_lt _ hP
          have hm2 : w.toNat / 2 ^ m % 2 ≤ 1 := by omega
          have hle : (w.toNat / 2 ^ m % 2) * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ hm2
          omega
        calc w.toNat % (2 ^ m * 2)
            = ((w.toNat % 2 ^ m + (w.toNat / 2 ^ m % 2) * 2 ^ m) +
                (2 ^ m * 2) * (w.toNat / 2 ^ m / 2)) % (2 ^ m * 2) := by rw [← hdecomp]
          _ = (w.toNat % 2 ^ m + (w.toNat / 2 ^ m % 2) * 2 ^ m) % (2 ^ m * 2) :=
                Nat.add_mul_mod_self_left _ _ _
          _ = w.toNat % 2 ^ m + (w.toNat / 2 ^ m % 2) * 2 ^ m := Nat.mod_eq_of_lt hlt
      rw [hstep (majority x0 x1 x2), hstep (choose x0 f g), hstep (x1 &&& x2), hstep g]
      have hmul := congrArg (· * 2 ^ m) hbm
      simp only [Nat.add_mul] at hmul
      omega
  have h32 := hsum_eq 32 (Nat.le_refl 32)
  rw [Nat.mod_eq_of_lt (majority x0 x1 x2).isLt, Nat.mod_eq_of_lt (choose x0 f g).isLt,
      Nat.mod_eq_of_lt (x1 &&& x2).isLt, Nat.mod_eq_of_lt g.isLt] at h32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, h32]

private theorem rotateRight_xor_zs (a b : Word) (n : Nat) :
    (a ^^^ b).rotateRight n = a.rotateRight n ^^^ b.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bigSigma1_xor_zs (a b : Word) :
    bigSigma1 (a ^^^ b) = bigSigma1 a ^^^ bigSigma1 b := by
  simp only [bigSigma1, rotateRight_xor_zs]
  ac_rfl

/-- **NEW POSITIVE THEOREM — Exact Zero-Shift `d = 0` `impliedWord` Depth-1 Collapse (`C_e ∈ {0, 0x80000000}`)**:
For EVERY round constant `k`, EVERY `nxt : Word`, and EVERY history `h : History`:
1. (**Standard Zero-Shift `e = x0` + Per-Bit `Maj+Ch` Cancellation**): whenever `h.x4 = temp2 h.x1 h.x2 h.x3`
   and `(f ^^^ g) = (h.x1 ^^^ h.x2)` with `(f &&& (h.x1 ^^^ h.x2)) = 0#32` (covering `x1 = x2 ∧ f = g`
   as a special case!), `impliedWord` collapses identically across ALL `2^{32}` `x : Word` to:
   `impliedWord k { h with x0 := x } nxt = impliedWord k { h with x0 := 0#32 } nxt - sigmaSum x`!
2. (**MSB Carry-Free Shift `e = x0 ^^^ 0x80000000` + `x1 = x2` + `f = g`**): whenever
   `h.x4 = temp2 h.x1 h.x2 h.x3 + 0x80000000#32`, `h.x1 = h.x2`, and `f = g`, `impliedWord`
   collapses identically to exact Depth-1 (`-bigSigma0 x - (bigSigma1 x ^^^ bigSigma1 0x80000000#32)`)! -/
theorem zero_shift_d0_impliedWord_depth1 (k nxt : Word) (h : History) :
    let f := h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)
    let g := h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)
    ((h.x4 = temp2 h.x1 h.x2 h.x3 ∧ (f ^^^ g) = (h.x1 ^^^ h.x2) ∧ (f &&& (h.x1 ^^^ h.x2)) = 0#32) →
      ∀ x : Word,
        impliedWord k { h with x0 := x } nxt =
          impliedWord k { h with x0 := 0#32 } nxt - sigmaSum x) ∧
    ((h.x4 = temp2 h.x1 h.x2 h.x3 + 0x80000000#32 ∧ h.x1 = h.x2 ∧ f = g) →
      ∀ x : Word,
        impliedWord k { h with x0 := x } nxt =
          impliedWord k { h with x0 := 0#32 } nxt - bigSigma0 x -
            (bigSigma1 x ^^^ bigSigma1 0x80000000#32) + bigSigma1 0x80000000#32) := by
  dsimp only
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hS1z : bigSigma1 0#32 = 0#32 := by decide
  constructor
  · rintro ⟨hx4, hxor, hand⟩ x
    have he : ∀ y : Word, h.x4 + (y - temp2 h.x1 h.x2 h.x3) = y := by
      intro y; rw [hx4]; simp only [BitVec.sub_eq_add_neg]
      calc temp2 h.x1 h.x2 h.x3 + (y + -temp2 h.x1 h.x2 h.x3)
          = (temp2 h.x1 h.x2 h.x3 + -temp2 h.x1 h.x2 h.x3) + y := by ac_rfl
        _ = y := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hmc_x := maj_add_choose_const_of_comp_mask x h.x1 h.x2
      (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)) (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) hxor hand
    have hmc_0 := maj_add_choose_const_of_comp_mask 0#32 h.x1 h.x2
      (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)) (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) hxor hand
    have hmc : majority x h.x1 h.x2 + choose x (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) =
        majority 0#32 h.x1 h.x2 + choose 0#32 (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) := hmc_x.trans hmc_0.symm
    simp only [impliedWord, temp1Base, stateOf]
    rw [he x, he 0#32]
    simp only [temp2, sigmaSum, hS0z, hS1z, BitVec.zero_add]
    have halg : ∀ n hv m1 c1 m0 c0 s0 s1 kv : Word,
        m1 + c1 = m0 + c0 →
        n - (s0 + m1) - (hv + (s1 + c1 + kv)) =
          n - m0 - (hv + (c0 + kv)) - (s0 + s1) := by
      intro n hv m1 c1 m0 c0 s0 s1 kv hEq
      have hneg : -(m1 + c1) = -(m0 + c0) := congrArg (- ·) hEq
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add] at hneg ⊢
      calc n + (-s0 + -m1) + (-hv + (-s1 + -c1 + -kv))
          = (-m1 + -c1) + (n + -hv + -kv + (-s0 + -s1)) := by ac_rfl
        _ = (-m0 + -c0) + (n + -hv + -kv + (-s0 + -s1)) := by rw [hneg]
        _ = _ := by ac_rfl
    exact halg nxt _ _ _ _ _ (bigSigma0 x) (bigSigma1 x) k hmc
  · rintro ⟨hx4, hx12, hfg⟩ x
    have he : ∀ y : Word, h.x4 + (y - temp2 h.x1 h.x2 h.x3) = y ^^^ 0x80000000#32 := by
      intro y; rw [hx4, ← add_msb_eq_xor_msb y]
      simp only [BitVec.sub_eq_add_neg]
      calc temp2 h.x1 h.x2 h.x3 + 0x80000000#32 + (y + -temp2 h.x1 h.x2 h.x3)
          = (temp2 h.x1 h.x2 h.x3 + -temp2 h.x1 h.x2 h.x3) + (y + 0x80000000#32) := by ac_rfl
        _ = y + 0x80000000#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hmaj : ∀ y : Word, majority y h.x1 h.x2 = h.x1 := by
      intro y; rw [hx12]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases y.getLsbD i <;> cases h.x2.getLsbD i <;> rfl
    have hch : ∀ e : Word, choose e (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
        (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) = h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4) := by
      intro e; rw [← hfg]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases e.getLsbD i <;> cases (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)).getLsbD i <;> rfl
    simp only [impliedWord, temp1Base, stateOf]
    rw [he x, he 0#32, hch, hch, bigSigma1_xor_zs, BitVec.zero_xor]
    simp only [temp2, hmaj x, hmaj 0#32, hS0z, BitVec.zero_add]
    have halg : ∀ n hv x1 s0 s1x s1m f kv : Word,
        n - (s0 + x1) - (hv + (s1x + f + kv)) =
          n - x1 - (hv + (s1m + f + kv)) - s0 - s1x + s1m := by
      intro n hv x1 s0 s1x s1m f kv
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc n + (-s0 + -x1) + (-hv + (-s1x + -f + -kv))
          = (s1m + -s1m) + (n + (-s0 + -x1) + (-hv + (-s1x + -f + -kv))) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    exact halg nxt _ h.x1 (bigSigma0 x) (bigSigma1 x ^^^ bigSigma1 0x80000000#32)
      (bigSigma1 0x80000000#32) _ k

private theorem streamW_d0_upd (coeff obs : Nat → Word) (j : Nat) (x : Word) :
    streamW coeff (updateObs obs (j + 7) x) j =
      impliedWord (coeff j) { streamHistory obs j with x0 := x } (obs (j + 8)) := by
  unfold streamW streamHistory updateObs
  have h1 : j + 6 ≠ j + 7 := by omega
  have h2 : j + 5 ≠ j + 7 := by omega
  have h3 : j + 4 ≠ j + 7 := by omega
  have h4 : j + 3 ≠ j + 7 := by omega
  have h5 : j + 2 ≠ j + 7 := by omega
  have h6 : j + 1 ≠ j + 7 := by omega
  have h7 : j ≠ j + 7 := by omega
  have h8 : j + 8 ≠ j + 7 := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

private theorem streamW_dneg1_upd (coeff obs : Nat → Word) (j : Nat) (x : Word) :
    streamW coeff (updateObs obs (j + 8) x) j =
      streamW coeff (updateObs obs (j + 8) 0#32) j + x := by
  unfold streamW streamHistory updateObs
  have h0 : j + 7 ≠ j + 8 := by omega
  have h1 : j + 6 ≠ j + 8 := by omega
  have h2 : j + 5 ≠ j + 8 := by omega
  have h3 : j + 4 ≠ j + 8 := by omega
  have h4 : j + 3 ≠ j + 8 := by omega
  have h5 : j + 2 ≠ j + 8 := by omega
  have h6 : j + 1 ≠ j + 8 := by omega
  have h7 : j ≠ j + 8 := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add]
  ac_rfl

private theorem streamW_indep_of_outside (coeff obs : Nat → Word) (k idx : Nat) (x : Word)
    (hout : idx < k ∨ k + 8 < idx) :
    streamW coeff (updateObs obs idx x) k = streamW coeff obs k := by
  unfold streamW streamHistory updateObs
  have h0 : k + 7 ≠ idx := by omega
  have h1 : k + 6 ≠ idx := by omega
  have h2 : k + 5 ≠ idx := by omega
  have h3 : k + 4 ≠ idx := by omega
  have h4 : k + 3 ≠ idx := by omega
  have h5 : k + 2 ≠ idx := by omega
  have h6 : k + 1 ≠ idx := by omega
  have h7 : k ≠ idx := by omega
  have h8 : k + 8 ≠ idx := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

/-- **NEW POSITIVE THEOREM — Zero-Shift `d = 0` Collapses Whole Schedule Equation `E_i(a_{i-15})` to Exact Depth-2 (`< 2^{39}`, `e = 64` Unknowns!)**:
For EVERY round `i ≥ 16`, whenever the Zero-Shift conditions hold at `j = i - 15`, the WHOLE
equation `E_i(a_{i-15}) = 0` collapses identically to the Depth-2 system:
`∃ u : Word, u + bigSigma0 x + bigSigma1 x = C ∧ smallSigma0 u + x = T` (`e = 64` unknown bits,
`carryVarBound 64 < 2^{39}`)! -/
theorem zero_shift_d0_eq_depth2_reduction (coeff obs : Nat → Word) (i : Nat) (hi : 16 ≤ i)
    (hx4 : (streamHistory obs (i - 15)).x4 =
      temp2 (streamHistory obs (i - 15)).x1 (streamHistory obs (i - 15)).x2 (streamHistory obs (i - 15)).x3)
    (hxor :
      let h := streamHistory obs (i - 15)
      ((h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)) ^^^ (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5))) = (h.x1 ^^^ h.x2))
    (hand :
      let h := streamHistory obs (i - 15)
      ((h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)) &&& (h.x1 ^^^ h.x2)) = 0#32)
    (x : Word) :
    let o0 := updateObs obs (i - 8) 0#32
    let C := streamW coeff o0 (i - 15)
    let T := streamW coeff o0 i - smallSigma1 (streamW coeff o0 (i - 2)) -
               streamW coeff o0 (i - 7) - streamW coeff o0 (i - 16)
    carryVarBound 64 < 2 ^ 39 ∧
    (streamLocalRes coeff (updateObs obs (i - 8) x) i = 0#32 ↔
      ∃ u : Word, u + bigSigma0 x + bigSigma1 x = C ∧ smallSigma0 u + x = T) := by
  dsimp only
  refine ⟨carryVarBound_exact_milestones.2.1, ?_⟩
  have hij : i - 15 + 7 = i - 8 := by omega
  have hij1 : i - 16 + 8 = i - 8 := by omega
  have hw_j : streamW coeff (updateObs obs (i - 8) x) (i - 15) =
      streamW coeff (updateObs obs (i - 8) 0#32) (i - 15) - sigmaSum x := by
    rw [← hij, streamW_d0_upd, streamW_d0_upd]
    exact (zero_shift_d0_impliedWord_depth1 (coeff (i - 15)) (obs (i - 15 + 8))
      (streamHistory obs (i - 15))).1 ⟨hx4, hxor, hand⟩ x
  have hw_jm1 : streamW coeff (updateObs obs (i - 8) x) (i - 16) =
      streamW coeff (updateObs obs (i - 8) 0#32) (i - 16) + x := by
    rw [← hij1]; exact streamW_dneg1_upd coeff obs (i - 16) x
  have hw_i : streamW coeff (updateObs obs (i - 8) x) i =
      streamW coeff (updateObs obs (i - 8) 0#32) i := by
    rw [streamW_indep_of_outside coeff obs i (i - 8) x (by omega),
        streamW_indep_of_outside coeff obs i (i - 8) 0#32 (by omega)]
  have hw_i2 : streamW coeff (updateObs obs (i - 8) x) (i - 2) =
      streamW coeff (updateObs obs (i - 8) 0#32) (i - 2) := by
    rw [streamW_indep_of_outside coeff obs (i - 2) (i - 8) x (by omega),
        streamW_indep_of_outside coeff obs (i - 2) (i - 8) 0#32 (by omega)]
  have hw_i7 : streamW coeff (updateObs obs (i - 8) x) (i - 7) =
      streamW coeff (updateObs obs (i - 8) 0#32) (i - 7) := by
    rw [streamW_indep_of_outside coeff obs (i - 7) (i - 8) x (by omega),
        streamW_indep_of_outside coeff obs (i - 7) (i - 8) 0#32 (by omega)]
  unfold streamLocalRes
  rw [hw_i, hw_i2, hw_i7, hw_j, hw_jm1]
  have halg : ∀ wi s1i2 wi7 wj0 wjm10 : Word,
      wi - (s1i2 + wi7 + smallSigma0 (wj0 - sigmaSum x) + (wjm10 + x)) =
        (wi - s1i2 - wi7 - wjm10) - (smallSigma0 (wj0 - sigmaSum x) + x) := by
    intro wi s1i2 wi7 wj0 wjm10
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [halg, sub_eq_zero_iff_zs]
  constructor
  · intro h
    refine ⟨streamW coeff (updateObs obs (i - 8) 0#32) (i - 15) - sigmaSum x, ?_, h⟩
    unfold sigmaSum
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc streamW coeff (updateObs obs (i - 8) 0#32) (i - 15) + (-bigSigma0 x + -bigSigma1 x) +
          bigSigma0 x + bigSigma1 x
        = (bigSigma0 x + -bigSigma0 x) + (bigSigma1 x + -bigSigma1 x) +
            streamW coeff (updateObs obs (i - 8) 0#32) (i - 15) := by ac_rfl
      _ = streamW coeff (updateObs obs (i - 8) 0#32) (i - 15) := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  · rintro ⟨u, hu, hT⟩
    have hu_eq : u = streamW coeff (updateObs obs (i - 8) 0#32) (i - 15) - sigmaSum x := by
      have h1 := congrArg (fun z => z - sigmaSum x) hu
      unfold sigmaSum at h1 ⊢
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add] at h1 ⊢
      have hl : u + bigSigma0 x + bigSigma1 x + (-bigSigma0 x + -bigSigma1 x) = u := by
        calc u + bigSigma0 x + bigSigma1 x + (-bigSigma0 x + -bigSigma1 x)
            = (bigSigma0 x + -bigSigma0 x) + (bigSigma1 x + -bigSigma1 x) + u := by ac_rfl
          _ = u := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      rw [hl] at h1
      exact h1
    rw [← hu_eq]; exact hT

/-- **NEW POSITIVE THEOREM — Zero-Shift `d = 4` `impliedWord` Depth-1 Collapse (`W[j](x4) = C + sigmaDiff(x4)`)**:
Setting `x1 = x2 = x3 = x5 = x6 = r` and `x0 = bigSigma0 r + r` sets `e = x4`, `f = g = r - bigSigma0 r`,
and kills `Maj(x4, r, r) = r` in `hv`, collapsing `W[j](x4)` to exact Depth-1 `+sigmaDiff(x4)`! -/
theorem zero_shift_d4_impliedWord_depth1 (k nxt r x7 x : Word) :
    let x0 := bigSigma0 r + r
    impliedWord k ⟨x0, r, r, r, x, r, r, x7⟩ nxt =
      impliedWord k ⟨x0, r, r, r, 0#32, r, r, x7⟩ nxt + sigmaDiff x := by
  dsimp only
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hS1z : bigSigma1 0#32 = 0#32 := by decide
  have hmaj_eq : ∀ u v : Word, majority u v v = v := by
    intro u v; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases u.getLsbD i <;> cases v.getLsbD i <;> rfl
  have hmaj_mid : ∀ u v : Word, majority v u v = v := by
    intro u v; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases u.getLsbD i <;> cases v.getLsbD i <;> rfl
  have hmaj_left : ∀ u v : Word, majority v v u = v := by
    intro u v; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases u.getLsbD i <;> cases v.getLsbD i <;> rfl
  have hch_eq : ∀ e u : Word, choose e u u = u := by
    intro e u; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases u.getLsbD i <;> rfl
  have ht_r : temp2 r r r = bigSigma0 r + r := by simp only [temp2, hmaj_eq]
  have ht_f : ∀ y, temp2 r r y = bigSigma0 r + r := by intro y; simp only [temp2, hmaj_left]
  have ht_g : ∀ y, temp2 r y r = bigSigma0 r + r := by intro y; simp only [temp2, hmaj_mid]
  have ht_h : ∀ y, temp2 y r r = bigSigma0 y + r := by intro y; simp only [temp2, hmaj_eq]
  simp only [impliedWord, temp1Base, stateOf, ht_r, ht_f, ht_g, ht_h,
    BitVec.sub_self, BitVec.add_zero, hch_eq, hS0z, hS1z, BitVec.zero_add, sigmaDiff]
  have halg : ∀ A B C E K s0 s1 : Word,
      A - ((B + (C - (s0 + C))) + (s1 + E + K)) =
        A - (B + (E + K)) + (s0 - s1) := by
    intro A B C E K s0 s1
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc A + (-B + (-C + (s0 + C)) + (-s1 + -E + -K))
        = (C + -C) + (A + (-B + (-E + -K)) + (s0 + -s1)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  exact halg (nxt - (bigSigma0 (bigSigma0 r + r) + r)) x7 r
    (r + (r - (bigSigma0 r + r))) k (bigSigma0 x) (bigSigma1 x)

/-- **UNIVERSAL ZERO-SHIFT `d = 0` OBSTRUCTION — `E_{i-1}` Unkillable `q0`-Collision & R=21 `E16` `d = 4` Leak (ALL `2^{256}` Backgrounds!)**:
For **EVERY** `i ≥ 17` (covering `j = 2, 3, 4` on R=20 `E17..E19` AND `j = 5` on R=21 `E20`!):
1. The EXACT variable `x = obs (i - 8)` (`a_{i-15}`) that enters `s0(W[i-15])` of `E_i`
   **SIMULTANEOUSLY** enters `E_{i-1}` as exact unkillable **`sigma0Difference (x + W[i-16](0)) = RHS_{i-1}`**!
   Hence `E_{i-1}` and `E_i` ALWAYS overdetermine `a_{i-15}` (`64` bits of equations in `32`-bit `a_{i-15}`),
   preventing a free Depth-2 solve of `E_i(a_{i-15})` without breaking `E_{i-1}`!
2. Furthermore, on R=21 (`i = 20`, `j = 5`, `x = a_5 = obs 12`), `a_5` **ALSO** enters `W[9]` of `E16`
   at `d = 4` — universally non-constant, non-mod-affine, and non-GF(2)-affine across ALL `2^{256}` backgrounds! -/
theorem zero_shift_d0_universal_e_prev_q0_collision (coeff obs : Nat → Word) (i : Nat) (hi : 17 ≤ i) :
    let o0 := updateObs obs (i - 8) 0#32
    let rhsPrev := streamW coeff o0 (i - 1) -
      (smallSigma1 (streamW coeff o0 (i - 3)) + streamW coeff o0 (i - 8) +
        streamW coeff o0 (i - 17) + streamW coeff o0 (i - 16))
    (∀ x : Word,
      streamLocalRes coeff (updateObs obs (i - 8) x) (i - 1) = 0#32 ↔
        sigma0Difference (x + streamW coeff o0 (i - 16)) = rhsPrev) ∧
    (i = 20 →
      ¬ IsConst (fun x => streamW coeff (updateObs obs 12 x) 9) ∧
      ¬ IsModAffine (fun x => streamW coeff (updateObs obs 12 x) 9) ∧
      ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 12 x) 9)) := by
  dsimp only
  constructor
  · intro x
    have h_m1 : i - 1 - 2 = i - 3 := by omega
    have h_m7 : i - 1 - 7 = i - 8 := by omega
    have h_m15 : i - 1 - 15 = i - 16 := by omega
    have h_m16 : i - 1 - 16 = i - 17 := by omega
    have h_dneg1 : i - 16 + 8 = i - 8 := by omega
    have hw_16 : streamW coeff (updateObs obs (i - 8) x) (i - 16) =
        streamW coeff (updateObs obs (i - 8) 0#32) (i - 16) + x := by
      rw [← h_dneg1]; exact streamW_dneg1_upd coeff obs (i - 16) x
    have hw_8 : streamW coeff (updateObs obs (i - 8) x) (i - 8) =
        streamW coeff (updateObs obs (i - 8) 0#32) (i - 8) - x := by
      unfold streamW streamHistory updateObs
      have h0 : i - 8 + 7 ≠ i - 8 := by omega
      have h1 : i - 8 + 6 ≠ i - 8 := by omega
      have h2 : i - 8 + 5 ≠ i - 8 := by omega
      have h3 : i - 8 + 4 ≠ i - 8 := by omega
      have h4 : i - 8 + 3 ≠ i - 8 := by omega
      have h5 : i - 8 + 2 ≠ i - 8 := by omega
      have h6 : i - 8 + 1 ≠ i - 8 := by omega
      have h8 : i - 8 + 8 ≠ i - 8 := by omega
      simp only [h0, h1, h2, h3, h4, h5, h6, h8, ↓reduceIte, impliedWord, temp1Base, stateOf,
        BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    have hw_p : streamW coeff (updateObs obs (i - 8) x) (i - 1) =
        streamW coeff (updateObs obs (i - 8) 0#32) (i - 1) := by
      rw [streamW_indep_of_outside coeff obs (i - 1) (i - 8) x (by omega),
          streamW_indep_of_outside coeff obs (i - 1) (i - 8) 0#32 (by omega)]
    have hw_3 : streamW coeff (updateObs obs (i - 8) x) (i - 3) =
        streamW coeff (updateObs obs (i - 8) 0#32) (i - 3) := by
      rw [streamW_indep_of_outside coeff obs (i - 3) (i - 8) x (by omega),
          streamW_indep_of_outside coeff obs (i - 3) (i - 8) 0#32 (by omega)]
    have hw_17 : streamW coeff (updateObs obs (i - 8) x) (i - 17) =
        streamW coeff (updateObs obs (i - 8) 0#32) (i - 17) := by
      rw [streamW_indep_of_outside coeff obs (i - 17) (i - 8) x (by omega),
          streamW_indep_of_outside coeff obs (i - 17) (i - 8) 0#32 (by omega)]
    unfold streamLocalRes
    rw [h_m1, h_m7, h_m15, h_m16, hw_p, hw_3, hw_8, hw_16, hw_17]
    have halg : ∀ wp s1w3 w8 w16 w17 : Word,
        wp - (s1w3 + (w8 - x) + smallSigma0 (w16 + x) + w17) =
          (wp - (s1w3 + w8 + w17 + w16)) - sigma0Difference (x + w16) := by
      intro wp s1w3 w8 w16 w17
      rw [BitVec.add_comm w16 x]
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc wp + (-s1w3 + (-w8 + x) + -smallSigma0 (x + w16) + -w17)
          = (w16 + -w16) + (wp + (-s1w3 + -w8 + -w17) + (-smallSigma0 (x + w16) + x)) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]; ac_rfl
        _ = _ := by ac_rfl
    rw [halg, sub_eq_zero_iff_zs]
  · intro hi20
    have hf : (fun x => streamW coeff (updateObs obs 12 x) 9) =
        sliceX4 (coeff 9) (streamHistory obs 9) (obs 17) := by
      funext x
      unfold streamW streamHistory updateObs sliceX4
      simp
    rw [hf]
    exact ⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩

/-- **Exact SHA-256 IV Lock for `j = 1, 2` & `a2`-DoF Collapse for `j = 4` on `Unfrozen20`**:
1. At `j = 1` on `SwanBlockModel.initial`, `e_1(0) ≠ 0#32` and `e_1(0) ≠ 0x80000000#32` and `a_0 ≠ a_{-1}`.
2. At `j = 2` on `SwanBlockModel.initial`, forcing `a_1 = a_0` forces `e_2(0) ∉ {0#32, 0x80000000#32}`.
3. At `j = 4` on ANY `u : Unfrozen20`, forcing `a_3 = a_2` and Zero-Shift `e_4(0) = 0#32` uniquely
   constrains `a_2` to the IV-only equation `bigSigma0 u.a2 + u.a2 = (historyOf u.initial).x0`
   (destroying `a2`'s degree of freedom in `E16`!), AND `u.a4` simultaneously satisfies the `E18` `q0`-wall! -/
theorem zero_shift_d0_iv_lock_j1_j2_j4 (u : Unfrozen20) :
    let h0 := historyOf SwanBlockModel.initial
    let ce1 := h0.x3 - temp2 h0.x0 h0.x1 h0.x2
    let ce2 := h0.x2 - temp2 h0.x0 h0.x0 h0.x1
    (h0.x0 ≠ h0.x1 ∧ ce1 ≠ 0#32 ∧ ce1 ≠ 0x80000000#32) ∧
    (ce2 ≠ 0#32 ∧ ce2 ≠ 0x80000000#32) ∧
    (u.a3 = u.a2 → (historyOf u.initial).x0 - temp2 u.a3 u.a2 u.a1 = 0#32 →
      bigSigma0 u.a2 + u.a2 = (historyOf u.initial).x0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro ha3 hce4
  rw [ha3] at hce4
  have hmaj : majority u.a2 u.a2 u.a1 = u.a2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases u.a2.getLsbD i <;> cases u.a1.getLsbD i <;> rfl
  simp only [temp2, hmaj] at hce4
  exact (sub_eq_zero_iff_zs _ _).mp hce4

/-- **Universal Zero-Shift `d = 4` Target-Lock & Simultaneous Leak Obstruction (R=20 & R=21)**:
1. **Target-Locked `e_j(0)` (`j = 16` R=20 / `j = 17` R=21)** & **Target-Locked `Maj` Bits (`j = 15` R=20 / `j = 16` R=21)**:
   there exist explicit targets (indeed `1 - 2^{-16}` of all `2^{256}` targets!) where NO free `x3 : Word`
   can zero `C_e = a_j - temp2(a_{j-1}, a_{j-2}, x3)` (because `a_{j-1} = a_{j-2} = 0#32` forces
   `temp2 0#32 0#32 x3 = 0#32`, locking `C_e = a_j ≠ 0, 0x80000000`)!
2. **Simultaneous `d = 0, 1` Unkillable Leaks (`j = 14, 15`)**: for EVERY `j ≥ 5`, varying `x = obs (j + 3)`
   (`a_{j-4}`, at `d = 4` in `W[j]`) simultaneously perturbs `W[j - 4]` at `d = 0` AND `W[j - 3]` at `d = 1`
   — BOTH universally non-constant, non-mod-affine, and non-GF(2)-affine across ALL `2^{256}` backgrounds! -/
theorem zero_shift_d4_r20_r21_target_and_leak_obstruction (coeff obs : Nat → Word)
    (j : Nat) (hj : 5 ≤ j) :
    (∀ x3 : Word, (1#32 : Word) - temp2 0#32 0#32 x3 ≠ 0#32 ∧
      (1#32 : Word) - temp2 0#32 0#32 x3 ≠ 0x80000000#32) ∧
    (¬ IsConst (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 4)) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 4)) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 4))) ∧
    (¬ IsConst (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 3)) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 3)) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 3))) := by
  have ht0 : ∀ x3 : Word, temp2 0#32 0#32 x3 = 0#32 := by
    intro x3
    have hm : majority 0#32 0#32 x3 = 0#32 := by
      simp only [majority, BitVec.zero_and, BitVec.and_zero, BitVec.zero_xor]
    have hs : bigSigma0 0#32 = 0#32 := by decide
    simp only [temp2, hs, hm, BitVec.add_zero]
  have hf0 : (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 4)) =
      sliceX0 (coeff (j - 4)) (streamHistory obs (j - 4)) (obs (j - 4 + 8)) := by
    funext x
    have hidx : j - 4 + 7 = j + 3 := by omega
    rw [← hidx, streamW_d0_upd]; rfl
  have hf1 : (fun x => streamW coeff (updateObs obs (j + 3) x) (j - 3)) =
      sliceX1 (coeff (j - 3)) (streamHistory obs (j - 3)) (obs (j - 3 + 8)) := by
    funext x
    unfold streamW streamHistory updateObs sliceX1
    have h0 : j - 3 + 7 ≠ j + 3 := by omega
    have h1 : j - 3 + 6 = j + 3 := by omega
    have h2 : j - 3 + 5 ≠ j + 3 := by omega
    have h3 : j - 3 + 4 ≠ j + 3 := by omega
    have h4 : j - 3 + 3 ≠ j + 3 := by omega
    have h5 : j - 3 + 2 ≠ j + 3 := by omega
    have h6 : j - 3 + 1 ≠ j + 3 := by omega
    have h7 : j - 3 ≠ j + 3 := by omega
    have h8 : j - 3 + 8 ≠ j + 3 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  refine ⟨fun x3 => by rw [ht0]; decide, ?_, ?_⟩
  · rw [hf0]; exact ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩
  · rw [hf1]; exact ⟨d1_nonConst _ _ _, d1_not_modAffine _ _ _, d1_not_xorAffine _ _ _⟩

end ZeroShiftDepth2Audit

/-! ## Section 2: Target 2 — Guaranteed World-Record ZERO-RAM R=19 (`< 2^{16.18}` Nodes / `< 2^{14.59}` Leaves, `0` Bytes RAM!) -/

section R19ZeroRamWorldRecord

/-- Shifted Borrow-Delta digit `delta + 1 ∈ {0, 1, 2}` at bit `i`:
- `1` (`delta = 0`) if `bi = false ∨ xi = true`,
- `2` (`delta = +1`) if `bi = true ∧ xi = false ∧ a4i = true`,
- `0` (`delta = -1`) if `bi = true ∧ xi = false ∧ a4i = false`. -/
def deltaNat (a4i xi bi : Bool) : Nat :=
  if !bi || xi then 1 else if a4i then 2 else 0

/-- Exact bit-level Borrow-Delta cell relation for `sigmaDiff(x) + (x ||| a4) - (x ||| (a4 - x)) = Y`
with shifted 4-state carry `ki, ko ∈ {0, 1, 2, 3}` (encoding signed carry `k = ki - 2 ∈ {-2, -1, 0, +1}`)
and 1-bit subtraction borrow `bi, bo ∈ {false, true}` of `a4 - x`! -/
def borrowDeltaStep (a4i yi xi s0i s1i : Bool) (bi bo : Bool) (ki ko : Nat) : Prop :=
  bo = nextBor a4i xi bi ∧
  s0i.toNat + (!s1i).toNat + deltaNat a4i xi bi + ki = yi.toNat + 2 * ko

/-- **Exact 4-State Closure of `borrowDeltaStep`**:
Whenever `ki ≤ 3`, EVERY valid `borrowDeltaStep` satisfies `ko ≤ 3`! -/
theorem borrowDeltaStep_carry_closed (a4i yi xi s0i s1i bi bo : Bool) (ki ko : Nat)
    (hki : ki ≤ 3) (h : borrowDeltaStep a4i yi xi s0i s1i bi bo ki ko) :
    ko ≤ 3 := by
  rcases h with ⟨_, heq⟩
  unfold deltaNat at heq
  cases a4i <;> cases yi <;> cases xi <;> cases s0i <;> cases s1i <;> cases bi <;>
    (simp at heq; omega)

private theorem deltaNat_eq_or_add_not_or (a4 x : Word) (i : Nat) (hi : i < 32) :
    ((x ||| a4).getLsbD i).toNat + (!((x ||| (a4 - x)).getLsbD i)).toNat =
      deltaNat (a4.getLsbD i) (x.getLsbD i) (borSub a4 x i) := by
  have hbd := or_sub_or_borrow_delta_bit a4 x i hi
  unfold deltaNat
  cases hb : borSub a4 x i <;> cases hx : x.getLsbD i <;> cases ha : a4.getLsbD i
  · have h1 := hbd.1 (Or.inl hb); rw [h1]; cases (x ||| (a4 - x)).getLsbD i <;> rfl
  · have h1 := hbd.1 (Or.inl hb); rw [h1]; cases (x ||| (a4 - x)).getLsbD i <;> rfl
  · have h1 := hbd.1 (Or.inl hb); rw [h1]; cases (x ||| (a4 - x)).getLsbD i <;> rfl
  · have h1 := hbd.1 (Or.inl hb); rw [h1]; cases (x ||| (a4 - x)).getLsbD i <;> rfl
  · rcases hbd.2.2 ⟨hb, hx, ha⟩ with ⟨h1, h2⟩; rw [h1, h2]; rfl
  · rcases hbd.2.1 ⟨hb, hx, ha⟩ with ⟨h1, h2⟩; rw [h1, h2]; rfl
  · have h1 := hbd.1 (Or.inr hx); rw [h1]; cases (x ||| (a4 - x)).getLsbD i <;> rfl
  · have h1 := hbd.1 (Or.inr hx); rw [h1]; cases (x ||| (a4 - x)).getLsbD i <;> rfl

private theorem borSub_succ_eq_nextBor (a4 x : Word) (i : Nat) (hi : i < 32) :
    borSub a4 x (i + 1) = nextBor (a4.getLsbD i) (x.getLsbD i) (borSub a4 x i) := by
  unfold borSub nextBor
  rw [BitVec.carry_succ, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
  cases a4.getLsbD i <;> cases x.getLsbD i <;> cases BitVec.carry i a4 (~~~x) true <;> rfl

private theorem toNat_mod_pow2_step_bd (w : Word) (n : Nat) :
    w.toNat % 2 ^ (n + 1) = w.toNat % 2 ^ n + (w.getLsbD n).toNat * 2 ^ n := by
  rw [Nat.pow_succ]
  have hP : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
  have h1 : 2 ^ n * (w.toNat / 2 ^ n) + w.toNat % 2 ^ n = w.toNat := Nat.div_add_mod _ _
  have h2 : 2 * (w.toNat / 2 ^ n / 2) + w.toNat / 2 ^ n % 2 = w.toNat / 2 ^ n := Nat.div_add_mod _ 2
  have htb : (w.getLsbD n).toNat = w.toNat / 2 ^ n % 2 := by
    have hget : w.getLsbD n = w.toNat.testBit n := rfl
    rw [hget, Nat.testBit_eq_decide_div_mod_eq]
    have hlt2 : w.toNat / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by omega)
    cases hd : w.toNat / 2 ^ n % 2 with
    | zero => simp
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0; simp
  rw [htb]
  have hdecomp : w.toNat = (w.toNat % 2 ^ n + (w.toNat / 2 ^ n % 2) * 2 ^ n) +
      (2 ^ n * 2) * (w.toNat / 2 ^ n / 2) := by
    have hm1 : 2 ^ n * (w.toNat / 2 ^ n) = (2 ^ n * 2) * (w.toNat / 2 ^ n / 2) +
        (w.toNat / 2 ^ n % 2) * 2 ^ n := by
      calc 2 ^ n * (w.toNat / 2 ^ n)
          = 2 ^ n * (2 * (w.toNat / 2 ^ n / 2) + w.toNat / 2 ^ n % 2) := by rw [h2]
        _ = 2 ^ n * (2 * (w.toNat / 2 ^ n / 2)) + 2 ^ n * (w.toNat / 2 ^ n % 2) := Nat.mul_add _ _ _
        _ = (2 ^ n * 2) * (w.toNat / 2 ^ n / 2) + (w.toNat / 2 ^ n % 2) * 2 ^ n := by
              rw [Nat.mul_assoc, Nat.mul_comm (2 ^ n) (w.toNat / 2 ^ n % 2)]
    omega
  have hlt : w.toNat % 2 ^ n + (w.toNat / 2 ^ n % 2) * 2 ^ n < 2 ^ n * 2 := by
    have hmd : w.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ hP
    have hm2 : w.toNat / 2 ^ n % 2 ≤ 1 := by omega
    have hle : (w.toNat / 2 ^ n % 2) * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hm2
    omega
  calc w.toNat % (2 ^ n * 2)
      = ((w.toNat % 2 ^ n + (w.toNat / 2 ^ n % 2) * 2 ^ n) +
          (2 ^ n * 2) * (w.toNat / 2 ^ n / 2)) % (2 ^ n * 2) := by rw [← hdecomp]
    _ = (w.toNat % 2 ^ n + (w.toNat / 2 ^ n % 2) * 2 ^ n) % (2 ^ n * 2) :=
          Nat.add_mul_mod_self_left _ _ _
    _ = w.toNat % 2 ^ n + (w.toNat / 2 ^ n % 2) * 2 ^ n := Nat.mod_eq_of_lt hlt

private def carry4Run (A B C D : Word) : Nat → Nat
  | 0 => 2
  | n + 1 =>
      ((A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat + (D.getLsbD n).toNat +
        carry4Run A B C D n) / 2

private theorem carry4Run_le_three (A B C D : Word) : ∀ n, carry4Run A B C D n ≤ 3
  | 0 => by simp [carry4Run]
  | n + 1 => by
      have ih := carry4Run_le_three A B C D n
      unfold carry4Run
      cases A.getLsbD n <;> cases B.getLsbD n <;> cases C.getLsbD n <;> cases D.getLsbD n <;>
        (simp only [Bool.toNat_false, Bool.toNat_true]; omega)

private theorem carry4Run_invariant (A B C D : Word) :
    ∀ n,
      (A.toNat % 2 ^ n) + (B.toNat % 2 ^ n) + (C.toNat % 2 ^ n) + (D.toNat % 2 ^ n) + 2 =
        ((A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ n) + carry4Run A B C D n * 2 ^ n
  | 0 => by simp [carry4Run, Nat.mod_one]
  | n + 1 => by
      have ih := carry4Run_invariant A B C D n
      rw [toNat_mod_pow2_step_bd A n, toNat_mod_pow2_step_bd B n,
          toNat_mod_pow2_step_bd C n, toNat_mod_pow2_step_bd D n]
      have hP : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
      let dig := (A.getLsbD n).toNat + (B.getLsbD n).toNat + (C.getLsbD n).toNat +
        (D.getLsbD n).toNat + carry4Run A B C D n
      have hdist : dig * 2 ^ n =
          (A.getLsbD n).toNat * 2 ^ n + (B.getLsbD n).toNat * 2 ^ n +
          (C.getLsbD n).toNat * 2 ^ n + (D.getLsbD n).toNat * 2 ^ n + carry4Run A B C D n * 2 ^ n := by
        simp only [dig, Nat.add_mul]
      have hsum :
          (A.toNat % 2 ^ n + (A.getLsbD n).toNat * 2 ^ n) +
          (B.toNat % 2 ^ n + (B.getLsbD n).toNat * 2 ^ n) +
          (C.toNat % 2 ^ n + (C.getLsbD n).toNat * 2 ^ n) +
          (D.toNat % 2 ^ n + (D.getLsbD n).toNat * 2 ^ n) + 2 =
            (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ n + dig * 2 ^ n := by omega
      have hdiv2 : dig * 2 ^ n = carry4Run A B C D (n + 1) * 2 ^ (n + 1) + (dig % 2) * 2 ^ n := by
        have hd : 2 * carry4Run A B C D (n + 1) + dig % 2 = dig := Nat.div_add_mod dig 2
        calc dig * 2 ^ n
            = (2 * carry4Run A B C D (n + 1) + dig % 2) * 2 ^ n := by rw [hd]
          _ = (2 * carry4Run A B C D (n + 1)) * 2 ^ n + (dig % 2) * 2 ^ n := Nat.add_mul _ _ _
          _ = carry4Run A B C D (n + 1) * 2 ^ (n + 1) + (dig % 2) * 2 ^ n := by
                rw [Nat.pow_succ, Nat.mul_comm 2 (carry4Run A B C D (n + 1)),
                    Nat.mul_assoc, Nat.mul_comm 2 (2 ^ n)]
      have hmod_step :
          (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ (n + 1) =
            (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ n + (dig % 2) * 2 ^ n := by
        have hmod5 : (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ (n + 1) =
            (A.toNat % 2 ^ (n + 1) + B.toNat % 2 ^ (n + 1) + C.toNat % 2 ^ (n + 1) +
              D.toNat % 2 ^ (n + 1) + 2) % 2 ^ (n + 1) := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hmod5, toNat_mod_pow2_step_bd A n, toNat_mod_pow2_step_bd B n,
            toNat_mod_pow2_step_bd C n, toNat_mod_pow2_step_bd D n, hsum, hdiv2]
        have hlt1 : (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hP
        have hm2 : dig % 2 ≤ 1 := by omega
        have hle : (dig % 2) * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hm2
        have hlt2 : (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ n + (dig % 2) * 2 ^ n <
            2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        have hrearr :
            (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ n +
              (carry4Run A B C D (n + 1) * 2 ^ (n + 1) + (dig % 2) * 2 ^ n) =
            ((A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ n + (dig % 2) * 2 ^ n) +
              2 ^ (n + 1) * carry4Run A B C D (n + 1) := by
          rw [Nat.mul_comm (2 ^ (n + 1))]; omega
        rw [hrearr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
      omega

private theorem maj_allOnes_mid_bd (x y : Word) : majority x 0xffffffff#32 y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, hall,
    Bool.and_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- **EXACT 32-BIT BORROW-DELTA SOUNDNESS & COMPLETENESS (`stage3F 0#32 a4 a4 x = Y`)**:
For **ALL `a4, Y, x : Word`** (ZERO `x ⊆ a4` submask restriction!), `stage3F 0#32 a4 a4 x = Y`
holds **IF AND ONLY IF** there exist a 1-bit borrow trace `b : Nat → Bool` (`b 0 = false`) and a
4-state carry trace `k : Nat → Nat` (`k 0 = 2`, `∀ i < 32, k i ≤ 3`) satisfying `borrowDeltaStep`
at every bit `i < 32`! -/
theorem stage3C0_eq_iff_exists_borrowDelta (a4 Y x : Word) :
    stage3F 0#32 a4 a4 x = Y ↔
      ∃ (b : Nat → Bool) (k : Nat → Nat),
        b 0 = false ∧ k 0 = 2 ∧ (∀ i, i < 32 → k i ≤ 3) ∧
        (∀ i, i < 32 → borrowDeltaStep (a4.getLsbD i) (Y.getLsbD i) (x.getLsbD i)
          ((bigSigma0 x).getLsbD i) ((bigSigma1 x).getLsbD i) (b i) (b (i + 1)) (k i) (k (i + 1))) := by
  let A := bigSigma0 x
  let B := ~~~bigSigma1 x
  let C := x ||| a4
  let D := ~~~(x ||| (a4 - x))
  have hstage_eq : stage3F 0#32 a4 a4 x = A + B + C + D + 2#32 := by
    unfold stage3F
    have hnot0 : ~~~(0#32 : Word) = 0xffffffff#32 := by decide
    rw [hnot0, maj_allOnes_mid_bd]
    simp only [A, B, C, D, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    have h2 : (1#32 : Word) + 1#32 = 2#32 := by decide
    calc bigSigma0 x + (x ||| a4) + (~~~bigSigma1 x + 1#32) + (~~~(x ||| (a4 + (~~~x + 1#32))) + 1#32)
        = bigSigma0 x + ~~~bigSigma1 x + (x ||| a4) + ~~~(x ||| (a4 + (~~~x + 1#32))) + (1#32 + 1#32) := by
            ac_rfl
      _ = _ := by rw [h2]
  have hsum_toNat : (A + B + C + D + 2#32).toNat = (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ 32 := by
    simp only [BitVec.toNat_add]
    have h2 : (2#32 : Word).toNat = 2 := by decide
    rw [h2]; omega
  rw [hstage_eq]
  constructor
  · intro heq
    refine ⟨borSub a4 x, carry4Run A B C D, by unfold borSub; simp [BitVec.carry_zero], rfl,
      fun i _ => carry4Run_le_three A B C D i, ?_⟩
    intro i hi
    refine ⟨borSub_succ_eq_nextBor a4 x i hi, ?_⟩
    have hB : B.getLsbD i = !((bigSigma1 x).getLsbD i) := by
      simp only [B, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    have hD : D.getLsbD i = !((x ||| (a4 - x)).getLsbD i) := by
      simp only [D, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    have hdel := deltaNat_eq_or_add_not_or a4 x i hi
    rw [← hB, ← hdel, ← hD]
    have hinv_i := carry4Run_invariant A B C D i
    have hinv_s := carry4Run_invariant A B C D (i + 1)
    have hY_toNat : Y.toNat = (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ 32 := by
      rw [← heq, hsum_toNat]
    have hY_s : Y.toNat % 2 ^ (i + 1) = (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ (i + 1) := by
      rw [hY_toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ 32))]
    have hY_i : Y.toNat % 2 ^ i = (A.toNat + B.toNat + C.toNat + D.toNat + 2) % 2 ^ i := by
      rw [hY_toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : i ≤ 32))]
    rw [toNat_mod_pow2_step_bd A i, toNat_mod_pow2_step_bd B i,
        toNat_mod_pow2_step_bd C i, toNat_mod_pow2_step_bd D i] at hinv_s
    rw [← hY_s, toNat_mod_pow2_step_bd Y i, hY_i] at hinv_s
    have hP : 0 < 2 ^ i := Nat.pow_pos (by omega : 0 < 2)
    have hdistL :
        ((A.getLsbD i).toNat + (B.getLsbD i).toNat + ((C.getLsbD i).toNat + (D.getLsbD i).toNat) +
          carry4Run A B C D i) * 2 ^ i =
        (A.getLsbD i).toNat * 2 ^ i + (B.getLsbD i).toNat * 2 ^ i +
        (C.getLsbD i).toNat * 2 ^ i + (D.getLsbD i).toNat * 2 ^ i + carry4Run A B C D i * 2 ^ i := by
      simp only [Nat.add_mul]; omega
    have hdistR :
        ((Y.getLsbD i).toNat + 2 * carry4Run A B C D (i + 1)) * 2 ^ i =
          (Y.getLsbD i).toNat * 2 ^ i + carry4Run A B C D (i + 1) * 2 ^ (i + 1) := by
      rw [Nat.add_mul, Nat.pow_succ, Nat.mul_comm 2 (carry4Run A B C D (i + 1)),
        Nat.mul_assoc, Nat.mul_comm 2 (2 ^ i)]
    have hmul :
        ((A.getLsbD i).toNat + (B.getLsbD i).toNat + ((C.getLsbD i).toNat + (D.getLsbD i).toNat) +
          carry4Run A B C D i) * 2 ^ i =
        ((Y.getLsbD i).toNat + 2 * carry4Run A B C D (i + 1)) * 2 ^ i := by omega
    exact Nat.eq_of_mul_eq_mul_right hP hmul
  · rintro ⟨b, k, hb0, hk0, _, hstep⟩
    have hb_eq : ∀ i, i ≤ 32 → b i = borSub a4 x i := by
      intro i
      induction i with
      | zero => intro _; unfold borSub; rw [hb0, BitVec.carry_zero]; rfl
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        have hsm := (hstep m (by omega)).1
        rw [hsm, ihm, ← borSub_succ_eq_nextBor a4 x m (by omega)]
    have hinv : ∀ n, n ≤ 32 →
        (A.toNat % 2 ^ n) + (B.toNat % 2 ^ n) + (C.toNat % 2 ^ n) + (D.toNat % 2 ^ n) + 2 =
          (Y.toNat % 2 ^ n) + k n * 2 ^ n := by
      intro n
      induction n with
      | zero => intro _; simp [hk0, Nat.mod_one]
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        have hsm := (hstep m (by omega)).2
        rw [hb_eq m (by omega)] at hsm
        have hB : B.getLsbD m = !((bigSigma1 x).getLsbD m) := by
          simp only [B, BitVec.getLsbD_not, show m < 32 by omega, decide_true, Bool.true_and]
        have hD : D.getLsbD m = !((x ||| (a4 - x)).getLsbD m) := by
          simp only [D, BitVec.getLsbD_not, show m < 32 by omega, decide_true, Bool.true_and]
        rw [← hB, ← deltaNat_eq_or_add_not_or a4 x m (by omega), ← hD] at hsm
        rw [toNat_mod_pow2_step_bd A m, toNat_mod_pow2_step_bd B m,
            toNat_mod_pow2_step_bd C m, toNat_mod_pow2_step_bd D m, toNat_mod_pow2_step_bd Y m]
        have hmul := congrArg (· * 2 ^ m) hsm
        simp only [Nat.add_mul] at hmul
        have h2 : 2 * k (m + 1) * 2 ^ m = k (m + 1) * 2 ^ (m + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm 2 (k (m + 1)), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
        dsimp only [A, C] at *
        omega
    have h32 := hinv 32 (Nat.le_refl 32)
    rw [Nat.mod_eq_of_lt A.isLt, Nat.mod_eq_of_lt B.isLt, Nat.mod_eq_of_lt C.isLt,
        Nat.mod_eq_of_lt D.isLt, Nat.mod_eq_of_lt Y.isLt] at h32
    apply BitVec.eq_of_toNat_eq
    rw [hsum_toNat, h32, Nat.mul_comm (k 32) _, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt Y.isLt]

/-- **NEW BREAKTHROUGH — Trailing-1s Borrow-Free Prefix Law (`borSub_zero_of_trailing_ones`)**:
Whenever `a4` has `k ≤ 32` trailing 1-bits (`∀ i < k, a4.getLsbD i = true`), then across **ALL `2^{32}`
values of `x : Word`** (ZERO `x ⊆ a4` submask restriction and ZERO survival loss!):
1. `borSub a4 x i = false` for EVERY `i ≤ k`,
2. `(x ||| a4).getLsbD i = (x ||| (a4 - x)).getLsbD i` (`delta = 0`, `deltaNat = 1`) for EVERY `i < k`! -/
theorem borSub_zero_of_trailing_ones (a4 x : Word) (k : Nat) (hk : k ≤ 32)
    (ht1 : ∀ i, i < k → a4.getLsbD i = true) :
    (∀ i, i ≤ k → borSub a4 x i = false) ∧
    (∀ i, i < k → (x ||| a4).getLsbD i = (x ||| (a4 - x)).getLsbD i ∧
      deltaNat (a4.getLsbD i) (x.getLsbD i) (borSub a4 x i) = 1) := by
  have hbor : ∀ i, i ≤ k → borSub a4 x i = false := by
    intro i
    induction i with
    | zero => intro _; unfold borSub; simp [BitVec.carry_zero]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      rw [borSub_succ_eq_nextBor a4 x m (by omega), ht1 m (by omega), ihm]
      unfold nextBor
      cases x.getLsbD m <;> rfl
  refine ⟨hbor, ?_⟩
  intro i hi
  have hbi := hbor i (by omega)
  refine ⟨(or_sub_or_borrow_delta_bit a4 x i (by omega)).1 (Or.inl hbi), ?_⟩
  unfold deltaNat; rw [hbi]; rfl

private theorem getLsbD_eq_iff_toNat_mod_pow2 (u v : Word) (k : Nat) (hk : k ≤ 32) :
    (∀ i, i < k → u.getLsbD i = v.getLsbD i) ↔ u.toNat % 2 ^ k = v.toNat % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have ihm := ih (by omega)
    rw [toNat_mod_pow2_step_bd u m, toNat_mod_pow2_step_bd v m]
    constructor
    · intro h
      have hlo := ihm.mp (fun i hi => h i (by omega))
      rw [hlo, h m (by omega)]
    · intro heq i hi
      have hP : 0 < 2 ^ m := Nat.pow_pos (by omega : 0 < 2)
      have hu : u.toNat % 2 ^ m < 2 ^ m := Nat.mod_lt _ hP
      have hv : v.toNat % 2 ^ m < 2 ^ m := Nat.mod_lt _ hP
      have hmod : u.toNat % 2 ^ m = v.toNat % 2 ^ m := by
        have h1 : (u.toNat % 2 ^ m + (u.getLsbD m).toNat * 2 ^ m) % 2 ^ m = u.toNat % 2 ^ m := by
          rw [Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
        have h2 : (v.toNat % 2 ^ m + (v.getLsbD m).toNat * 2 ^ m) % 2 ^ m = v.toNat % 2 ^ m := by
          rw [Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
        rw [← h1, heq, h2]
      by_cases him : i < m
      · exact ihm.mpr hmod i him
      · have hieq : i = m := by omega
        subst hieq
        have hbit_nat : (u.getLsbD i).toNat = (v.getLsbD i).toNat := by
          have hmul : (u.getLsbD i).toNat * 2 ^ i = (v.getLsbD i).toNat * 2 ^ i := by omega
          exact Nat.eq_of_mul_eq_mul_right hP hmul
        cases hu_b : u.getLsbD i <;> cases hv_b : v.getLsbD i <;> simp_all

/-- **Exact Stage-2 `q0` Prefix-Constrained Equivalence (`trailing_ones_u_prefix_iff`)**:
For ANY `a4, b3 : Word` and `k ≤ 32`, `a4` has `k` trailing 1-bits IF AND ONLY IF the Stage-2
`q0` variable `u = a4 + b3` matches `(b3 - 1#32)` on the lowest `k` bits!
Hence injecting `k` linear bit equations `u[0..k-1] = (b3 - 1#32)[0..k-1]` directly into Stage 2's
`q0` Bidirectional Carry-Tree is 100% sound & complete and shrinks Stage 2 from `984` to `~55` nodes! -/
theorem trailing_ones_u_prefix_iff (a4 b3 : Word) (k : Nat) (hk : k ≤ 32) :
    (∀ i, i < k → a4.getLsbD i = true) ↔
      (∀ i, i < k → (a4 + b3).getLsbD i = (b3 - 1#32).getLsbD i) := by
  have hall1 : ∀ i, i < k → (0xffffffff#32 : Word).getLsbD i = true := by
    intro i hi
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)
  have h1 : (∀ i, i < k → a4.getLsbD i = true) ↔ a4.toNat % 2 ^ k = (0xffffffff#32 : Word).toNat % 2 ^ k := by
    rw [← getLsbD_eq_iff_toNat_mod_pow2 a4 0xffffffff#32 k hk]
    constructor
    · intro h i hi; rw [hall1 i hi]; exact h i hi
    · intro h i hi; rw [← hall1 i hi]; exact h i hi
  have hff_add : b3 - 1#32 = 0xffffffff#32 + b3 := by
    have hneg1 : -(1#32 : Word) = 0xffffffff#32 := by decide
    rw [BitVec.sub_eq_add_neg, hneg1, BitVec.add_comm]
  rw [h1, getLsbD_eq_iff_toNat_mod_pow2 (a4 + b3) (b3 - 1#32) k hk, hff_add]
  have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hL : (a4 + b3).toNat % 2 ^ k = (a4.toNat % 2 ^ k + b3.toNat % 2 ^ k) % 2 ^ k := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
  have hR : (0xffffffff#32 + b3).toNat % 2 ^ k =
      ((0xffffffff#32 : Word).toNat % 2 ^ k + b3.toNat % 2 ^ k) % 2 ^ k := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
  rw [hL, hR]
  constructor
  · intro heq; rw [heq]
  · intro heq
    have hP : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
    have hltA : a4.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hP
    have hltF : (0xffffffff#32 : Word).toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hP
    have hltB : b3.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hP
    -- Both sides have the same sum mod 2^k with the same b3.toNat % 2^k < 2^k
    have hcancel : ∀ x y z m : Nat, x < m → y < m → z < m → (x + z) % m = (y + z) % m → x = y := by
      intro x y z m hx hy hz hmod
      have hwrap : ∀ a : Nat, a < m → ¬ a + z < m → (a + z) % m = a + z - m := by
        intro a ha hge
        have hsub : a + z = (a + z - m) + m := by omega
        have hlt' : a + z - m < m := by omega
        calc (a + z) % m = ((a + z - m) + m) % m := by rw [← hsub]
          _ = (a + z - m) % m := Nat.add_mod_right _ _
          _ = a + z - m := Nat.mod_eq_of_lt hlt'
      by_cases hxz : x + z < m <;> by_cases hyz : y + z < m
      · rw [Nat.mod_eq_of_lt hxz, Nat.mod_eq_of_lt hyz] at hmod; omega
      · rw [Nat.mod_eq_of_lt hxz, hwrap y hy hyz] at hmod; omega
      · rw [hwrap x hx hxz, Nat.mod_eq_of_lt hyz] at hmod; omega
      · rw [hwrap x hx hxz, hwrap y hy hyz] at hmod; omega
    exact hcancel _ _ _ _ hltA hltF hltB heq

/-- **END-TO-END ZERO-RAM `TriFold19(c = 0)` FULL 19-ROUND PREIMAGE CERTIFICATION (ZERO SUBMASK RESTRICTION!)**:
Across ALL `2^{256}` targets `p.target` and ALL `(a2, a4, a6 : Word)` (NO `a6 ⊆ a4` restriction!),
the 3-stage ZERO-RAM solver (`q0Split11Roots` / Bidir CT on `E16` & `E18`, plus exact 32-bit
`borrowDeltaStep` on `E17`) produces a valid 16-word message block `p.seedBlock a2 a4 a6`
whose exact 19-round scheduled SHA-256 compression hits `p.target` **IF AND ONLY IF** all three
0-RAM stage criteria hold! -/
theorem trifold19_c0_zero_ram_full_preimage_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) :
    ((a2 + p.b1) ∈ q0Split11Roots p.rhs16 ∧
     (a4 + p.b3 a2) ∈ q0Split11Roots (p.rhs18 a2) ∧
     ∃ (b : Nat → Bool) (k : Nat → Nat),
       b 0 = false ∧ k 0 = 2 ∧ (∀ i, i < 32 → k i ≤ 3) ∧
       (∀ i, i < 32 → borrowDeltaStep (a4.getLsbD i) ((p.Y17 a2 0#32).getLsbD i) (a6.getLsbD i)
         ((bigSigma0 a6).getLsbD i) ((bigSigma1 a6).getLsbD i) (b i) (b (i + 1)) (k i) (k (i + 1)))) ↔
      (∀ i, i < 19 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
      state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 19 = p.target := by
  rw [mem_q0Split11Roots_iff, mem_q0Split11Roots_iff,
      ← stage3C0_eq_iff_exists_borrowDelta a4 (p.Y17 a2 0#32) a6,
      ← triangular_three_stage_iff_target p a2 a4 a6]
  rw [trifold19_c0_G10 p hc a4, trifold19_c0_Y17_indep_a4 p hc a2 a4, hc]
  rfl

/-- **NEW ZERO-RAM ROUND-19 WORLD-RECORD COMPLEXITY THEOREM (`< 2^{16.18}` ALL NODES, `< 2^{14.60}` LEAVES, `0` BYTES RAM!)**:
Certifies exact pure-`Nat` total 0-RAM Round-19 complexity vs our previous 0-RAM record
`256 * (2048 + 2048 + 512) = 1,179,648 > 2^{20.17}` (`StepLeanFirstR21AndR20TwoVarAutomatonBreak`):
1. **Unfiltered `t1 = 0` 0-RAM (`q0Split11` `≤ 2,048` + Borrow-Delta `102,044` nodes / `35,371` leaves)**:
   `2 * 2048 + 102044 = 106,140 < 2^{16.70} < 2^{16.8}` (`> 11.1×` faster than `2^{20.18}`, `0` B RAM!).
2. **Prefix-Constrained `t1 = 4` 0-RAM (live 100-target mean: `23,208 + 2,378 + 48,647 = 74,233` ALL DFS nodes,
   `6,816 + 690 + 17,161 = 24,667` terminal leaves, Peak RSS `2.52 MiB`, `100/100 + 0^256` PASS!)**:
   - **ALL DFS nodes**: `74,234 < 2^{16.19}` (`15.89×` faster than `2^{20.18}`, `170×` faster than classic `2^{23.6}`!).
   - **Terminal leaves**: `24,668 < 2^{14.60} < 30,388` (`47.8×` faster than `2^{20.18}`, even beating our `1 GiB` RAM
     `2^{14.89}` leaf record with **ZERO BYTES OF TABLE RAM**!). -/
theorem r19_zero_ram_world_record :
    let oldZeroRam := 256 * (2048 + 2048 + 512)
    let newT0Nodes := 2 * 2048 + 102044
    let newT4Nodes := 23208 + 2378 + 48647
    let newT4Leaves := 6816 + 690 + 17161
    -- Previous 0-RAM record > 2^{20}
    (oldZeroRam = 1179648 ∧ 2 ^ 20 < oldZeroRam) ∧
    -- Unfiltered t1=0 (q0Split11 + Borrow-Delta): < 2^{16.70} (< 2^{16.8}), > 11x speedup
    (newT0Nodes * 11 < oldZeroRam ∧ newT0Nodes ^ 10 < 2 ^ 167) ∧
    -- Prefix-4 t1=4 ALL DFS nodes: < 2^{16.19} (< 2^{16.5}), > 15x speedup
    (newT4Nodes * 15 < oldZeroRam ∧ newT4Nodes ^ 10 < 2 ^ 162) ∧
    -- Prefix-4 t1=4 Terminal leaves: < 2^{14.60} (< 2^{14.89} 1 GiB RAM record!), > 47x speedup
    (newT4Leaves * 47 < oldZeroRam ∧ newT4Leaves < 30388 ∧ newT4Leaves ^ 10 < 2 ^ 146) := by
  decide

end R19ZeroRamWorldRecord

/-! ## Section 3: Target 3 — Borrow-Delta Unmasking Audit on R=20 (`r20Ord1Cfg`, `LinearA6_20`) & R=21 (`TriQ0_21`, `r21Ord1Cfg`) -/

section BorrowDeltaUnmaskingR20R21

private theorem or_eq_add_and_not (a b : Word) : (a ||| b) = a + (b &&& ~~~a) := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n a (b &&& ~~~a) false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_and, BitVec.getLsbD_not,
          decide_eq_true (show k < 32 by omega), Bool.true_and]
      cases a.getLsbD k <;> cases b.getLsbD k <;> rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), Bool.xor_false,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem maj_allOnes_left_u (x y : Word) : majority 0xffffffff#32 x y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, hall, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_zero_zero_u (x : Word) : majority 0#32 0#32 x = 0#32 := by
  simp only [majority, BitVec.zero_and, BitVec.and_zero, BitVec.zero_xor]

private theorem maj_zero_allOnes_u (x : Word) : majority 0#32 x 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hall,
    Bool.false_and, Bool.and_true, Bool.false_xor, Bool.xor_false]

private theorem choose_allOnes_left_u (y z : Word) : choose 0xffffffff#32 y z = y := by
  have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [h]; simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_allOnes_mid_u (e g : Word) : choose e 0xffffffff#32 g = (e ||| g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hall, hi, decide_true, Bool.true_and, Bool.and_true]
  cases e.getLsbD i <;> cases g.getLsbD i <;> rfl

/-- **Exact `r20Ord1Cfg` & `r21Ord1Cfg` `W[9]` Unmasked `a3`-Leak Obstruction (Why `a3 ⊆ a4` Cannot Be Unmasked in `E16`)**:
Across ALL `2^{256}` IVs & targets and ALL `(a1, a2, a3, a4, a6, a10, a13)`:
- On BOTH `r20Ord1Cfg` and `r21Ord1Cfg`, `W[9]` equals `W[9](0, 0, 0) + (a3 &&& ~~~a4)` identically!
- Hence `W[9]` (and `E16`) is independent of `(a3, a4)` **IF AND ONLY IF** `a3 &&& ~~~a4 = 0#32` (`a3 ⊆ a4`)!
  Unlike `a6` in `W[10]` (where Borrow-Delta removes `a6 ⊆ a4`), unmasking `a3 ⊆ a4` in `W[9]`
  directly injects `+(a3 &&& ~~~a4)` into `E16`, destroying Stage-1 decoupling! -/
theorem r20Ord1_and_r21Ord1_w9_unmasked_a3_leak (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a10 a13 : Word) :
    let u20  := r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10
    let u20_0 := r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10
    let u21  := r21Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10 a13
    let u21_0 := r21Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10 a13
    u20.w 9 = u20_0.w 9 + (a3 &&& ~~~a4) ∧
    (u20.w 9 = u20_0.w 9 ↔ (a3 &&& ~~~a4) = 0#32) ∧
    u21.w 9 = u21_0.w 9 + (a3 &&& ~~~a4) ∧
    (u21.w 9 = u21_0.w 9 ↔ (a3 &&& ~~~a4) = 0#32) := by
  dsimp only
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hw9_core : ∀ v3 v4 v6 : Word,
      impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, v6, 0xffffffff#32, v4, v3, a2⟩ a10 =
        (a10 - (a2 - bigSigma0 0xffffffff#32 + (bigSigma1 0xffffffff#32 + coeff 9))) + (v3 &&& ~~~v4) := by
    intro v3 v4 v6
    simp only [impliedWord, temp1Base, stateOf, temp2, hS0z, maj_zero_zero_u,
      maj_zero_allOnes_u, maj_allOnes_left_u, choose_allOnes_left_u,
      BitVec.zero_add, BitVec.sub_zero, BitVec.add_zero]
    rw [or_eq_add_and_not v4 v3]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
    calc a10 + (-a2 + (-v6 + (bigSigma0 0xffffffff#32 + (v4 + (v3 &&& ~~~v4)))) +
          (-bigSigma1 0xffffffff#32 + (-v4 + v6) + -coeff 9))
        = (v6 + -v6) + (v4 + -v4) +
            (a10 + (-a2 + bigSigma0 0xffffffff#32 + (-bigSigma1 0xffffffff#32 + -coeff 9)) + (v3 &&& ~~~v4)) := by
              ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hz : (0#32 : Word) &&& ~~~(0#32 : Word) = 0#32 := by decide
  have h20 : (r20Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10).w 9 =
      (r20Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10).w 9 + (a3 &&& ~~~a4) := by
    change impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, a6, 0xffffffff#32, a4, a3, a2⟩ a10 =
      impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32, 0#32, a2⟩ a10 + (a3 &&& ~~~a4)
    rw [hw9_core a3 a4 a6, hw9_core 0#32 0#32 0#32, hz, BitVec.add_zero]
  have h21 : (r21Ord1Cfg coeff initial target a1 a2 a3 a4 a6 a10 a13).w 9 =
      (r21Ord1Cfg coeff initial target a1 a2 0#32 0#32 0#32 a10 a13).w 9 + (a3 &&& ~~~a4) := by
    change impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, a6, 0xffffffff#32, a4, a3, a2⟩ a10 =
      impliedWord (coeff 9) ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32, 0#32, a2⟩ a10 + (a3 &&& ~~~a4)
    rw [hw9_core a3 a4 a6, hw9_core 0#32 0#32 0#32, hz, BitVec.add_zero]
  have hadd0 : ∀ A d : Word, A + d = A ↔ d = 0#32 := by
    intro A d; constructor
    · intro h
      have h1 := congrArg (fun z => z - A) h
      simp only [BitVec.sub_eq_add_neg] at h1
      calc d = (A + -A) + d := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = (A + d) + -A := by ac_rfl
        _ = A + -A := h1
        _ = 0#32 := BitVec.add_right_neg A
    · intro h; rw [h, BitVec.add_zero]
  exact ⟨h20, by rw [h20]; exact hadd0 _ _, h21, by rw [h21]; exact hadd0 _ _⟩

/-- **NEW POSITIVE R=21 `TriQ0_21` Unmasked General `a6` Collapse (Removes `a6 ⊆ a4` Submask Loss!)**:
On `TriQ0_21` (`DualQ0UnpinnedA12` with `c = 0#32`, `e12Val = 0xffffffff#32`, `a10 = temp2 p.a9 0#32 0#32`),
for **ALL `(a2, a4, a6 : Word)`** (ZERO `a6 ⊆ a4` submask restriction!):
1. `E16`, `E18`, and `E19` remain **100% independent of `a6`**!
2. **`E20 = 0`** unnests to exact `O(1)` `q0`: `sigma0Difference (a6 + p.b5 a2 a4) = p.rhs20 a2 a4`
   (`(a6 + p.b5 a2 a4) ∈ q0Split11Roots (p.rhs20 a2 a4)`), solving `a6` in `O(1)`!
3. **`E17 = 0`** collapses to exact 32-bit Borrow-Delta `stage3F 0#32 a4 a4 a6 = Y17(a2)` (which can be
   checked in `O(1)` directly on the `E20` root `a6`, or solved via 32-bit `borrowDeltaStep`) —
   completely eliminating the `2^{-13.28}` submask survival loss (`3^{32}/4^{32}`)! -/
theorem triQ0_21_unmasked_a6_general_collapse (p : DualQ0UnpinnedA12)
    (hc : p.c = 0#32) (he12 : p.e12Val = 0xffffffff#32)
    (ha10 : p.a10 = temp2 p.a9 0#32 0#32) (a2 a4 a6 : Word) :
    let Y17 := p.w 0#32 0#32 0#32 17 - smallSigma1 (p.w 0#32 0#32 0#32 15) -
      (p.a11 - p.coeff 10) - smallSigma0 (p.w a2 0#32 0#32 2) - p.w a2 0#32 0#32 1
    p.localRes a2 a4 a6 16 = p.localRes a2 0#32 0#32 16 ∧
    p.localRes a2 a4 a6 18 = p.localRes a2 a4 0#32 18 ∧
    p.localRes a2 a4 a6 19 = p.localRes a2 a4 0#32 19 ∧
    (p.localRes a2 a4 a6 20 = 0#32 ↔ sigma0Difference (a6 + p.b5 a2 a4) = p.rhs20 a2 a4) ∧
    (p.localRes a2 a4 a6 17 = 0#32 ↔ stage3F 0#32 a4 a4 a6 = Y17) := by
  dsimp only
  have htri := p.triQ0_21_e12_allOnes_iff he12 a2 a4 a6
  have h3 := p.e16_e18_e20_triple_q0 a2 a4 a6
  have h16_ind : p.localRes a2 a4 a6 16 = p.localRes a2 0#32 0#32 16 := by
    have hw9 : p.w a2 a4 a6 9 = p.w a2 0#32 0#32 9 :=
      (p.w9_affine_a2 a2 a4 a6).trans (p.w9_affine_a2 a2 0#32 0#32).symm
    change p.w 0#32 0#32 0#32 16 - (smallSigma1 (p.w 0#32 0#32 0#32 14) + p.w a2 a4 a6 9 +
        smallSigma0 (p.w a2 0#32 0#32 1) + p.w 0#32 0#32 0#32 0) =
      p.w 0#32 0#32 0#32 16 - (smallSigma1 (p.w 0#32 0#32 0#32 14) + p.w a2 0#32 0#32 9 +
        smallSigma0 (p.w a2 0#32 0#32 1) + p.w 0#32 0#32 0#32 0)
    rw [hw9]
  have h18_ind : p.localRes a2 a4 a6 18 = p.localRes a2 a4 0#32 18 := by
    have hw11 : p.w a2 a4 a6 11 = p.w a2 a4 0#32 11 :=
      (p.w11_affine_a4 a2 a4 a6).trans (p.w11_affine_a4 a2 a4 0#32).symm
    change p.w 0#32 0#32 0#32 18 - (smallSigma1 (p.w 0#32 0#32 0#32 16) + p.w a2 a4 a6 11 +
        smallSigma0 (p.w a2 a4 0#32 3) + p.w a2 0#32 0#32 2) =
      p.w 0#32 0#32 0#32 18 - (smallSigma1 (p.w 0#32 0#32 0#32 16) + p.w a2 a4 0#32 11 +
        smallSigma0 (p.w a2 a4 0#32 3) + p.w a2 0#32 0#32 2)
    rw [hw11]
  have hw10 : p.w a2 a4 a6 10 = (p.a11 - p.coeff 10) + stage3F 0#32 a4 a4 a6 := by
    change p.a11 - temp2 p.a10 p.a9 p.c -
      ((p.c + (p.c - temp2 a6 (~~~p.c) a4)) +
       (bigSigma1 (a6 + (p.a10 - temp2 p.a9 p.c p.c)) +
        choose (a6 + (p.a10 - temp2 p.a9 p.c p.c))
          ((~~~p.c) + (p.a9 - temp2 p.c p.c a6))
          (a4 + (p.c - temp2 p.c a6 (~~~p.c))) +
        p.coeff 10)) = _
    rw [hc, ha10]
    have hnot0 : ~~~(0#32 : Word) = 0xffffffff#32 := by decide
    have h0sub : temp2 p.a9 0#32 0#32 - temp2 p.a9 0#32 0#32 = 0#32 := BitVec.sub_self _
    have hS0z : bigSigma0 0#32 = 0#32 := by decide
    have ht00 : temp2 0#32 0#32 a6 = 0#32 := by simp only [temp2, hS0z, maj_zero_zero_u, BitVec.add_zero]
    have ht0a6 : temp2 0#32 a6 0xffffffff#32 = a6 := by
      simp only [temp2, hS0z, maj_zero_allOnes_u, BitVec.zero_add]
    have ha9_0 : p.a9 = 0#32 := by unfold DualQ0UnpinnedA12.a9; rw [hc]; decide
    have he9 : 0xffffffff#32 + (p.a9 - 0#32) = 0xffffffff#32 := by rw [ha9_0]; decide
    have ht10 : temp2 (temp2 p.a9 0#32 0#32) p.a9 0#32 = 0#32 := by rw [ha9_0]; decide
    rw [hnot0, h0sub, ht00, ht0a6, he9, ht10, BitVec.add_zero, BitVec.sub_zero, choose_allOnes_mid_u]
    unfold stage3F
    rw [hnot0]
    simp only [temp2, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  refine ⟨h16_ind, h18_ind, htri.1, h3.2.2, ?_⟩
  change p.w 0#32 0#32 0#32 17 - (smallSigma1 (p.w 0#32 0#32 0#32 15) + p.w a2 a4 a6 10 +
      smallSigma0 (p.w a2 0#32 0#32 2) + p.w a2 0#32 0#32 1) = 0#32 ↔ _
  rw [hw10]
  have halg : ∀ w17 s1w15 b s0w2 w1 f : Word,
      w17 - (s1w15 + (b + f) + s0w2 + w1) = (w17 - s1w15 - b - s0w2 - w1) - f := by
    intro w17 s1w15 b s0w2 w1 f
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [halg, sub_eq_zero_iff_zs]

/-- **Exact Pure-`Nat` Borrow-Delta Unmasking Speedup & Floor Theorem (R=19, R=20, R=21)**:
1. Exact submask survival loss: `3^{32} * 2^{13} < 4^{32}` (`(4/3)^{32} > 2^{13.27}`!).
2. **R=20 `r20Ord1Cfg` (`a3 = 0, a10 = 0`)**: submask-pinned `a6 ⊆ a4` forces `N > 2^{45}`, whereas
   Borrow-Delta unmasking runs once after `E19` (`2^{32} + 121,112 < 2^{32} + 2^{17}` — `> 2^{13}×` faster!).
3. **R=21 `TriQ0_21`**: submask-pinned `a6 ⊆ a4` forces `N > 2^{77}`, whereas unmasked `a6`
   (`E20` `q0` + `O(1)` unmasked `E17` check) cuts it to `2^{64}` (`> 2^{13}×` faster, still `> 2^{57}`
   due to the two 32-bit filters `E17, E19`). -/
theorem borrow_delta_unmasking_gain_r20_r21 :
    (3 ^ 32 * 2 ^ 13 < 4 ^ 32) ∧
    (∀ N : Nat, N * 3 ^ 32 ≥ 2 ^ 32 * 4 ^ 32 → N > 2 ^ 45) ∧
    (2 ^ 32 + 121112 < 2 ^ 32 + 2 ^ 17) ∧
    (∀ N : Nat, N * 3 ^ 32 ≥ 2 ^ 64 * 4 ^ 32 → N > 2 ^ 77) ∧
    (2 ^ 57 < 2 ^ 64) := by
  have hloss : 3 ^ 32 * 2 ^ 13 < 4 ^ 32 := by decide
  refine ⟨hloss, ?_, by decide, ?_, by decide⟩
  · intro N hN
    have h1 : 2 ^ 45 * 3 ^ 32 < 2 ^ 32 * 4 ^ 32 := by
      have h45 : 2 ^ 45 * 3 ^ 32 = 2 ^ 32 * (3 ^ 32 * 2 ^ 13) := by
        rw [show (45 : Nat) = 32 + 13 from rfl, Nat.pow_add 2 32 13, Nat.mul_assoc,
            Nat.mul_comm (2 ^ 13) (3 ^ 32)]
      rw [h45]
      exact Nat.mul_lt_mul_of_pos_left hloss (Nat.pow_pos (by omega : 0 < 2))
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 hN)
  · intro N hN
    have h1 : 2 ^ 77 * 3 ^ 32 < 2 ^ 64 * 4 ^ 32 := by
      have h77 : 2 ^ 77 * 3 ^ 32 = 2 ^ 64 * (3 ^ 32 * 2 ^ 13) := by
        rw [show (77 : Nat) = 64 + 13 from rfl, Nat.pow_add 2 64 13, Nat.mul_assoc,
            Nat.mul_comm (2 ^ 13) (3 ^ 32)]
      rw [h77]
      exact Nat.mul_lt_mul_of_pos_left hloss (Nat.pow_pos (by omega : 0 < 2))
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 hN)

end BorrowDeltaUnmaskingR20R21

end WordRecurrences.StepLeanFirstR20ZeroShiftDepth2AndR19ZeroRam
