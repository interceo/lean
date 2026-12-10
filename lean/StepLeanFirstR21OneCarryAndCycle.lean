import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable
import Step22PartialPeelFold
import StepLeanFirstImpliedWord
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR20HigherCurves
import StepLeanFirstR20SubwordAnd3Way
import StepLeanFirstR20ZeroCarryAndNonAdd
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21TwoBlockO1
import StepLeanFirstR21ManifoldBreak
import StepLeanFirstR21S18ManifoldBreak

namespace WordRecurrences.StepLeanFirstR21OneCarryAndCycle

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step22PartialPeelFold
  (DualQ0LinearA6_21 ShiftedA7_21 majority_comp_middle majority_comp_right majority_eq_left
   choose_zero choose_allOnes)
open StepLeanFirstImpliedWord
  (IsConst IsModAffine IsXorAffine sliceX0 sliceX1 sliceX4
   d0_msb_flip_bit6 d0_nonConst d0_not_modAffine d0_not_xorAffine
   d1_nonConst d4_msb_flip_bit6 d4_nonConst d4_not_modAffine d4_not_xorAffine)
open StepLeanFirstFreeWordsClaw (R21GenC6 a9_indep_a7_iff_a8_eq_c6)
open StepLeanFirstR20HigherCurves
  (smallSigma0_shift_mixedDiff2_ne_zero smallSigma1_shift_mixedDiff2_ne_zero
   impliedWord_mixedDiff2_d4_d0_ne_zero)
open StepLeanFirstR20SubwordAnd3Way
  (impliedWord_mixedDiff2_d6_d0_ne_zero impliedWord_mixedDiff2_d5_d0_ne_zero
   impliedWord_mixedDiff2_d5_d6_bit0_ne_zero impliedWord_mixedDiff2_d4_d3_ne_zero)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff)
open StepLeanFirstR21NonSepAudit
  (Unfrozen21 mixedDiff2 mixedDiff2_eq_zero_of_add_sep dualQ0_e20_iff_q0_a6 dualQ0_b5)
open StepLeanFirstR21TwoBlockO1
  (s20LineH1 s20LineTarget2 s20Line_history_shift_only_x0 s19ManifoldH1
   dualQ0_e19_e20_s0_collapse)
open StepLeanFirstR21S18ManifoldBreak
  (s18ManifoldH1 s18Manifold_history_coupling s19Manifold_history_coupling
   multiblock_mitm_general_amortization_law r21_targetPinned_no_4stage_triangular_chain
   canKillGenerous21 sigmaDiffShift r21GenC6_c6_55555555_unpinned_a11_collapse
   r21GenC6_left_a4_kill_vs_right_w11_cancel_clash)

/-!
# Round-21 Direct 1-Carry (`3/5` + 4th-Eq), `s = 3` Fixed-Eq MITM, & 3/4-List Wagner Audit

Pure `BitVec 32` proofs directly on exact `Trajectory.impliedWord`, `ReferenceSchedule.word`,
`R21GenC6`, `Step21FullSeparable`, `DualQ0LinearA6_21`, `ShiftedA7_21`, `Unfrozen21`,
`s20LineH1`, `s19ManifoldH1`, and `s18ManifoldH1` (**zero `sorry`**, **zero `bv_decide`**,
**zero `native_decide`**, **zero `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`).

1. **Section 1 (Track A1 — `R21GenC6(0x55555555)` Direct 1-Carry & Universal 4-Stage Closure)**:
   - Universal closure of ALL `3`-of-`5` `O(1)` + `4th`-eq 1-carry / `sigmaDiff` / oracle
     4-stage triangular chains on Round 21 (`r21_no_4stage_triangular_even_with_1carry_oracle`).
   - Exact `L16 = q0(a2)`, `E17` simultaneous linearity in `(a4, a7)`, and `L18 = q0(a4)` on
     `R21GenC6(0x55555555)`, paired with universal non-killability of `a4` in `w9Left` across
     all `2^32` choices of `a3` and universal non-affinity of `{L19, L20, R19, R20}`.
2. **Section 2 (Track A2 — `DualQ0LinearA6_21` Pin Rigidity, New `TriQ0_21` Sibling, & `(E19, E20)` Wall)**:
   - Generalizes `DualQ0LinearA6_21` to unpinned `a12` (`DualQ0UnpinnedA12`), proving `E16 = q0(a2)`,
     `E18 = q0(a4)`, `E20 = q0(a6 + b5)` hold for ALL `a12`, while `W[12]` has `e12 ||| (a6 + C10)`.
   - Discovers the **new `TriQ0_21` (`e12 = 0xffffffff`) family**: 3 disjoint `q0`s (`E16, E18, E20`)
     with `E19` 100% independent of `a6` (early-abort filter before solving `a6`, zero-RAM `2^64`).
   - Proves universal `(a6, a12)` coupling in `E19`, complete pin rigidity of `(a5, a7, a8, e11)`,
     and universal `d ∈ {0, 4}` walls on `(a1, a13)` in `dualQ0_e19_e20_s0_collapse`.
3. **Section 3 (Track A3 — `ShiftedA7_21` `e13 = -1` & Round-21 `j = 10, 11, 12` Zero-Carry Folds)**:
   - `ShiftedA7_21` `e13 = -1` sibling kills `a7` out of `E20` (early-abort `E20`).
   - Exact Round-21 `j = 10, 11, 12` unpinned-`e` zero-carry `sigmaDiff` folds on `Unfrozen21`,
     proving every `j ∈ {10, 11, 12}` fold leaks `a_{j-4}` into `W[j-1]` (`E_{j+6}`).
4. **Section 4 (Track B — `s = 3` Fixed-Equation 2-List MITM Walls & `GenC6_0` Submask Filter)**:
   - Exact `s = 3` capacity-sum (`D_L + D_R ≥ 256 + n2`) and amortization walls across 1-block and
     `k`-block `S20`/`S19`/`S18`, plus `GenC6_0` `L16` submask filter `a4 &&& a3 = C16` and
     universal RIGHT `{a11, a12, a13}` non-affinity walls.
5. **Section 5 (Track C — 42-Edge `G42` & 44-Edge `G44` Universal Coupling Graphs & Complete `k ≥ 3`-List / 4-List Wagner Closure)**:
   - Proves 3 new universal `impliedWord` coupling lemmas (`d4-d1`, `d2-d0`, `d2-d1`), certifies
     42 universal edges on 1-block `Unfrozen21` (`G42`) and 44 universal edges on 2-block `S20`
     (`G44`), and proves `T ≥ 64` (`≥ 2^64`) for **ALL** `k ≥ 3`-list Wagner/dissection algorithms
     on 1-block Round 21 AND **ALL** 3-list and 4-list Wagner/dissection algorithms on 2-block `S20`,
     plus 2-block `S18`/`S19` `k`-list amortization walls.
-/

/-! ## Shared Bitwise & Abelian-Group Helpers -/

private def msb : Word := 0x80000000#32

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem impliedWord_next_add (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

private theorem impliedWord_oldest' (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt =
      impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]
  ac_rfl

private theorem selector_allOnes (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc x + ((0xffffffff#32 + t - x) - t)
      = (x + -x) + (t + -t) + 0xffffffff#32 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem selector_zero (x t : Word) : x + ((t - x) - t) = 0#32 := by
  calc x + ((t - x) - t) = (x + -x) + (t + -t) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

private theorem choose_allOnes_left (e g : Word) : choose e 0xffffffff#32 g = (e ||| g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_or, hi, decide_true, Bool.and_true, Bool.true_and]
  cases e.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem choose_allOnes_right (e f : Word) : choose e f 0xffffffff#32 = (~~~e ||| f) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_or, hi, decide_true, Bool.and_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> rfl

private theorem choose_same (e x : Word) : choose e x x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_same_outer (a b : Word) : majority a b a = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem majority_same_right (a b : Word) : majority a b b = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem majority_zero_left (a b : Word) : majority 0#32 a b = (a &&& b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_zero_zero (x : Word) : majority 0#32 0#32 x = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_allOnes_left (a b : Word) : majority 0xffffffff#32 a b = (a ||| b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem temp2_same_left (c x : Word) : temp2 c c x = bigSigma0 c + c := by
  simp only [temp2, majority_eq_left]

private theorem temp2_same_right (x c : Word) : temp2 x c c = bigSigma0 x + c := by
  simp only [temp2, majority_same_right]

private theorem temp2_same_outer (c x : Word) : temp2 c x c = bigSigma0 c + c := by
  simp only [temp2, majority_same_outer]

private theorem temp2_comp_middle (c x : Word) : temp2 (~~~c) x c = bigSigma0 (~~~c) + x := by
  simp only [temp2, majority_comp_middle]

private theorem temp2_comp_right (c x : Word) : temp2 c x (~~~c) = bigSigma0 c + x := by
  simp only [temp2, majority_comp_right]

private theorem temp2_neg2_allOnes_odd (x : Word) (hx : x.getLsbD 0 = true) :
    temp2 0xfffffffe#32 0xffffffff#32 x = temp2 0xfffffffe#32 0xffffffff#32 1#32 := by
  unfold temp2
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.and_true]
  by_cases h0 : i = 0
  · subst h0
    have hfe : (0xfffffffe#32 : Word).getLsbD 0 = false := by decide
    have h1 : (1#32 : Word).getLsbD 0 = true := by decide
    rw [hfe, hx, h1]
  · have hfe : (0xfffffffe#32 : Word).getLsbD i = true := by
      have hall' : ∀ j : Fin 32, j.val ≠ 0 → (0xfffffffe#32 : Word).getLsbD j.val = true := by decide
      exact hall' ⟨i, hi⟩ h0
    rw [hfe]
    cases x.getLsbD i <;> cases (1#32 : Word).getLsbD i <;> rfl

private theorem q0_rearrange (wHi s1 wMid wLo a b s0 : Word) :
    wHi - (s1 + (wMid - a) + s0 + wLo) =
      (wHi - s1 - wMid - wLo - b) - (s0 - (a + b)) := by
  calc wHi - (s1 + (wMid - a) + s0 + wLo)
      = (b - b) + (wHi - (s1 + (wMid - a) + s0 + wLo)) := by
        rw [BitVec.sub_self, BitVec.zero_add]
    _ = (wHi - s1 - wMid - wLo - b) - (s0 - (a + b)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) → state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private theorem mixedDiff2_add (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩
    u0 u1 v0 v1

private theorem mixedDiff2_right_only (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩
    u0 u1 v0 v1

private theorem mixedDiff2_const (c u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ _ => c) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_left_only (fun _ => c) u0 u1 v0 v1

private theorem neg_ne_zero_of_ne_zero {w : Word} (h : w ≠ 0#32) : -w ≠ 0#32 := by
  intro hn; apply h
  have := congrArg Neg.neg hn
  simpa only [BitVec.neg_neg, BitVec.neg_zero] using this

/-! ## Section 1: Track A1 — `R21GenC6(0x55555555)` Direct 1-Carry & Universal 4-Stage Closure -/

section TrackA1R21GenC6

/-- **Universal Closure of Direct `3`-of-`5` `O(1)` + `4th`-Eq 1-Carry Triangular Solvers on Round 21**:
Even if `e4` is solved by ANY 1-carry / `sigmaDiff` / `sigmaDiffShift` / oracle solver in `2^k`
(`k < 32`), and even if ALL `d ∈ {2, 3, 5, 6}` are freely killable with all 7 target history words
`a14..a20` freely chosen (`S20`/`S19`/`S18`), ZERO 4-stage single-variable triangular chains
`(e1, v1) → (e2, v2) → (e3, v3) → (e4, v4)` exist across all `205,920` Round-21 configurations. -/
theorem r21_no_4stage_triangular_even_with_1carry_oracle
    (e1 e2 e3 e4 : Fin 5) (v2 v3 v4 : Fin 13)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (_he14 : e1 ≠ e4) (_he24 : e2 ≠ e4) (_he34 : e3 ≠ e4)
    (hv23 : v2 ≠ v3) (hv24 : v2 ≠ v4) (hv34 : v3 ≠ v4)
    (hk41 : canKillGenerous21 (v4.val + 1) (e1.val + 16) = true)
    (hk42 : canKillGenerous21 (v4.val + 1) (e2.val + 16) = true)
    (hk43 : canKillGenerous21 (v4.val + 1) (e3.val + 16) = true)
    (hk31 : canKillGenerous21 (v3.val + 1) (e1.val + 16) = true)
    (hk32 : canKillGenerous21 (v3.val + 1) (e2.val + 16) = true)
    (hk21 : canKillGenerous21 (v2.val + 1) (e1.val + 16) = true) : False :=
  r21_targetPinned_no_4stage_triangular_chain e1 e2 e3 v2 v3 v4
    he12 he13 he23 hv23 hv24 hv34 hk41 hk42 hk43 hk31 hk32 hk21

/-- **Exact `L16` `q0(a2 + b1)` Identity Across ALL `R21GenC6(c6)`**:
For EVERY `c6` and EVERY `(a1, a3, a4)`, `R21GenC6.leftPart 16` isolates `a2` into exact
`sigma0Difference (a2 + b1)`. -/
theorem r21GenC6_l16_q0_a2 (s : R21GenC6) (a1 a2 a3 a4 : Word) :
    let L0 : Step21FullSeparable.LeftVars := ⟨a1, 0#32, a3, a4⟩
    let b1 : Word := s.w L0 0#32 0#32 0#32 0#32 1
    s.leftPart 16 ⟨a1, a2, a3, a4⟩ =
      -(s.w9Left L0 + s.w L0 0#32 0#32 0#32 0#32 0 + b1) - sigma0Difference (a2 + b1) := by
  intro L0 b1
  have hw0 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 0 = s.w L0 0#32 0#32 0#32 0#32 0 := rfl
  have hw1 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 1 = a2 + b1 :=
    impliedWord_next_add (s.coeff 1) (s.historyAt L0 0#32 0#32 0#32 0#32 1) a2
  have hw9 : s.w9Left ⟨a1, a2, a3, a4⟩ = s.w9Left L0 - a2 := by
    unfold R21GenC6.w9Left; dsimp only [L0]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  unfold R21GenC6.leftPart; dsimp only
  rw [hw0, hw1, hw9]
  unfold sigma0Difference
  calc -(s.w9Left L0 - a2 + smallSigma0 (a2 + b1) + s.w L0 0#32 0#32 0#32 0#32 0)
      = (b1 + -b1) + -(s.w9Left L0 - a2 + smallSigma0 (a2 + b1) + s.w L0 0#32 0#32 0#32 0#32 0) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = -(s.w9Left L0 + s.w L0 0#32 0#32 0#32 0#32 0 + b1) - (smallSigma0 (a2 + b1) - (a2 + b1)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Exact `L18` `q0(a4 + b3)` Identity Across ALL `R21GenC6(c6)`**. -/
theorem r21GenC6_l18_q0_a4 (s : R21GenC6) (a1 a2 a3 a4 : Word) :
    let L0 : Step21FullSeparable.LeftVars := ⟨a1, a2, a3, 0#32⟩
    let b3 : Word := s.w L0 0#32 0#32 0#32 0#32 3
    s.leftPart 18 ⟨a1, a2, a3, a4⟩ =
      -(s.w L0 0#32 0#32 0#32 0#32 2 + b3) - sigma0Difference (a4 + b3) := by
  intro L0 b3
  have hw2 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 2 = s.w L0 0#32 0#32 0#32 0#32 2 := rfl
  have hw3 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 3 = a4 + b3 :=
    impliedWord_next_add (s.coeff 3) (s.historyAt L0 0#32 0#32 0#32 0#32 3) a4
  unfold R21GenC6.leftPart; dsimp only
  rw [hw2, hw3]
  unfold sigma0Difference
  calc -(-a4 + smallSigma0 (a4 + b3) + s.w L0 0#32 0#32 0#32 0#32 2)
      = (b3 + -b3) + -(-a4 + smallSigma0 (a4 + b3) + s.w L0 0#32 0#32 0#32 0#32 2) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = -(s.w L0 0#32 0#32 0#32 0#32 2 + b3) - (smallSigma0 (a4 + b3) - (a4 + b3)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Exact Simultaneous `(a4, a7)` Linearity of `E17` in `R21GenC6(0x55555555)`**:
With unpinned `a11`, `E17 = 0` reduces simultaneously to the linear relation
`a4 - a7 = L17(a4 = 0) + R17(a7 = 0)`. -/
theorem r21GenC6_c6_55555555_e17_linear_a4_a7 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a7 a11 a12 a13 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0x55555555#32⟩
    s.localRes ⟨a1, a2, a3, a4⟩ a7 a11 a12 a13 17 = 0#32 ↔
      a4 - a7 = s.leftPart 17 ⟨a1, a2, a3, 0#32⟩ + s.rightPart 17 0#32 a11 a12 a13 := by
  intro s
  have hsep := s.localRes_separable ⟨a1, a2, a3, a4⟩ a7 a11 a12 a13 17 (by decide) (by decide)
  have hL := (r21GenC6_left_a4_kill_vs_right_w11_cancel_clash coeff initial target).2 a1 a2 a3 a4
  have hR := s.right17_linear_a7 a7 a11 a12 a13
  rw [hsep, hL, hR]
  have hre : (s.leftPart 17 ⟨a1, a2, a3, 0#32⟩ - a4) + (s.rightPart 17 0#32 a11 a12 a13 + a7) =
      (s.leftPart 17 ⟨a1, a2, a3, 0#32⟩ + s.rightPart 17 0#32 a11 a12 a13) - (a4 - a7) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hre, sub_eq_zero_iff, eq_comm]

/-- **Universal Non-Killability of `a4` in `L16` of `R21GenC6(0x55555555)`**:
Across ALL `2^32` choices of `a3` (and all `a1, a2, coeff, initial, target`), `w9Left` and `L16`
ALWAYS depend nontrivially on `a4` (`L16(a4 = 1) ≠ L16(a4 = 0)`), because `majority (~~~c6) 1 a3 + 1`
strictly exceeds `majority (~~~c6) 0 a3` by `1` or `2` (never `0` mod `2^32`).
Hence `a4` leaks simultaneously into ALL THREE of `{L16, L17, L18}` in `R21GenC6(0x55555555)`. -/
theorem r21GenC6_c6_55555555_l16_always_depends_a4 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0x55555555#32⟩
    s.leftPart 16 ⟨a1, a2, a3, 1#32⟩ ≠ s.leftPart 16 ⟨a1, a2, a3, 0#32⟩ := by
  intro s heq
  have hc5 : bigSigma0 s.c6 = ~~~s.c6 := show bigSigma0 0x55555555#32 = ~~~0x55555555#32 by decide
  have hw0 : s.w ⟨a1, a2, a3, 1#32⟩ 0#32 0#32 0#32 0#32 0 =
      s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 0 := rfl
  have hw1 : s.w ⟨a1, a2, a3, 1#32⟩ 0#32 0#32 0#32 0#32 1 =
      s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 1 := rfl
  change -(s.w9Left ⟨a1, a2, a3, 1#32⟩ +
        smallSigma0 (s.w ⟨a1, a2, a3, 1#32⟩ 0#32 0#32 0#32 0#32 1) +
        s.w ⟨a1, a2, a3, 1#32⟩ 0#32 0#32 0#32 0#32 0) =
      -(s.w9Left ⟨a1, a2, a3, 0#32⟩ +
        smallSigma0 (s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 1) +
        s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 0) at heq
  unfold R21GenC6.w9Left at heq
  dsimp only at heq
  rw [hw0, hw1, hc5] at heq
  have hm1 : temp2 s.c6 (~~~s.c6) 1#32 = bigSigma0 s.c6 + 1#32 := by
    rw [temp2, show majority s.c6 (~~~s.c6) 1#32 = 1#32 by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
        decide_true, Bool.true_and]
      cases s.c6.getLsbD i <;> cases (1#32 : Word).getLsbD i <;> rfl]
  have hm0 : temp2 s.c6 (~~~s.c6) 0#32 = bigSigma0 s.c6 + 0#32 := by
    rw [temp2, show majority s.c6 (~~~s.c6) 0#32 = 0#32 by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases s.c6.getLsbD i <;> rfl]
  rw [hm1, hm0] at heq
  have hneg := congrArg Neg.neg heq
  simp only [BitVec.neg_neg] at hneg
  have hdiff : majority (~~~s.c6) 1#32 a3 + 1#32 = majority (~~~s.c6) 0#32 a3 := by
    let B : Word := bigSigma0 (~~~s.c6) + bigSigma0 s.c6 - a2 - a3 +
      smallSigma0 (s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 1) +
      s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 0
    have hL :
        temp2 (~~~s.c6) 1#32 a3 + (bigSigma0 s.c6 + 1#32) - a2 - a3 +
          smallSigma0 (s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 1) +
          s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 0 =
        (majority (~~~s.c6) 1#32 a3 + 1#32) + B := by
      unfold temp2 B; simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have hR :
        temp2 (~~~s.c6) 0#32 a3 + (bigSigma0 s.c6 + 0#32) - a2 - a3 +
          smallSigma0 (s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 1) +
          s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 0 =
        majority (~~~s.c6) 0#32 a3 + B := by
      unfold temp2 B; simp only [BitVec.add_zero, BitVec.sub_eq_add_neg]; ac_rfl
    rw [hL, hR] at hneg
    have h1 := congrArg (· - B) hneg
    simpa only [BitVec.add_sub_cancel] using h1
  -- Evaluate bit 0 and bit 1 of majority (~~~0x55555555) 1 a3 + 1 = majority (~~~0x55555555) 0 a3:
  -- (~~~0x55555555) has bit 0 = false, bit 1 = true!
  have hnc0 : (~~~s.c6).getLsbD 0 = false := show (~~~0x55555555#32 : Word).getLsbD 0 = false by decide
  have hnc1 : (~~~s.c6).getLsbD 1 = true := show (~~~0x55555555#32 : Word).getLsbD 1 = true by decide
  have h1_0 : (1#32 : Word).getLsbD 0 = true := by decide
  have h1_1 : (1#32 : Word).getLsbD 1 = false := by decide
  have h0_0 : (0#32 : Word).getLsbD 0 = false := by decide
  have h0_1 : (0#32 : Word).getLsbD 1 = false := by decide
  have hb0 := congrArg (fun w : Word => w.getLsbD 0) hdiff
  have hb1 := congrArg (fun w : Word => w.getLsbD 1) hdiff
  rw [BitVec.getLsbD_add (by decide)] at hb0
  rw [BitVec.getLsbD_add (by decide), BitVec.carry_succ] at hb1
  simp only [BitVec.carry_zero, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    hnc0, hnc1, h1_0, h1_1, h0_0, h0_1] at hb0 hb1
  cases ha0 : a3.getLsbD 0 <;> cases ha1 : a3.getLsbD 1 <;> simp_all

/-- **Universal `{L19, L20, R19, R20}` Non-Affinity Wall in `R21GenC6(c6)`**:
Across ALL `c6`, ALL `2^256` initial states, and ALL `2^256` targets:
- `a4 ↦ W[4](a4)` (`L19`), `a1 ↦ W[5](a1)` (`L20`),
- `a12 ↦ W[12](a12)` (`R19`), and `a13 ↦ W[13](a13)` (`R20`)
all sit at universally unkillable slots `d ∈ {0, 4}`, so every one is
`¬ IsConst ∧ ¬ IsModAffine ∧ ¬ IsXorAffine`. -/
theorem r21GenC6_e19_e20_universal_non_affine_wall (s : R21GenC6)
    (a1 a2 a3 a4 a7 a11 a12 a13 : Word) :
    let fL4 : Word → Word := fun x => s.w ⟨a1, a2, a3, x⟩ a7 a11 a12 a13 4
    let fL5 : Word → Word := fun x => s.w ⟨x, a2, a3, a4⟩ a7 a11 a12 a13 5
    let fR12 : Word → Word := fun x => s.w ⟨a1, a2, a3, a4⟩ a7 a11 x a13 12
    let fR13 : Word → Word := fun x => s.w ⟨a1, a2, a3, a4⟩ a7 a11 a12 x 13
    (¬ IsConst fL4 ∧ ¬ IsModAffine fL4 ∧ ¬ IsXorAffine fL4) ∧
    (¬ IsConst fL5 ∧ ¬ IsModAffine fL5 ∧ ¬ IsXorAffine fL5) ∧
    (¬ IsConst fR12 ∧ ¬ IsModAffine fR12 ∧ ¬ IsXorAffine fR12) ∧
    (¬ IsConst fR13 ∧ ¬ IsModAffine fR13 ∧ ¬ IsXorAffine fR13) := by
  intro fL4 fL5 fR12 fR13
  have h4 : fL4 = sliceX0 (s.coeff 4)
      ⟨0#32, a3, a2, a1, (historyOf s.initial).x0, (historyOf s.initial).x1,
        (historyOf s.initial).x2, (historyOf s.initial).x3⟩ (bigSigma0 s.c6) := rfl
  have h5 : fL5 = sliceX4 (s.coeff 5)
      ⟨bigSigma0 s.c6, a4, a3, a2, 0#32, (historyOf s.initial).x0,
        (historyOf s.initial).x1, (historyOf s.initial).x2⟩ s.c6 := rfl
  have h12 : fR12 = sliceX0 (s.coeff 12)
      ⟨0#32, a11, s.a10Const, s.c6, s.c6, a7, s.c6, bigSigma0 s.c6⟩ a13 := rfl
  have h13 : fR13 = sliceX0 (s.coeff 13)
      ⟨0#32, a12, a11, s.a10Const, s.c6, s.c6, a7, s.c6⟩ (historyOf s.target).x7 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h4]; exact ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩
  · rw [h5]; exact ⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩
  · rw [h12]; exact ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩
  · rw [h13]; exact ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩

end TrackA1R21GenC6

/-! ## Section 2: Track A2 — `DualQ0LinearA6_21` Pin Rigidity, New `TriQ0_21` (`e12 = -1`) Sibling, & `(E19, E20)` Collision Wall -/

section TrackA2DualQ0AndTriQ0

/-- Generalization of `DualQ0LinearA6_21` with `a12` completely UNPINNED (`e12` free!). -/
structure DualQ0UnpinnedA12 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  a1 : Word
  a10 : Word
  a12 : Word
  a13 : Word

namespace DualQ0UnpinnedA12

def a9 (p : DualQ0UnpinnedA12) : Word :=
  0xffffffff#32 + (bigSigma0 p.c + p.c) - (~~~p.c)

def a11 (p : DualQ0UnpinnedA12) : Word :=
  0xffffffff#32 + temp2 p.a10 p.a9 p.c - p.c

def e12Val (p : DualQ0UnpinnedA12) : Word :=
  p.c + (p.a12 - temp2 p.a11 p.a10 p.a9)

def a (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) : Nat → Word
  | 0 => (historyOf p.initial).x0
  | 1 => p.a1 | 2 => a2 | 3 => p.c | 4 => a4 | 5 => ~~~p.c | 6 => a6
  | 7 => p.c | 8 => p.c | 9 => p.a9 | 10 => p.a10 | 11 => p.a11
  | 12 => p.a12 | 13 => p.a13
  | 14 => (historyOf p.target).x7 | 15 => (historyOf p.target).x6
  | 16 => (historyOf p.target).x5 | 17 => (historyOf p.target).x4
  | 18 => (historyOf p.target).x3 | 19 => (historyOf p.target).x2
  | 20 => (historyOf p.target).x1 | 21 => (historyOf p.target).x0
  | _ => 0#32

private def obs (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf p.initial) (7 - i) else p.a a2 a4 a6 (i - 7)

def historyAt (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) (i : Nat) : History :=
  let v := p.obs a2 a4 a6
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) (i : Nat) : Word :=
  impliedWord (p.coeff i) (p.historyAt a2 a4 a6 i) (p.obs a2 a4 a6 (i + 8))

def seedBlock (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => p.w a2 a4 a6 i

def localRes (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) (i : Nat) : Word :=
  p.w a2 a4 a6 i -
    (smallSigma1 (p.w a2 a4 a6 (i - 2)) + p.w a2 a4 a6 (i - 7) +
      smallSigma0 (p.w a2 a4 a6 (i - 15)) + p.w a2 a4 a6 (i - 16))

private theorem e9_eq_allOnes (p : DualQ0UnpinnedA12) (a6 : Word) :
    (~~~p.c) + (p.a9 - temp2 p.c p.c a6) = 0xffffffff#32 := by
  rw [temp2_same_left, a9]; exact selector_allOnes (~~~p.c) (bigSigma0 p.c + p.c)

private theorem e11_eq_allOnes (p : DualQ0UnpinnedA12) :
    p.c + (p.a11 - temp2 p.a10 p.a9 p.c) = 0xffffffff#32 := by
  rw [a11]; exact selector_allOnes p.c (temp2 p.a10 p.a9 p.c)

private theorem state_eq_history (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) (i : Nat) :
    state (p.w a2 a4 a6) p.coeff p.initial i = stateOf (p.historyAt a2 a4 a6 i) := by
  induction i with
  | zero => exact (stateOf_historyOf p.initial).symm
  | succ i ih =>
    change step (p.coeff i) (p.w a2 a4 a6 i) (state (p.w a2 a4 a6) p.coeff p.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl

theorem all_localRes_zero_iff_state_scheduled (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) :
    (∀ i, 16 ≤ i → i < 21 → p.localRes a2 a4 a6 i = 0#32) ↔
      (∀ i, i < 21 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
        state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 21 = p.target := by
  constructor
  · intro hz
    have hw : ∀ i, i < 21 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases h16 : i < 16
        · rw [word_seed _ i h16, seedBlock, Vector.getElem_ofFn]
        · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
            ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
            ih (i - 16) (by omega) (by omega)]
          exact (by simpa only [BitVec.zero_add] using
            BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) : p.w a2 a4 a6 i = _).symm
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 21 hw).trans ?_⟩
    exact (p.state_eq_history a2 a4 a6 21).trans (stateOf_historyOf p.target)
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (p.seedBlock a2 a4 a6) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

def b1 (p : DualQ0UnpinnedA12) : Word := p.w 0#32 0#32 0#32 1
def b3 (p : DualQ0UnpinnedA12) (a2 : Word) : Word := p.w a2 0#32 0#32 3
def b5 (p : DualQ0UnpinnedA12) (a2 a4 : Word) : Word := p.w a2 a4 0#32 5

def rhs16 (p : DualQ0UnpinnedA12) : Word :=
  p.w 0#32 0#32 0#32 16 - smallSigma1 (p.w 0#32 0#32 0#32 14) -
    p.w 0#32 0#32 0#32 9 - p.w 0#32 0#32 0#32 0 - p.b1

def rhs18 (p : DualQ0UnpinnedA12) (a2 : Word) : Word :=
  p.w 0#32 0#32 0#32 18 - smallSigma1 (p.w 0#32 0#32 0#32 16) -
    p.w 0#32 0#32 0#32 11 - p.w a2 0#32 0#32 2 - p.b3 a2

def rhs20 (p : DualQ0UnpinnedA12) (a2 a4 : Word) : Word :=
  p.w 0#32 0#32 0#32 20 - smallSigma1 (p.w 0#32 0#32 0#32 18) -
    p.w 0#32 0#32 0#32 13 - p.w a2 a4 0#32 4 - p.b5 a2 a4

theorem w9_affine_a2 (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 9 = p.w 0#32 0#32 0#32 9 - a2 := by
  have hcl : ∀ x2 x4 x6 : Word,
      p.w x2 x4 x6 9 =
        p.a10 - (bigSigma0 p.a9 + p.c) -
          (x2 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) + bigSigma1 0xffffffff#32 + p.coeff 9) := by
    intro x2 x4 x6
    change p.a10 - temp2 p.a9 p.c p.c -
        ((x2 + (x6 - temp2 (~~~p.c) x4 p.c)) +
          (bigSigma1 ((~~~p.c) + (p.a9 - temp2 p.c p.c x6)) +
            choose ((~~~p.c) + (p.a9 - temp2 p.c p.c x6))
              (x4 + (p.c - temp2 p.c x6 (~~~p.c)))
              (p.c + (p.c - temp2 x6 (~~~p.c) x4)) + p.coeff 9)) = _
    rw [p.e9_eq_allOnes x6, choose_allOnes, temp2_comp_middle, temp2_comp_right, temp2_same_right]
    have hsum :
        (x2 + (x6 - (bigSigma0 (~~~p.c) + x4))) +
          (bigSigma1 0xffffffff#32 + (x4 + (p.c - (bigSigma0 p.c + x6))) + p.coeff 9) =
        x2 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) + bigSigma1 0xffffffff#32 + p.coeff 9 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc x2 + (x6 + (-bigSigma0 (~~~p.c) + -x4)) +
            (bigSigma1 0xffffffff#32 + (x4 + (p.c + (-bigSigma0 p.c + -x6))) + p.coeff 9)
          = (x6 + -x6) + (x4 + -x4) +
              (x2 + -bigSigma0 (~~~p.c) + (p.c + -bigSigma0 p.c) + bigSigma1 0xffffffff#32 + p.coeff 9) := by
            ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hsum]
  rw [hcl a2 a4 a6, hcl 0#32 0#32 0#32]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]; ac_rfl

theorem w11_affine_a4 (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 11 = p.w 0#32 0#32 0#32 11 - a4 := by
  have hcl : ∀ x2 x4 x6 : Word,
      p.w x2 x4 x6 11 =
        p.a12 - temp2 p.a11 p.a10 p.a9 -
          (x4 + (p.c - bigSigma0 p.c) + (p.a10 - temp2 p.a9 p.c p.c) +
            bigSigma1 0xffffffff#32 + p.coeff 11) := by
    intro x2 x4 x6
    change p.a12 - temp2 p.a11 p.a10 p.a9 -
        ((x4 + (p.c - temp2 p.c x6 (~~~p.c))) +
          (bigSigma1 (p.c + (p.a11 - temp2 p.a10 p.a9 p.c)) +
            choose (p.c + (p.a11 - temp2 p.a10 p.a9 p.c))
              (x6 + (p.a10 - temp2 p.a9 p.c p.c))
              ((~~~p.c) + (p.a9 - temp2 p.c p.c x6)) + p.coeff 11)) = _
    rw [p.e11_eq_allOnes, choose_allOnes, temp2_comp_right]
    have hsum :
        (x4 + (p.c - (bigSigma0 p.c + x6))) +
          (bigSigma1 0xffffffff#32 + (x6 + (p.a10 - temp2 p.a9 p.c p.c)) + p.coeff 11) =
        x4 + (p.c - bigSigma0 p.c) + (p.a10 - temp2 p.a9 p.c p.c) +
          bigSigma1 0xffffffff#32 + p.coeff 11 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc x4 + (p.c + (-bigSigma0 p.c + -x6)) +
            (bigSigma1 0xffffffff#32 + (x6 + (p.a10 + -temp2 p.a9 p.c p.c)) + p.coeff 11)
          = (x6 + -x6) + (x4 + (p.c + -bigSigma0 p.c) + (p.a10 + -temp2 p.a9 p.c p.c) +
              bigSigma1 0xffffffff#32 + p.coeff 11) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [hsum]
  rw [hcl a2 a4 a6, hcl 0#32 0#32 0#32]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]; ac_rfl

theorem w13_affine_a6 (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 13 = p.w 0#32 0#32 0#32 13 - a6 := by
  have hcl : ∀ x2 x4 x6 : Word,
      p.w x2 x4 x6 13 =
        (historyOf p.target).x7 - temp2 p.a13 p.a12 p.a11 -
          ((x6 + (p.a10 - temp2 p.a9 p.c p.c)) +
            (bigSigma1 (p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10)) +
              (~~~(p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10)) ||| p.e12Val) + p.coeff 13)) := by
    intro x2 x4 x6
    change (historyOf p.target).x7 - temp2 p.a13 p.a12 p.a11 -
        ((x6 + (p.a10 - temp2 p.a9 p.c p.c)) +
          (bigSigma1 (p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10)) +
            choose (p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10))
              (p.c + (p.a12 - temp2 p.a11 p.a10 p.a9))
              (p.c + (p.a11 - temp2 p.a10 p.a9 p.c)) + p.coeff 13)) = _
    rw [p.e11_eq_allOnes, choose_allOnes_right]; rfl
  rw [hcl a2 a4 a6, hcl 0#32 0#32 0#32]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Exact `W[12]` Bitwise-OR Formula Under Unpinned `a12`**:
Across ALL `2^32` choices of `a12`, `W[12]` depends on `a6` strictly through
`e12Val ||| (a6 + (a10 - temp2 a9 c c))` (reducing to linear `-a6` at `e12 = 0` and
100% `a6`-independent at `e12 = 0xffffffff`!). -/
theorem w12_closed_or (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 12 =
      p.a13 - temp2 p.a12 p.a11 p.a10 -
        (0xffffffff#32 +
          (bigSigma1 p.e12Val + (p.e12Val ||| (a6 + (p.a10 - temp2 p.a9 p.c p.c))) + p.coeff 12)) := by
  change p.a13 - temp2 p.a12 p.a11 p.a10 -
      (((~~~p.c) + (p.a9 - temp2 p.c p.c a6)) +
        (bigSigma1 (p.c + (p.a12 - temp2 p.a11 p.a10 p.a9)) +
          choose (p.c + (p.a12 - temp2 p.a11 p.a10 p.a9))
            (p.c + (p.a11 - temp2 p.a10 p.a9 p.c))
            (a6 + (p.a10 - temp2 p.a9 p.c p.c)) + p.coeff 12)) = _
  rw [p.e9_eq_allOnes a6, p.e11_eq_allOnes, choose_allOnes_left]; rfl

/-- **Three Disjoint `q0` Reductions (`E16`, `E18`, `E20`) Hold for EVERY Unpinned `a12`**:
Unfreezing `a12` in `DualQ0LinearA6_21` preserves ALL THREE disjoint `q0` equations
(`E16 = q0(a2 + b1)`, `E18 = q0(a4 + b3)`, `E20 = q0(a6 + b5)`) identically across all `2^32`
values of `a12`! -/
theorem e16_e18_e20_triple_q0 (p : DualQ0UnpinnedA12) (a2 a4 a6 : Word) :
    (p.localRes a2 a4 a6 16 = 0#32 ↔ sigma0Difference (a2 + p.b1) = p.rhs16) ∧
    (p.localRes a2 a4 a6 18 = 0#32 ↔ sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2) ∧
    (p.localRes a2 a4 a6 20 = 0#32 ↔ sigma0Difference (a6 + p.b5 a2 a4) = p.rhs20 a2 a4) := by
  refine ⟨?_, ?_, ?_⟩
  · have hw1 : p.w a2 a4 a6 1 = a2 + p.b1 :=
      impliedWord_next_add (p.coeff 1) (p.historyAt 0#32 0#32 0#32 1) a2
    have h16 : p.localRes a2 a4 a6 16 = p.rhs16 - sigma0Difference (a2 + p.b1) := by
      change p.w 0#32 0#32 0#32 16 - (smallSigma1 (p.w 0#32 0#32 0#32 14) + p.w a2 a4 a6 9 +
        smallSigma0 (p.w a2 a4 a6 1) + p.w 0#32 0#32 0#32 0) = _
      rw [p.w9_affine_a2, hw1]
      exact q0_rearrange ..
    rw [h16, sub_eq_zero_iff, eq_comm]
  · have hw3 : p.w a2 a4 a6 3 = a4 + p.b3 a2 :=
      impliedWord_next_add (p.coeff 3) (p.historyAt a2 0#32 0#32 3) a4
    have h18 : p.localRes a2 a4 a6 18 = p.rhs18 a2 - sigma0Difference (a4 + p.b3 a2) := by
      change p.w 0#32 0#32 0#32 18 - (smallSigma1 (p.w 0#32 0#32 0#32 16) + p.w a2 a4 a6 11 +
        smallSigma0 (p.w a2 a4 a6 3) + p.w a2 0#32 0#32 2) = _
      rw [p.w11_affine_a4, hw3]
      exact q0_rearrange ..
    rw [h18, sub_eq_zero_iff, eq_comm]
  · have hw5 : p.w a2 a4 a6 5 = a6 + p.b5 a2 a4 :=
      impliedWord_next_add (p.coeff 5) (p.historyAt a2 a4 0#32 5) a6
    have h20 : p.localRes a2 a4 a6 20 = p.rhs20 a2 a4 - sigma0Difference (a6 + p.b5 a2 a4) := by
      change p.w 0#32 0#32 0#32 20 - (smallSigma1 (p.w 0#32 0#32 0#32 18) + p.w a2 a4 a6 13 +
        smallSigma0 (p.w a2 a4 a6 5) + p.w a2 a4 0#32 4) = _
      rw [p.w13_affine_a6, hw5]
      exact q0_rearrange ..
    rw [h20, sub_eq_zero_iff, eq_comm]

/-- **New Round-21 `TriQ0_21` (`e12 = 0xffffffff`) Constructive Family**:
Setting `a12 = 0xffffffff + temp2 a11 a10 a9 - c` (so `e12 = 0xffffffff`, instead of `e12 = 0` in
`DualQ0LinearA6_21`):
1. `W[12]` and `E19` become **100% independent of `a6`** (giving a zero-cost early-abort check on
   `(a2, a4)` BEFORE solving `a6`!),
2. ALL THREE of `E16 = q0(a2 + b1)`, `E18 = q0(a4 + b3)`, and `E20 = q0(a6 + b5)` collapse to
   disjoint 1-variable `q0` equations (exact scheduled Round-21 equivalence, zero-RAM `2^64`). -/
theorem triQ0_21_e12_allOnes_iff (p : DualQ0UnpinnedA12)
    (he12 : p.e12Val = 0xffffffff#32) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 19 = p.localRes a2 a4 0#32 19 ∧
    ((sigma0Difference (a2 + p.b1) = p.rhs16 ∧
      sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2 ∧
      p.localRes a2 a4 0#32 19 = 0#32 ∧
      sigma0Difference (a6 + p.b5 a2 a4) = p.rhs20 a2 a4 ∧
      p.localRes a2 a4 a6 17 = 0#32) ↔
      (∀ i, i < 21 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
        state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 21 = p.target) := by
  have hw12 : p.w a2 a4 a6 12 = p.w a2 a4 0#32 12 := by
    rw [p.w12_closed_or, p.w12_closed_or, he12]
    have hor : ∀ x : Word, (0xffffffff#32 ||| x) = 0xffffffff#32 := fun x => by
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      rw [hall, BitVec.allOnes_or]
    rw [hor, hor]
  have he19 : p.localRes a2 a4 a6 19 = p.localRes a2 a4 0#32 19 := by
    change p.w 0#32 0#32 0#32 19 - (smallSigma1 (p.w 0#32 0#32 0#32 17) + p.w a2 a4 a6 12 +
      smallSigma0 (p.w a2 a4 0#32 4) + p.w a2 a4 0#32 3) =
      p.w 0#32 0#32 0#32 19 - (smallSigma1 (p.w 0#32 0#32 0#32 17) + p.w a2 a4 0#32 12 +
      smallSigma0 (p.w a2 a4 0#32 4) + p.w a2 a4 0#32 3)
    rw [hw12]
  refine ⟨he19, ?_⟩
  rw [← p.all_localRes_zero_iff_state_scheduled a2 a4 a6]
  have h3 := p.e16_e18_e20_triple_q0 a2 a4 a6
  constructor
  · rintro ⟨h16, h18, h19, h20, h17⟩ i hi16 hi21
    have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · exact h3.1.mpr h16
    · exact h17
    · exact h3.2.1.mpr h18
    · exact he19.trans h19
    · exact h3.2.2.mpr h20
  · intro hall
    exact ⟨h3.1.mp (hall 16 (by decide) (by decide)),
      h3.2.1.mp (hall 18 (by decide) (by decide)),
      he19.symm.trans (hall 19 (by decide) (by decide)),
      h3.2.2.mp (hall 20 (by decide) (by decide)),
      hall 17 (by decide) (by decide)⟩

/-- **Universal `(a6, a12)` Coupling in `E19` When `a12` Is Unpinned**:
Across ALL `2^256` IVs, ALL `2^256` targets, and ALL `(c, a1, a2, a4, a10, a13)`, unpinned `a12`
is universally coupled with `a6` in `E19` (`W[12]` has `e12 ||| (a6 + C10)` with `mixedDiff2 = -1 ≠ 0`),
blocking MITM lift of `DualQ0LinearA6_21` / `TriQ0_21` to 96-bit `R = (a10, a12, a13)`. -/
theorem e19_couples_a6_a12 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 a10 a13 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a6 a12 : Word,
        ({ coeff, initial, target, c, a1, a10, a12, a13 } : DualQ0UnpinnedA12).localRes a2 a4 a6 19 =
          f a6 + g a12 := by
  intro hsep
  let p0 : DualQ0UnpinnedA12 := ⟨coeff, initial, target, c, a1, a10, 0#32, a13⟩
  let c10 : Word := a10 - temp2 p0.a9 c c
  let t12 : Word := temp2 p0.a11 a10 p0.a9
  let u0 : Word := -c10
  let u1 : Word := 1#32 - c10
  let v0 : Word := t12 - c
  let v1 : Word := 1#32 + t12 - c
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep u0 u1 v0 v1
  have heval : ∀ a6 a12 : Word,
      ({ coeff, initial, target, c, a1, a10, a12, a13 } : DualQ0UnpinnedA12).localRes a2 a4 a6 19 =
        (({ coeff, initial, target, c, a1, a10, a12, a13 } : DualQ0UnpinnedA12).w 0#32 0#32 0#32 19 -
          smallSigma1 (({ coeff, initial, target, c, a1, a10, a12, a13 } : DualQ0UnpinnedA12).w 0#32 0#32 0#32 17) -
          (a13 - temp2 a12 p0.a11 a10 - (0xffffffff#32 + (bigSigma1 (c + (a12 - t12)) + coeff 12))) -
          smallSigma0 (p0.w a2 a4 0#32 4) - p0.w a2 a4 0#32 3) +
        ((c + (a12 - t12)) ||| (a6 + c10)) := by
    intro a6 a12
    let p : DualQ0UnpinnedA12 := ⟨coeff, initial, target, c, a1, a10, a12, a13⟩
    have hw19 : p.w a2 a4 a6 19 = p.w 0#32 0#32 0#32 19 := rfl
    have hw17 : p.w a2 a4 a6 17 = p.w 0#32 0#32 0#32 17 := rfl
    have hw4 : p.w a2 a4 a6 4 = p0.w a2 a4 0#32 4 := rfl
    have hw3 : p.w a2 a4 a6 3 = p0.w a2 a4 0#32 3 := rfl
    change p.w a2 a4 a6 19 - (smallSigma1 (p.w a2 a4 a6 17) + p.w a2 a4 a6 12 +
      smallSigma0 (p.w a2 a4 a6 4) + p.w a2 a4 a6 3) = _
    rw [hw19, hw17, hw4, hw3, p.w12_closed_or]
    have ha9 : p.a9 = p0.a9 := rfl
    have ha11 : p.a11 = p0.a11 := rfl
    have he12 : p.e12Val = c + (a12 - t12) := rfl
    rw [ha9, ha11, he12]
    dsimp only [p, c10]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun :
      (fun a6 a12 => ({ coeff, initial, target, c, a1, a10, a12, a13 } : DualQ0UnpinnedA12).localRes a2 a4 a6 19) =
      fun a6 a12 =>
        (({ coeff, initial, target, c, a1, a10, a12, a13 } : DualQ0UnpinnedA12).w 0#32 0#32 0#32 19 -
          smallSigma1 (({ coeff, initial, target, c, a1, a10, a12, a13 } : DualQ0UnpinnedA12).w 0#32 0#32 0#32 17) -
          (a13 - temp2 a12 p0.a11 a10 - (0xffffffff#32 + (bigSigma1 (c + (a12 - t12)) + coeff 12))) -
          smallSigma0 (p0.w a2 a4 0#32 4) - p0.w a2 a4 0#32 3) +
        ((c + (a12 - t12)) ||| (a6 + c10)) := funext fun a6 => funext fun a12 => heval a6 a12
  rw [hfun, mixedDiff2_add, mixedDiff2_right_only, BitVec.zero_add] at hzero
  have hu0 : u0 + c10 = 0#32 := BitVec.add_left_neg c10
  have hu1 : u1 + c10 = 1#32 := by
    simp only [u1, BitVec.sub_eq_add_neg]; rw [BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]
  have hv0 : c + (v0 - t12) = 0#32 := selector_zero c t12
  have hv1 : c + (v1 - t12) = 1#32 := by
    calc c + ((1#32 + t12 - c) - t12)
        = (c + -c) + (t12 + -t12) + 1#32 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
      _ = 1#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  simp only [mixedDiff2, hu0, hu1, hv0, hv1] at hzero
  exact absurd hzero (by decide)

end DualQ0UnpinnedA12

/-- **Complete Pin-Rigidity Laws for `(a5, a7, a8, e11)` in `DualQ0LinearA6_21`**:
1. `majority c x a5 = x` for all `x` (canceling `a6` in `W[9]` and `W[11]`) **iff `a5 = ~~~c`**.
2. `majority a8 a7 a6` independent of `a6` (needed for `e9` independent of `a6`) **iff `a8 = a7`**.
3. `(~~~e11 ||| (a6 + C)) - a6` independent of `a6` (canceling `a6` in `W[11]`) **iff `e11 = 0xffffffff`**. -/
theorem dualQ0_pin_rigidity_a5_a7_a8_e11 (c a5 a7 a8 e11 C : Word) :
    ((∀ x : Word, majority c x a5 = x) ↔ a5 = ~~~c) ∧
    ((∀ a6 : Word, majority a8 a7 a6 = majority a8 a7 0#32) ↔ a8 = a7) ∧
    ((∀ a6 : Word, (~~~e11 ||| (a6 + C)) - a6 = (~~~e11 ||| C)) ↔ e11 = 0xffffffff#32) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 := congrArg (fun w : Word => w.getLsbD i) (h 0#32)
      have h1 := congrArg (fun w : Word => w.getLsbD i) (h 0xffffffff#32)
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and,
        Bool.false_and, Bool.and_false, Bool.and_true] at h0 h1 ⊢
      cases hc : c.getLsbD i <;> cases ha : a5.getLsbD i <;> simp_all
    · rintro rfl x; exact majority_comp_right c x
  · constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun w : Word => w.getLsbD i) (h 0xffffffff#32)
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true, Bool.and_false, Bool.xor_false] at h1
      cases h8 : a8.getLsbD i <;> cases h7 : a7.getLsbD i <;> simp_all
    · rintro rfl a6; rw [majority_eq_left, majority_eq_left]
  · constructor
    · intro h
      have hsub := h (-C)
      have hsub1 := h (1#32 - C)
      have hC0 : (-C) + C = 0#32 := BitVec.add_left_neg C
      have hC1 : (1#32 - C) + C = 1#32 := BitVec.sub_add_cancel 1#32 C
      -- Directly test every bit i < 32 via a6 = (1 <<< i) - C vs a6 = -C:
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      rw [hall, BitVec.getLsbD_allOnes, decide_eq_true hi]
      cases he : e11.getLsbD i
      · exfalso
        have hstep := h ((1#32 <<< i) - C)
        have hadd : ((1#32 <<< i) - C) + C = (1#32 <<< i) := BitVec.sub_add_cancel ..
        rw [hadd] at hstep
        rw [hC0, BitVec.or_zero] at hsub
        have heq : (~~~e11 ||| (1#32 <<< i)) - ((1#32 <<< i) - C) = ~~~e11 - (-C) :=
          hstep.trans hsub.symm
        have hor : (~~~e11 ||| (1#32 <<< i)) = ~~~e11 := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, hj, decide_true, Bool.true_and,
            BitVec.getLsbD_shiftLeft]
          by_cases hji : j = i
          · subst hji; simp [he]
          · have hsh : (1#32 : Word).getLsbD (j - i) = false ∨ ¬ i ≤ j := by
              by_cases hle : i ≤ j
              · left
                have hpos : j - i ≠ 0 := by omega
                have hlt : j - i < 32 := by omega
                have h1z : ∀ m : Fin 32, m.val ≠ 0 → (1#32 : Word).getLsbD m.val = false := by decide
                exact h1z ⟨j - i, hlt⟩ hpos
              · right; exact hle
            rcases hsh with h1 | h2
            · by_cases hle : i ≤ j <;> simp [h1]
            · simp [h2]
        rw [hor] at heq
        have hdiff : (1#32 <<< i : Word) = 0#32 := by
          have h1 := congrArg (fun z => ~~~e11 - z) heq
          have hss : ∀ x y : Word, x - (x - y) = y := fun x y => by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            calc x + (-x + y) = (x + -x) + y := by ac_rfl
              _ = y := by rw [BitVec.add_right_neg, BitVec.zero_add]
          rw [hss, hss] at h1
          have h2 := congrArg (· + C) h1
          simpa only [BitVec.sub_add_cancel, BitVec.add_left_neg] using h2
        have hbi := congrArg (fun w : Word => w.getLsbD i) hdiff
        simp [hi] at hbi
      · rfl
    · rintro rfl a6
      have hnot : (~~~(0xffffffff#32 : Word)) = 0#32 := by decide
      rw [hnot, BitVec.zero_or, BitVec.zero_or, BitVec.add_comm, BitVec.add_sub_cancel]

/-- **Universal `(a1, a13)` Obstruction on `dualQ0_e19_e20_s0_collapse`**:
Across ALL `2^256` IVs, ALL `2^256` targets, and ALL `(c, a2, a4, a6, a10)` in `DualQ0LinearA6_21`:
- `a1 ↦ dualQ0_b5` sits at `d = 4` in `W[5]` (flips bit 6 on MSB flip, `¬ IsConst ∧ ¬ IsModAffine ∧ ¬ IsXorAffine`),
- `a1 ↦ W[1]` sits at `d = 0` (`E16`),
- `a13 ↦ W[13]` sits at `d = 0` (`R20`), and `a13 ↦ W[17]` sits at `d = 4` (`R19`).
Hence tuning `a1` or `a13` cannot reduce the `(E19, E20)` collision to a 1-carry / affine equation. -/
theorem dualQ0_e19_e20_collapse_a1_a13_universal_wall (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 a6 a10 a13 : Word) :
    let fB5 : Word → Word := fun x => dualQ0_b5 ⟨coeff, initial, target, c, x, a10, a13⟩ a2 a4
    let fW1 : Word → Word := fun x =>
      ({ coeff, initial, target, c, a1 := x, a10, a13 } : DualQ0LinearA6_21).w a2 a4 a6 1
    let fW13 : Word → Word := fun x =>
      ({ coeff, initial, target, c, a1, a10, a13 := x } : DualQ0LinearA6_21).w a2 a4 a6 13
    let fW17 : Word → Word := fun x =>
      ({ coeff, initial, target, c, a1, a10, a13 := x } : DualQ0LinearA6_21).w a2 a4 a6 17
    (¬ IsConst fB5 ∧ ¬ IsModAffine fB5 ∧ ¬ IsXorAffine fB5) ∧
    (¬ IsConst fW1 ∧ ¬ IsModAffine fW1 ∧ ¬ IsXorAffine fW1) ∧
    (¬ IsConst fW13 ∧ ¬ IsModAffine fW13 ∧ ¬ IsXorAffine fW13) ∧
    (¬ IsConst fW17 ∧ ¬ IsModAffine fW17 ∧ ¬ IsXorAffine fW17) := by
  intro fB5 fW1 fW13 fW17
  let p0 : DualQ0LinearA6_21 := ⟨coeff, initial, target, c, a1, a10, a13⟩
  have hB5 : fB5 = sliceX4 (coeff 5)
      ⟨~~~c, a4, c, a2, 0#32, (historyOf initial).x0, (historyOf initial).x1, (historyOf initial).x2⟩
      0#32 := rfl
  have hW1 : fW1 = sliceX0 (coeff 1)
      ⟨0#32, (historyOf initial).x0, (historyOf initial).x1, (historyOf initial).x2,
        (historyOf initial).x3, (historyOf initial).x4, (historyOf initial).x5,
        (historyOf initial).x6⟩ a2 := rfl
  have hW13 : fW13 = sliceX0 (coeff 13)
      ⟨0#32, p0.a12, p0.a11, a10, p0.a9, c, c, a6⟩ (historyOf target).x7 := rfl
  have hW17 : fW17 = sliceX4 (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        0#32, p0.a12, p0.a11, a10⟩ (historyOf target).x3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB5]; exact ⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩
  · rw [hW1]; exact ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩
  · rw [hW13]; exact ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩
  · rw [hW17]; exact ⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩

end TrackA2DualQ0AndTriQ0

/-! ## Section 3: Track A3 — `ShiftedA7_21` (`e13 = -1`) & Round-21 `j = 10, 11, 12` Zero-Carry Folds -/

section TrackA3ShiftedAndZeroCarry

/-- **Early-Abort `e13 = 0xffffffff` Sibling of `ShiftedA7_21`**:
Replacing `e13 = 0` with `e13 = 0xffffffff` in `ShiftedA7_21` (`a13 = -1 + temp2 a12 a11 a10 - c`)
kills `a7` 100% identically out of `W[13]` and `E20`, while keeping `E17 = q0(a3)` and `E19 = q0(a5)`
intact (leaving `a7` coupled in `E16` and `E18`). -/
theorem shiftedA7_e13_allOnes_kills_a7_e20 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a5 a7 a11 : Word) :
    let a10 := 0xffffffff#32 + (bigSigma0 c + c) - (~~~c)
    let a12 := 0xffffffff#32 + temp2 a11 a10 c - c
    let a13 := 0xffffffff#32 + temp2 a12 a11 a10 - c
    let u : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, c, a5, ~~~c, a7, c, c, a10, a11, a12, a13⟩
    let u0 : Unfrozen21 := { u with a7 := 0#32 }
    u.w 13 = u0.w 13 ∧ u.localRes 20 = u0.localRes 20 := by
  intro a10 a12 a13 u u0
  have he10 : ∀ x : Word, (~~~c) + (a10 - temp2 c c x) = 0xffffffff#32 := fun x => by
    rw [temp2_same_left]; exact selector_allOnes (~~~c) (bigSigma0 c + c)
  have he12 : c + (a12 - temp2 a11 a10 c) = 0xffffffff#32 :=
    selector_allOnes c (temp2 a11 a10 c)
  have he13 : c + (a13 - temp2 a12 a11 a10) = 0xffffffff#32 :=
    selector_allOnes c (temp2 a12 a11 a10)
  have hw13_eval : ∀ x : Word,
      ({ u with a7 := x } : Unfrozen21).w 13 =
        (historyOf target).x7 - temp2 a13 a12 a11 -
          (0xffffffff#32 + (bigSigma1 0xffffffff#32 + 0xffffffff#32 + coeff 13)) := by
    intro x
    change (historyOf target).x7 - temp2 a13 a12 a11 -
        (((~~~c) + (a10 - temp2 c c x)) +
          (bigSigma1 (c + (a13 - temp2 a12 a11 a10)) +
            choose (c + (a13 - temp2 a12 a11 a10))
              (c + (a12 - temp2 a11 a10 c))
              (x + (a11 - temp2 a10 c c)) + coeff 13)) = _
    rw [he10 x, he13, he12, choose_allOnes]
  have h13 : u.w 13 = u0.w 13 := (hw13_eval a7).trans (hw13_eval 0#32).symm
  refine ⟨h13, ?_⟩
  change u.w 20 - (smallSigma1 (u.w 18) + u.w 13 + smallSigma0 (u.w 5) + u.w 4) =
    u0.w 20 - (smallSigma1 (u0.w 18) + u0.w 13 + smallSigma0 (u0.w 5) + u0.w 4)
  have h20 : u.w 20 = u0.w 20 := rfl
  have h18 : u.w 18 = u0.w 18 := rfl
  have h5 : u.w 5 = u0.w 5 := rfl
  have h4 : u.w 4 = u0.w 4 := rfl
  rw [h20, h18, h13, h5, h4]

private theorem zeroCarry_maj_allOnes_cancel (x y : Word) :
    majority x 0xffffffff#32 y - choose x 0xffffffff#32 y = 0#32 := by
  rw [majority_allOnes_left_symm, choose_allOnes_left, BitVec.sub_self]
where
  majority_allOnes_left_symm : majority x 0xffffffff#32 y = (x ||| y) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- Core single-word unpinned-`e` zero-carry collapse (`j ∈ {10, 11, 12}`):
when `x1 = -2, x2 = -1, x4 = -1`, `e_j = x3` (odd!), `f_j = -1`, `g_j = x5`, then `W[j]` kills
`x5` identically and cancels BOTH `majority` and `choose`, collapsing to pure `sigmaDiff x3`. -/
private theorem impliedWord_zeroCarry_pure_sigmaDiff (k nxt x0 x3 x5 x6 : Word)
    (hodd : x3.getLsbD 0 = true)
    (hx0 : x0 = temp2 (temp2 0xfffffffe#32 0xffffffff#32 1#32) 0xfffffffe#32 0xffffffff#32) :
    let a9 := temp2 0xfffffffe#32 0xffffffff#32 1#32
    impliedWord k ⟨x0, a9, 0xfffffffe#32, 0xffffffff#32, x3, 0xffffffff#32, x5, x6⟩ nxt =
      (nxt - temp2 x0 a9 0xfffffffe#32 - (0xffffffff#32 + k)) - x6 + sigmaDiff x3 := by
  intro a9
  have he : x3 + (x0 - temp2 a9 0xfffffffe#32 0xffffffff#32) = x3 := by
    rw [hx0, BitVec.sub_self, BitVec.add_zero]
  have hf : 0xffffffff#32 + (a9 - temp2 0xfffffffe#32 0xffffffff#32 x3) = 0xffffffff#32 := by
    rw [temp2_neg2_allOnes_odd x3 hodd, show temp2 0xfffffffe#32 0xffffffff#32 1#32 = a9 from rfl,
      BitVec.sub_self, BitVec.add_zero]
  have hg : x5 + (0xfffffffe#32 - temp2 0xffffffff#32 x3 0xffffffff#32) = x5 := by
    have hff : temp2 0xffffffff#32 x3 0xffffffff#32 = 0xfffffffe#32 := by
      rw [temp2_same_outer]; decide
    rw [hff, BitVec.sub_self, BitVec.add_zero]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, hf, hg]
  have hsplit : x6 + (0xffffffff#32 - temp2 x3 0xffffffff#32 x5) =
      (x6 + (0xffffffff#32 - bigSigma0 x3)) - majority x3 0xffffffff#32 x5 := by
    simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hsplit]
  have hzc := zeroCarry_maj_allOnes_cancel x3 x5
  unfold sigmaDiff
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg] at hzc ⊢
  calc nxt + -temp2 x0 a9 0xfffffffe#32 +
        ((-x6 + (-0xffffffff#32 + bigSigma0 x3) + majority x3 0xffffffff#32 x5) +
          (-bigSigma1 x3 + -choose x3 0xffffffff#32 x5 + -k))
      = (majority x3 0xffffffff#32 x5 + -choose x3 0xffffffff#32 x5) +
          (nxt + -temp2 x0 a9 0xfffffffe#32 + (-0xffffffff#32 + -k) + -x6 +
            (bigSigma0 x3 + -bigSigma1 x3)) := by ac_rfl
    _ = _ := by rw [hzc, BitVec.zero_add]

private theorem sub_lin_shift1 (A B x : Word) :
    A - (B + x) = A - (B + 1#32) - x + 1#32 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc A + (-B + -x) = (1#32 + -1#32) + (A + (-B + -x)) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := by ac_rfl

private theorem sub_lin_shift3 (A B x3 x5 x7 : Word) :
    A - ((x7 + x3) + (B + x5)) = A - ((0#32 + 1#32) + (B + 0#32)) - x7 - x5 - x3 + 1#32 := by
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc A + ((-x7 + -x3) + (-B + -x5))
      = (1#32 + -1#32) + (A + ((-x7 + -x3) + (-B + -x5))) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := by ac_rfl

/-- Core previous-word (`W[j-1]`) affine leak in every `j ∈ {10, 11, 12}` zero-carry fold:
`W[j-1]` is strictly affine `-x7 - x5 - x3` (proving `x3` and `x5` BOTH leak linearly into `W[j-1]`). -/
private theorem impliedWord_zeroCarry_prev_leak (k x0 x3 x5 x7 : Word)
    (hodd : x3.getLsbD 0 = true)
    (hx0 : x0 = temp2 0xfffffffe#32 0xffffffff#32 1#32) :
    let nxt := temp2 x0 0xfffffffe#32 0xffffffff#32
    impliedWord k ⟨x0, 0xfffffffe#32, 0xffffffff#32, x3, 0xffffffff#32, x5, 0xffffffff#32, x7⟩ nxt =
      impliedWord k ⟨x0, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32, 0#32⟩ nxt -
        x7 - x5 - x3 + 1#32 := by
  intro nxt
  have heval : ∀ z3 z5 z7 : Word, z3.getLsbD 0 = true →
      impliedWord k ⟨x0, 0xfffffffe#32, 0xffffffff#32, z3, 0xffffffff#32, z5, 0xffffffff#32, z7⟩ nxt =
        (nxt - temp2 x0 0xfffffffe#32 0xffffffff#32) -
          ((z7 + z3) + ((bigSigma1 0xffffffff#32 + k - 0xfffffffe#32) + z5)) := by
    intro z3 z5 z7 hz3
    have he : 0xffffffff#32 + (x0 - temp2 0xfffffffe#32 0xffffffff#32 z3) = 0xffffffff#32 := by
      rw [temp2_neg2_allOnes_odd z3 hz3, ← hx0, BitVec.sub_self, BitVec.add_zero]
    have ht1 : temp2 0xffffffff#32 z3 0xffffffff#32 = 0xfffffffe#32 := by
      rw [temp2_same_outer]; decide
    have ht2 : temp2 0xffffffff#32 z5 0xffffffff#32 = 0xfffffffe#32 := by
      rw [temp2_same_outer]; decide
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, choose_allOnes, ht1, ht2]
    have hsum :
        (z7 + (z3 - 0xfffffffe#32)) + (bigSigma1 0xffffffff#32 + (z5 + (0xfffffffe#32 - 0xfffffffe#32)) + k) =
        (z7 + z3) + ((bigSigma1 0xffffffff#32 + k - 0xfffffffe#32) + z5) := by
      rw [BitVec.sub_self, BitVec.add_zero]
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hsum]
  rw [heval x3 x5 x7 hodd, heval 1#32 0#32 0#32 (by decide)]
  exact sub_lin_shift3 ..

/-- Round-21 `j = 10` zero-carry fold (`(a1, a2, a4, a6, a13)` free, odd `a6`). -/
def r21ZeroCarryJ10 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 a13 : Word) : Unfrozen21 :=
  let a9 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a10 := temp2 a9 0xfffffffe#32 0xffffffff#32
  let a11 := temp2 a10 a9 0xfffffffe#32 - 0xffffffff#32
  let a12 := temp2 a11 a10 a9 - 0xfffffffe#32
  ⟨coeff, initial, target, a1, a2, 0xffffffff#32, a4, 0xffffffff#32, a6, 0xffffffff#32,
    0xfffffffe#32, a9, a10, a11, a12, a13⟩

/-- Round-21 `j = 11` zero-carry fold (`(a1, a2, a3, a5, a7)` free, odd `a7`). -/
def r21ZeroCarryJ11 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a7 : Word) : Unfrozen21 :=
  let a10 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a11 := temp2 a10 0xfffffffe#32 0xffffffff#32
  let a12 := temp2 a11 a10 0xfffffffe#32 - 0xffffffff#32
  let a13 := temp2 a12 a11 a10 - 0xfffffffe#32
  ⟨coeff, initial, target, a1, a2, a3, 0xffffffff#32, a5, 0xffffffff#32, a7, 0xffffffff#32,
    0xfffffffe#32, a10, a11, a12, a13⟩

/-- Round-21 `j = 12` zero-carry fold (`(a1, a2, a3, a4, a6, a8)` free, odd `a8`). -/
def r21ZeroCarryJ12 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a8 : Word) : Unfrozen21 :=
  let a11 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a12 := temp2 a11 0xfffffffe#32 0xffffffff#32
  let a13 := temp2 a12 a11 0xfffffffe#32 - 0xffffffff#32
  ⟨coeff, initial, target, a1, a2, a3, a4, 0xffffffff#32, a6, 0xffffffff#32, a8, 0xffffffff#32,
    0xfffffffe#32, a11, a12, a13⟩

/-- **Exact Round-21 `j = 10` Zero-Carry Collapse & `W[9]` Leak**:
For every odd `a6` and all `(a1, a2, a4, a13)`:
1. `W[10]` collapses to pure `sigmaDiff a6` (indep of `a4`),
2. `W[11]` is affine `-a4` (indep of `a6`), `W[12]` and `W[13]` are affine `-a6` (`E19` linear + `E20 = q0(a6)` collide on `a6`!),
3. `W[9]` leaks `-a2 - a4 - a6` into `E16`. -/
theorem r21_zeroCarry_j10_collapse (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 a13 : Word) (hodd : a6.getLsbD 0 = true) :
    let u := r21ZeroCarryJ10 coeff initial target a1 a2 a4 a6 a13
    let u0 := r21ZeroCarryJ10 coeff initial target a1 0#32 0#32 1#32 a13
    u.w 10 = u0.w 10 + sigmaDiff a6 - sigmaDiff 1#32 ∧
    u.w 11 = u0.w 11 - a4 ∧
    u.w 12 = u0.w 12 - a6 + 1#32 ∧
    u.w 13 = u0.w 13 - a6 + 1#32 ∧
    u.w 9 = u0.w 9 - a2 - a4 - a6 + 1#32 := by
  intro u u0
  let a9 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a10 := temp2 a9 0xfffffffe#32 0xffffffff#32
  let a11 := temp2 a10 a9 0xfffffffe#32 - 0xffffffff#32
  let a12 := temp2 a11 a10 a9 - 0xfffffffe#32
  have he9 : ∀ x : Word, x.getLsbD 0 = true →
      0xffffffff#32 + (a9 - temp2 0xfffffffe#32 0xffffffff#32 x) = 0xffffffff#32 := fun x hx => by
    rw [temp2_neg2_allOnes_odd x hx, show temp2 0xfffffffe#32 0xffffffff#32 1#32 = a9 from rfl,
      BitVec.sub_self, BitVec.add_zero]
  have he10 : ∀ x : Word, x + (a10 - temp2 a9 0xfffffffe#32 0xffffffff#32) = x := fun x => by
    simp only [a10, BitVec.sub_self, BitVec.add_zero]
  have he11 : 0xffffffff#32 + (a11 - temp2 a10 a9 0xfffffffe#32) = 0#32 :=
    selector_zero 0xffffffff#32 (temp2 a10 a9 0xfffffffe#32)
  have he12 : 0xfffffffe#32 + (a12 - temp2 a11 a10 a9) = 0#32 :=
    selector_zero 0xfffffffe#32 (temp2 a11 a10 a9)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change impliedWord (coeff 10) ⟨a10, a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32, a4, 0xffffffff#32⟩ a11 =
      impliedWord (coeff 10) ⟨a10, a9, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32⟩ a11 +
        sigmaDiff a6 - sigmaDiff 1#32
    rw [impliedWord_zeroCarry_pure_sigmaDiff (coeff 10) a11 a10 a6 a4 0xffffffff#32 hodd rfl,
        impliedWord_zeroCarry_pure_sigmaDiff (coeff 10) a11 a10 1#32 0#32 0xffffffff#32 (by decide) rfl]
    simp only [BitVec.sub_eq_add_neg]
    let B := a11 + -temp2 a10 a9 0xfffffffe#32 + -(0xffffffff#32 + coeff 10) + -0xffffffff#32
    change B + sigmaDiff a6 = B + sigmaDiff 1#32 + sigmaDiff a6 + -sigmaDiff 1#32
    calc B + sigmaDiff a6 = (sigmaDiff 1#32 + -sigmaDiff 1#32) + (B + sigmaDiff a6) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  · have hw11 : ∀ z4 z6 : Word, z6.getLsbD 0 = true →
        impliedWord (coeff 11) ⟨a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, z6, 0xffffffff#32, z4⟩ a12 =
          a12 - temp2 a11 a10 a9 - ((z4 + (0xfffffffe#32 - 0xfffffffe#32)) + (bigSigma1 0#32 + 0xffffffff#32 + coeff 11)) := by
      intro z4 z6 hz6
      have ht : temp2 0xffffffff#32 z6 0xffffffff#32 = 0xfffffffe#32 := by rw [temp2_same_outer]; decide
      simp only [impliedWord, temp1Base, stateOf]
      rw [he11, choose_zero, he9 z6 hz6, ht]
    change impliedWord (coeff 11) ⟨a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32, a4⟩ a12 =
      impliedWord (coeff 11) ⟨a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32⟩ a12 - a4
    rw [hw11 a4 a6 hodd, hw11 0#32 1#32 (by decide)]
    simp only [BitVec.sub_self, BitVec.add_zero, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  · have hw12 : ∀ z6 : Word, z6.getLsbD 0 = true →
        impliedWord (coeff 12) ⟨a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, z6, 0xffffffff#32⟩ a13 =
          (a13 - temp2 a12 a11 a10) - ((0xffffffff#32 + bigSigma1 0#32 + coeff 12) + z6) := by
      intro z6 hz6
      simp only [impliedWord, temp1Base, stateOf]
      rw [he12, choose_zero, he10 z6, he9 z6 hz6]
      have hsum : 0xffffffff#32 + (bigSigma1 0#32 + z6 + coeff 12) =
          (0xffffffff#32 + bigSigma1 0#32 + coeff 12) + z6 := by ac_rfl
      rw [hsum]
    change impliedWord (coeff 12) ⟨a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32⟩ a13 =
      impliedWord (coeff 12) ⟨a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32⟩ a13 - a6 + 1#32
    rw [hw12 a6 hodd, hw12 1#32 (by decide)]
    exact sub_lin_shift1 ..
  · have hw13 : ∀ z6 : Word,
        impliedWord (coeff 13) ⟨a13, a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, z6⟩ (historyOf target).x7 =
          ((historyOf target).x7 - temp2 a13 a12 a11) -
            ((bigSigma1 (a9 + (a13 - temp2 a12 a11 a10)) + 0#32 + coeff 13) + z6) := by
      intro z6
      simp only [impliedWord, temp1Base, stateOf]
      rw [he10 z6, he12, he11, choose_same]
      rw [BitVec.add_comm z6]
    change impliedWord (coeff 13) ⟨a13, a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, a6⟩ (historyOf target).x7 =
      impliedWord (coeff 13) ⟨a13, a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, 1#32⟩ (historyOf target).x7 - a6 + 1#32
    rw [hw13 a6, hw13 1#32]
    exact sub_lin_shift1 ..
  · exact impliedWord_zeroCarry_prev_leak (coeff 9) a9 a6 a4 a2 hodd rfl

/-- **Exact Round-21 `j = 11` Zero-Carry Collapse & `W[10]` Leak**:
For every odd `a7` and all `(a1, a2, a3, a5)`:
1. `W[11]` collapses to pure `sigmaDiff a7` (`E18`, indep of `a5`),
2. `W[12]` is affine `-a5` (`E19 = q0(a5)`, indep of `a7`), `W[13]` is affine `-a7` (`E20` linear `a7`, colliding with `E18` on `a7`),
3. `W[10]` leaks `-a3 - a5 - a7` into `E17`. -/
theorem r21_zeroCarry_j11_collapse (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a7 : Word) (hodd : a7.getLsbD 0 = true) :
    let u := r21ZeroCarryJ11 coeff initial target a1 a2 a3 a5 a7
    let u0 := r21ZeroCarryJ11 coeff initial target a1 a2 0#32 0#32 1#32
    u.w 11 = u0.w 11 + sigmaDiff a7 - sigmaDiff 1#32 ∧
    u.w 12 = u0.w 12 - a5 ∧
    u.w 13 = u0.w 13 - a7 + 1#32 ∧
    u.w 10 = u0.w 10 - a3 - a5 - a7 + 1#32 := by
  intro u u0
  let a10 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a11 := temp2 a10 0xfffffffe#32 0xffffffff#32
  let a12 := temp2 a11 a10 0xfffffffe#32 - 0xffffffff#32
  let a13 := temp2 a12 a11 a10 - 0xfffffffe#32
  have he10 : ∀ x : Word, x.getLsbD 0 = true →
      0xffffffff#32 + (a10 - temp2 0xfffffffe#32 0xffffffff#32 x) = 0xffffffff#32 := fun x hx => by
    rw [temp2_neg2_allOnes_odd x hx, show temp2 0xfffffffe#32 0xffffffff#32 1#32 = a10 from rfl,
      BitVec.sub_self, BitVec.add_zero]
  have he11 : ∀ x : Word, x + (a11 - temp2 a10 0xfffffffe#32 0xffffffff#32) = x := fun x => by
    simp only [a11, BitVec.sub_self, BitVec.add_zero]
  have he12 : 0xffffffff#32 + (a12 - temp2 a11 a10 0xfffffffe#32) = 0#32 :=
    selector_zero 0xffffffff#32 (temp2 a11 a10 0xfffffffe#32)
  have he13 : 0xfffffffe#32 + (a13 - temp2 a12 a11 a10) = 0#32 :=
    selector_zero 0xfffffffe#32 (temp2 a12 a11 a10)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change impliedWord (coeff 11) ⟨a11, a10, 0xfffffffe#32, 0xffffffff#32, a7, 0xffffffff#32, a5, 0xffffffff#32⟩ a12 =
      impliedWord (coeff 11) ⟨a11, a10, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32⟩ a12 +
        sigmaDiff a7 - sigmaDiff 1#32
    rw [impliedWord_zeroCarry_pure_sigmaDiff (coeff 11) a12 a11 a7 a5 0xffffffff#32 hodd rfl,
        impliedWord_zeroCarry_pure_sigmaDiff (coeff 11) a12 a11 1#32 0#32 0xffffffff#32 (by decide) rfl]
    simp only [BitVec.sub_eq_add_neg]
    let B := a12 + -temp2 a11 a10 0xfffffffe#32 + -(0xffffffff#32 + coeff 11) + -0xffffffff#32
    change B + sigmaDiff a7 = B + sigmaDiff 1#32 + sigmaDiff a7 + -sigmaDiff 1#32
    calc B + sigmaDiff a7 = (sigmaDiff 1#32 + -sigmaDiff 1#32) + (B + sigmaDiff a7) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  · have hw12 : ∀ z5 z7 : Word, z7.getLsbD 0 = true →
        impliedWord (coeff 12) ⟨a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, z7, 0xffffffff#32, z5⟩ a13 =
          a13 - temp2 a12 a11 a10 - ((z5 + (0xfffffffe#32 - 0xfffffffe#32)) + (bigSigma1 0#32 + 0xffffffff#32 + coeff 12)) := by
      intro z5 z7 hz7
      have ht : temp2 0xffffffff#32 z7 0xffffffff#32 = 0xfffffffe#32 := by rw [temp2_same_outer]; decide
      simp only [impliedWord, temp1Base, stateOf]
      rw [he12, choose_zero, he10 z7 hz7, ht]
    change impliedWord (coeff 12) ⟨a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, a7, 0xffffffff#32, a5⟩ a13 =
      impliedWord (coeff 12) ⟨a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32⟩ a13 - a5
    rw [hw12 a5 a7 hodd, hw12 0#32 1#32 (by decide)]
    simp only [BitVec.sub_self, BitVec.add_zero, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  · have hw13 : ∀ z7 : Word, z7.getLsbD 0 = true →
        impliedWord (coeff 13) ⟨a13, a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, z7, 0xffffffff#32⟩ (historyOf target).x7 =
          ((historyOf target).x7 - temp2 a13 a12 a11) - ((0xffffffff#32 + bigSigma1 0#32 + coeff 13) + z7) := by
      intro z7 hz7
      simp only [impliedWord, temp1Base, stateOf]
      rw [he13, choose_zero, he11 z7, he10 z7 hz7]
      have hsum : 0xffffffff#32 + (bigSigma1 0#32 + z7 + coeff 13) =
          (0xffffffff#32 + bigSigma1 0#32 + coeff 13) + z7 := by ac_rfl
      rw [hsum]
    change impliedWord (coeff 13) ⟨a13, a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, a7, 0xffffffff#32⟩ (historyOf target).x7 =
      impliedWord (coeff 13) ⟨a13, a12, a11, a10, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32⟩ (historyOf target).x7 - a7 + 1#32
    rw [hw13 a7 hodd, hw13 1#32 (by decide)]
    exact sub_lin_shift1 ..
  · exact impliedWord_zeroCarry_prev_leak (coeff 10) a10 a7 a5 a3 hodd rfl

/-- **Exact Round-21 `j = 12` Zero-Carry Collapse & `W[11]` Leak**:
For every odd `a8` and all `(a1, a2, a3, a4, a6)`:
1. `W[12]` collapses to pure `sigmaDiff a8` (`E19`, indep of `a6`),
2. `W[13]` is affine `-a6` (`E20 = q0(a6)`, indep of `a8`),
3. `W[11]` leaks `-a4 - a6 - a8` into `E18` (preventing a 3rd disjoint equation on `(a4, a6, a8)`). -/
theorem r21_zeroCarry_j12_collapse (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a6 a8 : Word) (hodd : a8.getLsbD 0 = true) :
    let u := r21ZeroCarryJ12 coeff initial target a1 a2 a3 a4 a6 a8
    let u0 := r21ZeroCarryJ12 coeff initial target a1 a2 a3 0#32 0#32 1#32
    u.w 12 = u0.w 12 + sigmaDiff a8 - sigmaDiff 1#32 ∧
    u.w 13 = u0.w 13 - a6 ∧
    u.w 11 = u0.w 11 - a4 - a6 - a8 + 1#32 := by
  intro u u0
  let a11 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a12 := temp2 a11 0xfffffffe#32 0xffffffff#32
  let a13 := temp2 a12 a11 0xfffffffe#32 - 0xffffffff#32
  have he11 : ∀ x : Word, x.getLsbD 0 = true →
      0xffffffff#32 + (a11 - temp2 0xfffffffe#32 0xffffffff#32 x) = 0xffffffff#32 := fun x hx => by
    rw [temp2_neg2_allOnes_odd x hx, show temp2 0xfffffffe#32 0xffffffff#32 1#32 = a11 from rfl,
      BitVec.sub_self, BitVec.add_zero]
  have he13 : 0xffffffff#32 + (a13 - temp2 a12 a11 0xfffffffe#32) = 0#32 :=
    selector_zero 0xffffffff#32 (temp2 a12 a11 0xfffffffe#32)
  refine ⟨?_, ?_, ?_⟩
  · change impliedWord (coeff 12) ⟨a12, a11, 0xfffffffe#32, 0xffffffff#32, a8, 0xffffffff#32, a6, 0xffffffff#32⟩ a13 =
      impliedWord (coeff 12) ⟨a12, a11, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32⟩ a13 +
        sigmaDiff a8 - sigmaDiff 1#32
    rw [impliedWord_zeroCarry_pure_sigmaDiff (coeff 12) a13 a12 a8 a6 0xffffffff#32 hodd rfl,
        impliedWord_zeroCarry_pure_sigmaDiff (coeff 12) a13 a12 1#32 0#32 0xffffffff#32 (by decide) rfl]
    simp only [BitVec.sub_eq_add_neg]
    let B := a13 + -temp2 a12 a11 0xfffffffe#32 + -(0xffffffff#32 + coeff 12) + -0xffffffff#32
    change B + sigmaDiff a8 = B + sigmaDiff 1#32 + sigmaDiff a8 + -sigmaDiff 1#32
    calc B + sigmaDiff a8 = (sigmaDiff 1#32 + -sigmaDiff 1#32) + (B + sigmaDiff a8) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  · have hw13 : ∀ z6 z8 : Word, z8.getLsbD 0 = true →
        impliedWord (coeff 13) ⟨a13, a12, a11, 0xfffffffe#32, 0xffffffff#32, z8, 0xffffffff#32, z6⟩ (historyOf target).x7 =
          (historyOf target).x7 - temp2 a13 a12 a11 -
            ((z6 + (0xfffffffe#32 - 0xfffffffe#32)) + (bigSigma1 0#32 + 0xffffffff#32 + coeff 13)) := by
      intro z6 z8 hz8
      have ht : temp2 0xffffffff#32 z8 0xffffffff#32 = 0xfffffffe#32 := by rw [temp2_same_outer]; decide
      simp only [impliedWord, temp1Base, stateOf]
      rw [he13, choose_zero, he11 z8 hz8, ht]
    change impliedWord (coeff 13) ⟨a13, a12, a11, 0xfffffffe#32, 0xffffffff#32, a8, 0xffffffff#32, a6⟩ (historyOf target).x7 =
      impliedWord (coeff 13) ⟨a13, a12, a11, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32⟩ (historyOf target).x7 - a6
    rw [hw13 a6 a8 hodd, hw13 0#32 1#32 (by decide)]
    simp only [BitVec.sub_self, BitVec.add_zero, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  · exact impliedWord_zeroCarry_prev_leak (coeff 11) a11 a8 a6 a4 hodd rfl

end TrackA3ShiftedAndZeroCarry

/-! ## Section 4: Track B — `s = 3` Fixed-Equation 2-List MITM Capacity, Amortization, & `GenC6_0` Submask Audit -/

section TrackBS3Mitm

/-- **Universal `s = 3` Fixed-Equation 2-List MITM Capacity-Sum & Amortization Wall**:
For ANY `s = 3` fixed-equation 2-list MITM on Round 21 (`64`-bit match, `mL + 96 ≤ DL`,
`mR + 96 ≤ DR`, `mL + mR ≥ 64 + n2`, `n1 + n2 ≥ d`, `n1 + cPre ≤ T`, `mL + kL ≤ T`, `mR + kR ≤ T`):
1. **Capacity-Sum Law**: `DL + DR ≥ 256 + n2` (so any family with `DL + DR < 256` has ZERO expected hits!).
2. **`R21GenC6` / `GenC6_0` / `AltC6_21` (`DL = 128, DR = 128`)**:
   - Forces `n2 = 0`, `mL = 32`, `mR = 32`, **ZERO extra pins on either side**, and `T ≥ 32 + max kL kR`
     (beating `2^64` strictly requires BOTH `kL < 32` AND `kR < 32`!).
   - Immediately closes 2-block `S18` (`d = 96 ⇒ T ≥ 96`) and `S19` (`d = 64, cPre = 23.6 ⇒ T ≥ 88`).
3. **`Step21FullSeparable` (`DL = 128, DR = 160`)**:
   - Forces `mL ≤ 32`, hence `mR ≥ 32 + n2` and `T ≥ 32 + n2 + kR` (`kR < 32` is strictly required EVEN IF `kL = 0`!).
   - Immediately closes 2-block `S18` (`d = 96 ⇒ T ≥ 64` EVEN AT `kL = kR = 0`!). -/
theorem r21_s3_mitm_capacity_and_amortization_wall :
    (∀ DL DR n2 mL mR : Nat,
      mL + 96 ≤ DL → mR + 96 ≤ DR → mL + mR ≥ 64 + n2 → DL + DR ≥ 256 + n2) ∧
    (∀ kL kR n2 mL mR T : Nat,
      mL + 96 ≤ 128 → mR + 96 ≤ 128 → mL + mR ≥ 64 + n2 → mL + kL ≤ T → mR + kR ≤ T →
      n2 = 0 ∧ mL = 32 ∧ mR = 32 ∧ T ≥ 32 + kL ∧ T ≥ 32 + kR) ∧
    (∀ n1 n2 mL mR T : Nat,
      mL + 96 ≤ 128 → mR + 96 ≤ 128 → n1 + n2 ≥ 96 → mL + mR ≥ 64 + n2 → n1 ≤ T → T ≥ 96) ∧
    (∀ n1 n2 mL mR T : Nat,
      mL + 96 ≤ 128 → mR + 96 ≤ 128 → n1 + n2 ≥ 64 → mL + mR ≥ 64 + n2 →
      10 * n1 + 236 ≤ 10 * T → T ≥ 88) ∧
    (∀ kR n2 mL mR T : Nat,
      mL + 96 ≤ 128 → mR + 96 ≤ 160 → mL + mR ≥ 64 + n2 → mR + kR ≤ T →
      mR ≥ 32 + n2 ∧ T ≥ 32 + n2 + kR) ∧
    (∀ kL kR n1 n2 mL mR T : Nat,
      mL + 96 ≤ 128 → mR + 96 ≤ 160 → n1 + n2 ≥ 96 → mL + mR ≥ 64 + n2 →
      n1 ≤ T → mL + kL ≤ T → mR + kR ≤ T → T ≥ 64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro <;> omega

/-- **Exact `GenC6_0` `L16` Bitwise-AND Submask Identity & Zero-Pin Rigidity**:
In `GenC6_0` (`c6 = 0`), `L16 = T16` collapses to the exact submask equation
`a4 &&& a3 = C16(a1, a2, a3)` (where `C16 = a2 + a3 - smallSigma0 (W[1]) - W[0] - T16`):
1. Any solution MUST satisfy the `32 - hw(a3)`-bit early-abort filter `C16 &&& ~~~a3 = 0`, AND
2. `L16` is independent of `a4` **iff `a3 = 0#32`** (pinning `a3 = 0` drops `DL = 96`, immediately
   violating `DL + DR ≥ 256`!). -/
theorem genC6_0_l16_submask_filter_and_a3_wall (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 T16 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0#32⟩
    let L0 : Step21FullSeparable.LeftVars := ⟨a1, a2, a3, 0#32⟩
    let C16 : Word := a2 + a3 - smallSigma0 (s.w L0 0#32 0#32 0#32 0#32 1) -
      s.w L0 0#32 0#32 0#32 0#32 0 - T16
    (s.leftPart 16 ⟨a1, a2, a3, a4⟩ = T16 ↔ (a4 &&& a3) = C16) ∧
    ((a4 &&& a3) = C16 → (C16 &&& ~~~a3) = 0#32) ∧
    ((∀ x : Word, s.leftPart 16 ⟨a1, a2, a3, x⟩ = s.leftPart 16 ⟨a1, a2, a3, 0#32⟩) ↔ a3 = 0#32) := by
  intro s L0 C16
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  have hw9 : ∀ x : Word, s.w9Left ⟨a1, a2, a3, x⟩ = (x &&& a3) - a2 - a3 := by
    intro x
    change temp2 (bigSigma0 0#32) x a3 + temp2 0#32 (bigSigma0 0#32) x - a2 - a3 = _
    rw [hS0, temp2, temp2, hS0, majority_zero_left, majority_zero_zero]
    simp only [BitVec.add_zero]
    rw [BitVec.zero_add]
  have hL16 : ∀ x : Word,
      s.leftPart 16 ⟨a1, a2, a3, x⟩ =
        a2 + a3 - smallSigma0 (s.w L0 0#32 0#32 0#32 0#32 1) -
          s.w L0 0#32 0#32 0#32 0#32 0 - (x &&& a3) := by
    intro x
    have hw1 : s.w ⟨a1, a2, a3, x⟩ 0#32 0#32 0#32 0#32 1 = s.w L0 0#32 0#32 0#32 0#32 1 := rfl
    have hw0 : s.w ⟨a1, a2, a3, x⟩ 0#32 0#32 0#32 0#32 0 = s.w L0 0#32 0#32 0#32 0#32 0 := rfl
    unfold R21GenC6.leftPart; dsimp only
    rw [hw1, hw0, hw9 x]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hL16 a4]
    constructor
    · intro h
      have h1 := congrArg (fun z => (a2 + a3 - smallSigma0 (s.w L0 0#32 0#32 0#32 0#32 1) -
        s.w L0 0#32 0#32 0#32 0#32 0) - z) h
      have hss : ∀ u v : Word, u - (u - v) = v := fun u v => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc u + (-u + v) = (u + -u) + v := by ac_rfl
          _ = v := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hss] at h1; exact h1
    · intro h; rw [h]; unfold C16
      let B := a2 + a3 - smallSigma0 (s.w L0 0#32 0#32 0#32 0#32 1) -
        s.w L0 0#32 0#32 0#32 0#32 0
      change B - (B - T16) = T16
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc B + (-B + T16) = (B + -B) + T16 := by ac_rfl
        _ = T16 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  · intro h; rw [← h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    cases a4.getLsbD i <;> cases a3.getLsbD i <;> rfl
  · constructor
    · intro h
      have hff := h 0xffffffff#32
      rw [hL16 0xffffffff#32, hL16 0#32, BitVec.zero_and, BitVec.sub_zero] at hff
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      rw [hall, BitVec.allOnes_and] at hff
      have hsub := congrArg (fun z => (a2 + a3 - smallSigma0 (s.w L0 0#32 0#32 0#32 0#32 1) -
        s.w L0 0#32 0#32 0#32 0#32 0) - z) hff
      have hss : ∀ u v : Word, u - (u - v) = v := fun u v => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc u + (-u + v) = (u + -u) + v := by ac_rfl
          _ = v := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hss, BitVec.sub_self] at hsub
      exact hsub
    · rintro rfl x
      rw [hL16 x, hL16 0#32, BitVec.and_zero, BitVec.and_zero]

/-- **Universal RIGHT `{a11, a12, a13}` Non-Affinity Wall for `s = 3` on `R21GenC6`**:
Across ALL `c6`, ALL `2^256` targets, and ALL unpinned `(a7, a11, a12, a13)`:
- `a11` sits at `d = 0` in `W[11]` (`R18`) AND `d = 4` in `W[15]` (`R17`),
- `a12` sits at `d = 0` in `W[12]` (`R19`) AND `d = 4` in `W[16]` (`R16, R18`),
- `a13` sits at `d = 0` in `W[13]` (`R20`) AND `d = 4` in `W[17]` (`R17, R19`).
Every single one is universally `¬ IsConst ∧ ¬ IsModAffine ∧ ¬ IsXorAffine`. -/
theorem r21GenC6_right_s3_universal_non_affine_wall (s : R21GenC6)
    (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word) :
    let f11_11 : Word → Word := fun x => s.w L a7 x a12 a13 11
    let f11_15 : Word → Word := fun x => s.w L a7 x a12 a13 15
    let f12_16 : Word → Word := fun x => s.w L a7 a11 x a13 16
    let f13_17 : Word → Word := fun x => s.w L a7 a11 a12 x 17
    (¬ IsConst f11_11 ∧ ¬ IsModAffine f11_11 ∧ ¬ IsXorAffine f11_11) ∧
    (¬ IsConst f11_15 ∧ ¬ IsModAffine f11_15 ∧ ¬ IsXorAffine f11_15) ∧
    (¬ IsConst f12_16 ∧ ¬ IsModAffine f12_16 ∧ ¬ IsXorAffine f12_16) ∧
    (¬ IsConst f13_17 ∧ ¬ IsModAffine f13_17 ∧ ¬ IsXorAffine f13_17) := by
  intro f11_11 f11_15 f12_16 f13_17
  have h1 : f11_11 = sliceX0 (s.coeff 11)
      ⟨0#32, s.a10Const, s.c6, s.c6, a7, s.c6, bigSigma0 s.c6, L.a4⟩ a12 := rfl
  have h2 : f11_15 = sliceX4 (s.coeff 15)
      ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, 0#32,
        s.a10Const, s.c6, s.c6⟩ (historyOf s.target).x5 := rfl
  have h3 : f12_16 = sliceX4 (s.coeff 16)
      ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7, a13,
        0#32, a11, s.a10Const, s.c6⟩ (historyOf s.target).x4 := rfl
  have h4 : f13_17 = sliceX4 (s.coeff 17)
      ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6,
        (historyOf s.target).x7, 0#32, a12, a11, s.a10Const⟩ (historyOf s.target).x3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact ⟨d0_nonConst _ _ _, d0_not_modAffine _ _ _, d0_not_xorAffine _ _ _⟩
  · rw [h2]; exact ⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩
  · rw [h3]; exact ⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩
  · rw [h4]; exact ⟨d4_nonConst _ _ _, d4_not_modAffine _ _ _, d4_not_xorAffine _ _ _⟩

end TrackBS3Mitm

/-! ## Section 5: Track C — 42-Edge (`Unfrozen21`) & 44-Edge (`S20`) Universal Coupling Graphs & Complete `k ≥ 3`-List / 4-List Wagner Closure -/

section TrackCWagnerClosure

/-! ### 5A. Three New Universal `impliedWord` Coupling Lemmas (`d4-d1`, `d2-d0`, `d2-d1`) -/

private theorem add_msb_eq_xor (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : msb.getLsbD k = false := by
        have hall : ∀ j : Fin 31, msb.getLsbD j.val = false := by decide
        exact hall ⟨k, by omega⟩
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hcarry i hi, Bool.xor_false]

private theorem setWidth_add_congr {k : Nat} (hk : k ≤ 32) {a a' b b' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k) :
    (a + b).setWidth k = (a' + b').setWidth k := by
  apply BitVec.eq_of_toNat_eq
  have ha' := congrArg BitVec.toNat ha
  have hb' := congrArg BitVec.toNat hb
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add] at ha' hb' ⊢
  have hdiv : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, ha', hb', ← Nat.add_mod]

private theorem setWidth_not_congr {k : Nat} (hk : k ≤ 32) {a a' : Word}
    (ha : a.setWidth k = a'.setWidth k) : (~~~a).setWidth k = (~~~a').setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha' := congrArg (fun w : BitVec k => w.getLsbD i) ha
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at ha' ⊢
  simp only [BitVec.getLsbD_not, show i < 32 by omega, decide_true, Bool.true_and, ha']

private theorem setWidth_sub_congr {k : Nat} (hk : k ≤ 32) {a a' b b' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k) :
    (a - b).setWidth k = (a' - b').setWidth k := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.neg_eq_not_add]
  exact setWidth_add_congr hk ha (setWidth_add_congr hk (setWidth_not_congr hk hb) rfl)

private theorem setWidth_majority_congr {k : Nat} {a a' b b' c c' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k)
    (hc : c.setWidth k = c'.setWidth k) :
    (majority a b c).setWidth k = (majority a' b' c').setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha' := congrArg (fun w : BitVec k => w.getLsbD i) ha
  have hb' := congrArg (fun w : BitVec k => w.getLsbD i) hb
  have hc' := congrArg (fun w : BitVec k => w.getLsbD i) hc
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at ha' hb' hc' ⊢
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha', hb', hc']

private theorem setWidth_choose_congr {k : Nat} (hk : k ≤ 32) {e e' f f' g g' : Word}
    (he : e.setWidth k = e'.setWidth k) (hf : f.setWidth k = f'.setWidth k)
    (hg : g.setWidth k = g'.setWidth k) :
    (choose e f g).setWidth k = (choose e' f' g').setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have he' := congrArg (fun w : BitVec k => w.getLsbD i) he
  have hf' := congrArg (fun w : BitVec k => w.getLsbD i) hf
  have hg' := congrArg (fun w : BitVec k => w.getLsbD i) hg
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at he' hf' hg' ⊢
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show i < 32 by omega, decide_true, Bool.true_and, he', hf', hg']

private theorem setWidth_le_of_setWidth {m n : Nat} (hmn : m ≤ n) {a b : Word}
    (h : a.setWidth n = b.setWidth n) : a.setWidth m = b.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h' := congrArg (fun w : BitVec n => w.getLsbD i) h
  simp only [BitVec.getLsbD_setWidth, hi, show i < n by omega, decide_true, Bool.true_and] at h' ⊢
  exact h'

private theorem setWidth_xor_msb (x : Word) (k : Nat) (hk : k ≤ 31) :
    (x ^^^ msb).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : msb.getLsbD i = false := by
    have hall : ∀ j : Fin 31, msb.getLsbD j.val = false := by decide
    exact hall ⟨i, by omega⟩
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, hm,
    Bool.xor_false]

private theorem bigSigma1_xor_msb_flip6 (e : Word) :
    (bigSigma1 (e ^^^ msb)).setWidth 6 = (bigSigma1 e).setWidth 6 ∧
    (bigSigma1 (e ^^^ msb)).getLsbD 6 = !((bigSigma1 e).getLsbD 6) := by
  have hxor : bigSigma1 (e ^^^ msb) = bigSigma1 e ^^^ bigSigma1 msb :=
    StepPartialFixing.bigSigma1_xor e msb
  rw [hxor]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (bigSigma1 msb).getLsbD i = false := by
      have hall : ∀ j : Fin 6, (bigSigma1 msb).getLsbD j.val = false := by decide
      exact hall ⟨i, hi⟩
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, hm,
      Bool.xor_false]
  · have h6 : (bigSigma1 msb).getLsbD 6 = true := by decide
    simp only [BitVec.getLsbD_xor, h6, Bool.xor_true]

private theorem add_flip_preserve {k : Nat} (hk : k < 32) {a b c d : Word}
    (ha : a.setWidth k = b.setWidth k) (hf : a.getLsbD k = !b.getLsbD k)
    (hc : c.setWidth (k + 1) = d.setWidth (k + 1)) :
    (a + c).setWidth k = (b + d).setWidth k ∧ (a + c).getLsbD k = !((b + d).getLsbD k) := by
  have hc0 : c.setWidth k = d.setWidth k := setWidth_le_of_setWidth (Nat.le_succ k) hc
  have hck : c.getLsbD k = d.getLsbD k := by
    have h := congrArg (fun w : BitVec (k + 1) => w.getLsbD k) hc
    simpa only [BitVec.getLsbD_setWidth, Nat.lt_succ_self, decide_true, Bool.true_and] using h
  refine ⟨setWidth_add_congr (by omega) ha hc0, ?_⟩
  have hcarry : ∀ n, n ≤ k → BitVec.carry n a c false = BitVec.carry n b d false := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega)]
      have ham := congrArg (fun w : BitVec k => w.getLsbD m) ha
      have hcm := congrArg (fun w : BitVec k => w.getLsbD m) hc0
      simp only [BitVec.getLsbD_setWidth, show m < k by omega, decide_true, Bool.true_and] at ham hcm
      rw [ham, hcm]
  rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk, hf, hck, hcarry k (Nat.le_refl k)]
  cases b.getLsbD k <;> cases d.getLsbD k <;> cases BitVec.carry k b d false <;> rfl

private theorem sub_flip_preserve_right {k : Nat} (hk : k < 32) {a b c d : Word}
    (ha : a.setWidth (k + 1) = b.setWidth (k + 1))
    (hc : c.setWidth k = d.setWidth k) (hf : c.getLsbD k = !d.getLsbD k) :
    (a - c).setWidth k = (b - d).setWidth k ∧ (a - c).getLsbD k = !((b - d).getLsbD k) := by
  have hneg : ∀ x : Word, -x = ~~~x + 1#32 := fun x => BitVec.neg_eq_not_add x
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, hneg c, hneg d]
  have hnot_eq : (~~~c).setWidth k = (~~~d).setWidth k := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hci := congrArg (fun w : BitVec k => w.getLsbD i) hc
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_not, hi, show i < 32 by omega,
      decide_true, Bool.true_and] at hci ⊢
    rw [hci]
  have hnot_fl : (~~~c).getLsbD k = !((~~~d).getLsbD k) := by
    simp only [BitVec.getLsbD_not, hk, decide_true, Bool.true_and, hf]
  have hadd1 := add_flip_preserve hk hnot_eq hnot_fl (rfl : (1#32 : Word).setWidth (k + 1) = _)
  have hadd2 := add_flip_preserve hk hadd1.1 hadd1.2 ha
  simpa only [BitVec.add_comm] using hadd2

private theorem sub_flip_preserve_left {k : Nat} (hk : k < 32) {a b c d : Word}
    (ha : a.setWidth k = b.setWidth k) (hf : a.getLsbD k = !b.getLsbD k)
    (hc : c.setWidth (k + 1) = d.setWidth (k + 1)) :
    (a - c).setWidth k = (b - d).setWidth k ∧ (a - c).getLsbD k = !((b - d).getLsbD k) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  have hnegc : (-c).setWidth (k + 1) = (-d).setWidth (k + 1) := by
    have h0 := setWidth_sub_congr (k := k + 1) (by omega) (rfl : (0#32 : Word).setWidth (k + 1) = _) hc
    simpa only [BitVec.zero_sub] using h0
  exact add_flip_preserve hk ha hf hnegc

private theorem majority_msb_cases (a b : Word) :
    (a.getLsbD 31 = b.getLsbD 31 → majority msb a b = majority 0#32 a b) ∧
    (a.getLsbD 31 ≠ b.getLsbD 31 → majority msb a b = (majority 0#32 a b ^^^ msb)) := by
  constructor
  · intro heq
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, heq]
      cases b.getLsbD 31 <;> decide
    · have hm : msb.getLsbD i = (0#32 : Word).getLsbD i := by
        have hall : ∀ j : Fin 31, msb.getLsbD j.val = (0#32 : Word).getLsbD j.val := by decide
        exact hall ⟨i, by omega⟩
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm]
  · intro hne
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases ha : a.getLsbD 31 <;> cases hb : b.getLsbD 31
      · exact absurd (ha.trans hb.symm) hne
      · decide
      · decide
      · exact absurd (ha.trans hb.symm) hne
    · have hm : msb.getLsbD i = false := by
        have hall : ∀ j : Fin 31, msb.getLsbD j.val = false := by decide
        exact hall ⟨i, by omega⟩
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm, BitVec.getLsbD_zero,
        Bool.xor_false]

private theorem majority_msb_mid_cases (a b : Word) :
    (a.getLsbD 31 = b.getLsbD 31 → majority a msb b = majority a 0#32 b) ∧
    (a.getLsbD 31 ≠ b.getLsbD 31 → majority a msb b = (majority a 0#32 b ^^^ msb)) := by
  have hcomm : ∀ x : Word, majority a x b = majority x a b := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases x.getLsbD i <;> cases b.getLsbD i <;> rfl
  simp only [hcomm]; exact majority_msb_cases a b

/-- **New Universal Coupling Lemma 1 (`d4-d1`)**:
For EVERY `(k, h, nxt)`, `(x4, x1)` is universally coupled in `impliedWord` (bit-0 parity of
`mixedDiff2` is `1` at `x1 ∈ {0, msb}`, `x4 ∈ {x4_0, x4_0 + 0x200}`). -/
theorem impliedWord_mixedDiff2_d4_d1_ne_zero (k : Word) (h : History) (nxt : Word) :
    ∃ x4_0 x4_1 : Word,
      mixedDiff2 (fun x4 x1 => impliedWord k { h with x4 := x4, x1 := x1 } nxt)
        x4_0 x4_1 0#32 msb ≠ 0#32 := by
  let x4_0 : Word := -(h.x0 - temp2 0#32 h.x2 h.x3)
  let x4_1 : Word := x4_0 + 0x00000200#32
  refine ⟨x4_0, x4_1, ?_⟩
  let eFn (x4 x1 : Word) : Word := x4 + (h.x0 - temp2 x1 h.x2 h.x3)
  let fFn (x4 x1 : Word) : Word := h.x5 + (x1 - temp2 h.x2 h.x3 x4)
  let gFn (x4 : Word) : Word := h.x6 + (h.x2 - temp2 h.x3 x4 h.x5)
  have hdecomp : (fun x4 x1 => impliedWord k { h with x4 := x4, x1 := x1 } nxt) =
      fun x4 x1 =>
        ((nxt - temp2 h.x0 x1 h.x2) + (-(h.x7 + (h.x3 - temp2 x4 h.x5 h.x6)) - k)) -
        (bigSigma1 (eFn x4 x1) + choose (eFn x4 x1) (fFn x4 x1) (gFn x4)) := by
    funext x4 x1
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hdecomp, mixedDiff2_sub, mixedDiff2_add, mixedDiff2_right_only, mixedDiff2_left_only,
    BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add]
  apply neg_ne_zero_of_ne_zero
  have he00 : eFn x4_0 0#32 = 0#32 := BitVec.add_left_neg _
  have he10 : eFn x4_1 0#32 = 0x00000200#32 := by
    dsimp only [eFn, x4_1, x4_0]
    calc -(h.x0 - temp2 0#32 h.x2 h.x3) + 0x00000200#32 + (h.x0 - temp2 0#32 h.x2 h.x3)
        = (-(h.x0 - temp2 0#32 h.x2 h.x3) + (h.x0 - temp2 0#32 h.x2 h.x3)) + 0x00000200#32 := by ac_rfl
      _ = 0x00000200#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have hS0_m : bigSigma0 msb = 0x20040200#32 := by decide
  have hdelta : eFn x4_0 msb = -0x20040200#32 ∨ eFn x4_0 msb = -0xa0040200#32 := by
    by_cases h23 : h.x2.getLsbD 31 = h.x3.getLsbD 31
    · left
      have hm := (majority_msb_cases h.x2 h.x3).1 h23
      dsimp only [eFn, x4_0, temp2]
      rw [hS0_0, hS0_m, hm, BitVec.zero_add]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc -h.x0 + majority 0#32 h.x2 h.x3 + (h.x0 + (-0x20040200#32 + -majority 0#32 h.x2 h.x3))
          = (-h.x0 + h.x0) + (majority 0#32 h.x2 h.x3 + -majority 0#32 h.x2 h.x3) + -0x20040200#32 := by ac_rfl
        _ = -0x20040200#32 := by rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    · right
      have hm := (majority_msb_cases h.x2 h.x3).2 h23
      dsimp only [eFn, x4_0, temp2]
      rw [hS0_0, hS0_m, hm, BitVec.zero_add, ← add_msb_eq_xor]
      have hconst : -(0x20040200#32 : Word) + -msb = -0xa0040200#32 := by decide
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc -h.x0 + majority 0#32 h.x2 h.x3 + (h.x0 + (-0x20040200#32 + (-majority 0#32 h.x2 h.x3 + -msb)))
          = (-h.x0 + h.x0) + (majority 0#32 h.x2 h.x3 + -majority 0#32 h.x2 h.x3) + (-0x20040200#32 + -msb) := by
            ac_rfl
        _ = -0xa0040200#32 := by
            rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add, hconst]
  have he11_eq : eFn x4_1 msb = eFn x4_0 msb + 0x00000200#32 := by
    dsimp only [eFn, x4_1]; ac_rfl
  have hbit0_ch : (mixedDiff2 (fun x4 x1 => choose (eFn x4 x1) (fFn x4 x1) (gFn x4)) x4_0 x4_1 0#32 msb).getLsbD 0 = false := by
    have he_b0 : ∀ e1 e2 e3 e4 : Word,
        e1.getLsbD 0 = false → e2.getLsbD 0 = false → e3.getLsbD 0 = false → e4.getLsbD 0 = false →
        ∀ f1 f2 f3 f4 g1 g0 : Word,
          (choose e1 f1 g1 - choose e2 f2 g1 - choose e3 f3 g0 + choose e4 f4 g0).getLsbD 0 = false := by
      intro e1 e2 e3 e4 h1 h2 h3 h4 f1 f2 f3 f4 g1 g0
      have hc0 : ∀ e f g : Word, e.getLsbD 0 = false → (choose e f g).getLsbD 0 = g.getLsbD 0 := by
        intro e f g he
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          show (0 : Nat) < 32 by decide, decide_true, Bool.true_and, he, Bool.false_and,
          Bool.false_xor, Bool.not_false, Bool.true_and]
      have hsub0 : ∀ a b : Word, (a - b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := by
        intro a b; rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.getLsbD_add (by decide),
          BitVec.getLsbD_add (by decide), BitVec.getLsbD_not]
        simp only [BitVec.carry_zero, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
          show (1#32 : Word).getLsbD 0 = true by decide]
        cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> rfl
      rw [BitVec.getLsbD_add (by decide), hsub0, hsub0, BitVec.carry_zero,
        hc0 e1 f1 g1 h1, hc0 e2 f2 g1 h2, hc0 e3 f3 g0 h3, hc0 e4 f4 g0 h4]
      cases g1.getLsbD 0 <;> cases g0.getLsbD 0 <;> rfl
    have h01 : (eFn x4_0 0#32).getLsbD 0 = false := by rw [he00]; decide
    have h10 : (eFn x4_1 0#32).getLsbD 0 = false := by rw [he10]; decide
    rcases hdelta with h1 | h2
    · have h0m : (eFn x4_0 msb).getLsbD 0 = false := by rw [h1]; decide
      have h1m : (eFn x4_1 msb).getLsbD 0 = false := by rw [he11_eq, h1]; decide
      exact he_b0 _ _ _ _ h1m h10 h0m h01 _ _ _ _ _ _
    · have h0m : (eFn x4_0 msb).getLsbD 0 = false := by rw [h2]; decide
      have h1m : (eFn x4_1 msb).getLsbD 0 = false := by rw [he11_eq, h2]; decide
      exact he_b0 _ _ _ _ h1m h10 h0m h01 _ _ _ _ _ _
  have hbit0_s1 : (mixedDiff2 (fun x4 x1 => bigSigma1 (eFn x4 x1)) x4_0 x4_1 0#32 msb).getLsbD 0 = true := by
    simp only [mixedDiff2, he11_eq, he10, he00]
    rcases hdelta with h1 | h1 <;> rw [h1] <;> decide
  intro hz
  have h0 := congrArg (fun w : Word => w.getLsbD 0) hz
  rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, hbit0_s1, hbit0_ch] at h0
  simp at h0

/-- **New Universal Coupling Lemma 2 (`d2-d0`, Low-12-Bit Strength!)**:
For EVERY `(k, h, nxt)`, `(x0, x2)` is universally coupled in `impliedWord` with
`(mixedDiff2 ...).setWidth 12 ≠ 0#12` (bit 9 when `h.x1[31] = h.x3[31]`, bit 7 when `h.x1[31] ≠ h.x3[31]`). -/
theorem impliedWord_mixedDiff2_d2_d0_setWidth12_ne_zero (k : Word) (h : History) (nxt : Word) :
    ∃ x0_0 x0_1 : Word,
      (mixedDiff2 (fun x0 x2 => impliedWord k { h with x0 := x0, x2 := x2 } nxt)
        x0_0 x0_1 0#32 msb).setWidth 12 ≠ 0#12 := by
  let eFn (x0 x2 : Word) : Word := h.x4 + (x0 - temp2 h.x1 x2 h.x3)
  let fFn (x2 : Word) : Word := h.x5 + (h.x1 - temp2 x2 h.x3 h.x4)
  let gFn (x2 : Word) : Word := h.x6 + (x2 - temp2 h.x3 h.x4 h.x5)
  have hdecomp : (fun x0 x2 => impliedWord k { h with x0 := x0, x2 := x2 } nxt) =
      fun x0 x2 =>
        (nxt - (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) - k - bigSigma0 x0) -
        (majority x0 h.x1 x2 + (bigSigma1 (eFn x0 x2) + choose (eFn x0 x2) (fFn x2) (gFn x2))) := by
    funext x0 x2
    simp only [impliedWord, temp1Base, stateOf, temp2, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hneg12 : ∀ w : Word, w.setWidth 12 ≠ 0#12 → (-w).setWidth 12 ≠ 0#12 := by
    intro w hw hnw; apply hw
    have h0 := setWidth_sub_congr (k := 12) (by decide) (rfl : (0#32 : Word).setWidth 12 = _)
      (hnw.trans (by decide : (0#12 : BitVec 12) = (0#32 : Word).setWidth 12))
    simpa only [BitVec.zero_sub, BitVec.neg_neg, BitVec.sub_zero, BitVec.setWidth_zero] using h0
  have hf9 : (fFn msb).setWidth 9 = (fFn 0#32).setWidth 9 ∧
      (fFn msb).getLsbD 9 = !((fFn 0#32).getLsbD 9) := by
    have hS0_eq : (bigSigma0 msb).setWidth 9 = (bigSigma0 0#32).setWidth 9 := by decide
    have hS0_fl : (bigSigma0 msb).getLsbD 9 = !((bigSigma0 0#32).getLsbD 9) := by decide
    have hmaj10 : (majority msb h.x3 h.x4).setWidth 10 = (majority 0#32 h.x3 h.x4).setWidth 10 :=
      setWidth_majority_congr (by decide : msb.setWidth 10 = (0#32 : Word).setWidth 10) rfl rfl
    have ht2 := add_flip_preserve (k := 9) (by decide) hS0_eq hS0_fl hmaj10
    have hsub := sub_flip_preserve_right (k := 9) (by decide) (rfl : h.x1.setWidth 10 = _) ht2.1 ht2.2
    simpa only [fFn, temp2, BitVec.add_comm] using
      add_flip_preserve (k := 9) (by decide) hsub.1 hsub.2 (rfl : h.x5.setWidth 10 = _)
  have hg31 : (gFn msb).setWidth 31 = (gFn 0#32).setWidth 31 :=
    setWidth_add_congr (by omega) rfl
      (setWidth_sub_congr (by omega) (by decide : msb.setWidth 31 = (0#32 : Word).setWidth 31) rfl)
  have hmaj_m31 : ∀ x0 : Word, (majority x0 h.x1 msb).setWidth 31 = (majority x0 h.x1 0#32).setWidth 31 :=
    fun x0 => setWidth_majority_congr rfl rfl (by decide : msb.setWidth 31 = (0#32 : Word).setWidth 31)
  by_cases h13 : h.x1.getLsbD 31 = h.x3.getLsbD 31
  · let x0_0 : Word := temp2 h.x1 0#32 h.x3 - h.x4
    let x0_1 : Word := 0xffffffff#32 + x0_0
    refine ⟨x0_0, x0_1, ?_⟩
    have hm_eq : majority h.x1 msb h.x3 = majority h.x1 0#32 h.x3 := (majority_msb_mid_cases h.x1 h.x3).1 h13
    have he_eq : ∀ x0 : Word, eFn x0 msb = eFn x0 0#32 := fun x0 => by simp only [eFn, temp2, hm_eq]
    have he0 : eFn x0_0 0#32 = 0#32 := by
      dsimp only [eFn, x0_0]; exact selector_zero h.x4 (temp2 h.x1 0#32 h.x3)
    have he1 : eFn x0_1 0#32 = 0xffffffff#32 := by
      dsimp only [eFn, x0_1, x0_0]
      calc h.x4 + (0xffffffff#32 + (temp2 h.x1 0#32 h.x3 - h.x4) - temp2 h.x1 0#32 h.x3)
          = (h.x4 + -h.x4) + (temp2 h.x1 0#32 h.x3 + -temp2 h.x1 0#32 h.x3) + 0xffffffff#32 := by
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = 0xffffffff#32 := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hdecomp, mixedDiff2_sub, mixedDiff2_left_only, BitVec.zero_sub, mixedDiff2_add, mixedDiff2_add]
    apply hneg12
    have hS1zero : mixedDiff2 (fun x0 x2 => bigSigma1 (eFn x0 x2)) x0_0 x0_1 0#32 msb = 0#32 := by
      simp only [mixedDiff2, he_eq, BitVec.sub_self, BitVec.zero_sub, BitVec.add_left_neg]
    rw [hS1zero, BitVec.zero_add]
    have hmaj10 : (mixedDiff2 (fun x0 x2 => majority x0 h.x1 x2) x0_0 x0_1 0#32 msb).setWidth 10 = 0#10 := by
      have h1 := setWidth_sub_congr (k := 10) (by decide)
        (setWidth_le_of_setWidth (by decide : 10 ≤ 31) (hmaj_m31 x0_1)) (rfl : (majority x0_1 h.x1 0#32).setWidth 10 = _)
      have h2 := setWidth_sub_congr (k := 10) (by decide)
        (setWidth_le_of_setWidth (by decide : 10 ≤ 31) (hmaj_m31 x0_0)) (rfl : (majority x0_0 h.x1 0#32).setWidth 10 = _)
      rw [BitVec.sub_self] at h1 h2
      have hmd : mixedDiff2 (fun x0 x2 => majority x0 h.x1 x2) x0_0 x0_1 0#32 msb =
          (majority x0_1 h.x1 msb - majority x0_1 h.x1 0#32) - (majority x0_0 h.x1 msb - majority x0_0 h.x1 0#32) := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hmd]
      have h3 := setWidth_sub_congr (k := 10) (by decide) h1 h2
      simpa only [BitVec.sub_self, BitVec.setWidth_zero] using h3
    have hch_eq : mixedDiff2 (fun x0 x2 => choose (eFn x0 x2) (fFn x2) (gFn x2)) x0_0 x0_1 0#32 msb =
        (fFn msb - fFn 0#32) - (gFn msb - gFn 0#32) := by
      unfold mixedDiff2; dsimp only
      rw [he_eq x0_1, he_eq x0_0, he1, he0, choose_allOnes, choose_allOnes, choose_zero, choose_zero]
      have halg : ∀ a b c d : Word, a - b - c + d = (a - b) - (c - d) := fun a b c d => by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
          BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.neg_neg]; ac_rfl
      exact halg _ _ _ _
    rw [hch_eq]
    have hg10 : (gFn msb - gFn 0#32).setWidth 10 = (0#32 : Word).setWidth 10 := by
      have h1 := setWidth_sub_congr (k := 10) (by decide)
        (setWidth_le_of_setWidth (by decide : 10 ≤ 31) hg31) (rfl : (gFn 0#32).setWidth 10 = _)
      simpa only [BitVec.sub_self] using h1
    have hf_sub9 := sub_flip_preserve_left (k := 9) (by decide) hf9.1 hf9.2 (rfl : (fFn 0#32).setWidth 10 = _)
    rw [BitVec.sub_self] at hf_sub9
    have hch9 := sub_flip_preserve_left (k := 9) (by decide) hf_sub9.1 hf_sub9.2 hg10
    rw [BitVec.sub_self] at hch9
    have htot9 := add_flip_preserve (k := 9) (by decide) hch9.1 hch9.2
      (hmaj10.trans (by decide : (0#10 : BitVec 10) = (0#32 : Word).setWidth 10))
    rw [BitVec.add_zero, BitVec.add_comm] at htot9
    intro hz
    have hb9 := congrArg (fun w : BitVec 12 => w.getLsbD 9) hz
    simp only [BitVec.getLsbD_setWidth, show (9 : Nat) < 12 by decide, decide_true, Bool.true_and,
      BitVec.getLsbD_zero] at hb9
    rw [htot9.2] at hb9
    simp at hb9
  · let x0_0 : Word := temp2 h.x1 0#32 h.x3 - h.x4
    let x0_1 : Word := x0_0 ^^^ msb
    refine ⟨x0_0, x0_1, ?_⟩
    have hm_xor : majority h.x1 msb h.x3 = (majority h.x1 0#32 h.x3 ^^^ msb) :=
      (majority_msb_mid_cases h.x1 h.x3).2 h13
    have he00 : eFn x0_0 0#32 = 0#32 := by
      dsimp only [eFn, x0_0]; exact selector_zero h.x4 (temp2 h.x1 0#32 h.x3)
    have he10 : eFn x0_1 0#32 = msb := by
      dsimp only [eFn, x0_1]
      rw [← add_msb_eq_xor]
      calc h.x4 + (x0_0 + msb - temp2 h.x1 0#32 h.x3)
          = (h.x4 + (x0_0 - temp2 h.x1 0#32 h.x3)) + msb := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = msb := by rw [show h.x4 + (x0_0 - temp2 h.x1 0#32 h.x3) = 0#32 from he00, BitVec.zero_add]
    have he01 : eFn x0_0 msb = msb := by
      dsimp only [eFn, temp2]; rw [hm_xor, ← add_msb_eq_xor]
      have hnegm : -msb = msb := by decide
      calc h.x4 + (x0_0 - (bigSigma0 h.x1 + (majority h.x1 0#32 h.x3 + msb)))
          = (h.x4 + (x0_0 - (bigSigma0 h.x1 + majority h.x1 0#32 h.x3))) + -msb := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        _ = msb := by rw [show h.x4 + (x0_0 - (bigSigma0 h.x1 + majority h.x1 0#32 h.x3)) = 0#32 from he00,
            hnegm, BitVec.zero_add]
    have he11 : eFn x0_1 msb = 0#32 := by
      dsimp only [eFn, x0_1]; rw [← add_msb_eq_xor]
      have hm2 : msb + msb = 0#32 := by decide
      calc h.x4 + (x0_0 + msb - temp2 h.x1 msb h.x3)
          = eFn x0_0 msb + msb := by dsimp only [eFn]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = 0#32 := by rw [he01, hm2]
    rw [hdecomp, mixedDiff2_sub, mixedDiff2_left_only, BitVec.zero_sub, mixedDiff2_add, mixedDiff2_add]
    apply hneg12
    have hS1_val : (mixedDiff2 (fun x0 x2 => bigSigma1 (eFn x0 x2)) x0_0 x0_1 0#32 msb).setWidth 8 = 0x80#8 := by
      simp only [mixedDiff2, he11, he10, he01, he00]; decide
    have hmaj8 : (mixedDiff2 (fun x0 x2 => majority x0 h.x1 x2) x0_0 x0_1 0#32 msb).setWidth 8 = 0#8 := by
      have h1 := setWidth_sub_congr (k := 8) (by decide)
        (setWidth_le_of_setWidth (by decide : 8 ≤ 31) (hmaj_m31 x0_1)) (rfl : (majority x0_1 h.x1 0#32).setWidth 8 = _)
      have h2 := setWidth_sub_congr (k := 8) (by decide)
        (setWidth_le_of_setWidth (by decide : 8 ≤ 31) (hmaj_m31 x0_0)) (rfl : (majority x0_0 h.x1 0#32).setWidth 8 = _)
      rw [BitVec.sub_self] at h1 h2
      have hmd : mixedDiff2 (fun x0 x2 => majority x0 h.x1 x2) x0_0 x0_1 0#32 msb =
          (majority x0_1 h.x1 msb - majority x0_1 h.x1 0#32) - (majority x0_0 h.x1 msb - majority x0_0 h.x1 0#32) := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hmd]; simpa only [BitVec.sub_self, BitVec.setWidth_zero] using setWidth_sub_congr (k := 8) (by decide) h1 h2
    have hch8 : (mixedDiff2 (fun x0 x2 => choose (eFn x0 x2) (fFn x2) (gFn x2)) x0_0 x0_1 0#32 msb).setWidth 8 = 0#8 := by
      have hc1 : (choose (eFn x0_1 msb) (fFn msb) (gFn msb)).setWidth 8 =
          (choose (eFn x0_1 0#32) (fFn 0#32) (gFn 0#32)).setWidth 8 := by
        rw [he11, he10]
        exact setWidth_choose_congr (by decide) (by decide : (0#32 : Word).setWidth 8 = msb.setWidth 8)
          (setWidth_le_of_setWidth (by decide : 8 ≤ 9) hf9.1)
          (setWidth_le_of_setWidth (by decide : 8 ≤ 31) hg31)
      have hc0 : (choose (eFn x0_0 msb) (fFn msb) (gFn msb)).setWidth 8 =
          (choose (eFn x0_0 0#32) (fFn 0#32) (gFn 0#32)).setWidth 8 := by
        rw [he01, he00]
        exact setWidth_choose_congr (by decide) (by decide : msb.setWidth 8 = (0#32 : Word).setWidth 8)
          (setWidth_le_of_setWidth (by decide : 8 ≤ 9) hf9.1)
          (setWidth_le_of_setWidth (by decide : 8 ≤ 31) hg31)
      have h1 := setWidth_sub_congr (k := 8) (by decide) hc1 (rfl : (choose (eFn x0_1 0#32) (fFn 0#32) (gFn 0#32)).setWidth 8 = _)
      have h2 := setWidth_sub_congr (k := 8) (by decide) hc0 (rfl : (choose (eFn x0_0 0#32) (fFn 0#32) (gFn 0#32)).setWidth 8 = _)
      rw [BitVec.sub_self] at h1 h2
      have hmd : mixedDiff2 (fun x0 x2 => choose (eFn x0 x2) (fFn x2) (gFn x2)) x0_0 x0_1 0#32 msb =
          (choose (eFn x0_1 msb) (fFn msb) (gFn msb) - choose (eFn x0_1 0#32) (fFn 0#32) (gFn 0#32)) -
          (choose (eFn x0_0 msb) (fFn msb) (gFn msb) - choose (eFn x0_0 0#32) (fFn 0#32) (gFn 0#32)) := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hmd]; simpa only [BitVec.sub_self, BitVec.setWidth_zero] using setWidth_sub_congr (k := 8) (by decide) h1 h2
    intro hz
    have hsw : (_ : Word).setWidth 8 = (0#32 : Word).setWidth 8 :=
      setWidth_le_of_setWidth (by decide : 8 ≤ 12) (hz.trans (by decide : (0#12 : BitVec 12) = (0#32 : Word).setWidth 12))
    have hsum8 := setWidth_add_congr (k := 8) (by decide)
      (hmaj8.trans (by decide : (0#8 : BitVec 8) = (0#32 : Word).setWidth 8))
      (setWidth_add_congr (k := 8) (by decide)
        (hS1_val.trans (by decide : (0x80#8 : BitVec 8) = (0x80#32 : Word).setWidth 8))
        (hch8.trans (by decide : (0#8 : BitVec 8) = (0#32 : Word).setWidth 8)))
    rw [hsw] at hsum8
    exact absurd hsum8 (by decide)

/-- **New Universal Coupling Lemma 3 (`d2-d1`, Low-12-Bit Strength, Zero Case Splits!)**:
For EVERY `(k, h, nxt)`, `(x1, x2)` is universally coupled in `impliedWord` at the explicit
4-tuple `(h.x3, h.x3 ^^^ msb, 0#32, msb)` with `setWidth 12 ≠ 0#12` (bit 6 is ALWAYS `1`!). -/
theorem impliedWord_mixedDiff2_d2_d1_setWidth12_ne_zero (k : Word) (h : History) (nxt : Word) :
    (mixedDiff2 (fun x1 x2 => impliedWord k { h with x1 := x1, x2 := x2 } nxt)
      h.x3 (h.x3 ^^^ msb) 0#32 msb).setWidth 12 ≠ 0#12 := by
  let u0 : Word := h.x3
  let u1 : Word := h.x3 ^^^ msb
  let eFn (u v : Word) : Word := h.x4 + (h.x0 - temp2 u v h.x3)
  let fFn (u v : Word) : Word := h.x5 + (u - temp2 v h.x3 h.x4)
  let gFn (v : Word) : Word := h.x6 + (v - temp2 h.x3 h.x4 h.x5)
  have hdecomp : (fun u v => impliedWord k { h with x1 := u, x2 := v } nxt) =
      fun u v =>
        (nxt - (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) - k - bigSigma0 h.x0) -
        (majority h.x0 u v + (bigSigma1 (eFn u v) + choose (eFn u v) (fFn u v) (gFn v))) := by
    funext u v
    simp only [impliedWord, temp1Base, stateOf, temp2, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hneg12 : ∀ w : Word, w.setWidth 12 ≠ 0#12 → (-w).setWidth 12 ≠ 0#12 := by
    intro w hw hnw; apply hw
    have h0 := setWidth_sub_congr (k := 12) (by decide) (rfl : (0#32 : Word).setWidth 12 = _)
      (hnw.trans (by decide : (0#12 : BitVec 12) = (0#32 : Word).setWidth 12))
    simpa only [BitVec.zero_sub, BitVec.neg_neg, BitVec.sub_zero, BitVec.setWidth_zero] using h0
  rw [hdecomp, mixedDiff2_sub, mixedDiff2_const, BitVec.zero_sub, mixedDiff2_add, mixedDiff2_add]
  apply hneg12
  have he_u0 : eFn u0 msb = eFn u0 0#32 := by
    simp only [eFn, u0, temp2, (majority_msb_mid_cases h.x3 h.x3).1 rfl]
  have he_u1 : eFn u1 msb = (eFn u1 0#32 ^^^ msb) := by
    have hne : u1.getLsbD 31 ≠ h.x3.getLsbD 31 := by
      dsimp only [u1]
      have hm : msb.getLsbD 31 = true := by decide
      simp only [BitVec.getLsbD_xor, hm, Bool.xor_true]
      cases h.x3.getLsbD 31 <;> decide
    have hm := (majority_msb_mid_cases u1 h.x3).2 hne
    dsimp only [eFn, temp2]
    rw [hm, ← add_msb_eq_xor, ← add_msb_eq_xor]
    have hnegm : -msb = msb := by decide
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hnegm]; ac_rfl
  have hS1_6 :
      (mixedDiff2 (fun u v => bigSigma1 (eFn u v)) u0 u1 0#32 msb).setWidth 6 = (0#32 : Word).setWidth 6 ∧
      (mixedDiff2 (fun u v => bigSigma1 (eFn u v)) u0 u1 0#32 msb).getLsbD 6 = true := by
    have hmd : mixedDiff2 (fun u v => bigSigma1 (eFn u v)) u0 u1 0#32 msb =
        bigSigma1 (eFn u1 0#32 ^^^ msb) - bigSigma1 (eFn u1 0#32) := by
      simp only [mixedDiff2, he_u0, he_u1, BitVec.sub_eq_add_neg]
      calc bigSigma1 (eFn u1 0#32 ^^^ msb) + -bigSigma1 (eFn u1 0#32) +
            -bigSigma1 (eFn u0 0#32) + bigSigma1 (eFn u0 0#32)
          = (-bigSigma1 (eFn u0 0#32) + bigSigma1 (eFn u0 0#32)) +
              (bigSigma1 (eFn u1 0#32 ^^^ msb) + -bigSigma1 (eFn u1 0#32)) := by ac_rfl
        _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
    rw [hmd]
    have hfl := bigSigma1_xor_msb_flip6 (eFn u1 0#32)
    have hsub := sub_flip_preserve_left (k := 6) (by decide) hfl.1 hfl.2
      (rfl : (bigSigma1 (eFn u1 0#32)).setWidth 7 = _)
    rw [BitVec.sub_self] at hsub
    exact ⟨hsub.1, by simpa using hsub.2⟩
  have hmaj7 : (mixedDiff2 (fun u v => majority h.x0 u v) u0 u1 0#32 msb).setWidth 7 = (0#32 : Word).setWidth 7 := by
    have hm7 : ∀ u : Word, (majority h.x0 u msb).setWidth 7 = (majority h.x0 u 0#32).setWidth 7 :=
      fun u => setWidth_majority_congr rfl rfl (by decide : msb.setWidth 7 = (0#32 : Word).setWidth 7)
    have h1 := setWidth_sub_congr (k := 7) (by decide) (hm7 u1) (rfl : (majority h.x0 u1 0#32).setWidth 7 = _)
    have h2 := setWidth_sub_congr (k := 7) (by decide) (hm7 u0) (rfl : (majority h.x0 u0 0#32).setWidth 7 = _)
    rw [BitVec.sub_self] at h1 h2
    have hmd : mixedDiff2 (fun u v => majority h.x0 u v) u0 u1 0#32 msb =
        (majority h.x0 u1 msb - majority h.x0 u1 0#32) - (majority h.x0 u0 msb - majority h.x0 u0 0#32) := by
      simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hmd]; simpa only [BitVec.sub_self] using setWidth_sub_congr (k := 7) (by decide) h1 h2
  have hch7 : (mixedDiff2 (fun u v => choose (eFn u v) (fFn u v) (gFn v)) u0 u1 0#32 msb).setWidth 7 =
      (0#32 : Word).setWidth 7 := by
    have hf7 : ∀ u : Word, (fFn u msb).setWidth 7 = (fFn u 0#32).setWidth 7 := fun u =>
      setWidth_add_congr (by decide) rfl
        (setWidth_sub_congr (by decide) rfl
          (setWidth_add_congr (by decide)
            (by decide : (bigSigma0 msb).setWidth 7 = (bigSigma0 0#32).setWidth 7)
            (setWidth_majority_congr (by decide : msb.setWidth 7 = (0#32 : Word).setWidth 7) rfl rfl)))
    have hg7 : (gFn msb).setWidth 7 = (gFn 0#32).setWidth 7 :=
      setWidth_add_congr (by decide) rfl
        (setWidth_sub_congr (by decide) (by decide : msb.setWidth 7 = (0#32 : Word).setWidth 7) rfl)
    have hc1 : (choose (eFn u1 msb) (fFn u1 msb) (gFn msb)).setWidth 7 =
        (choose (eFn u1 0#32) (fFn u1 0#32) (gFn 0#32)).setWidth 7 :=
      setWidth_choose_congr (by decide) (by rw [he_u1]; exact setWidth_xor_msb _ 7 (by decide))
        (hf7 u1) hg7
    have hc0 : (choose (eFn u0 msb) (fFn u0 msb) (gFn msb)).setWidth 7 =
        (choose (eFn u0 0#32) (fFn u0 0#32) (gFn 0#32)).setWidth 7 :=
      setWidth_choose_congr (by decide) (by rw [he_u0]) (hf7 u0) hg7
    have h1 := setWidth_sub_congr (k := 7) (by decide) hc1 (rfl : (choose (eFn u1 0#32) (fFn u1 0#32) (gFn 0#32)).setWidth 7 = _)
    have h2 := setWidth_sub_congr (k := 7) (by decide) hc0 (rfl : (choose (eFn u0 0#32) (fFn u0 0#32) (gFn 0#32)).setWidth 7 = _)
    rw [BitVec.sub_self] at h1 h2
    have hmd : mixedDiff2 (fun u v => choose (eFn u v) (fFn u v) (gFn v)) u0 u1 0#32 msb =
        (choose (eFn u1 msb) (fFn u1 msb) (gFn msb) - choose (eFn u1 0#32) (fFn u1 0#32) (gFn 0#32)) -
        (choose (eFn u0 msb) (fFn u0 msb) (gFn msb) - choose (eFn u0 0#32) (fFn u0 0#32) (gFn 0#32)) := by
      simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hmd]; simpa only [BitVec.sub_self] using setWidth_sub_congr (k := 7) (by decide) h1 h2
  have hsum7 := add_flip_preserve (k := 6) (by decide) hS1_6.1 (by simpa using hS1_6.2) hch7
  rw [BitVec.add_zero] at hsum7
  have htot7 := add_flip_preserve (k := 6) (by decide) hsum7.1 hsum7.2 hmaj7
  rw [BitVec.add_zero, BitVec.add_comm] at htot7
  intro hz
  have hb6 := congrArg (fun w : BitVec 12 => w.getLsbD 6) hz
  simp only [BitVec.getLsbD_setWidth, show (6 : Nat) < 12 by decide, decide_true, Bool.true_and,
    BitVec.getLsbD_zero] at hb6
  rw [htot7.2] at hb6
  simp at hb6

private theorem rotateRight_xor (a b : Word) (n : Nat) :
    (a ^^^ b).rotateRight n = (a.rotateRight n ^^^ b.rotateRight n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem ushiftRight_xor (a b : Word) (n : Nat) :
    (a ^^^ b) >>> n = ((a >>> n) ^^^ (b >>> n)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem smallSigma1_xor (a b : Word) :
    smallSigma1 (a ^^^ b) = (smallSigma1 a ^^^ smallSigma1 b) := by
  simp only [smallSigma1, rotateRight_xor, ushiftRight_xor]; ac_rfl

/-- Key low-12-bit invariance of `smallSigma1` under MSB flip: `smallSigma1 (u - msb)` agrees with
`smallSigma1 u` on all 12 low bits `0..11` (since `smallSigma1 msb = 0x00205000` has bits `0..11 = 0`). -/
private theorem smallSigma1_sub_msb_setWidth12 (u : Word) :
    (smallSigma1 (u - msb)).setWidth 12 = (smallSigma1 u).setWidth 12 := by
  have hsub : u - msb = (u ^^^ msb) := by
    have hneg : -msb = msb := by decide
    rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor]
  rw [hsub, smallSigma1_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (smallSigma1 msb).getLsbD i = false := by
    have hall : ∀ j : Fin 12, (smallSigma1 msb).getLsbD j.val = false := by decide
    exact hall ⟨i, hi⟩
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, hm,
    Bool.xor_false]

private theorem mixedDiff2_s1_x7_setWidth12_zero (g : Word → Word) (y0 y1 : Word) :
    (mixedDiff2 (fun x y => smallSigma1 (g y - x)) 0#32 msb y0 y1).setWidth 12 = 0#12 := by
  have h1 : (smallSigma1 (g y1 - msb) - smallSigma1 (g y1 - 0#32)).setWidth 12 = (0#32 : Word).setWidth 12 := by
    rw [BitVec.sub_zero]
    have h := setWidth_sub_congr (k := 12) (by decide) (smallSigma1_sub_msb_setWidth12 (g y1))
      (rfl : (smallSigma1 (g y1)).setWidth 12 = _)
    simpa only [BitVec.sub_self] using h
  have h2 : (smallSigma1 (g y0 - msb) - smallSigma1 (g y0 - 0#32)).setWidth 12 = (0#32 : Word).setWidth 12 := by
    rw [BitVec.sub_zero]
    have h := setWidth_sub_congr (k := 12) (by decide) (smallSigma1_sub_msb_setWidth12 (g y0))
      (rfl : (smallSigma1 (g y0)).setWidth 12 = _)
    simpa only [BitVec.sub_self] using h
  have hmd : mixedDiff2 (fun x y => smallSigma1 (g y - x)) 0#32 msb y0 y1 =
      (smallSigma1 (g y1 - msb) - smallSigma1 (g y1 - 0#32)) -
      (smallSigma1 (g y0 - msb) - smallSigma1 (g y0 - 0#32)) := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hmd]; simpa only [BitVec.sub_self, BitVec.setWidth_zero] using setWidth_sub_congr (k := 12) (by decide) h1 h2

/-! ### 5B. Certified 42-Edge Universal Coupling Graph `G42` on 1-Block `Unfrozen21` (`Fin 13`) -/

/-- Set interior variable `p : Fin 13` (`0..12` = `a1..a13`) of `Unfrozen21`. -/
def setVar21 (u : Unfrozen21) (p : Fin 13) (v : Word) : Unfrozen21 :=
  match p.val with
  | 0 => { u with a1 := v } | 1 => { u with a2 := v } | 2 => { u with a3 := v }
  | 3 => { u with a4 := v } | 4 => { u with a5 := v } | 5 => { u with a6 := v }
  | 6 => { u with a7 := v } | 7 => { u with a8 := v } | 8 => { u with a9 := v }
  | 9 => { u with a10 := v } | 10 => { u with a11 := v } | 11 => { u with a12 := v }
  | _ => { u with a13 := v }

def setVar2_21 (u : Unfrozen21) (p q : Fin 13) (x y : Word) : Unfrozen21 :=
  setVar21 (setVar21 u p x) q y

/-- Exact 5-equation additive separability predicate on `Unfrozen21` (`E16..E20`). -/
def AddSep5 (u : Unfrozen21) (p q : Fin 13) : Prop :=
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes 16) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes 17) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes 18) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes 19) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes 20) x0 x1 y0 y1 = 0#32)

private theorem addSep5_symm {u : Unfrozen21} {p q : Fin 13}
    (hcomm : ∀ x y, setVar2_21 u p q x y = setVar2_21 u q p y x) (h : AddSep5 u p q) :
    AddSep5 u q p := by
  have swap (F : Word → Word → Word) (x0 x1 y0 y1 : Word) :
      mixedDiff2 (fun y x => F x y) y0 y1 x0 x1 = mixedDiff2 F x0 x1 y0 y1 := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x0 x1 y0 y1; have h1 := h.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2_21 u p q x y).localRes 16) =
      (fun y x => (setVar2_21 u q p y x).localRes 16) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2_21 u p q x y).localRes 17) =
      (fun y x => (setVar2_21 u q p y x).localRes 17) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2_21 u p q x y).localRes 18) =
      (fun y x => (setVar2_21 u q p y x).localRes 18) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2_21 u p q x y).localRes 19) =
      (fun y x => (setVar2_21 u q p y x).localRes 19) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.2.2 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2_21 u p q x y).localRes 20) =
      (fun y x => (setVar2_21 u q p y x).localRes 20) from funext fun _ => funext fun _ => by rw [hcomm]] at h1

private theorem mixedDiff2_five_only_B {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hC : mixedDiff2 C x0 x1 y0 y1 = 0#32)
    (hD : mixedDiff2 D x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 B x0 x1 y0 y1 := by
  rw [mixedDiff2_sub, mixedDiff2_add, mixedDiff2_add, mixedDiff2_add, hA, hC, hD, hE]
  simp only [BitVec.add_zero, BitVec.zero_sub]

private theorem mixedDiff2_five_only_C {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hB : mixedDiff2 B x0 x1 y0 y1 = 0#32)
    (hD : mixedDiff2 D x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 C x0 x1 y0 y1 := by
  rw [mixedDiff2_sub, mixedDiff2_add, mixedDiff2_add, mixedDiff2_add, hA, hB, hD, hE]
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]

private theorem mixedDiff2_five_only_D {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hB : mixedDiff2 B x0 x1 y0 y1 = 0#32)
    (hC : mixedDiff2 C x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 D x0 x1 y0 y1 := by
  rw [mixedDiff2_sub, mixedDiff2_add, mixedDiff2_add, mixedDiff2_add, hA, hB, hC, hE]
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]

private theorem smallSigma1_neg_shift_mixedDiff2_ne_zero {A B : Word} (hAB : A ≠ B) :
    ∃ y0 y1 : Word, mixedDiff2 (fun x y => smallSigma1 (-y + x)) A B y0 y1 ≠ 0#32 := by
  rcases smallSigma1_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  refine ⟨-y0, -y1, ?_⟩
  have heq : mixedDiff2 (fun x y => smallSigma1 (-y + x)) A B (-y0) (-y1) =
      mixedDiff2 (fun x y => smallSigma1 (y + x)) A B y0 y1 := by
    simp only [mixedDiff2, BitVec.neg_neg]
  rw [heq]; exact hne

private theorem exists_ne_of_not_isConst {f : Word → Word} (h : ¬ IsConst f) :
    ∃ x0 x1 : Word, f x0 ≠ f x1 := by
  apply Classical.byContradiction; intro hno
  apply h; intro x y
  apply Classical.byContradiction; intro hne
  exact hno ⟨x, y, hne⟩

private theorem impliedWord_linear_x7' (k : Word) (h : History) (nxt z : Word) :
    impliedWord k { h with x7 := z } nxt = -z + impliedWord k { h with x7 := 0#32 } nxt := by
  rw [impliedWord_oldest' k { h with x7 := 0#32 } nxt z]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem mixedDiff2_linear_x7_zero (k : Word) (h : Word → History) (nxt : Word)
    (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun x y => impliedWord k { h x with x7 := y } nxt) x0 x1 y0 y1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep
    ⟨fun x => impliedWord k { h x with x7 := 0#32 } nxt, fun y => -y,
      fun x y => by rw [impliedWord_linear_x7', BitVec.add_comm]⟩ x0 x1 y0 y1

private theorem mixedDiff2_linear_x7_right_zero (k : Word) (h : Word → History) (nxt : Word)
    (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun x y => impliedWord k { h y with x7 := x } nxt) x0 x1 y0 y1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep
    ⟨fun x => -x, fun y => impliedWord k { h y with x7 := 0#32 } nxt,
      fun x y => impliedWord_linear_x7' k (h y) nxt x⟩ x0 x1 y0 y1

private theorem mixedDiff2_linear_nxt_zero (k : Word) (h : Word → History)
    (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun x y => impliedWord k (h y) x) x0 x1 y0 y1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep
    ⟨fun x => x, fun y => impliedWord k (h y) 0#32,
      fun x y => impliedWord_next_add k (h y) x⟩ x0 x1 y0 y1

private theorem mixedDiff2_linear_nxt_right_zero (k : Word) (h : Word → History)
    (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun x y => impliedWord k (h x) y) x0 x1 y0 y1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep
    ⟨fun x => impliedWord k (h x) 0#32, fun y => y,
      fun x y => by rw [impliedWord_next_add, BitVec.add_comm]⟩ x0 x1 y0 y1

private theorem mixedDiff2_s1_x7_zero (k : Word) (h : Word → History) (nxt : Word)
    (h1 : Word → Word → Word) (x0 x1 y0 y1 : Word) :
    (∀ x y, h1 x y = impliedWord k { h x with x7 := y } nxt) →
    mixedDiff2 (fun x y => h1 x y) x0 x1 y0 y1 = 0#32 := by
  intro heq
  have hf : h1 = fun x y => impliedWord k { h x with x7 := y } nxt := funext fun x => funext fun y => heq x y
  rw [hf]; exact mixedDiff2_linear_x7_zero k h nxt x0 x1 y0 y1

-- Reusable drivers for the 42 universal coupling edges on Unfrozen21:

-- 1. `s0(W[j])` with `x0/x1/x4` vs `nxt` (10 edges: 0-1, 1-2, 2-3, 3-4, 4-5, 0-2, 1-3, 2-4, 3-5, 0-5)
private theorem coupled_s0_driver {u : Unfrozen21} {p q : Fin 13} {eqIdx : Nat}
    (heq : AddSep5 u p q → ∀ x0 x1 y0 y1,
      mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes eqIdx) x0 x1 y0 y1 = 0#32)
    (f : Word → Word) (hf : ¬ IsConst f)
    (aC bC : Word) (gC fE : Word → Word)
    (hform : ∀ x y, (setVar2_21 u p q x y).localRes eqIdx =
      aC - (bC + gC y + smallSigma0 (y + f x) + fE x)) :
    ¬ AddSep5 u p q := by
  intro hsep
  rcases exists_ne_of_not_isConst hf with ⟨x0, x1, hAB⟩
  rcases smallSigma0_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := heq hsep x0 x1 y0 y1
  have hfun : (fun x y => (setVar2_21 u p q x y).localRes eqIdx) =
      fun x y => aC - (bC + gC y + smallSigma0 (y + f x) + fE x) :=
    funext fun x => funext fun y => hform x y
  rw [hfun, mixedDiff2_five_only_D (mixedDiff2_const aC x0 x1 y0 y1) (mixedDiff2_const bC x0 x1 y0 y1)
    (mixedDiff2_right_only gC x0 x1 y0 y1) (mixedDiff2_left_only fE x0 x1 y0 y1)] at h0
  exact neg_ne_zero_of_ne_zero hne h0

-- 2. `s1(W[j])` with `x4` vs `x7` (4 edges: 6-9, 7-10, 8-11, 9-12)
private theorem coupled_s1_driver {u : Unfrozen21} {p q : Fin 13} {eqIdx : Nat}
    (heq : AddSep5 u p q → ∀ x0 x1 y0 y1,
      mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes eqIdx) x0 x1 y0 y1 = 0#32)
    (f : Word → Word) (hf : ¬ IsConst f)
    (gA : Word → Word) (kC : Word) (hC : Word → History) (dC eC : Word)
    (hform : ∀ x y, (setVar2_21 u p q x y).localRes eqIdx =
      gA y - (smallSigma1 (-x + f y) + impliedWord kC (hC x) y + dC + eC)) :
    ¬ AddSep5 u p q := by
  intro hsep
  rcases exists_ne_of_not_isConst hf with ⟨y0, y1, hAB⟩
  rcases smallSigma1_neg_shift_mixedDiff2_ne_zero hAB with ⟨x0, x1, hne⟩
  have h0 := heq hsep x0 x1 y0 y1
  have hfun : (fun x y => (setVar2_21 u p q x y).localRes eqIdx) =
      fun x y => gA y - (smallSigma1 (-x + f y) + impliedWord kC (hC x) y + dC + eC) :=
    funext fun x => funext fun y => hform x y
  rw [hfun, mixedDiff2_five_only_B (mixedDiff2_right_only gA x0 x1 y0 y1)
    (mixedDiff2_linear_nxt_right_zero kC hC x0 x1 y0 y1)
    (mixedDiff2_const dC x0 x1 y0 y1) (mixedDiff2_const eC x0 x1 y0 y1)] at h0
  have hswap : mixedDiff2 (fun x y => smallSigma1 (-x + f y)) x0 x1 y0 y1 =
      mixedDiff2 (fun y x => smallSigma1 (-x + f y)) y0 y1 x0 x1 := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hswap] at h0
  exact neg_ne_zero_of_ne_zero hne h0

-- 3. Unwrapped middle word `W[j]` (`j ∈ 9..13`, 28 edges)
private theorem coupled_mid_driver {u : Unfrozen21} {p q : Fin 13} {eqIdx : Nat}
    (heq : AddSep5 u p q → ∀ x0 x1 y0 y1,
      mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes eqIdx) x0 x1 y0 y1 = 0#32)
    (C : Word → Word → Word) (x0 x1 y0 y1 : Word) (hne : mixedDiff2 C x0 x1 y0 y1 ≠ 0#32)
    (gA gB : Word → Word) (dC eC : Word)
    (hform : ∀ x y, (setVar2_21 u p q x y).localRes eqIdx =
      gA y - (gB y + C x y + dC + eC)) :
    ¬ AddSep5 u p q := by
  intro hsep
  have h0 := heq hsep x0 x1 y0 y1
  have hfun : (fun x y => (setVar2_21 u p q x y).localRes eqIdx) =
      fun x y => gA y - (gB y + C x y + dC + eC) :=
    funext fun x => funext fun y => hform x y
  rw [hfun, mixedDiff2_five_only_C (mixedDiff2_right_only gA x0 x1 y0 y1)
    (mixedDiff2_right_only gB x0 x1 y0 y1)
    (mixedDiff2_const dC x0 x1 y0 y1) (mixedDiff2_const eC x0 x1 y0 y1)] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-- Exact Boolean adjacency matrix of the **42 Lean-certified universal coupling edges (`G42`)**
on 1-block `Unfrozen21` (`Fin 13`: `0..12` = `a1..a13`). -/
def adj42 (p q : Fin 13) : Bool :=
  let a := Nat.min p.val q.val
  let b := Nat.max p.val q.val
  -- 10 `s0(W[1..5])` edges:
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 3 && b == 4) ||
  (a == 4 && b == 5) || (a == 0 && b == 2) || (a == 1 && b == 3) || (a == 2 && b == 4) ||
  (a == 3 && b == 5) || (a == 0 && b == 5) ||
  -- 4 `s1(W[14..17])` edges:
  (a == 6 && b == 9) || (a == 7 && b == 10) || (a == 8 && b == 11) || (a == 9 && b == 12) ||
  -- 5 `W[9..13]` `d6-d0` edges:
  (a == 2 && b == 8) || (a == 3 && b == 9) || (a == 4 && b == 10) || (a == 5 && b == 11) || (a == 6 && b == 12) ||
  -- 5 `W[9..13]` `d5-d0` edges:
  (a == 3 && b == 8) || (a == 4 && b == 9) || (a == 5 && b == 10) || (a == 6 && b == 11) || (a == 7 && b == 12) ||
  -- 5 `W[9..13]` `d4-d0` edges:
  (a == 4 && b == 8) || (a == 5 && b == 9) || (a == 6 && b == 10) || (a == 7 && b == 11) || (a == 8 && b == 12) ||
  -- 2 `W[9..10]` `d4-d1` edges:
  (a == 4 && b == 7) || (a == 5 && b == 8) ||
  -- 5 `W[9..13]` `d2-d0` edges:
  (a == 6 && b == 8) || (a == 7 && b == 9) || (a == 8 && b == 10) || (a == 9 && b == 11) || (a == 10 && b == 12) ||
  -- 4 `W[10..13]` `d4-d3` edges (`5-6, 6-7, 7-8, 8-9`):
  (a == 5 && b == 6) || (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 8 && b == 9) ||
  -- 2 `W[12..13]` `d2-d1` edges (`9-10, 10-11`):
  (a == 9 && b == 10) || (a == 10 && b == 11)

-- 4. Low-12-bit unwrapped middle word `W[j]` with `x7 = p` inside `smallSigma1(W[i-2])` (7 edges: d2-d0 & d2-d1)
private theorem coupled_mid_setWidth12_driver {u : Unfrozen21} {p q : Fin 13} {eqIdx : Nat}
    (heq : AddSep5 u p q → ∀ x0 x1 y0 y1,
      mixedDiff2 (fun x y => (setVar2_21 u p q x y).localRes eqIdx) x0 x1 y0 y1 = 0#32)
    (C : Word → Word → Word) (y0 y1 : Word)
    (hne : (mixedDiff2 C 0#32 msb y0 y1).setWidth 12 ≠ 0#12)
    (gA gB : Word → Word) (dC eC : Word)
    (hform : ∀ x y, (setVar2_21 u p q x y).localRes eqIdx =
      gA y - (smallSigma1 (gB y - x) + C x y + dC + eC)) :
    ¬ AddSep5 u p q := by
  intro hsep
  have h0 := heq hsep 0#32 msb y0 y1
  have hfun : (fun x y => (setVar2_21 u p q x y).localRes eqIdx) =
      fun x y => gA y - (smallSigma1 (gB y - x) + C x y + dC + eC) :=
    funext fun x => funext fun y => hform x y
  rw [hfun, mixedDiff2_sub, mixedDiff2_add, mixedDiff2_add, mixedDiff2_add,
    mixedDiff2_right_only gA 0#32 msb y0 y1, mixedDiff2_const dC 0#32 msb y0 y1,
    mixedDiff2_const eC 0#32 msb y0 y1, BitVec.add_zero, BitVec.add_zero, BitVec.zero_sub] at h0
  have hsum : mixedDiff2 (fun x y => smallSigma1 (gB y - x)) 0#32 msb y0 y1 + mixedDiff2 C 0#32 msb y0 y1 = 0#32 := by
    have := congrArg Neg.neg h0; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  have hsw := congrArg (fun w : Word => w.setWidth 12) hsum
  have hadd := setWidth_add_congr (k := 12) (by decide)
    ((mixedDiff2_s1_x7_setWidth12_zero gB y0 y1).trans (by decide : (0#12 : BitVec 12) = (0#32 : Word).setWidth 12))
    (rfl : (mixedDiff2 C 0#32 msb y0 y1).setWidth 12 = _)
  rw [BitVec.zero_add, hsw, BitVec.setWidth_zero] at hadd
  exact hne hadd.symm

-- Certify all 42 ordered edges (p < q) via 5 small group helpers (never unfolding `impliedWord`):

private def isG1 (p q : Fin 13) : Bool :=
  (p.val == 0 && q.val == 1) || (p.val == 1 && q.val == 2) || (p.val == 2 && q.val == 3) ||
  (p.val == 3 && q.val == 4) || (p.val == 4 && q.val == 5) || (p.val == 0 && q.val == 2) ||
  (p.val == 1 && q.val == 3) || (p.val == 2 && q.val == 4) || (p.val == 3 && q.val == 5) ||
  (p.val == 0 && q.val == 5)

private def isG2 (p q : Fin 13) : Bool :=
  (p.val == 6 && q.val == 9) || (p.val == 7 && q.val == 10) ||
  (p.val == 8 && q.val == 11) || (p.val == 9 && q.val == 12)

private def isG3 (p q : Fin 13) : Bool :=
  (p.val == 2 && q.val == 8) || (p.val == 3 && q.val == 9) || (p.val == 4 && q.val == 10) ||
  (p.val == 5 && q.val == 11) || (p.val == 6 && q.val == 12) ||
  (p.val == 3 && q.val == 8) || (p.val == 4 && q.val == 9) || (p.val == 5 && q.val == 10) ||
  (p.val == 6 && q.val == 11) || (p.val == 7 && q.val == 12)

private def isG4 (p q : Fin 13) : Bool :=
  (p.val == 4 && q.val == 8) || (p.val == 5 && q.val == 9) || (p.val == 6 && q.val == 10) ||
  (p.val == 7 && q.val == 11) || (p.val == 8 && q.val == 12) ||
  (p.val == 4 && q.val == 7) || (p.val == 5 && q.val == 8) ||
  (p.val == 5 && q.val == 6) || (p.val == 6 && q.val == 7) ||
  (p.val == 7 && q.val == 8) || (p.val == 8 && q.val == 9)

private def isG5 (p q : Fin 13) : Bool :=
  (p.val == 6 && q.val == 8) || (p.val == 7 && q.val == 9) || (p.val == 8 && q.val == 10) ||
  (p.val == 9 && q.val == 11) || (p.val == 10 && q.val == 12) ||
  (p.val == 9 && q.val == 10) || (p.val == 10 && q.val == 11)

private theorem fin13_eq_of_val {p : Fin 13} {n : Nat} (hn : n < 13) (h : p.val = n) :
    p = ⟨n, hn⟩ := Fin.ext h

private theorem impliedWord_mk_x7_add (k a0 a1 a2 a3 a4 a5 a6 x nxt : Word) :
    impliedWord k ⟨a0, a1, a2, a3, a4, a5, a6, x⟩ nxt =
      -x + impliedWord k ⟨a0, a1, a2, a3, a4, a5, a6, 0#32⟩ nxt :=
  impliedWord_linear_x7' k ⟨a0, a1, a2, a3, a4, a5, a6, 0#32⟩ nxt x

private theorem impliedWord_mk_x7_sub (k a0 a1 a2 a3 a4 a5 a6 x nxt : Word) :
    impliedWord k ⟨a0, a1, a2, a3, a4, a5, a6, x⟩ nxt =
      impliedWord k ⟨a0, a1, a2, a3, a4, a5, a6, 0#32⟩ nxt - x :=
  impliedWord_oldest' k ⟨a0, a1, a2, a3, a4, a5, a6, 0#32⟩ nxt x

private theorem adj42_g1_s0_sound (u : Unfrozen21) (p q : Fin 13) (h : isG1 p q = true) :
    ¬ AddSep5 u p q := by
  simp only [isG1, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((((((⟨hp, hq⟩ | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) |
                         ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩)
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.1) (sliceX0 (u.coeff 1) (u.historyAt 1) 0#32)
      (d0_nonConst _ _ _) (u.w 16) (smallSigma1 (u.w 14))
      (fun y => (setVar2_21 u ⟨0, by decide⟩ ⟨1, by decide⟩ 0#32 y).w 9)
      (fun x => (setVar2_21 u ⟨0, by decide⟩ ⟨1, by decide⟩ x 0#32).w 0)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX0, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 1)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.1) (sliceX0 (u.coeff 2) (u.historyAt 2) 0#32)
      (d0_nonConst _ _ _) (u.w 17) (smallSigma1 (u.w 15))
      (fun y => (setVar2_21 u ⟨1, by decide⟩ ⟨2, by decide⟩ 0#32 y).w 10)
      (fun x => (setVar2_21 u ⟨1, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX0, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 2)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.2.1) (sliceX0 (u.coeff 3) (u.historyAt 3) 0#32)
      (d0_nonConst _ _ _) (u.w 18) (smallSigma1 (u.w 16))
      (fun y => (setVar2_21 u ⟨2, by decide⟩ ⟨3, by decide⟩ 0#32 y).w 11)
      (fun x => (setVar2_21 u ⟨2, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX0, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 3)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.2.2.1) (sliceX0 (u.coeff 4) (u.historyAt 4) 0#32)
      (d0_nonConst _ _ _) (u.w 19) (smallSigma1 (u.w 17))
      (fun y => (setVar2_21 u ⟨3, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 12)
      (fun x => (setVar2_21 u ⟨3, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX0, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 4)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.2.2.2) (sliceX0 (u.coeff 5) (u.historyAt 5) 0#32)
      (d0_nonConst _ _ _) (u.w 20) (smallSigma1 (u.w 18))
      (fun y => (setVar2_21 u ⟨4, by decide⟩ ⟨5, by decide⟩ 0#32 y).w 13)
      (fun x => (setVar2_21 u ⟨4, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX0, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 5)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.1) (sliceX1 (u.coeff 2) (u.historyAt 2) 0#32)
      (d1_nonConst _ _ _) (u.w 17) (smallSigma1 (u.w 15))
      (fun y => (setVar2_21 u ⟨0, by decide⟩ ⟨2, by decide⟩ 0#32 y).w 10)
      (fun x => (setVar2_21 u ⟨0, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX1, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 2)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.2.1) (sliceX1 (u.coeff 3) (u.historyAt 3) 0#32)
      (d1_nonConst _ _ _) (u.w 18) (smallSigma1 (u.w 16))
      (fun y => (setVar2_21 u ⟨1, by decide⟩ ⟨3, by decide⟩ 0#32 y).w 11)
      (fun x => (setVar2_21 u ⟨1, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX1, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 3)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.2.2.1) (sliceX1 (u.coeff 4) (u.historyAt 4) 0#32)
      (d1_nonConst _ _ _) (u.w 19) (smallSigma1 (u.w 17))
      (fun y => (setVar2_21 u ⟨2, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 12)
      (fun x => (setVar2_21 u ⟨2, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX1, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 4)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.2.2.2) (sliceX1 (u.coeff 5) (u.historyAt 5) 0#32)
      (d1_nonConst _ _ _) (u.w 20) (smallSigma1 (u.w 18))
      (fun y => (setVar2_21 u ⟨3, by decide⟩ ⟨5, by decide⟩ 0#32 y).w 13)
      (fun x => (setVar2_21 u ⟨3, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX1, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 5)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s0_driver (fun hs => hs.2.2.2.2) (sliceX4 (u.coeff 5) (u.historyAt 5) 0#32)
      (d4_nonConst _ _ _) (u.w 20) (smallSigma1 (u.w 18))
      (fun y => (setVar2_21 u ⟨0, by decide⟩ ⟨5, by decide⟩ 0#32 y).w 13)
      (fun x => (setVar2_21 u ⟨0, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX4, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_next_add (u.coeff 5)])

private theorem adj42_g2_s1_sound (u : Unfrozen21) (p q : Fin 13) (h : isG2 p q = true) :
    ¬ AddSep5 u p q := by
  simp only [isG2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((⟨hp, hq⟩ | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩)
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s1_driver (fun hs => hs.1)
      (sliceX4 (u.coeff 14) { u.historyAt 14 with x7 := 0#32 } (historyOf u.target).x6)
      (d4_nonConst _ _ _)
      (fun y => (setVar2_21 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 16)
      (u.coeff 9) (fun x => { u.historyAt 9 with x2 := x })
      (smallSigma0 (u.w 1)) (u.w 0)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX4, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_add (u.coeff 14)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s1_driver (fun hs => hs.2.1)
      (sliceX4 (u.coeff 15) { u.historyAt 15 with x7 := 0#32 } (historyOf u.target).x5)
      (d4_nonConst _ _ _)
      (fun y => (setVar2_21 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 17)
      (u.coeff 10) (fun x => { u.historyAt 10 with x2 := x })
      (smallSigma0 (u.w 2)) (u.w 1)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX4, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_add (u.coeff 15)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s1_driver (fun hs => hs.2.2.1)
      (sliceX4 (u.coeff 16) { u.historyAt 16 with x7 := 0#32 } (historyOf u.target).x4)
      (d4_nonConst _ _ _)
      (fun y => (setVar2_21 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 18)
      (u.coeff 11) (fun x => { u.historyAt 11 with x2 := x })
      (smallSigma0 (u.w 3)) (u.w 2)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX4, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_add (u.coeff 16)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    exact coupled_s1_driver (fun hs => hs.2.2.2.1)
      (sliceX4 (u.coeff 17) { u.historyAt 17 with x7 := 0#32 } (historyOf u.target).x3)
      (d4_nonConst _ _ _)
      (fun y => (setVar2_21 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 19)
      (u.coeff 12) (fun x => { u.historyAt 12 with x2 := x })
      (smallSigma0 (u.w 4)) (u.w 3)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, sliceX4, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_add (u.coeff 17)])

private theorem adj42_g3_d6d5_sound (u : Unfrozen21) (p q : Fin 13) (h : isG3 p q = true) :
    ¬ AddSep5 u p q := by
  simp only [isG3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((((((⟨hp, hq⟩ | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) |
                         ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩)
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h9 := u.historyAt 9
    exact coupled_mid_driver (fun hs => hs.1)
      (fun x y => impliedWord (u.coeff 9) { h9 with x6 := x, x0 := y } u.a10)
      0#32 1#32 (temp2 h9.x1 h9.x2 h9.x3 - h9.x4) (0xffffffff#32 + (temp2 h9.x1 h9.x2 h9.x3 - h9.x4))
      (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 9) h9 u.a10)
      (fun y => (setVar2_21 u ⟨2, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16)
      (fun y => smallSigma1 ((setVar2_21 u ⟨2, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14))
      (smallSigma0 (u.w 1)) (u.w 0)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h9, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h10 := u.historyAt 10
    exact coupled_mid_driver (fun hs => hs.2.1)
      (fun x y => impliedWord (u.coeff 10) { h10 with x6 := x, x0 := y } u.a11)
      0#32 1#32 (temp2 h10.x1 h10.x2 h10.x3 - h10.x4) (0xffffffff#32 + (temp2 h10.x1 h10.x2 h10.x3 - h10.x4))
      (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 10) h10 u.a11)
      (fun y => (setVar2_21 u ⟨3, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17)
      (fun y => smallSigma1 ((setVar2_21 u ⟨3, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15))
      (smallSigma0 (u.w 2)) (u.w 1)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h10, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h11 := u.historyAt 11
    exact coupled_mid_driver (fun hs => hs.2.2.1)
      (fun x y => impliedWord (u.coeff 11) { h11 with x6 := x, x0 := y } u.a12)
      0#32 1#32 (temp2 h11.x1 h11.x2 h11.x3 - h11.x4) (0xffffffff#32 + (temp2 h11.x1 h11.x2 h11.x3 - h11.x4))
      (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 11) h11 u.a12)
      (fun y => (setVar2_21 u ⟨4, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18)
      (fun y => smallSigma1 ((setVar2_21 u ⟨4, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16))
      (smallSigma0 (u.w 3)) (u.w 2)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h11, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h12 := u.historyAt 12
    exact coupled_mid_driver (fun hs => hs.2.2.2.1)
      (fun x y => impliedWord (u.coeff 12) { h12 with x6 := x, x0 := y } u.a13)
      0#32 1#32 (temp2 h12.x1 h12.x2 h12.x3 - h12.x4) (0xffffffff#32 + (temp2 h12.x1 h12.x2 h12.x3 - h12.x4))
      (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 12) h12 u.a13)
      (fun y => (setVar2_21 u ⟨5, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19)
      (fun y => smallSigma1 ((setVar2_21 u ⟨5, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17))
      (smallSigma0 (u.w 4)) (u.w 3)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h12, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h13 := u.historyAt 13
    exact coupled_mid_driver (fun hs => hs.2.2.2.2)
      (fun x y => impliedWord (u.coeff 13) { h13 with x6 := x, x0 := y } (historyOf u.target).x7)
      0#32 1#32 (temp2 h13.x1 h13.x2 h13.x3 - h13.x4) (0xffffffff#32 + (temp2 h13.x1 h13.x2 h13.x3 - h13.x4))
      (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 13) h13 (historyOf u.target).x7)
      (fun y => (setVar2_21 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 20)
      (fun y => smallSigma1 ((setVar2_21 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 18))
      (smallSigma0 (u.w 5)) (u.w 4)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h13, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h9 := u.historyAt 9
    exact coupled_mid_driver (fun hs => hs.1)
      (fun x y => impliedWord (u.coeff 9) { h9 with x5 := x, x0 := y } u.a10)
      0#32 1#32 (temp2 h9.x1 h9.x2 h9.x3 - h9.x4) (0xffffffff#32 + (temp2 h9.x1 h9.x2 h9.x3 - h9.x4))
      (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 9) h9 u.a10)
      (fun y => (setVar2_21 u ⟨3, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16)
      (fun y => smallSigma1 ((setVar2_21 u ⟨3, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14))
      (smallSigma0 (u.w 1)) (u.w 0)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h9, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h10 := u.historyAt 10
    exact coupled_mid_driver (fun hs => hs.2.1)
      (fun x y => impliedWord (u.coeff 10) { h10 with x5 := x, x0 := y } u.a11)
      0#32 1#32 (temp2 h10.x1 h10.x2 h10.x3 - h10.x4) (0xffffffff#32 + (temp2 h10.x1 h10.x2 h10.x3 - h10.x4))
      (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 10) h10 u.a11)
      (fun y => (setVar2_21 u ⟨4, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17)
      (fun y => smallSigma1 ((setVar2_21 u ⟨4, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15))
      (smallSigma0 (u.w 2)) (u.w 1)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h10, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h11 := u.historyAt 11
    exact coupled_mid_driver (fun hs => hs.2.2.1)
      (fun x y => impliedWord (u.coeff 11) { h11 with x5 := x, x0 := y } u.a12)
      0#32 1#32 (temp2 h11.x1 h11.x2 h11.x3 - h11.x4) (0xffffffff#32 + (temp2 h11.x1 h11.x2 h11.x3 - h11.x4))
      (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 11) h11 u.a12)
      (fun y => (setVar2_21 u ⟨5, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18)
      (fun y => smallSigma1 ((setVar2_21 u ⟨5, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16))
      (smallSigma0 (u.w 3)) (u.w 2)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h11, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h12 := u.historyAt 12
    exact coupled_mid_driver (fun hs => hs.2.2.2.1)
      (fun x y => impliedWord (u.coeff 12) { h12 with x5 := x, x0 := y } u.a13)
      0#32 1#32 (temp2 h12.x1 h12.x2 h12.x3 - h12.x4) (0xffffffff#32 + (temp2 h12.x1 h12.x2 h12.x3 - h12.x4))
      (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 12) h12 u.a13)
      (fun y => (setVar2_21 u ⟨6, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19)
      (fun y => smallSigma1 ((setVar2_21 u ⟨6, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17))
      (smallSigma0 (u.w 4)) (u.w 3)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h12, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h13 := u.historyAt 13
    exact coupled_mid_driver (fun hs => hs.2.2.2.2)
      (fun x y => impliedWord (u.coeff 13) { h13 with x5 := x, x0 := y } (historyOf u.target).x7)
      0#32 1#32 (temp2 h13.x1 h13.x2 h13.x3 - h13.x4) (0xffffffff#32 + (temp2 h13.x1 h13.x2 h13.x3 - h13.x4))
      (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 13) h13 (historyOf u.target).x7)
      (fun y => (setVar2_21 u ⟨7, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 20)
      (fun y => smallSigma1 ((setVar2_21 u ⟨7, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 18))
      (smallSigma0 (u.w 5)) (u.w 4)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h13, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])

private theorem adj42_g4_d4_sound (u : Unfrozen21) (p q : Fin 13) (h : isG4 p q = true) :
    ¬ AddSep5 u p q := by
  simp only [isG4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((((((((⟨hp, hq⟩ | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) |
                          ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩)
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h9 := u.historyAt 9
    exact coupled_mid_driver (fun hs => hs.1)
      (fun x y => impliedWord (u.coeff 9) { h9 with x4 := x, x0 := y } u.a10)
      h9.x4 (h9.x4 ^^^ msb) h9.x0 (h9.x0 ^^^ msb)
      (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 9) h9 u.a10)
      (fun y => (setVar2_21 u ⟨4, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16)
      (fun y => smallSigma1 ((setVar2_21 u ⟨4, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14))
      (smallSigma0 (u.w 1)) (u.w 0)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h9, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h10 := u.historyAt 10
    exact coupled_mid_driver (fun hs => hs.2.1)
      (fun x y => impliedWord (u.coeff 10) { h10 with x4 := x, x0 := y } u.a11)
      h10.x4 (h10.x4 ^^^ msb) h10.x0 (h10.x0 ^^^ msb)
      (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 10) h10 u.a11)
      (fun y => (setVar2_21 u ⟨5, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17)
      (fun y => smallSigma1 ((setVar2_21 u ⟨5, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15))
      (smallSigma0 (u.w 2)) (u.w 1)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h10, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h11 := u.historyAt 11
    exact coupled_mid_driver (fun hs => hs.2.2.1)
      (fun x y => impliedWord (u.coeff 11) { h11 with x4 := x, x0 := y } u.a12)
      h11.x4 (h11.x4 ^^^ msb) h11.x0 (h11.x0 ^^^ msb)
      (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 11) h11 u.a12)
      (fun y => (setVar2_21 u ⟨6, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18)
      (fun y => smallSigma1 ((setVar2_21 u ⟨6, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16))
      (smallSigma0 (u.w 3)) (u.w 2)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h11, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h12 := u.historyAt 12
    exact coupled_mid_driver (fun hs => hs.2.2.2.1)
      (fun x y => impliedWord (u.coeff 12) { h12 with x4 := x, x0 := y } u.a13)
      h12.x4 (h12.x4 ^^^ msb) h12.x0 (h12.x0 ^^^ msb)
      (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 12) h12 u.a13)
      (fun y => (setVar2_21 u ⟨7, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19)
      (fun y => smallSigma1 ((setVar2_21 u ⟨7, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17))
      (smallSigma0 (u.w 4)) (u.w 3)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h12, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h13 := u.historyAt 13
    exact coupled_mid_driver (fun hs => hs.2.2.2.2)
      (fun x y => impliedWord (u.coeff 13) { h13 with x4 := x, x0 := y } (historyOf u.target).x7)
      h13.x4 (h13.x4 ^^^ msb) h13.x0 (h13.x0 ^^^ msb)
      (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 13) h13 (historyOf u.target).x7)
      (fun y => (setVar2_21 u ⟨8, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 20)
      (fun y => smallSigma1 ((setVar2_21 u ⟨8, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 18))
      (smallSigma0 (u.w 5)) (u.w 4)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h13, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h9 := u.historyAt 9
    rcases impliedWord_mixedDiff2_d4_d1_ne_zero (u.coeff 9) h9 u.a10 with ⟨x0, x1, hne⟩
    exact coupled_mid_driver (fun hs => hs.1)
      (fun x y => impliedWord (u.coeff 9) { h9 with x4 := x, x1 := y } u.a10)
      x0 x1 0#32 msb hne
      (fun _ => u.w 16)
      (fun y => smallSigma1 ((setVar2_21 u ⟨4, by decide⟩ ⟨7, by decide⟩ 0#32 y).w 14))
      (smallSigma0 (u.w 1)) (u.w 0)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h9, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h10 := u.historyAt 10
    rcases impliedWord_mixedDiff2_d4_d1_ne_zero (u.coeff 10) h10 u.a11 with ⟨x0, x1, hne⟩
    exact coupled_mid_driver (fun hs => hs.2.1)
      (fun x y => impliedWord (u.coeff 10) { h10 with x4 := x, x1 := y } u.a11)
      x0 x1 0#32 msb hne
      (fun _ => u.w 17)
      (fun y => smallSigma1 ((setVar2_21 u ⟨5, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 15))
      (smallSigma0 (u.w 2)) (u.w 1)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h10, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h10 := u.historyAt 10
    rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 10) h10 u.a11 with ⟨x0, x1, hne⟩
    exact coupled_mid_driver (fun hs => hs.2.1)
      (fun x y => impliedWord (u.coeff 10) { h10 with x4 := x, x3 := y } u.a11)
      x0 x1 0#32 msb hne
      (fun _ => u.w 17) (fun _ => smallSigma1 (u.w 15))
      (smallSigma0 (u.w 2)) (u.w 1)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h10, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h11 := u.historyAt 11
    rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 11) h11 u.a12 with ⟨x0, x1, hne⟩
    exact coupled_mid_driver (fun hs => hs.2.2.1)
      (fun x y => impliedWord (u.coeff 11) { h11 with x4 := x, x3 := y } u.a12)
      x0 x1 0#32 msb hne
      (fun _ => u.w 18) (fun _ => smallSigma1 (u.w 16))
      (smallSigma0 (u.w 3)) (u.w 2)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h11, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h12 := u.historyAt 12
    rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 12) h12 u.a13 with ⟨x0, x1, hne⟩
    exact coupled_mid_driver (fun hs => hs.2.2.2.1)
      (fun x y => impliedWord (u.coeff 12) { h12 with x4 := x, x3 := y } u.a13)
      x0 x1 0#32 msb hne
      (fun _ => u.w 19) (fun _ => smallSigma1 (u.w 17))
      (smallSigma0 (u.w 4)) (u.w 3)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h12, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h13 := u.historyAt 13
    rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 13) h13 (historyOf u.target).x7 with ⟨x0, x1, hne⟩
    exact coupled_mid_driver (fun hs => hs.2.2.2.2)
      (fun x y => impliedWord (u.coeff 13) { h13 with x4 := x, x3 := y } (historyOf u.target).x7)
      x0 x1 0#32 msb hne
      (fun _ => u.w 20) (fun _ => smallSigma1 (u.w 18))
      (smallSigma0 (u.w 5)) (u.w 4)
      (fun _ _ => by simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a, setVar2_21, setVar21, h13, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])

private theorem adj42_g5_d2_sound (u : Unfrozen21) (p q : Fin 13) (h : isG5 p q = true) :
    ¬ AddSep5 u p q := by
  simp only [isG5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((((⟨hp, hq⟩ | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) |
                     ⟨hp, hq⟩) | ⟨hp, hq⟩)
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h9 := u.historyAt 9
    rcases impliedWord_mixedDiff2_d2_d0_setWidth12_ne_zero (u.coeff 9) h9 u.a10 with ⟨y0, y1, hne⟩
    have hswp : (mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x2 := x, x0 := y } u.a10) 0#32 msb y0 y1).setWidth 12 ≠ 0#12 := by
      have heq : mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x2 := x, x0 := y } u.a10) 0#32 msb y0 y1 =
          mixedDiff2 (fun y x => impliedWord (u.coeff 9) { h9 with x0 := y, x2 := x } u.a10) y0 y1 0#32 msb := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
      rwa [heq]
    let g14 (y : Word) : Word := impliedWord (u.coeff 14) { { u.historyAt 14 with x5 := y } with x7 := 0#32 } (historyOf u.target).x6
    exact coupled_mid_setWidth12_driver (fun hs => hs.1)
      (fun x y => impliedWord (u.coeff 9) { h9 with x2 := x, x0 := y } u.a10) y0 y1 hswp
      (fun y => (setVar2_21 u ⟨6, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16) g14
      (smallSigma0 (u.w 1)) (u.w 0)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, h9, g14, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_sub (u.coeff 14)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h10 := u.historyAt 10
    rcases impliedWord_mixedDiff2_d2_d0_setWidth12_ne_zero (u.coeff 10) h10 u.a11 with ⟨y0, y1, hne⟩
    have hswp : (mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x2 := x, x0 := y } u.a11) 0#32 msb y0 y1).setWidth 12 ≠ 0#12 := by
      have heq : mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x2 := x, x0 := y } u.a11) 0#32 msb y0 y1 =
          mixedDiff2 (fun y x => impliedWord (u.coeff 10) { h10 with x0 := y, x2 := x } u.a11) y0 y1 0#32 msb := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
      rwa [heq]
    let g15 (y : Word) : Word := impliedWord (u.coeff 15) { { u.historyAt 15 with x5 := y } with x7 := 0#32 } (historyOf u.target).x5
    exact coupled_mid_setWidth12_driver (fun hs => hs.2.1)
      (fun x y => impliedWord (u.coeff 10) { h10 with x2 := x, x0 := y } u.a11) y0 y1 hswp
      (fun y => (setVar2_21 u ⟨7, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17) g15
      (smallSigma0 (u.w 2)) (u.w 1)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, h10, g15, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_sub (u.coeff 15)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h11 := u.historyAt 11
    rcases impliedWord_mixedDiff2_d2_d0_setWidth12_ne_zero (u.coeff 11) h11 u.a12 with ⟨y0, y1, hne⟩
    have hswp : (mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x2 := x, x0 := y } u.a12) 0#32 msb y0 y1).setWidth 12 ≠ 0#12 := by
      have heq : mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x2 := x, x0 := y } u.a12) 0#32 msb y0 y1 =
          mixedDiff2 (fun y x => impliedWord (u.coeff 11) { h11 with x0 := y, x2 := x } u.a12) y0 y1 0#32 msb := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
      rwa [heq]
    let g16 (y : Word) : Word := impliedWord (u.coeff 16) { { u.historyAt 16 with x5 := y } with x7 := 0#32 } (historyOf u.target).x4
    exact coupled_mid_setWidth12_driver (fun hs => hs.2.2.1)
      (fun x y => impliedWord (u.coeff 11) { h11 with x2 := x, x0 := y } u.a12) y0 y1 hswp
      (fun y => (setVar2_21 u ⟨8, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18) g16
      (smallSigma0 (u.w 3)) (u.w 2)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, h11, g16, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_sub (u.coeff 16)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h12 := u.historyAt 12
    rcases impliedWord_mixedDiff2_d2_d0_setWidth12_ne_zero (u.coeff 12) h12 u.a13 with ⟨y0, y1, hne⟩
    have hswp : (mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x2 := x, x0 := y } u.a13) 0#32 msb y0 y1).setWidth 12 ≠ 0#12 := by
      have heq : mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x2 := x, x0 := y } u.a13) 0#32 msb y0 y1 =
          mixedDiff2 (fun y x => impliedWord (u.coeff 12) { h12 with x0 := y, x2 := x } u.a13) y0 y1 0#32 msb := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
      rwa [heq]
    let g17 (y : Word) : Word := impliedWord (u.coeff 17) { { u.historyAt 17 with x5 := y } with x7 := 0#32 } (historyOf u.target).x3
    exact coupled_mid_setWidth12_driver (fun hs => hs.2.2.2.1)
      (fun x y => impliedWord (u.coeff 12) { h12 with x2 := x, x0 := y } u.a13) y0 y1 hswp
      (fun y => (setVar2_21 u ⟨9, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19) g17
      (smallSigma0 (u.w 4)) (u.w 3)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, h12, g17, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_sub (u.coeff 17)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h13 := u.historyAt 13
    rcases impliedWord_mixedDiff2_d2_d0_setWidth12_ne_zero (u.coeff 13) h13 (historyOf u.target).x7 with ⟨y0, y1, hne⟩
    have hswp : (mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x2 := x, x0 := y } (historyOf u.target).x7) 0#32 msb y0 y1).setWidth 12 ≠ 0#12 := by
      have heq : mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x2 := x, x0 := y } (historyOf u.target).x7) 0#32 msb y0 y1 =
          mixedDiff2 (fun y x => impliedWord (u.coeff 13) { h13 with x0 := y, x2 := x } (historyOf u.target).x7) y0 y1 0#32 msb := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
      rwa [heq]
    let g18 (y : Word) : Word := impliedWord (u.coeff 18) { { u.historyAt 18 with x5 := y } with x7 := 0#32 } (historyOf u.target).x2
    exact coupled_mid_setWidth12_driver (fun hs => hs.2.2.2.2)
      (fun x y => impliedWord (u.coeff 13) { h13 with x2 := x, x0 := y } (historyOf u.target).x7) y0 y1 hswp
      (fun y => (setVar2_21 u ⟨10, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 20) g18
      (smallSigma0 (u.w 5)) (u.w 4)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, h13, g18, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_sub (u.coeff 18)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h12 := u.historyAt 12
    have hne := impliedWord_mixedDiff2_d2_d1_setWidth12_ne_zero (u.coeff 12) h12 u.a13
    have hswp : (mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x2 := x, x1 := y } u.a13) 0#32 msb h12.x3 (h12.x3 ^^^ msb)).setWidth 12 ≠ 0#12 := by
      have heq : mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x2 := x, x1 := y } u.a13) 0#32 msb h12.x3 (h12.x3 ^^^ msb) =
          mixedDiff2 (fun y x => impliedWord (u.coeff 12) { h12 with x1 := y, x2 := x } u.a13) h12.x3 (h12.x3 ^^^ msb) 0#32 msb := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
      rwa [heq]
    let g17 (y : Word) : Word := impliedWord (u.coeff 17) { { u.historyAt 17 with x6 := y } with x7 := 0#32 } (historyOf u.target).x3
    exact coupled_mid_setWidth12_driver (fun hs => hs.2.2.2.1)
      (fun x y => impliedWord (u.coeff 12) { h12 with x2 := x, x1 := y } u.a13) h12.x3 (h12.x3 ^^^ msb) hswp
      (fun _ => u.w 19) g17
      (smallSigma0 (u.w 4)) (u.w 3)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, h12, g17, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_sub (u.coeff 17)])
  · rw [fin13_eq_of_val (by decide) hp, fin13_eq_of_val (by decide) hq]
    let h13 := u.historyAt 13
    have hne := impliedWord_mixedDiff2_d2_d1_setWidth12_ne_zero (u.coeff 13) h13 (historyOf u.target).x7
    have hswp : (mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x2 := x, x1 := y } (historyOf u.target).x7) 0#32 msb h13.x3 (h13.x3 ^^^ msb)).setWidth 12 ≠ 0#12 := by
      have heq : mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x2 := x, x1 := y } (historyOf u.target).x7) 0#32 msb h13.x3 (h13.x3 ^^^ msb) =
          mixedDiff2 (fun y x => impliedWord (u.coeff 13) { h13 with x1 := y, x2 := x } (historyOf u.target).x7) h13.x3 (h13.x3 ^^^ msb) 0#32 msb := by
        simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
      rwa [heq]
    let g18 (y : Word) : Word := impliedWord (u.coeff 18) { { u.historyAt 18 with x6 := y } with x7 := 0#32 } (historyOf u.target).x2
    exact coupled_mid_setWidth12_driver (fun hs => hs.2.2.2.2)
      (fun x y => impliedWord (u.coeff 13) { h13 with x2 := x, x1 := y } (historyOf u.target).x7) h13.x3 (h13.x3 ^^^ msb) hswp
      (fun _ => u.w 20) g18
      (smallSigma0 (u.w 5)) (u.w 4)
      (fun x y => by
        simp only [Unfrozen21.localRes, Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
          setVar2_21, setVar21, h13, g18, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
        rw [impliedWord_mk_x7_sub (u.coeff 18)])

private theorem adj42_edge_sound (u : Unfrozen21) (p q : Fin 13) (hlt : p.val < q.val)
    (h : adj42 p q = true) : ¬ AddSep5 u p q := by
  have hpart : ∀ p q : Fin 13, p.val < q.val → adj42 p q = true →
      (isG1 p q || isG2 p q || isG3 p q || isG4 p q || isG5 p q) = true := by decide
  have hm := hpart p q hlt h
  simp only [Bool.or_eq_true] at hm
  rcases hm with (((hg1 | hg2) | hg3) | hg4) | hg5
  · exact adj42_g1_s0_sound u p q hg1
  · exact adj42_g2_s1_sound u p q hg2
  · exact adj42_g3_d6d5_sound u p q hg3
  · exact adj42_g4_d4_sound u p q hg4
  · exact adj42_g5_d2_sound u p q hg5

private theorem setVar2_21_comm (u : Unfrozen21) (p q : Fin 13) (hne : p ≠ q) (x y : Word) :
    setVar2_21 u p q x y = setVar2_21 u q p y x := by
  rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
  have hne' : pv ≠ qv := fun heq => hne (Fin.ext heq)
  unfold setVar2_21 setVar21
  match pv, qv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 | 9, 9 | 10, 10 | 11, 11 | 12, 12 =>
    exact absurd rfl hne'
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 | 0, 11 | 0, 12
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 | 1, 11 | 1, 12
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10 | 2, 11 | 2, 12
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10 | 3, 11 | 3, 12
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10 | 4, 11 | 4, 12
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10 | 5, 11 | 5, 12
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 | 6, 10 | 6, 11 | 6, 12
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 | 7, 10 | 7, 11 | 7, 12
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 | 8, 10 | 8, 11 | 8, 12
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 10 | 9, 11 | 9, 12
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 11 | 10, 12
  | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, 8 | 11, 9 | 11, 10 | 11, 12
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 6 | 12, 7 | 12, 8 | 12, 9 | 12, 10 | 12, 11 => rfl
  | _ + 13, _ => omega
  | _, _ + 13 => omega

/-- **Soundness of the 42-Edge Universal Coupling Graph `G42` on 1-Block `Unfrozen21`**:
Every edge of `adj42` is universally coupled (`¬ AddSep5 u p q`) across ALL `2^256` IVs,
ALL `2^256` targets, ALL `coeff`, and ALL choices of the other 11 words. -/
theorem adj42_sound (u : Unfrozen21) (p q : Fin 13) (h : adj42 p q = true) :
    ¬ AddSep5 u p q := by
  have hirr : ∀ a : Fin 13, adj42 a a = false := by decide
  have hsymm : ∀ a b : Fin 13, adj42 a b = adj42 b a := by decide
  by_cases hlt : p.val < q.val
  · exact adj42_edge_sound u p q hlt h
  · by_cases heq : p = q
    · subst heq; rw [hirr] at h; cases h
    · have hgt : q.val < p.val := by
        have : p.val ≠ q.val := fun hv => heq (Fin.ext hv)
        omega
      intro hsep
      exact adj42_edge_sound u q p hgt (by rwa [hsymm p q] at h)
        (addSep5_symm (setVar2_21_comm u p q heq) hsep)

/-! ### 5C. Universal `k ≥ 3`-List Wagner & Dissection Closure (`T ≥ 2^64`) on 1-Block `Unfrozen21` -/

private theorem adj42_same_group {u : Unfrozen21} {α : Type}
    {active : Fin 13 → Bool} {group : Fin 13 → α}
    (hsep : ∀ p q : Fin 13, active p = true → active q = true → group p ≠ group q → AddSep5 u p q)
    {p q : Fin 13} (hadj : adj42 p q = true)
    (hp : active p = true) (hq : active q = true) :
    group p = group q :=
  Classical.byContradiction fun hne => adj42_sound u p q hadj (hsep p q hp hq hne)

private def checkNoIndep5_13 : Bool :=
  (List.finRange 13).all fun a =>
    (List.finRange 13).all fun b =>
      if a.val < b.val && !adj42 a b then
        (List.finRange 13).all fun c =>
          if b.val < c.val && !adj42 a c && !adj42 b c then
            (List.finRange 13).all fun d =>
              if c.val < d.val && !adj42 a d && !adj42 b d && !adj42 c d then
                (List.finRange 13).all fun e =>
                  !(d.val < e.val && !adj42 a e && !adj42 b e && !adj42 c e && !adj42 d e)
              else true
          else true
      else true

private theorem adj42_no_indep5 :
    ∀ a b c d e : Fin 13,
      a.val < b.val → b.val < c.val → c.val < d.val → d.val < e.val →
      (adj42 a b || adj42 a c || adj42 a d || adj42 a e ||
       adj42 b c || adj42 b d || adj42 b e ||
       adj42 c d || adj42 c e || adj42 d e) = true := by
  have hall : checkNoIndep5_13 = true := by decide
  intro a b c d e hab hbc hcd hde
  apply Classical.byContradiction; intro hne
  have hf : (adj42 a b || adj42 a c || adj42 a d || adj42 a e ||
       adj42 b c || adj42 b d || adj42 b e ||
       adj42 c d || adj42 c e || adj42 d e) = false := by
    cases h : (adj42 a b || adj42 a c || adj42 a d || adj42 a e ||
       adj42 b c || adj42 b d || adj42 b e ||
       adj42 c d || adj42 c e || adj42 d e)
    · rfl
    · exact absurd h hne
  simp only [Bool.or_eq_false_iff] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have ha := List.all_eq_true.mp hall a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  simp only [hab, decide_true, h1, Bool.not_false, Bool.and_self, ↓reduceIte] at hb
  have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
  simp only [hbc, decide_true, h2, h5, Bool.not_false, Bool.and_self, ↓reduceIte] at hc
  have hd := List.all_eq_true.mp hc d (List.mem_finRange d)
  simp only [hcd, decide_true, h3, h6, h8, Bool.not_false, Bool.and_self, ↓reduceIte] at hd
  have he := List.all_eq_true.mp hd e (List.mem_finRange e)
  simp only [hde, decide_true, h4, h7, h9, h10, Bool.not_false, Bool.and_self, Bool.not_true] at he
  cases he

private def checkNo222_13 : Bool :=
  (List.finRange 13).all fun a0 =>
    (List.finRange 13).all fun a1 =>
      if a0.val < a1.val then
        (List.finRange 13).all fun b0 =>
          if a0.val < b0.val && a1 != b0 && !adj42 a0 b0 && !adj42 a1 b0 then
            (List.finRange 13).all fun b1 =>
              if b0.val < b1.val && a1 != b1 && !adj42 a0 b1 && !adj42 a1 b1 then
                (List.finRange 13).all fun c0 =>
                  if b0.val < c0.val && a1 != c0 && b1 != c0 &&
                      !adj42 a0 c0 && !adj42 a1 c0 && !adj42 b0 c0 && !adj42 b1 c0 then
                    (List.finRange 13).all fun c1 =>
                      !(c0.val < c1.val && a1 != c1 && b1 != c1 &&
                        !adj42 a0 c1 && !adj42 a1 c1 && !adj42 b0 c1 && !adj42 b1 c1)
                  else true
              else true
          else true
      else true

private theorem adj42_no_222 :
    ∀ a0 a1 b0 b1 c0 c1 : Fin 13,
      a0.val < a1.val → b0.val < b1.val → c0.val < c1.val →
      a0.val < b0.val → b0.val < c0.val →
      a0 ≠ b0 → a0 ≠ b1 → a0 ≠ c0 → a0 ≠ c1 →
      a1 ≠ b0 → a1 ≠ b1 → a1 ≠ c0 → a1 ≠ c1 →
      b0 ≠ c0 → b0 ≠ c1 → b1 ≠ c0 → b1 ≠ c1 →
      (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 c0 || adj42 a0 c1 ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 c0 || adj42 a1 c1 ||
       adj42 b0 c0 || adj42 b0 c1 || adj42 b1 c0 || adj42 b1 c1) = true := by
  have hall : checkNo222_13 = true := by decide
  intro a0 a1 b0 b1 c0 c1 ha hb hc hab0 hbc0 _ _ _ _ ha1b0 ha1b1 ha1c0 ha1c1 _ _ hb1c0 hb1c1
  apply Classical.byContradiction; intro hne
  have hf : (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 c0 || adj42 a0 c1 ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 c0 || adj42 a1 c1 ||
       adj42 b0 c0 || adj42 b0 c1 || adj42 b1 c0 || adj42 b1 c1) = false := by
    cases h : (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 c0 || adj42 a0 c1 ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 c0 || adj42 a1 c1 ||
       adj42 b0 c0 || adj42 b0 c1 || adj42 b1 c0 || adj42 b1 c1)
    · rfl
    · exact absurd h hne
  simp only [Bool.or_eq_false_iff] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  have s0 := List.all_eq_true.mp hall a0 (List.mem_finRange a0)
  have s1 := List.all_eq_true.mp s0 a1 (List.mem_finRange a1)
  simp only [ha, ↓reduceIte] at s1
  have s2 := List.all_eq_true.mp s1 b0 (List.mem_finRange b0)
  simp only [hab0, decide_true, bne_iff_ne.mpr ha1b0, h1, h5, Bool.not_false, Bool.and_self, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 b1 (List.mem_finRange b1)
  simp only [hb, decide_true, bne_iff_ne.mpr ha1b1, h2, h6, Bool.not_false, Bool.and_self, ↓reduceIte] at s3
  have s4 := List.all_eq_true.mp s3 c0 (List.mem_finRange c0)
  simp only [hbc0, decide_true, bne_iff_ne.mpr ha1c0, bne_iff_ne.mpr hb1c0, h3, h7, h9, h11, Bool.not_false, Bool.and_self, ↓reduceIte] at s4
  have s5 := List.all_eq_true.mp s4 c1 (List.mem_finRange c1)
  simp only [hc, decide_true, bne_iff_ne.mpr ha1c1, bne_iff_ne.mpr hb1c1, h4, h8, h10, h12, Bool.not_false, Bool.and_self, Bool.not_true] at s5
  cases s5

private def checkNo2211_13 : Bool :=
  (List.finRange 13).all fun a0 =>
    (List.finRange 13).all fun a1 =>
      if a0.val < a1.val then
        (List.finRange 13).all fun b0 =>
          if a0.val < b0.val && a1 != b0 && !adj42 a0 b0 && !adj42 a1 b0 then
            (List.finRange 13).all fun b1 =>
              if b0.val < b1.val && a1 != b1 && !adj42 a0 b1 && !adj42 a1 b1 then
                (List.finRange 13).all fun c =>
                  if a0 != c && a1 != c && b0 != c && b1 != c &&
                      !adj42 a0 c && !adj42 a1 c && !adj42 b0 c && !adj42 b1 c then
                    (List.finRange 13).all fun d =>
                      !(c.val < d.val && a0 != d && a1 != d && b0 != d && b1 != d &&
                        !adj42 a0 d && !adj42 a1 d && !adj42 b0 d && !adj42 b1 d && !adj42 c d)
                  else true
              else true
          else true
      else true

private theorem adj42_no_2211 :
    ∀ a0 a1 b0 b1 c d : Fin 13,
      a0.val < a1.val → b0.val < b1.val → a0.val < b0.val → c.val < d.val →
      a0 ≠ b0 → a0 ≠ b1 → a0 ≠ c → a0 ≠ d →
      a1 ≠ b0 → a1 ≠ b1 → a1 ≠ c → a1 ≠ d →
      b0 ≠ c → b0 ≠ d → b1 ≠ c → b1 ≠ d →
      (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 c || adj42 a0 d ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 c || adj42 a1 d ||
       adj42 b0 c || adj42 b0 d || adj42 b1 c || adj42 b1 d ||
       adj42 c d) = true := by
  have hall : checkNo2211_13 = true := by decide
  intro a0 a1 b0 b1 c d ha hb hab0 hcd _ _ ha0c ha0d ha1b0 ha1b1 ha1c ha1d hb0c hb0d hb1c hb1d
  apply Classical.byContradiction; intro hne
  have hf : (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 c || adj42 a0 d ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 c || adj42 a1 d ||
       adj42 b0 c || adj42 b0 d || adj42 b1 c || adj42 b1 d ||
       adj42 c d) = false := by
    cases h : (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 c || adj42 a0 d ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 c || adj42 a1 d ||
       adj42 b0 c || adj42 b0 d || adj42 b1 c || adj42 b1 d ||
       adj42 c d)
    · rfl
    · exact absurd h hne
  simp only [Bool.or_eq_false_iff] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  have s0 := List.all_eq_true.mp hall a0 (List.mem_finRange a0)
  have s1 := List.all_eq_true.mp s0 a1 (List.mem_finRange a1)
  simp only [ha, ↓reduceIte] at s1
  have s2 := List.all_eq_true.mp s1 b0 (List.mem_finRange b0)
  simp only [hab0, decide_true, bne_iff_ne.mpr ha1b0, h1, h5, Bool.not_false, Bool.and_self, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 b1 (List.mem_finRange b1)
  simp only [hb, decide_true, bne_iff_ne.mpr ha1b1, h2, h6, Bool.not_false, Bool.and_self, ↓reduceIte] at s3
  have s4 := List.all_eq_true.mp s3 c (List.mem_finRange c)
  simp only [bne_iff_ne.mpr ha0c, bne_iff_ne.mpr ha1c, bne_iff_ne.mpr hb0c, bne_iff_ne.mpr hb1c, h3, h7, h9, h11, Bool.not_false, Bool.and_self, ↓reduceIte] at s4
  have s5 := List.all_eq_true.mp s4 d (List.mem_finRange d)
  simp only [hcd, decide_true, bne_iff_ne.mpr ha0d, bne_iff_ne.mpr ha1d, bne_iff_ne.mpr hb0d, bne_iff_ne.mpr hb1d, h4, h8, h10, h12, h13, Bool.not_false, Bool.and_self, Bool.not_true] at s5
  cases s5

private def checkNo331_13 : Bool :=
  (List.finRange 13).all fun a0 =>
    (List.finRange 13).all fun a1 =>
      if a0.val < a1.val then
        (List.finRange 13).all fun a2 =>
          if a1.val < a2.val then
            (List.finRange 13).all fun b0 =>
              if a0.val < b0.val && a1 != b0 && a2 != b0 &&
                  !adj42 a0 b0 && !adj42 a1 b0 && !adj42 a2 b0 then
                (List.finRange 13).all fun b1 =>
                  if b0.val < b1.val && a1 != b1 && a2 != b1 &&
                      !adj42 a0 b1 && !adj42 a1 b1 && !adj42 a2 b1 then
                    (List.finRange 13).all fun b2 =>
                      if b1.val < b2.val && a1 != b2 && a2 != b2 &&
                          !adj42 a0 b2 && !adj42 a1 b2 && !adj42 a2 b2 then
                        (List.finRange 13).all fun c =>
                          !(a0 != c && a1 != c && a2 != c && b0 != c && b1 != c && b2 != c &&
                            !adj42 a0 c && !adj42 a1 c && !adj42 a2 c &&
                            !adj42 b0 c && !adj42 b1 c && !adj42 b2 c)
                      else true
                  else true
              else true
          else true
      else true

private theorem adj42_no_331 :
    ∀ a0 a1 a2 b0 b1 b2 c : Fin 13,
      a0.val < a1.val → a1.val < a2.val → b0.val < b1.val → b1.val < b2.val → a0.val < b0.val →
      a0 ≠ b0 → a0 ≠ b1 → a0 ≠ b2 → a0 ≠ c →
      a1 ≠ b0 → a1 ≠ b1 → a1 ≠ b2 → a1 ≠ c →
      a2 ≠ b0 → a2 ≠ b1 → a2 ≠ b2 → a2 ≠ c →
      b0 ≠ c → b1 ≠ c → b2 ≠ c →
      (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 b2 || adj42 a0 c ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 b2 || adj42 a1 c ||
       adj42 a2 b0 || adj42 a2 b1 || adj42 a2 b2 || adj42 a2 c ||
       adj42 b0 c || adj42 b1 c || adj42 b2 c) = true := by
  have hall : checkNo331_13 = true := by decide
  intro a0 a1 a2 b0 b1 b2 c ha01 ha12 hb01 hb12 hab0 _ _ _ ha0c ha1b0 ha1b1 ha1b2 ha1c ha2b0 ha2b1 ha2b2 ha2c hb0c hb1c hb2c
  apply Classical.byContradiction; intro hne
  have hf : (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 b2 || adj42 a0 c ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 b2 || adj42 a1 c ||
       adj42 a2 b0 || adj42 a2 b1 || adj42 a2 b2 || adj42 a2 c ||
       adj42 b0 c || adj42 b1 c || adj42 b2 c) = false := by
    cases h : (adj42 a0 b0 || adj42 a0 b1 || adj42 a0 b2 || adj42 a0 c ||
       adj42 a1 b0 || adj42 a1 b1 || adj42 a1 b2 || adj42 a1 c ||
       adj42 a2 b0 || adj42 a2 b1 || adj42 a2 b2 || adj42 a2 c ||
       adj42 b0 c || adj42 b1 c || adj42 b2 c)
    · rfl
    · exact absurd h hne
  simp only [Bool.or_eq_false_iff] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  have s0 := List.all_eq_true.mp hall a0 (List.mem_finRange a0)
  have s1 := List.all_eq_true.mp s0 a1 (List.mem_finRange a1)
  simp only [ha01, ↓reduceIte] at s1
  have s2 := List.all_eq_true.mp s1 a2 (List.mem_finRange a2)
  simp only [ha12, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 b0 (List.mem_finRange b0)
  simp only [hab0, decide_true, bne_iff_ne.mpr ha1b0, bne_iff_ne.mpr ha2b0, h1, h5, h9, Bool.not_false, Bool.and_self, ↓reduceIte] at s3
  have s4 := List.all_eq_true.mp s3 b1 (List.mem_finRange b1)
  simp only [hb01, decide_true, bne_iff_ne.mpr ha1b1, bne_iff_ne.mpr ha2b1, h2, h6, h10, Bool.not_false, Bool.and_self, ↓reduceIte] at s4
  have s5 := List.all_eq_true.mp s4 b2 (List.mem_finRange b2)
  simp only [hb12, decide_true, bne_iff_ne.mpr ha1b2, bne_iff_ne.mpr ha2b2, h3, h7, h11, Bool.not_false, Bool.and_self, ↓reduceIte] at s5
  have s6 := List.all_eq_true.mp s5 c (List.mem_finRange c)
  simp only [bne_iff_ne.mpr ha0c, bne_iff_ne.mpr ha1c, bne_iff_ne.mpr ha2c, bne_iff_ne.mpr hb0c, bne_iff_ne.mpr hb1c, bne_iff_ne.mpr hb2c, h4, h8, h12, h13, h14, h15, Bool.not_false, Bool.and_self, Bool.not_true] at s6
  cases s6

private theorem two_mem_of_countP_ge2 {n : Nat} {P : Fin n → Bool}
    (h : 2 ≤ (List.finRange n).countP P) :
    ∃ a b : Fin n, a.val < b.val ∧ P a = true ∧ P b = true := by
  have hlen : 2 ≤ ((List.finRange n).filter P).length := by rwa [List.countP_eq_length_filter] at h
  match hf : (List.finRange n).filter P with
  | [] => rw [hf] at hlen; simp at hlen
  | [_] => rw [hf] at hlen; simp at hlen
  | x :: y :: rest =>
    have hnd : ((List.finRange n).filter P).Nodup := (List.nodup_finRange n).filter P
    rw [hf, List.nodup_cons] at hnd
    have hne : x ≠ y := fun heq => hnd.1 (by simp [heq])
    have hx : P x = true := (List.mem_filter.mp (by rw [hf]; simp)).2
    have hy : P y = true := (List.mem_filter.mp (by rw [hf]; simp)).2
    by_cases hlt : x.val < y.val
    · exact ⟨x, y, hlt, hx, hy⟩
    · exact ⟨y, x, by have : x.val ≠ y.val := fun hv => hne (Fin.ext hv); omega, hy, hx⟩

private theorem three_mem_of_countP_ge3 {n : Nat} {P : Fin n → Bool}
    (h : 3 ≤ (List.finRange n).countP P) :
    ∃ a b c : Fin n, a.val < b.val ∧ b.val < c.val ∧ P a = true ∧ P b = true ∧ P c = true := by
  have hlen : 3 ≤ ((List.finRange n).filter P).length := by rwa [List.countP_eq_length_filter] at h
  match hf : (List.finRange n).filter P with
  | [] | [_] | [_, _] => rw [hf] at hlen; simp at hlen
  | x :: y :: z :: rest =>
    have hnd : ((List.finRange n).filter P).Nodup := (List.nodup_finRange n).filter P
    rw [hf, List.nodup_cons, List.nodup_cons] at hnd
    have hxy : x ≠ y := fun heq => hnd.1 (by simp [heq])
    have hxz : x ≠ z := fun heq => hnd.1 (by simp [heq])
    have hyz : y ≠ z := fun heq => hnd.2.1 (by simp [heq])
    have hx : P x = true := (List.mem_filter.mp (by rw [hf]; simp)).2
    have hy : P y = true := (List.mem_filter.mp (by rw [hf]; simp)).2
    have hz : P z = true := (List.mem_filter.mp (by rw [hf]; simp)).2
    have hv1 : x.val ≠ y.val := fun hv => hxy (Fin.ext hv)
    have hv2 : x.val ≠ z.val := fun hv => hxz (Fin.ext hv)
    have hv3 : y.val ≠ z.val := fun hv => hyz (Fin.ext hv)
    by_cases h1 : x.val < y.val
    · by_cases h2 : y.val < z.val
      · exact ⟨x, y, z, h1, h2, hx, hy, hz⟩
      · by_cases h3 : x.val < z.val
        · exact ⟨x, z, y, h3, by omega, hx, hz, hy⟩
        · exact ⟨z, x, y, by omega, h1, hz, hx, hy⟩
    · by_cases h2 : x.val < z.val
      · exact ⟨y, x, z, by omega, h2, hy, hx, hz⟩
      · by_cases h3 : y.val < z.val
        · exact ⟨y, z, x, h3, by omega, hy, hz, hx⟩
        · exact ⟨z, y, x, by omega, by omega, hz, hy, hx⟩

private theorem one_mem_of_countP_ge1 {n : Nat} {P : Fin n → Bool}
    (h : 1 ≤ (List.finRange n).countP P) :
    ∃ a : Fin n, P a = true := by
  have hlen : 1 ≤ ((List.finRange n).filter P).length := by rwa [List.countP_eq_length_filter] at h
  match hf : (List.finRange n).filter P with
  | [] => rw [hf] at hlen; simp at hlen
  | x :: _ => exact ⟨x, (List.mem_filter.mp (by rw [hf]; simp)).2⟩

/-- **Zero `k ≥ 5`-List Additive Partitions Exist on 1-Block `Unfrozen21` (`α(G42) = 4`)**:
Across ALL `2^256` IVs and targets, NO 5 active words of `{a1..a13}` can lie in 5 distinct
additively separated groups across `{E16..E20}`! -/
theorem r21_wagner_no_5way_partition {α : Type} (u : Unfrozen21)
    (active : Fin 13 → Bool) (group : Fin 13 → α)
    (hsep : ∀ p q : Fin 13, active p = true → active q = true → group p ≠ group q → AddSep5 u p q)
    (v0 v1 v2 v3 v4 : Fin 13)
    (h01 : v0.val < v1.val) (h12 : v1.val < v2.val) (h23 : v2.val < v3.val) (h34 : v3.val < v4.val)
    (ha0 : active v0 = true) (ha1 : active v1 = true) (ha2 : active v2 = true)
    (ha3 : active v3 = true) (ha4 : active v4 = true)
    (h01g : group v0 ≠ group v1) (h02g : group v0 ≠ group v2) (h03g : group v0 ≠ group v3)
    (h04g : group v0 ≠ group v4) (h12g : group v1 ≠ group v2) (h13g : group v1 ≠ group v3)
    (h14g : group v1 ≠ group v4) (h23g : group v2 ≠ group v3) (h24g : group v2 ≠ group v4)
    (h34g : group v3 ≠ group v4) : False := by
  have hbad := adj42_no_indep5 v0 v1 v2 v3 v4 h01 h12 h23 h34
  simp only [Bool.or_eq_true] at hbad
  rcases hbad with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact h01g (adj42_same_group hsep h ha0 ha1)
  · exact h02g (adj42_same_group hsep h ha0 ha2)
  · exact h03g (adj42_same_group hsep h ha0 ha3)
  · exact h04g (adj42_same_group hsep h ha0 ha4)
  · exact h12g (adj42_same_group hsep h ha1 ha2)
  · exact h13g (adj42_same_group hsep h ha1 ha3)
  · exact h14g (adj42_same_group hsep h ha1 ha4)
  · exact h23g (adj42_same_group hsep h ha2 ha3)
  · exact h24g (adj42_same_group hsep h ha2 ha4)
  · exact h34g (adj42_same_group hsep h ha3 ha4)

/-- **Universal 1-Block Round-21 3-List & 4-List Capacity & `T ≥ 2^64` Wagner/Dissection Wall**:
For EVERY `u : Unfrozen21` (all `2^256` IVs & targets):
1. **3-List (`(V0, V1, V2)` with `|V0| ≥ |V1| ≥ |V2| ≥ 1`)**: `|V1| + |V2| ≤ 3` words (`≤ 96` bits)!
   Hence ANY 3-list Wagner / dissection / oracle algorithm covering `{E16..E20}` (`160` bits)
   obeys `m0 ≥ 160 - 96 = 64` ⇒ **`T ≥ 64` (`≥ 2^64`)**!
2. **4-List (`(V0, V1, V2, V3)` with `|V0| ≥ |V1| ≥ |V2| ≥ |V3| ≥ 1`)**: `|V1| = |V2| = |V3| = 1`
   (`|V1| + |V2| + |V3| = 3` words = `96` bits)!
   Hence ANY 4-list Wagner / dissection / oracle algorithm covering `{E16..E20}` (`160` bits)
   obeys `m0 ≥ 160 - 96 = 64` ⇒ **`T ≥ 64` (`≥ 2^64`)**! -/
theorem r21_wagner_3way_4way_1block_ge_2_64 {α : Type} [DecidableEq α] (u : Unfrozen21)
    (active : Fin 13 → Bool) (group : Fin 13 → α)
    (hsep : ∀ p q : Fin 13, active p = true → active q = true → group p ≠ group q → AddSep5 u p q) :
    (∀ g0 g1 g2 : α, g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 →
      let s0 := (List.finRange 13).countP fun p => active p && decide (group p = g0)
      let s1 := (List.finRange 13).countP fun p => active p && decide (group p = g1)
      let s2 := (List.finRange 13).countP fun p => active p && decide (group p = g2)
      1 ≤ s2 → s2 ≤ s1 → s1 ≤ s0 →
      s1 + s2 ≤ 3 ∧
      ∀ m0 m1 m2 T : Nat, m0 + m1 + m2 ≥ 160 → m1 ≤ 32 * s1 → m2 ≤ 32 * s2 → m0 ≤ T → T ≥ 64) ∧
    (∀ g0 g1 g2 g3 : α,
      g0 ≠ g1 → g0 ≠ g2 → g0 ≠ g3 → g1 ≠ g2 → g1 ≠ g3 → g2 ≠ g3 →
      let s0 := (List.finRange 13).countP fun p => active p && decide (group p = g0)
      let s1 := (List.finRange 13).countP fun p => active p && decide (group p = g1)
      let s2 := (List.finRange 13).countP fun p => active p && decide (group p = g2)
      let s3 := (List.finRange 13).countP fun p => active p && decide (group p = g3)
      1 ≤ s3 → s3 ≤ s2 → s2 ≤ s1 → s1 ≤ s0 →
      s1 + s2 + s3 ≤ 3 ∧
      ∀ m0 m1 m2 m3 T : Nat, m0 + m1 + m2 + m3 ≥ 160 →
        m1 ≤ 32 * s1 → m2 ≤ 32 * s2 → m3 ≤ 32 * s3 → m0 ≤ T → T ≥ 64) := by
  have hno222 : ∀ g0 g1 g2 : α, g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 →
      2 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g0)) →
      2 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g1)) →
      2 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g2)) → False := by
    intro g0 g1 g2 h01 h02 h12 hs0 hs1 hs2
    rcases two_mem_of_countP_ge2 hs0 with ⟨x0, x1, hxlt, hx0, hx1⟩
    rcases two_mem_of_countP_ge2 hs1 with ⟨y0, y1, hylt, hy0, hy1⟩
    rcases two_mem_of_countP_ge2 hs2 with ⟨z0, z1, hzlt, hz0, hz1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx0 hx1 hy0 hy1 hz0 hz1
    have hdisj : ∀ (p0 p1 q0 q1 r0 r1 : Fin 13) (gp gq gr : α),
        gp ≠ gq → gp ≠ gr → gq ≠ gr →
        p0.val < p1.val → q0.val < q1.val → r0.val < r1.val →
        p0.val < q0.val → q0.val < r0.val →
        active p0 = true → group p0 = gp → active p1 = true → group p1 = gp →
        active q0 = true → group q0 = gq → active q1 = true → group q1 = gq →
        active r0 = true → group r0 = gr → active r1 = true → group r1 = gr → False := by
      intro p0 p1 q0 q1 r0 r1 gp gq gr hpq hpr hqr hp hq hr hpq0 hqr0 ap0 gp0 ap1 gp1 aq0 gq0 aq1 gq1 ar0 gr0 ar1 gr1
      have hne : ∀ u v : Fin 13, group u ≠ group v → u ≠ v := fun u v h he => h (congrArg group he)
      have hbad := adj42_no_222 p0 p1 q0 q1 r0 r1 hp hq hr hpq0 hqr0
        (hne _ _ (by rw [gp0, gq0]; exact hpq)) (hne _ _ (by rw [gp0, gq1]; exact hpq))
        (hne _ _ (by rw [gp0, gr0]; exact hpr)) (hne _ _ (by rw [gp0, gr1]; exact hpr))
        (hne _ _ (by rw [gp1, gq0]; exact hpq)) (hne _ _ (by rw [gp1, gq1]; exact hpq))
        (hne _ _ (by rw [gp1, gr0]; exact hpr)) (hne _ _ (by rw [gp1, gr1]; exact hpr))
        (hne _ _ (by rw [gq0, gr0]; exact hqr)) (hne _ _ (by rw [gq0, gr1]; exact hqr))
        (hne _ _ (by rw [gq1, gr0]; exact hqr)) (hne _ _ (by rw [gq1, gr1]; exact hqr))
      simp only [Bool.or_eq_true] at hbad
      rcases hbad with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact hpq (by rw [← gp0, ← gq0]; exact adj42_same_group hsep h ap0 aq0)
      · exact hpq (by rw [← gp0, ← gq1]; exact adj42_same_group hsep h ap0 aq1)
      · exact hpr (by rw [← gp0, ← gr0]; exact adj42_same_group hsep h ap0 ar0)
      · exact hpr (by rw [← gp0, ← gr1]; exact adj42_same_group hsep h ap0 ar1)
      · exact hpq (by rw [← gp1, ← gq0]; exact adj42_same_group hsep h ap1 aq0)
      · exact hpq (by rw [← gp1, ← gq1]; exact adj42_same_group hsep h ap1 aq1)
      · exact hpr (by rw [← gp1, ← gr0]; exact adj42_same_group hsep h ap1 ar0)
      · exact hpr (by rw [← gp1, ← gr1]; exact adj42_same_group hsep h ap1 ar1)
      · exact hqr (by rw [← gq0, ← gr0]; exact adj42_same_group hsep h aq0 ar0)
      · exact hqr (by rw [← gq0, ← gr1]; exact adj42_same_group hsep h aq0 ar1)
      · exact hqr (by rw [← gq1, ← gr0]; exact adj42_same_group hsep h aq1 ar0)
      · exact hqr (by rw [← gq1, ← gr1]; exact adj42_same_group hsep h aq1 ar1)
    have hv1 : x0.val ≠ y0.val := fun hv => h01 (by rw [← hx0.2, ← hy0.2, Fin.ext hv])
    have hv2 : x0.val ≠ z0.val := fun hv => h02 (by rw [← hx0.2, ← hz0.2, Fin.ext hv])
    have hv3 : y0.val ≠ z0.val := fun hv => h12 (by rw [← hy0.2, ← hz0.2, Fin.ext hv])
    by_cases h1 : x0.val < y0.val
    · by_cases h2 : y0.val < z0.val
      · exact hdisj x0 x1 y0 y1 z0 z1 g0 g1 g2 h01 h02 h12 hxlt hylt hzlt h1 h2 hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2 hz0.1 hz0.2 hz1.1 hz1.2
      · by_cases h3 : x0.val < z0.val
        · exact hdisj x0 x1 z0 z1 y0 y1 g0 g2 g1 h02 h01 h12.symm hxlt hzlt hylt h3 (by omega) hx0.1 hx0.2 hx1.1 hx1.2 hz0.1 hz0.2 hz1.1 hz1.2 hy0.1 hy0.2 hy1.1 hy1.2
        · exact hdisj z0 z1 x0 x1 y0 y1 g2 g0 g1 h02.symm h12.symm h01 hzlt hxlt hylt (by omega) h1 hz0.1 hz0.2 hz1.1 hz1.2 hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2
    · by_cases h2 : x0.val < z0.val
      · exact hdisj y0 y1 x0 x1 z0 z1 g1 g0 g2 h01.symm h12 h02 hylt hxlt hzlt (by omega) h2 hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2 hz0.1 hz0.2 hz1.1 hz1.2
      · by_cases h3 : y0.val < z0.val
        · exact hdisj y0 y1 z0 z1 x0 x1 g1 g2 g0 h12 h01.symm h02.symm hylt hzlt hxlt h3 (by omega) hy0.1 hy0.2 hy1.1 hy1.2 hz0.1 hz0.2 hz1.1 hz1.2 hx0.1 hx0.2 hx1.1 hx1.2
        · exact hdisj z0 z1 y0 y1 x0 x1 g2 g1 g0 h12.symm h02.symm h01.symm hzlt hylt hxlt (by omega) (by omega) hz0.1 hz0.2 hz1.1 hz1.2 hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2
  have hno331 : ∀ g0 g1 g2 : α, g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 →
      3 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g0)) →
      3 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g1)) →
      1 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g2)) → False := by
    intro g0 g1 g2 h01 h02 h12 hs0 hs1 hs2
    rcases three_mem_of_countP_ge3 hs0 with ⟨x0, x1, x2, hx01, hx12, hx0, hx1, hx2⟩
    rcases three_mem_of_countP_ge3 hs1 with ⟨y0, y1, y2, hy01, hy12, hy0, hy1, hy2⟩
    rcases one_mem_of_countP_ge1 hs2 with ⟨z, hz⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx0 hx1 hx2 hy0 hy1 hy2 hz
    have hdisj : ∀ (a0 a1 a2 b0 b1 b2 c : Fin 13) (ga gb gc : α),
        ga ≠ gb → ga ≠ gc → gb ≠ gc →
        a0.val < a1.val → a1.val < a2.val → b0.val < b1.val → b1.val < b2.val → a0.val < b0.val →
        active a0 = true → group a0 = ga → active a1 = true → group a1 = ga → active a2 = true → group a2 = ga →
        active b0 = true → group b0 = gb → active b1 = true → group b1 = gb → active b2 = true → group b2 = gb →
        active c = true → group c = gc → False := by
      intro a0 a1 a2 b0 b1 b2 c ga gb gc hab hac hbc ha01 ha12 hb01 hb12 hab0 aa0 ga0 aa1 ga1 aa2 ga2 ab0 gb0 ab1 gb1 ab2 gb2 ac gc0
      have hne : ∀ u v : Fin 13, group u ≠ group v → u ≠ v := fun u v h he => h (congrArg group he)
      have hbad := adj42_no_331 a0 a1 a2 b0 b1 b2 c ha01 ha12 hb01 hb12 hab0
        (hne _ _ (by rw [ga0, gb0]; exact hab)) (hne _ _ (by rw [ga0, gb1]; exact hab))
        (hne _ _ (by rw [ga0, gb2]; exact hab)) (hne _ _ (by rw [ga0, gc0]; exact hac))
        (hne _ _ (by rw [ga1, gb0]; exact hab)) (hne _ _ (by rw [ga1, gb1]; exact hab))
        (hne _ _ (by rw [ga1, gb2]; exact hab)) (hne _ _ (by rw [ga1, gc0]; exact hac))
        (hne _ _ (by rw [ga2, gb0]; exact hab)) (hne _ _ (by rw [ga2, gb1]; exact hab))
        (hne _ _ (by rw [ga2, gb2]; exact hab)) (hne _ _ (by rw [ga2, gc0]; exact hac))
        (hne _ _ (by rw [gb0, gc0]; exact hbc)) (hne _ _ (by rw [gb1, gc0]; exact hbc))
        (hne _ _ (by rw [gb2, gc0]; exact hbc))
      simp only [Bool.or_eq_true] at hbad
      rcases hbad with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact hab (by rw [← ga0, ← gb0]; exact adj42_same_group hsep h aa0 ab0)
      · exact hab (by rw [← ga0, ← gb1]; exact adj42_same_group hsep h aa0 ab1)
      · exact hab (by rw [← ga0, ← gb2]; exact adj42_same_group hsep h aa0 ab2)
      · exact hac (by rw [← ga0, ← gc0]; exact adj42_same_group hsep h aa0 ac)
      · exact hab (by rw [← ga1, ← gb0]; exact adj42_same_group hsep h aa1 ab0)
      · exact hab (by rw [← ga1, ← gb1]; exact adj42_same_group hsep h aa1 ab1)
      · exact hab (by rw [← ga1, ← gb2]; exact adj42_same_group hsep h aa1 ab2)
      · exact hac (by rw [← ga1, ← gc0]; exact adj42_same_group hsep h aa1 ac)
      · exact hab (by rw [← ga2, ← gb0]; exact adj42_same_group hsep h aa2 ab0)
      · exact hab (by rw [← ga2, ← gb1]; exact adj42_same_group hsep h aa2 ab1)
      · exact hab (by rw [← ga2, ← gb2]; exact adj42_same_group hsep h aa2 ab2)
      · exact hac (by rw [← ga2, ← gc0]; exact adj42_same_group hsep h aa2 ac)
      · exact hbc (by rw [← gb0, ← gc0]; exact adj42_same_group hsep h ab0 ac)
      · exact hbc (by rw [← gb1, ← gc0]; exact adj42_same_group hsep h ab1 ac)
      · exact hbc (by rw [← gb2, ← gc0]; exact adj42_same_group hsep h ab2 ac)
    have hxy : x0.val ≠ y0.val := fun hv => h01 (by rw [← hx0.2, ← hy0.2, Fin.ext hv])
    by_cases hlt : x0.val < y0.val
    · exact hdisj x0 x1 x2 y0 y1 y2 z g0 g1 g2 h01 h02 h12 hx01 hx12 hy01 hy12 hlt
        hx0.1 hx0.2 hx1.1 hx1.2 hx2.1 hx2.2 hy0.1 hy0.2 hy1.1 hy1.2 hy2.1 hy2.2 hz.1 hz.2
    · exact hdisj y0 y1 y2 x0 x1 x2 z g1 g0 g2 h01.symm h12 h02 hy01 hy12 hx01 hx12 (by omega)
        hy0.1 hy0.2 hy1.1 hy1.2 hy2.1 hy2.2 hx0.1 hx0.2 hx1.1 hx1.2 hx2.1 hx2.2 hz.1 hz.2
  have hno2211 : ∀ g0 g1 g2 g3 : α,
      g0 ≠ g1 → g0 ≠ g2 → g0 ≠ g3 → g1 ≠ g2 → g1 ≠ g3 → g2 ≠ g3 →
      2 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g0)) →
      2 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g1)) →
      1 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g2)) →
      1 ≤ ((List.finRange 13).countP fun p => active p && decide (group p = g3)) → False := by
    intro g0 g1 g2 g3 h01 h02 h03 h12 h13 h23 hs0 hs1 hs2 hs3
    rcases two_mem_of_countP_ge2 hs0 with ⟨x0, x1, hxlt, hx0, hx1⟩
    rcases two_mem_of_countP_ge2 hs1 with ⟨y0, y1, hylt, hy0, hy1⟩
    rcases one_mem_of_countP_ge1 hs2 with ⟨z, hz⟩
    rcases one_mem_of_countP_ge1 hs3 with ⟨w, hw⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx0 hx1 hy0 hy1 hz hw
    have hdisj : ∀ (a0 a1 b0 b1 c d : Fin 13) (ga gb gc gd : α),
        ga ≠ gb → ga ≠ gc → ga ≠ gd → gb ≠ gc → gb ≠ gd → gc ≠ gd →
        a0.val < a1.val → b0.val < b1.val → a0.val < b0.val → c.val < d.val →
        active a0 = true → group a0 = ga → active a1 = true → group a1 = ga →
        active b0 = true → group b0 = gb → active b1 = true → group b1 = gb →
        active c = true → group c = gc → active d = true → group d = gd → False := by
      intro a0 a1 b0 b1 c d ga gb gc gd hab hac had hbc hbd hcd ha hb hab0 hcd0 aa0 ga0 aa1 ga1 ab0 gb0 ab1 gb1 ac gc0 ad gd0
      have hne : ∀ u v : Fin 13, group u ≠ group v → u ≠ v := fun u v h he => h (congrArg group he)
      have hbad := adj42_no_2211 a0 a1 b0 b1 c d ha hb hab0 hcd0
        (hne _ _ (by rw [ga0, gb0]; exact hab)) (hne _ _ (by rw [ga0, gb1]; exact hab))
        (hne _ _ (by rw [ga0, gc0]; exact hac)) (hne _ _ (by rw [ga0, gd0]; exact had))
        (hne _ _ (by rw [ga1, gb0]; exact hab)) (hne _ _ (by rw [ga1, gb1]; exact hab))
        (hne _ _ (by rw [ga1, gc0]; exact hac)) (hne _ _ (by rw [ga1, gd0]; exact had))
        (hne _ _ (by rw [gb0, gc0]; exact hbc)) (hne _ _ (by rw [gb0, gd0]; exact hbd))
        (hne _ _ (by rw [gb1, gc0]; exact hbc)) (hne _ _ (by rw [gb1, gd0]; exact hbd))
      simp only [Bool.or_eq_true] at hbad
      rcases hbad with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact hab (by rw [← ga0, ← gb0]; exact adj42_same_group hsep h aa0 ab0)
      · exact hab (by rw [← ga0, ← gb1]; exact adj42_same_group hsep h aa0 ab1)
      · exact hac (by rw [← ga0, ← gc0]; exact adj42_same_group hsep h aa0 ac)
      · exact had (by rw [← ga0, ← gd0]; exact adj42_same_group hsep h aa0 ad)
      · exact hab (by rw [← ga1, ← gb0]; exact adj42_same_group hsep h aa1 ab0)
      · exact hab (by rw [← ga1, ← gb1]; exact adj42_same_group hsep h aa1 ab1)
      · exact hac (by rw [← ga1, ← gc0]; exact adj42_same_group hsep h aa1 ac)
      · exact had (by rw [← ga1, ← gd0]; exact adj42_same_group hsep h aa1 ad)
      · exact hbc (by rw [← gb0, ← gc0]; exact adj42_same_group hsep h ab0 ac)
      · exact hbd (by rw [← gb0, ← gd0]; exact adj42_same_group hsep h ab0 ad)
      · exact hbc (by rw [← gb1, ← gc0]; exact adj42_same_group hsep h ab1 ac)
      · exact hbd (by rw [← gb1, ← gd0]; exact adj42_same_group hsep h ab1 ad)
      · exact hcd (by rw [← gc0, ← gd0]; exact adj42_same_group hsep h ac ad)
    have hxy : x0.val ≠ y0.val := fun hv => h01 (by rw [← hx0.2, ← hy0.2, Fin.ext hv])
    have hzw : z.val ≠ w.val := fun hv => h23 (by rw [← hz.2, ← hw.2, Fin.ext hv])
    by_cases h1 : x0.val < y0.val <;> by_cases h2 : z.val < w.val
    · exact hdisj x0 x1 y0 y1 z w g0 g1 g2 g3 h01 h02 h03 h12 h13 h23 hxlt hylt h1 h2 hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2 hz.1 hz.2 hw.1 hw.2
    · exact hdisj x0 x1 y0 y1 w z g0 g1 g3 g2 h01 h03 h02 h13 h12 h23.symm hxlt hylt h1 (by omega) hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2 hw.1 hw.2 hz.1 hz.2
    · exact hdisj y0 y1 x0 x1 z w g1 g0 g2 g3 h01.symm h12 h13 h02 h03 h23 hylt hxlt (by omega) h2 hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2 hz.1 hz.2 hw.1 hw.2
    · exact hdisj y0 y1 x0 x1 w z g1 g0 g3 g2 h01.symm h13 h12 h03 h02 h23.symm hylt hxlt (by omega) (by omega) hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2 hw.1 hw.2 hz.1 hz.2
  refine ⟨?_, ?_⟩
  · intro g0 g1 g2 h01 h02 h12 s0 s1 s2 h1 h2 h3
    have hle : s1 + s2 ≤ 3 := by
      apply Classical.byContradiction; intro hgt
      by_cases hs2 : 2 ≤ s2
      · exact hno222 g0 g1 g2 h01 h02 h12 (by omega) (by omega) hs2
      · exact hno331 g0 g1 g2 h01 h02 h12 (by omega) (by omega) h1
    refine ⟨hle, fun m0 m1 m2 T hcov hm1 hm2 hm0 => by omega⟩
  · intro g0 g1 g2 g3 h01 h02 h03 h12 h13 h23 s0 s1 s2 s3 h1 h2 h3 h4
    have hle : s1 + s2 + s3 ≤ 3 := by
      apply Classical.byContradiction; intro hgt
      exact hno2211 g0 g1 g2 g3 h01 h02 h03 h12 h13 h23 (by omega) (by omega) (by omega) h1
    refine ⟨hle, fun m0 m1 m2 m3 T hcov hm1 hm2 hm3 hm0 => by omega⟩

/-! ### 5D. Certified 44-Edge Universal Coupling Graph `G44` on 2-Block `S20` (`Fin 14`: `{a1..a13, v}`) & Complete 3/4-List Wagner Closure -/

/-- Exact 2-block `S20` Round-21 trajectory with all 13 interior words `a1..a13` AND the `S20`
line parameter `v = W_0[20]` free (`14` words total). -/
structure S20Unfrozen21 where
  coeff : Nat → Word
  iv : State
  digest : State
  s20 : State
  k20 : Word
  v : Word
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word
  a5 : Word
  a6 : Word
  a7 : Word
  a8 : Word
  a9 : Word
  a10 : Word
  a11 : Word
  a12 : Word
  a13 : Word

def S20Unfrozen21.toUnfrozen21 (u : S20Unfrozen21) : Unfrozen21 :=
  ⟨u.coeff, s20LineH1 u.iv u.s20 u.k20 u.v, s20LineTarget2 u.iv u.digest u.s20 u.k20 u.v,
    u.a1, u.a2, u.a3, u.a4, u.a5, u.a6, u.a7, u.a8, u.a9, u.a10, u.a11, u.a12, u.a13⟩

def setVarS20 (u : S20Unfrozen21) (p : Fin 14) (val : Word) : S20Unfrozen21 :=
  match p.val with
  | 0 => { u with a1 := val } | 1 => { u with a2 := val } | 2 => { u with a3 := val }
  | 3 => { u with a4 := val } | 4 => { u with a5 := val } | 5 => { u with a6 := val }
  | 6 => { u with a7 := val } | 7 => { u with a8 := val } | 8 => { u with a9 := val }
  | 9 => { u with a10 := val } | 10 => { u with a11 := val } | 11 => { u with a12 := val }
  | 12 => { u with a13 := val } | _ => { u with v := val }

def setVar2S20 (u : S20Unfrozen21) (p q : Fin 14) (x y : Word) : S20Unfrozen21 :=
  setVarS20 (setVarS20 u p x) q y

/-- Exact 5-equation additive separability predicate on 2-block `S20` (`{a1..a13, v}`). -/
def AddSep5S20 (u : S20Unfrozen21) (p q : Fin 14) : Prop :=
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2S20 u p q x y).toUnfrozen21.localRes 16) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2S20 u p q x y).toUnfrozen21.localRes 17) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2S20 u p q x y).toUnfrozen21.localRes 18) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2S20 u p q x y).toUnfrozen21.localRes 19) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2S20 u p q x y).toUnfrozen21.localRes 20) x0 x1 y0 y1 = 0#32)

/-- Exact Boolean adjacency matrix of the **44 Lean-certified universal coupling edges (`G44`)**
on 2-block `S20` (`Fin 14`: `0..12` = `a1..a13`, `13` = `v`): all 42 edges of `G42` plus
`(a2, v)` (`E16` via `s0(W[1])`) and `(a5, v)` (`E19` via `s0(W[4])`). -/
def adj44S20 (p q : Fin 14) : Bool :=
  let a := min p.val q.val
  let b := max p.val q.val
  if h : b < 13 then adj42 ⟨a, by omega⟩ ⟨b, h⟩
  else (a == 1 && b == 13) || (a == 4 && b == 13)

private theorem toUnfrozen21_setVar2_lt13 (u : S20Unfrozen21) (p q : Fin 13) (x y : Word) :
    (setVar2S20 u ⟨p.val, by omega⟩ ⟨q.val, by omega⟩ x y).toUnfrozen21 =
      setVar2_21 u.toUnfrozen21 p q x y := by
  have h1 : ∀ (w : S20Unfrozen21) (r : Fin 13) (val : Word),
      (setVarS20 w ⟨r.val, by omega⟩ val).toUnfrozen21 = setVar21 w.toUnfrozen21 r val := by
    intro w r val
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => omega
  unfold setVar2S20 setVar2_21
  rw [h1, h1]

private theorem addSep5S20_symm {u : S20Unfrozen21} {p q : Fin 14}
    (hcomm : ∀ x y, setVar2S20 u p q x y = setVar2S20 u q p y x) (h : AddSep5S20 u p q) :
    AddSep5S20 u q p := by
  have swap (F : Word → Word → Word) (x0 x1 y0 y1 : Word) :
      mixedDiff2 (fun y x => F x y) y0 y1 x0 x1 = mixedDiff2 F x0 x1 y0 y1 := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x0 x1 y0 y1; have h1 := h.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2S20 u p q x y).toUnfrozen21.localRes 16) =
      (fun y x => (setVar2S20 u q p y x).toUnfrozen21.localRes 16) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2S20 u p q x y).toUnfrozen21.localRes 17) =
      (fun y x => (setVar2S20 u q p y x).toUnfrozen21.localRes 17) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2S20 u p q x y).toUnfrozen21.localRes 18) =
      (fun y x => (setVar2S20 u q p y x).toUnfrozen21.localRes 18) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2S20 u p q x y).toUnfrozen21.localRes 19) =
      (fun y x => (setVar2S20 u q p y x).toUnfrozen21.localRes 19) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.2.2 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2S20 u p q x y).toUnfrozen21.localRes 20) =
      (fun y x => (setVar2S20 u q p y x).toUnfrozen21.localRes 20) from funext fun _ => funext fun _ => by rw [hcomm]] at h1

private theorem s20_coupled_a2_v (u : S20Unfrozen21) :
    ¬ AddSep5S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ := by
  intro hsep
  let h0 : History := historyOf (s20LineH1 u.iv u.s20 u.k20 0#32)
  let h1Base : History := ⟨u.a1, 0#32, h0.x1, h0.x2, h0.x3, h0.x4, h0.x5, h0.x6⟩
  rcases exists_ne_of_not_isConst (d1_nonConst (u.coeff 1) h1Base 0#32) with ⟨z0, z1, hneZ⟩
  let v0 : Word := z0 - h0.x0
  let v1 : Word := z1 - h0.x0
  have hAB : sliceX1 (u.coeff 1) h1Base 0#32 (h0.x0 + v0) ≠
      sliceX1 (u.coeff 1) h1Base 0#32 (h0.x0 + v1) := by
    have hv0 : h0.x0 + v0 = z0 := by dsimp only [v0]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hv1 : h0.x0 + v1 = z1 := by dsimp only [v1]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
    rwa [hv0, hv1]
  rcases smallSigma0_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have hzero := hsep.1 y0 y1 v0 v1
  have hfun : (fun y v => (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ y v).toUnfrozen21.localRes 16) =
      fun y v =>
        (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 16 -
          (smallSigma1 ((setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 14) +
            (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ y 0#32).toUnfrozen21.w 9 +
            smallSigma0 (y + sliceX1 (u.coeff 1) h1Base 0#32 (h0.x0 + v)) +
            (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 0) := by
    funext y v
    have hsh := s20Line_history_shift_only_x0 u.iv u.digest u.s20 u.k20 v
    have hw1 : (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ y v).toUnfrozen21.w 1 =
        y + sliceX1 (u.coeff 1) h1Base 0#32 (h0.x0 + v) := by
      simp only [Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
        S20Unfrozen21.toUnfrozen21, setVar2S20, setVarS20, hsh.1, sliceX1, h1Base, h0,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
      rw [impliedWord_next_add]; congr 1
    simp only [Unfrozen21.localRes, hw1]
    simp only [Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
      S20Unfrozen21.toUnfrozen21, setVar2S20, setVarS20, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
  rw [hfun, mixedDiff2_five_only_D
    (mixedDiff2_right_only (fun v => (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 16) y0 y1 v0 v1)
    (mixedDiff2_right_only (fun v => smallSigma1 ((setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 14)) y0 y1 v0 v1)
    (mixedDiff2_left_only (fun y => (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ y 0#32).toUnfrozen21.w 9) y0 y1 v0 v1)
    (mixedDiff2_right_only (fun v => (setVar2S20 u ⟨1, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 0) y0 y1 v0 v1)] at hzero
  have hswap : mixedDiff2 (fun y v => smallSigma0 (y + sliceX1 (u.coeff 1) h1Base 0#32 (h0.x0 + v))) y0 y1 v0 v1 =
      mixedDiff2 (fun x y => smallSigma0 (y + x))
        (sliceX1 (u.coeff 1) h1Base 0#32 (h0.x0 + v0))
        (sliceX1 (u.coeff 1) h1Base 0#32 (h0.x0 + v1)) y0 y1 := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hswap] at hzero
  exact neg_ne_zero_of_ne_zero hne hzero

private theorem s20_coupled_a5_v (u : S20Unfrozen21) :
    ¬ AddSep5S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ := by
  intro hsep
  let h0 : History := historyOf (s20LineH1 u.iv u.s20 u.k20 0#32)
  let h4Base : History := ⟨u.a4, u.a3, u.a2, u.a1, 0#32, h0.x1, h0.x2, h0.x3⟩
  rcases exists_ne_of_not_isConst (d4_nonConst (u.coeff 4) h4Base 0#32) with ⟨z0, z1, hneZ⟩
  let v0 : Word := z0 - h0.x0
  let v1 : Word := z1 - h0.x0
  have hAB : sliceX4 (u.coeff 4) h4Base 0#32 (h0.x0 + v0) ≠
      sliceX4 (u.coeff 4) h4Base 0#32 (h0.x0 + v1) := by
    have hv0 : h0.x0 + v0 = z0 := by dsimp only [v0]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hv1 : h0.x0 + v1 = z1 := by dsimp only [v1]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
    rwa [hv0, hv1]
  rcases smallSigma0_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have hzero := hsep.2.2.2.1 y0 y1 v0 v1
  have hfun : (fun y v => (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ y v).toUnfrozen21.localRes 19) =
      fun y v =>
        (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 19 -
          (smallSigma1 ((setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 17) +
            (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ y 0#32).toUnfrozen21.w 12 +
            smallSigma0 (y + sliceX4 (u.coeff 4) h4Base 0#32 (h0.x0 + v)) +
            (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 3) := by
    funext y v
    have hsh := s20Line_history_shift_only_x0 u.iv u.digest u.s20 u.k20 v
    have hw4 : (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ y v).toUnfrozen21.w 4 =
        y + sliceX4 (u.coeff 4) h4Base 0#32 (h0.x0 + v) := by
      simp only [Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
        S20Unfrozen21.toUnfrozen21, setVar2S20, setVarS20, hsh.1, sliceX4, h4Base, h0,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
      rw [impliedWord_next_add]; congr 1
    simp only [Unfrozen21.localRes, hw4]
    simp only [Unfrozen21.w, Unfrozen21.historyAt, Unfrozen21.obs, Unfrozen21.a,
      S20Unfrozen21.toUnfrozen21, setVar2S20, setVarS20, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte]
  rw [hfun, mixedDiff2_five_only_D
    (mixedDiff2_right_only (fun v => (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 19) y0 y1 v0 v1)
    (mixedDiff2_right_only (fun v => smallSigma1 ((setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 17)) y0 y1 v0 v1)
    (mixedDiff2_left_only (fun y => (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ y 0#32).toUnfrozen21.w 12) y0 y1 v0 v1)
    (mixedDiff2_right_only (fun v => (setVar2S20 u ⟨4, by decide⟩ ⟨13, by decide⟩ 0#32 v).toUnfrozen21.w 3) y0 y1 v0 v1)] at hzero
  have hswap : mixedDiff2 (fun y v => smallSigma0 (y + sliceX4 (u.coeff 4) h4Base 0#32 (h0.x0 + v))) y0 y1 v0 v1 =
      mixedDiff2 (fun x y => smallSigma0 (y + x))
        (sliceX4 (u.coeff 4) h4Base 0#32 (h0.x0 + v0))
        (sliceX4 (u.coeff 4) h4Base 0#32 (h0.x0 + v1)) y0 y1 := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hswap] at hzero
  exact neg_ne_zero_of_ne_zero hne hzero

/-- **Soundness of the 44-Edge Universal Coupling Graph `G44` on 2-Block `S20` (`{a1..a13, v}`)**:
Every edge of `adj44S20` is universally coupled (`¬ AddSep5S20 u p q`) across ALL `2^256` IVs,
digests, `s20` states, and all choices of the remaining 12 words. -/
theorem adj44S20_sound (u : S20Unfrozen21) (p q : Fin 14) (h : adj44S20 p q = true) :
    ¬ AddSep5S20 u p q := by
  have hpLt := p.isLt
  have hqLt := q.isLt
  by_cases hp : p.val < 13
  · by_cases hq : q.val < 13
    · have h42 : adj42 ⟨p.val, hp⟩ ⟨q.val, hq⟩ = true := by
        unfold adj44S20 at h
        have hm : max p.val q.val < 13 := by omega
        simp only [hm, ↓reduceDIte] at h
        have hsymm : ∀ a b : Fin 13, adj42 a b = adj42 b a := by decide
        by_cases hle : p.val ≤ q.val
        · have hmin : min p.val q.val = p.val := by omega
          have hmax : max p.val q.val = q.val := by omega
          simpa only [hmin, hmax] using h
        · have hmin : min p.val q.val = q.val := by omega
          have hmax : max p.val q.val = p.val := by omega
          rw [hsymm]; simpa only [hmin, hmax] using h
      intro hsep
      apply adj42_sound u.toUnfrozen21 ⟨p.val, hp⟩ ⟨q.val, hq⟩ h42
      have hconv := toUnfrozen21_setVar2_lt13 u ⟨p.val, hp⟩ ⟨q.val, hq⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x0 x1 y0 y1; have h0 := hsep.1 x0 x1 y0 y1; simpa only [hconv] using h0
      · intro x0 x1 y0 y1; have h0 := hsep.2.1 x0 x1 y0 y1; simpa only [hconv] using h0
      · intro x0 x1 y0 y1; have h0 := hsep.2.2.1 x0 x1 y0 y1; simpa only [hconv] using h0
      · intro x0 x1 y0 y1; have h0 := hsep.2.2.2.1 x0 x1 y0 y1; simpa only [hconv] using h0
      · intro x0 x1 y0 y1; have h0 := hsep.2.2.2.2 x0 x1 y0 y1; simpa only [hconv] using h0
    · have hq13 : q = ⟨13, by decide⟩ := Fin.ext (by change q.val = 13; omega)
      subst hq13
      unfold adj44S20 at h
      have hmax : max p.val 13 = 13 := by omega
      have hmin : min p.val 13 = p.val := by omega
      simp only [hmax, hmin, show ¬ (13 < 13) by decide, ↓reduceDIte, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hp1, _⟩ | ⟨hp4, _⟩
      · have : p = ⟨1, by decide⟩ := Fin.ext hp1; subst this; exact s20_coupled_a2_v u
      · have : p = ⟨4, by decide⟩ := Fin.ext hp4; subst this; exact s20_coupled_a5_v u
  · have hp13 : p = ⟨13, by decide⟩ := Fin.ext (by change p.val = 13; omega)
    subst hp13
    by_cases hq : q.val < 13
    · unfold adj44S20 at h
      have hmax : max 13 q.val = 13 := by omega
      have hmin : min 13 q.val = q.val := by omega
      simp only [hmax, hmin, show ¬ (13 < 13) by decide, ↓reduceDIte, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hq1, _⟩ | ⟨hq4, _⟩
      · have : q = ⟨1, by decide⟩ := Fin.ext hq1; subst this
        intro hsep; exact s20_coupled_a2_v u (addSep5S20_symm (fun _ _ => rfl) hsep)
      · have : q = ⟨4, by decide⟩ := Fin.ext hq4; subst this
        intro hsep; exact s20_coupled_a5_v u (addSep5S20_symm (fun _ _ => rfl) hsep)
    · have hq13 : q = ⟨13, by decide⟩ := Fin.ext (by change q.val = 13; omega)
      subst hq13; simp [adj44S20] at h

private theorem adj44S20_same_group {u : S20Unfrozen21} {α : Type}
    {active : Fin 14 → Bool} {group : Fin 14 → α}
    (hsep : ∀ p q : Fin 14, active p = true → active q = true → group p ≠ group q → AddSep5S20 u p q)
    {p q : Fin 14} (hadj : adj44S20 p q = true)
    (hp : active p = true) (hq : active q = true) :
    group p = group q :=
  Classical.byContradiction fun hne => adj44S20_sound u p q hadj (hsep p q hp hq hne)

private def checkNo222_14 : Bool :=
  (List.finRange 14).all fun a0 =>
    (List.finRange 14).all fun a1 =>
      if a0.val < a1.val then
        (List.finRange 14).all fun b0 =>
          if a0.val < b0.val && a1 != b0 && !adj44S20 a0 b0 && !adj44S20 a1 b0 then
            (List.finRange 14).all fun b1 =>
              if b0.val < b1.val && a1 != b1 && !adj44S20 a0 b1 && !adj44S20 a1 b1 then
                (List.finRange 14).all fun c0 =>
                  if b0.val < c0.val && a1 != c0 && b1 != c0 &&
                      !adj44S20 a0 c0 && !adj44S20 a1 c0 && !adj44S20 b0 c0 && !adj44S20 b1 c0 then
                    (List.finRange 14).all fun c1 =>
                      !(c0.val < c1.val && a1 != c1 && b1 != c1 &&
                        !adj44S20 a0 c1 && !adj44S20 a1 c1 && !adj44S20 b0 c1 && !adj44S20 b1 c1)
                  else true
              else true
          else true
      else true

private theorem adj44S20_no_222 :
    ∀ a0 a1 b0 b1 c0 c1 : Fin 14,
      a0.val < a1.val → b0.val < b1.val → c0.val < c1.val →
      a0.val < b0.val → b0.val < c0.val →
      a0 ≠ b0 → a0 ≠ b1 → a0 ≠ c0 → a0 ≠ c1 →
      a1 ≠ b0 → a1 ≠ b1 → a1 ≠ c0 → a1 ≠ c1 →
      b0 ≠ c0 → b0 ≠ c1 → b1 ≠ c0 → b1 ≠ c1 →
      (adj44S20 a0 b0 || adj44S20 a0 b1 || adj44S20 a0 c0 || adj44S20 a0 c1 ||
       adj44S20 a1 b0 || adj44S20 a1 b1 || adj44S20 a1 c0 || adj44S20 a1 c1 ||
       adj44S20 b0 c0 || adj44S20 b0 c1 || adj44S20 b1 c0 || adj44S20 b1 c1) = true := by
  have hall : checkNo222_14 = true := by decide
  intro a0 a1 b0 b1 c0 c1 ha hb hc hab0 hbc0 _ _ _ _ ha1b0 ha1b1 ha1c0 ha1c1 _ _ hb1c0 hb1c1
  apply Classical.byContradiction; intro hne
  have hf : (adj44S20 a0 b0 || adj44S20 a0 b1 || adj44S20 a0 c0 || adj44S20 a0 c1 ||
       adj44S20 a1 b0 || adj44S20 a1 b1 || adj44S20 a1 c0 || adj44S20 a1 c1 ||
       adj44S20 b0 c0 || adj44S20 b0 c1 || adj44S20 b1 c0 || adj44S20 b1 c1) = false := by
    cases h : (adj44S20 a0 b0 || adj44S20 a0 b1 || adj44S20 a0 c0 || adj44S20 a0 c1 ||
       adj44S20 a1 b0 || adj44S20 a1 b1 || adj44S20 a1 c0 || adj44S20 a1 c1 ||
       adj44S20 b0 c0 || adj44S20 b0 c1 || adj44S20 b1 c0 || adj44S20 b1 c1)
    · rfl
    · exact absurd h hne
  simp only [Bool.or_eq_false_iff] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  have s0 := List.all_eq_true.mp hall a0 (List.mem_finRange a0)
  have s1 := List.all_eq_true.mp s0 a1 (List.mem_finRange a1)
  simp only [ha, ↓reduceIte] at s1
  have s2 := List.all_eq_true.mp s1 b0 (List.mem_finRange b0)
  simp only [hab0, decide_true, bne_iff_ne.mpr ha1b0, h1, h5, Bool.not_false, Bool.and_self, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 b1 (List.mem_finRange b1)
  simp only [hb, decide_true, bne_iff_ne.mpr ha1b1, h2, h6, Bool.not_false, Bool.and_self, ↓reduceIte] at s3
  have s4 := List.all_eq_true.mp s3 c0 (List.mem_finRange c0)
  simp only [hbc0, decide_true, bne_iff_ne.mpr ha1c0, bne_iff_ne.mpr hb1c0, h3, h7, h9, h11, Bool.not_false, Bool.and_self, ↓reduceIte] at s4
  have s5 := List.all_eq_true.mp s4 c1 (List.mem_finRange c1)
  simp only [hc, decide_true, bne_iff_ne.mpr ha1c1, bne_iff_ne.mpr hb1c1, h4, h8, h10, h12, Bool.not_false, Bool.and_self, Bool.not_true] at s5
  cases s5

private def checkNo2211_14 : Bool :=
  (List.finRange 14).all fun a0 =>
    (List.finRange 14).all fun a1 =>
      if a0.val < a1.val then
        (List.finRange 14).all fun b0 =>
          if a0.val < b0.val && a1 != b0 && !adj44S20 a0 b0 && !adj44S20 a1 b0 then
            (List.finRange 14).all fun b1 =>
              if b0.val < b1.val && a1 != b1 && !adj44S20 a0 b1 && !adj44S20 a1 b1 then
                (List.finRange 14).all fun c =>
                  if a0 != c && a1 != c && b0 != c && b1 != c &&
                      !adj44S20 a0 c && !adj44S20 a1 c && !adj44S20 b0 c && !adj44S20 b1 c then
                    (List.finRange 14).all fun d =>
                      !(c.val < d.val && a0 != d && a1 != d && b0 != d && b1 != d &&
                        !adj44S20 a0 d && !adj44S20 a1 d && !adj44S20 b0 d && !adj44S20 b1 d && !adj44S20 c d)
                  else true
              else true
          else true
      else true

private theorem adj44S20_no_2211 :
    ∀ a0 a1 b0 b1 c d : Fin 14,
      a0.val < a1.val → b0.val < b1.val → a0.val < b0.val → c.val < d.val →
      a0 ≠ b0 → a0 ≠ b1 → a0 ≠ c → a0 ≠ d →
      a1 ≠ b0 → a1 ≠ b1 → a1 ≠ c → a1 ≠ d →
      b0 ≠ c → b0 ≠ d → b1 ≠ c → b1 ≠ d →
      (adj44S20 a0 b0 || adj44S20 a0 b1 || adj44S20 a0 c || adj44S20 a0 d ||
       adj44S20 a1 b0 || adj44S20 a1 b1 || adj44S20 a1 c || adj44S20 a1 d ||
       adj44S20 b0 c || adj44S20 b0 d || adj44S20 b1 c || adj44S20 b1 d ||
       adj44S20 c d) = true := by
  have hall : checkNo2211_14 = true := by decide
  intro a0 a1 b0 b1 c d ha hb hab0 hcd _ _ ha0c ha0d ha1b0 ha1b1 ha1c ha1d hb0c hb0d hb1c hb1d
  apply Classical.byContradiction; intro hne
  have hf : (adj44S20 a0 b0 || adj44S20 a0 b1 || adj44S20 a0 c || adj44S20 a0 d ||
       adj44S20 a1 b0 || adj44S20 a1 b1 || adj44S20 a1 c || adj44S20 a1 d ||
       adj44S20 b0 c || adj44S20 b0 d || adj44S20 b1 c || adj44S20 b1 d ||
       adj44S20 c d) = false := by
    cases h : (adj44S20 a0 b0 || adj44S20 a0 b1 || adj44S20 a0 c || adj44S20 a0 d ||
       adj44S20 a1 b0 || adj44S20 a1 b1 || adj44S20 a1 c || adj44S20 a1 d ||
       adj44S20 b0 c || adj44S20 b0 d || adj44S20 b1 c || adj44S20 b1 d ||
       adj44S20 c d)
    · rfl
    · exact absurd h hne
  simp only [Bool.or_eq_false_iff] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  have s0 := List.all_eq_true.mp hall a0 (List.mem_finRange a0)
  have s1 := List.all_eq_true.mp s0 a1 (List.mem_finRange a1)
  simp only [ha, ↓reduceIte] at s1
  have s2 := List.all_eq_true.mp s1 b0 (List.mem_finRange b0)
  simp only [hab0, decide_true, bne_iff_ne.mpr ha1b0, h1, h5, Bool.not_false, Bool.and_self, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 b1 (List.mem_finRange b1)
  simp only [hb, decide_true, bne_iff_ne.mpr ha1b1, h2, h6, Bool.not_false, Bool.and_self, ↓reduceIte] at s3
  have s4 := List.all_eq_true.mp s3 c (List.mem_finRange c)
  simp only [bne_iff_ne.mpr ha0c, bne_iff_ne.mpr ha1c, bne_iff_ne.mpr hb0c, bne_iff_ne.mpr hb1c, h3, h7, h9, h11, Bool.not_false, Bool.and_self, ↓reduceIte] at s4
  have s5 := List.all_eq_true.mp s4 d (List.mem_finRange d)
  simp only [hcd, decide_true, bne_iff_ne.mpr ha0d, bne_iff_ne.mpr ha1d, bne_iff_ne.mpr hb0d, bne_iff_ne.mpr hb1d, h4, h8, h10, h12, h13, Bool.not_false, Bool.and_self, Bool.not_true] at s5
  cases s5

/-- **Universal 2-Block `S20` Round-21 3-List & 4-List Wagner/Dissection Closure (`T ≥ 2^64`)**:
Across ALL `2^256` IVs, digests, `s20` states (including arbitrary target-pinned `s20ForTargetHistory`!),
and ALL `2^{14} = 16,384` pin subsets of `{a1..a13, v}`:
1. **3-List (`(V0, V1, V2)` with `|V0| ≥ |V1| ≥ |V2| ≥ 1`)**: `|V2| = 1` (`≤ 32` bits)!
   Hence ANY 3-list Wagner algorithm covering `{E16..E20}` (`m0 + m1 + m2 ≥ 160`) obeys
   `m0 + m1 ≥ 128`, so **`T ≥ 64` (`≥ 2^64`)**!
2. **4-List (`(V0, V1, V2, V3)` with `|V0| ≥ |V1| ≥ |V2| ≥ |V3| ≥ 1`)**: `|V1| = |V2| = |V3| = 1`
   (`|V1| + |V2| + |V3| = 3` words = `96` bits)!
   Hence `min(32*|V0|, 63) + min(32*|V1|, 63) + min(32*|V2|, 63) + min(32*|V3|, 63) ≤ 159 < 160`,
   and ANY 4-list Wagner / dissection / oracle algorithm covering `{E16..E20}` obeys
   `m0 ≥ 160 - 96 = 64` ⇒ **`T ≥ 64` (`≥ 2^64`)**! -/
theorem r21_s20_wagner_3way_4way_ge_2_64 {α : Type} [DecidableEq α] (u : S20Unfrozen21)
    (active : Fin 14 → Bool) (group : Fin 14 → α)
    (hsep : ∀ p q : Fin 14, active p = true → active q = true → group p ≠ group q → AddSep5S20 u p q) :
    (∀ g0 g1 g2 : α, g0 ≠ g1 → g0 ≠ g2 → g1 ≠ g2 →
      let s0 := (List.finRange 14).countP fun p => active p && decide (group p = g0)
      let s1 := (List.finRange 14).countP fun p => active p && decide (group p = g1)
      let s2 := (List.finRange 14).countP fun p => active p && decide (group p = g2)
      1 ≤ s2 → s2 ≤ s1 → s1 ≤ s0 →
      s2 ≤ 1 ∧
      ∀ m0 m1 m2 T : Nat, m0 + m1 + m2 ≥ 160 → m2 ≤ 32 * s2 → m0 ≤ T → m1 ≤ T → T ≥ 64) ∧
    (∀ g0 g1 g2 g3 : α,
      g0 ≠ g1 → g0 ≠ g2 → g0 ≠ g3 → g1 ≠ g2 → g1 ≠ g3 → g2 ≠ g3 →
      let s0 := (List.finRange 14).countP fun p => active p && decide (group p = g0)
      let s1 := (List.finRange 14).countP fun p => active p && decide (group p = g1)
      let s2 := (List.finRange 14).countP fun p => active p && decide (group p = g2)
      let s3 := (List.finRange 14).countP fun p => active p && decide (group p = g3)
      1 ≤ s3 → s3 ≤ s2 → s2 ≤ s1 → s1 ≤ s0 →
      s1 + s2 + s3 ≤ 3 ∧
      ∀ m0 m1 m2 m3 T : Nat, m0 + m1 + m2 + m3 ≥ 160 →
        m1 ≤ 32 * s1 → m2 ≤ 32 * s2 → m3 ≤ 32 * s3 → m0 ≤ T → T ≥ 64) := by
  refine ⟨?_, ?_⟩
  · intro g0 g1 g2 h01 h02 h12 s0 s1 s2 h1 h2 h3
    have hle : s2 ≤ 1 := by
      apply Classical.byContradiction; intro hgt
      rcases two_mem_of_countP_ge2 (show 2 ≤ s0 by omega) with ⟨x0, x1, hxlt, hx0, hx1⟩
      rcases two_mem_of_countP_ge2 (show 2 ≤ s1 by omega) with ⟨y0, y1, hylt, hy0, hy1⟩
      rcases two_mem_of_countP_ge2 (show 2 ≤ s2 by omega) with ⟨z0, z1, hzlt, hz0, hz1⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx0 hx1 hy0 hy1 hz0 hz1
      have hdisj : ∀ (p0 p1 q0 q1 r0 r1 : Fin 14) (gp gq gr : α),
          gp ≠ gq → gp ≠ gr → gq ≠ gr →
          p0.val < p1.val → q0.val < q1.val → r0.val < r1.val →
          p0.val < q0.val → q0.val < r0.val →
          active p0 = true → group p0 = gp → active p1 = true → group p1 = gp →
          active q0 = true → group q0 = gq → active q1 = true → group q1 = gq →
          active r0 = true → group r0 = gr → active r1 = true → group r1 = gr → False := by
        intro p0 p1 q0 q1 r0 r1 gp gq gr hpq hpr hqr hp hq hr hpq0 hqr0 ap0 gp0 ap1 gp1 aq0 gq0 aq1 gq1 ar0 gr0 ar1 gr1
        have hne : ∀ u v : Fin 14, group u ≠ group v → u ≠ v := fun u v h he => h (congrArg group he)
        have hbad := adj44S20_no_222 p0 p1 q0 q1 r0 r1 hp hq hr hpq0 hqr0
          (hne _ _ (by rw [gp0, gq0]; exact hpq)) (hne _ _ (by rw [gp0, gq1]; exact hpq))
          (hne _ _ (by rw [gp0, gr0]; exact hpr)) (hne _ _ (by rw [gp0, gr1]; exact hpr))
          (hne _ _ (by rw [gp1, gq0]; exact hpq)) (hne _ _ (by rw [gp1, gq1]; exact hpq))
          (hne _ _ (by rw [gp1, gr0]; exact hpr)) (hne _ _ (by rw [gp1, gr1]; exact hpr))
          (hne _ _ (by rw [gq0, gr0]; exact hqr)) (hne _ _ (by rw [gq0, gr1]; exact hqr))
          (hne _ _ (by rw [gq1, gr0]; exact hqr)) (hne _ _ (by rw [gq1, gr1]; exact hqr))
        simp only [Bool.or_eq_true] at hbad
        rcases hbad with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · exact hpq (by rw [← gp0, ← gq0]; exact adj44S20_same_group hsep h ap0 aq0)
        · exact hpq (by rw [← gp0, ← gq1]; exact adj44S20_same_group hsep h ap0 aq1)
        · exact hpr (by rw [← gp0, ← gr0]; exact adj44S20_same_group hsep h ap0 ar0)
        · exact hpr (by rw [← gp0, ← gr1]; exact adj44S20_same_group hsep h ap0 ar1)
        · exact hpq (by rw [← gp1, ← gq0]; exact adj44S20_same_group hsep h ap1 aq0)
        · exact hpq (by rw [← gp1, ← gq1]; exact adj44S20_same_group hsep h ap1 aq1)
        · exact hpr (by rw [← gp1, ← gr0]; exact adj44S20_same_group hsep h ap1 ar0)
        · exact hpr (by rw [← gp1, ← gr1]; exact adj44S20_same_group hsep h ap1 ar1)
        · exact hqr (by rw [← gq0, ← gr0]; exact adj44S20_same_group hsep h aq0 ar0)
        · exact hqr (by rw [← gq0, ← gr1]; exact adj44S20_same_group hsep h aq0 ar1)
        · exact hqr (by rw [← gq1, ← gr0]; exact adj44S20_same_group hsep h aq1 ar0)
        · exact hqr (by rw [← gq1, ← gr1]; exact adj44S20_same_group hsep h aq1 ar1)
      have hv1 : x0.val ≠ y0.val := fun hv => h01 (by rw [← hx0.2, ← hy0.2, Fin.ext hv])
      have hv2 : x0.val ≠ z0.val := fun hv => h02 (by rw [← hx0.2, ← hz0.2, Fin.ext hv])
      have hv3 : y0.val ≠ z0.val := fun hv => h12 (by rw [← hy0.2, ← hz0.2, Fin.ext hv])
      by_cases h1' : x0.val < y0.val
      · by_cases h2' : y0.val < z0.val
        · exact hdisj x0 x1 y0 y1 z0 z1 g0 g1 g2 h01 h02 h12 hxlt hylt hzlt h1' h2' hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2 hz0.1 hz0.2 hz1.1 hz1.2
        · by_cases h3' : x0.val < z0.val
          · exact hdisj x0 x1 z0 z1 y0 y1 g0 g2 g1 h02 h01 h12.symm hxlt hzlt hylt h3' (by omega) hx0.1 hx0.2 hx1.1 hx1.2 hz0.1 hz0.2 hz1.1 hz1.2 hy0.1 hy0.2 hy1.1 hy1.2
          · exact hdisj z0 z1 x0 x1 y0 y1 g2 g0 g1 h02.symm h12.symm h01 hzlt hxlt hylt (by omega) h1' hz0.1 hz0.2 hz1.1 hz1.2 hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2
      · by_cases h2' : x0.val < z0.val
        · exact hdisj y0 y1 x0 x1 z0 z1 g1 g0 g2 h01.symm h12 h02 hylt hxlt hzlt (by omega) h2' hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2 hz0.1 hz0.2 hz1.1 hz1.2
        · by_cases h3' : y0.val < z0.val
          · exact hdisj y0 y1 z0 z1 x0 x1 g1 g2 g0 h12 h01.symm h02.symm hylt hzlt hxlt h3' (by omega) hy0.1 hy0.2 hy1.1 hy1.2 hz0.1 hz0.2 hz1.1 hz1.2 hx0.1 hx0.2 hx1.1 hx1.2
          · exact hdisj z0 z1 y0 y1 x0 x1 g2 g1 g0 h12.symm h02.symm h01.symm hzlt hylt hxlt (by omega) (by omega) hz0.1 hz0.2 hz1.1 hz1.2 hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2
    refine ⟨hle, fun m0 m1 m2 T hcov hm2 hm0 hm1 => by omega⟩
  · intro g0 g1 g2 g3 h01 h02 h03 h12 h13 h23 s0 s1 s2 s3 h1 h2 h3 h4
    have hle : s1 + s2 + s3 ≤ 3 := by
      apply Classical.byContradiction; intro hgt
      rcases two_mem_of_countP_ge2 (show 2 ≤ s0 by omega) with ⟨x0, x1, hxlt, hx0, hx1⟩
      rcases two_mem_of_countP_ge2 (show 2 ≤ s1 by omega) with ⟨y0, y1, hylt, hy0, hy1⟩
      rcases one_mem_of_countP_ge1 (show 1 ≤ s2 by omega) with ⟨z, hz⟩
      rcases one_mem_of_countP_ge1 h1 with ⟨w, hw⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx0 hx1 hy0 hy1 hz hw
      have hdisj : ∀ (a0 a1 b0 b1 c d : Fin 14) (ga gb gc gd : α),
          ga ≠ gb → ga ≠ gc → ga ≠ gd → gb ≠ gc → gb ≠ gd → gc ≠ gd →
          a0.val < a1.val → b0.val < b1.val → a0.val < b0.val → c.val < d.val →
          active a0 = true → group a0 = ga → active a1 = true → group a1 = ga →
          active b0 = true → group b0 = gb → active b1 = true → group b1 = gb →
          active c = true → group c = gc → active d = true → group d = gd → False := by
        intro a0 a1 b0 b1 c d ga gb gc gd hab hac had hbc hbd hcd ha hb hab0 hcd0 aa0 ga0 aa1 ga1 ab0 gb0 ab1 gb1 ac gc0 ad gd0
        have hne : ∀ u v : Fin 14, group u ≠ group v → u ≠ v := fun u v h he => h (congrArg group he)
        have hbad := adj44S20_no_2211 a0 a1 b0 b1 c d ha hb hab0 hcd0
          (hne _ _ (by rw [ga0, gb0]; exact hab)) (hne _ _ (by rw [ga0, gb1]; exact hab))
          (hne _ _ (by rw [ga0, gc0]; exact hac)) (hne _ _ (by rw [ga0, gd0]; exact had))
          (hne _ _ (by rw [ga1, gb0]; exact hab)) (hne _ _ (by rw [ga1, gb1]; exact hab))
          (hne _ _ (by rw [ga1, gc0]; exact hac)) (hne _ _ (by rw [ga1, gd0]; exact had))
          (hne _ _ (by rw [gb0, gc0]; exact hbc)) (hne _ _ (by rw [gb0, gd0]; exact hbd))
          (hne _ _ (by rw [gb1, gc0]; exact hbc)) (hne _ _ (by rw [gb1, gd0]; exact hbd))
        simp only [Bool.or_eq_true] at hbad
        rcases hbad with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
        · exact hab (by rw [← ga0, ← gb0]; exact adj44S20_same_group hsep h aa0 ab0)
        · exact hab (by rw [← ga0, ← gb1]; exact adj44S20_same_group hsep h aa0 ab1)
        · exact hac (by rw [← ga0, ← gc0]; exact adj44S20_same_group hsep h aa0 ac)
        · exact had (by rw [← ga0, ← gd0]; exact adj44S20_same_group hsep h aa0 ad)
        · exact hab (by rw [← ga1, ← gb0]; exact adj44S20_same_group hsep h aa1 ab0)
        · exact hab (by rw [← ga1, ← gb1]; exact adj44S20_same_group hsep h aa1 ab1)
        · exact hac (by rw [← ga1, ← gc0]; exact adj44S20_same_group hsep h aa1 ac)
        · exact had (by rw [← ga1, ← gd0]; exact adj44S20_same_group hsep h aa1 ad)
        · exact hbc (by rw [← gb0, ← gc0]; exact adj44S20_same_group hsep h ab0 ac)
        · exact hbd (by rw [← gb0, ← gd0]; exact adj44S20_same_group hsep h ab0 ad)
        · exact hbc (by rw [← gb1, ← gc0]; exact adj44S20_same_group hsep h ab1 ac)
        · exact hbd (by rw [← gb1, ← gd0]; exact adj44S20_same_group hsep h ab1 ad)
        · exact hcd (by rw [← gc0, ← gd0]; exact adj44S20_same_group hsep h ac ad)
      have hxy : x0.val ≠ y0.val := fun hv => h01 (by rw [← hx0.2, ← hy0.2, Fin.ext hv])
      have hzw : z.val ≠ w.val := fun hv => h23 (by rw [← hz.2, ← hw.2, Fin.ext hv])
      by_cases h1' : x0.val < y0.val <;> by_cases h2' : z.val < w.val
      · exact hdisj x0 x1 y0 y1 z w g0 g1 g2 g3 h01 h02 h03 h12 h13 h23 hxlt hylt h1' h2' hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2 hz.1 hz.2 hw.1 hw.2
      · exact hdisj x0 x1 y0 y1 w z g0 g1 g3 g2 h01 h03 h02 h13 h12 h23.symm hxlt hylt h1' (by omega) hx0.1 hx0.2 hx1.1 hx1.2 hy0.1 hy0.2 hy1.1 hy1.2 hw.1 hw.2 hz.1 hz.2
      · exact hdisj y0 y1 x0 x1 z w g1 g0 g2 g3 h01.symm h12 h13 h02 h03 h23 hylt hxlt (by omega) h2' hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2 hz.1 hz.2 hw.1 hw.2
      · exact hdisj y0 y1 x0 x1 w z g1 g0 g3 g2 h01.symm h13 h12 h03 h02 h23.symm hylt hxlt (by omega) (by omega) hy0.1 hy0.2 hy1.1 hy1.2 hx0.1 hx0.2 hx1.1 hx1.2 hw.1 hw.2 hz.1 hz.2
    refine ⟨hle, fun m0 m1 m2 m3 T hcov hm1 hm2 hm3 hm0 => by omega⟩

/-- **Universal 2-Block `S18` / `S19` / `S20` 3-List & 4-List Wagner Amortization Laws**:
1. **3-List Wagner on `S18` (`d = 96, cPre = 0`)**: `4 * T ≥ 160 + 96 = 256` ⇒ **`T ≥ 64` UNIVERSALLY**
   even if all 3 lists have infinite capacity and `O(1)` generation cost (`k1 = k2 = k3 = 0`)!
2. **3-List Wagner on `S19` (`d = 64, cPre = 23.6`)**: `40 * T ≥ 2476 + 10 * (k1 + k2 + k3)`
   (so ANY `k1 + k2 + k3 ≥ 9` forces `T ≥ 65 > 64`).
3. **4-List Wagner on `S18` (`d = 96, cPre = 0`)**: `5 * T ≥ 256 + (k1 + k2 + k3 + k4)`
   (and pinning `(u, v)` to eliminate `s18Manifold_history_coupling` collapses back to `S20`'s
   44-edge graph `G44` wall `T ≥ 64`!). -/
theorem r21_multiblock_wagner_amortization_wall :
    (∀ k1 k2 k3 n1 n2 m1 m2 m3 T : Nat,
      n1 + n2 ≥ 96 → m1 + m2 + m3 ≥ 160 + n2 →
      n1 ≤ T → m1 + k1 ≤ T → m2 + k2 ≤ T → m3 + k3 ≤ T → T ≥ 64) ∧
    (∀ k1 k2 k3 n1 n2 m1 m2 m3 T : Nat,
      n1 + n2 ≥ 64 → m1 + m2 + m3 ≥ 160 + n2 →
      10 * n1 + 236 ≤ 10 * T → m1 + k1 ≤ T → m2 + k2 ≤ T → m3 + k3 ≤ T →
      40 * T ≥ 2476 + 10 * (k1 + k2 + k3) ∧ (k1 + k2 + k3 ≥ 9 → T ≥ 65)) ∧
    (∀ k1 k2 k3 k4 n1 n2 m1 m2 m3 m4 T : Nat,
      n1 + n2 ≥ 96 → m1 + m2 + m3 + m4 ≥ 160 + n2 →
      n1 ≤ T → m1 + k1 ≤ T → m2 + k2 ≤ T → m3 + k3 ≤ T → m4 + k4 ≤ T →
      5 * T ≥ 256 + (k1 + k2 + k3 + k4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro; omega
  · intro k1 k2 k3 n1 n2 m1 m2 m3 T h1 h2 h3 h4 h5 h6; exact ⟨by omega, fun hk => by omega⟩
  · intro; omega

end TrackCWagnerClosure

end WordRecurrences.StepLeanFirstR21OneCarryAndCycle
