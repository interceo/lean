import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import TwoBlockForward
import SHA256TwoBlockPadding
import SwanPaddingAgreement
import StepSatCarryElim
import Step19TriangularFold
import Step20CrossSigmaAndLinearA6
import Step21UniversalObstruction
import StepLeanFirstImpliedWord
import StepLeanFirstFullEq
import StepLeanFirstR20TwoBlockO1
import StepLeanFirstR20NewBasisAndCarry
import StepLeanFirstR20AffineAndSubmask
import StepLeanFirstR20OneCarryAndNonTri

/-!
# Lean-First Breakthrough & Obstruction Audit:
# Target 1 (Free-Start / Pseudo-Preimage R=20: `O(1)` No-DM vs Universal Davies–Meyer Wall),
# Target 2 (Real FIPS 180-4 119B 2-Block Padded R=20: Fixed-IV `2^{40}`, `959`-Bit `2^{33}`, & `W[13]` Wall),
# Target 3 (Unified Round-19 `TriFold19(c = 0, a6 ⊆ a4)` with `2^{15}` Split-Carry + `2^{10}`/`2^8` Masked Solvers)

Pure `BitVec 32` Lean-First proofs directly on exact SHA-256 definitions —
**0 `sorry`**, **0 `bv_decide`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace WordRecurrences.StepLeanFirstR20FreeStartAndPad

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (gf2Basis gf2Apply gf2Apply_xor gf2_linear_ext_basis
  bigSigma0_xor bigSigma1_xor)
open Step19TriangularFold (TriFold19 stage3F triangular_three_stage_iff_target)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6
  round20_linearA6_iff)
open Step21UniversalObstruction (eqWords canKillVarInWord canKillVarInEq
  canKillVarInWordDM20 canKillVarInEqDM20 isPivotPinned)
open StepLeanFirstImpliedWord (IsConst IsModAffine sliceX0 sliceX1 sliceX4
  d0_nonConst d0_not_modAffine d1_nonConst d1_not_modAffine d4_nonConst d4_not_modAffine)
open StepLeanFirstR20TwoBlockO1 (compress20 twoBlockDigest20 twoBlockDigest20_eq_twoBlockForward
  twoBlockDigest20_eq_iff line1D block1_r20_from_s19_control_224 line1D_history_invariance
  dm20_any_nonzero_h1_perturbation_hits_all4 dm20_lineH_universal_obstruction
  MD119Config20 twoBlock_md119_forward_pad64_free twoBlock_md119_w13_linear_a6
  twoBlock_md119_pad_iff)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff wordParity)
open StepLeanFirstR20NewBasisAndCarry (trifold19_c0_subset_stage3_eq_sigmaDiff
  trifold19_c0_G10 trifold19_c0_Y17_indep_a4 trifold19_c0_subset_full_reduction_iff)
open StepLeanFirstR20AffineAndSubmask (IsMaskedParityCheck masked_gf2_parity_sound mask24Low)
open StepLeanFirstR20OneCarryAndNonTri (borSub nextBor sigmaDiffSplit15Roots
  mem_sigmaDiffSplit15Roots_iff sigmaDiffSplit15Roots_length_le)

/-! ## Shared Bitwise & Abelian-Group Helpers -/

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem sub_cancel_self_sub (A B : Word) : A - (A - B) = B := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm B, BitVec.sub_add_cancel]

private theorem add_sub_cancel_left' (x y : Word) : x + (y - x) = y := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

private theorem getLsbD_allOnes32 (i : Nat) (hi : i < 32) :
    (0xffffffff#32 : Word).getLsbD i = true := by
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [hall, BitVec.getLsbD_allOnes, decide_eq_true hi]

private theorem choose_allOnes' (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_same' (e f : Word) : choose e f f = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> rfl

private theorem not_isConst_sub_shift {f : Word → Word} (h : ¬ IsConst f) (c : Word) :
    ¬ IsConst (fun u => f (c - u)) := by
  intro hc
  apply h
  intro x y
  have hxy := hc (c - x) (c - y)
  dsimp only at hxy
  rwa [sub_cancel_self_sub, sub_cancel_self_sub] at hxy

private theorem not_isModAffine_sub_shift {f : Word → Word} (h : ¬ IsModAffine f) (c : Word) :
    ¬ IsModAffine (fun u => f (c - u)) := by
  intro ha
  apply h
  obtain ⟨α, hα⟩ := (StepLeanFirstImpliedWord.isModAffine_iff_exists_slope _).mp ha
  apply (StepLeanFirstImpliedWord.isModAffine_iff_exists_slope f).mpr
  refine ⟨-α, fun z => ?_⟩
  have hz := hα (c - z)
  have h0 := hα c
  dsimp only at hz h0
  rw [sub_cancel_self_sub] at hz
  rw [BitVec.sub_self] at h0
  have hdiff : f z - f 0#32 = α * (c - z) - α * c := by
    rw [hz, h0]
    let y0 := f (c - 0#32)
    change (y0 + α * (c - z)) - (y0 + α * c) = _
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc y0 + α * (c + -z) + (-y0 + -(α * c))
        = (y0 + -y0) + (α * (c + -z) + -(α * c)) := by ac_rfl
      _ = α * (c + -z) + -(α * c) := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hmul : α * (c - z) - α * c = (-α) * z := by
    rw [BitVec.mul_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_mul]
    calc α * c + -(α * z) + -(α * c) = (α * c + -(α * c)) + -(α * z) := by ac_rfl
      _ = -(α * z) := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [hmul] at hdiff
  exact (BitVec.sub_eq_iff_eq_add.mp hdiff).trans (BitVec.add_comm _ _)

/-! ## Section 1: Target 1 — Free-Start / Pseudo-Preimage 20-Round SHA-256
    (`O(1)` Purely Linear Solver Without Davies–Meyer vs Universal Davies–Meyer Obstructions) -/

section Target1FreeStartR20

/-! ### Part 1A: Exact `O(1)` Purely Linear Free-Start 20-Round Solver (No Davies–Meyer Feed-Forward) -/

/-- Configuration for exact `O(1)` purely linear 20-round free-start compression inversion
(`state (word blk) coeff H0 20 = target` with `H0` free, NO Davies–Meyer feed-forward).
All 256 bits of `(hA, hB, hC, hD, c, a10, a2, a4)` remain completely free! -/
structure FreeStartNoDM20 where
  coeff : Nat → Word
  target : State
  hA : Word
  hB : Word
  hC : Word
  hD : Word
  c : Word
  a10 : Word
  a2 : Word
  a4 : Word

namespace FreeStartNoDM20

/-- Chosen `a1` forcing `e1 = 0xffffffff#32` (killing `hF` in `W[1]` and `hF, hG` in `W[2]`). -/
def a1 (cfg : FreeStartNoDM20) : Word :=
  0xffffffff#32 + temp2 cfg.hA cfg.hB cfg.hC - cfg.hD

/-- Free-start initial state `H0(hF, hG, hH)` with `H0.e = 0xffffffff#32`. -/
def initState (cfg : FreeStartNoDM20) (hF hG hH : Word) : State :=
  ⟨cfg.hA, cfg.hB, cfg.hC, cfg.hD, 0xffffffff#32, hF, hG, hH⟩

/-- Associated `LinearA6_20` instance for `(hF, hG, hH)`. -/
def toLinearA6 (cfg : FreeStartNoDM20) (hF hG hH : Word) : LinearA6_20 :=
  ⟨cfg.coeff, cfg.initState hF hG hH, cfg.target, cfg.c, cfg.a10⟩

/-- Step 1 (`E19 = 0`, purely linear): exact closed-form `a6` (independent of `hF, hG, hH`). -/
def solveA6 (cfg : FreeStartNoDM20) : Word :=
  (cfg.toLinearA6 0#32 0#32 0#32).solveA6 cfg.a1 cfg.a2 cfg.a4

/-- Parameterized Step 2 (`E18 = 0`, purely linear) given `a6`. -/
def solveHFOf (cfg : FreeStartNoDM20) (a6 : Word) : Word :=
  let s := cfg.toLinearA6 0#32 0#32 0#32
  s.w cfg.a1 cfg.a2 cfg.a4 a6 2 -
    (s.w cfg.a1 cfg.a2 cfg.a4 a6 18 -
      smallSigma1 (s.w cfg.a1 cfg.a2 cfg.a4 a6 16) -
      s.w cfg.a1 cfg.a2 cfg.a4 a6 11 -
      smallSigma0 (s.w cfg.a1 cfg.a2 cfg.a4 a6 3))

/-- Parameterized Step 3 (`E17 = 0`, purely linear) given `(a6, hF)`. -/
def solveHGOf (cfg : FreeStartNoDM20) (a6 hF : Word) : Word :=
  let s := cfg.toLinearA6 hF 0#32 0#32
  s.w cfg.a1 cfg.a2 cfg.a4 a6 1 -
    (s.w cfg.a1 cfg.a2 cfg.a4 a6 17 -
      smallSigma1 (s.w cfg.a1 cfg.a2 cfg.a4 a6 15) -
      s.w cfg.a1 cfg.a2 cfg.a4 a6 10 -
      smallSigma0 (s.w cfg.a1 cfg.a2 cfg.a4 a6 2))

/-- Parameterized Step 4 (`E16 = 0`, purely linear) given `(a6, hF, hG)`. -/
def solveHHOf (cfg : FreeStartNoDM20) (a6 hF hG : Word) : Word :=
  let s := cfg.toLinearA6 hF hG 0#32
  s.w cfg.a1 cfg.a2 cfg.a4 a6 0 -
    (s.w cfg.a1 cfg.a2 cfg.a4 a6 16 -
      smallSigma1 (s.w cfg.a1 cfg.a2 cfg.a4 a6 14) -
      s.w cfg.a1 cfg.a2 cfg.a4 a6 9 -
      smallSigma0 (s.w cfg.a1 cfg.a2 cfg.a4 a6 1))

/-- Step 2 (`E18 = 0`, purely linear): exact closed-form `H0.f`. -/
def solveHF (cfg : FreeStartNoDM20) : Word := cfg.solveHFOf cfg.solveA6

/-- Step 3 (`E17 = 0`, purely linear): exact closed-form `H0.g`. -/
def solveHG (cfg : FreeStartNoDM20) : Word := cfg.solveHGOf cfg.solveA6 cfg.solveHF

/-- Step 4 (`E16 = 0`, purely linear): exact closed-form `H0.h`. -/
def solveHH (cfg : FreeStartNoDM20) : Word := cfg.solveHHOf cfg.solveA6 cfg.solveHF cfg.solveHG

/-- Complete closed-form `O(1)` free-start initial state `H0`. -/
def solvedH0 (cfg : FreeStartNoDM20) : State :=
  cfg.initState cfg.solveHF cfg.solveHG cfg.solveHH

/-- Complete closed-form `O(1)` 16-word message block `blk`. -/
def solvedBlock (cfg : FreeStartNoDM20) : Vector Word 16 :=
  (cfg.toLinearA6 cfg.solveHF cfg.solveHG cfg.solveHH).seedBlock cfg.a1 cfg.a2 cfg.a4 cfg.solveA6

private theorem historyOf_initState_low5 (cfg : FreeStartNoDM20) (hF hG hH hF' hG' hH' : Word) :
    let hi := historyOf (cfg.initState hF hG hH)
    let hi' := historyOf (cfg.initState hF' hG' hH')
    hi.x0 = hi'.x0 ∧ hi.x1 = hi'.x1 ∧ hi.x2 = hi'.x2 ∧ hi.x3 = hi'.x3 ∧ hi.x4 = hi'.x4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem w_ge3_indep_fgh (cfg : FreeStartNoDM20) (a6 hF hG hH hF' hG' hH' : Word)
    (i : Nat) (hi : i = 3 ∨ i = 4 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
      i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19) :
    (cfg.toLinearA6 hF hG hH).w cfg.a1 cfg.a2 cfg.a4 a6 i =
      (cfg.toLinearA6 hF' hG' hH').w cfg.a1 cfg.a2 cfg.a4 a6 i := by
  let x4 := 0xffffffff#32 - (cfg.hA - temp2 cfg.hB cfg.hC cfg.hD)
  let a9 := a9Free cfg.c
  let a11 := a11Free cfg.c cfg.a10
  let a12 := a12LinearA6 cfg.c cfg.a10
  let ht := historyOf cfg.target
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change impliedWord (cfg.coeff 3) ⟨cfg.c, cfg.a2, cfg.a1, cfg.hA, cfg.hB, cfg.hC, cfg.hD, x4⟩ cfg.a4 =
      impliedWord (cfg.coeff 3) ⟨cfg.c, cfg.a2, cfg.a1, cfg.hA, cfg.hB, cfg.hC, cfg.hD, x4⟩ cfg.a4; rfl
  · change impliedWord (cfg.coeff 4) ⟨cfg.a4, cfg.c, cfg.a2, cfg.a1, cfg.hA, cfg.hB, cfg.hC, cfg.hD⟩ (~~~cfg.c) =
      impliedWord (cfg.coeff 4) ⟨cfg.a4, cfg.c, cfg.a2, cfg.a1, cfg.hA, cfg.hB, cfg.hC, cfg.hD⟩ (~~~cfg.c); rfl
  · change impliedWord (cfg.coeff 9) ⟨a9, cfg.c, cfg.c, a6, ~~~cfg.c, cfg.a4, cfg.c, cfg.a2⟩ cfg.a10 =
      impliedWord (cfg.coeff 9) ⟨a9, cfg.c, cfg.c, a6, ~~~cfg.c, cfg.a4, cfg.c, cfg.a2⟩ cfg.a10; rfl
  · change impliedWord (cfg.coeff 10) ⟨cfg.a10, a9, cfg.c, cfg.c, a6, ~~~cfg.c, cfg.a4, cfg.c⟩ a11 =
      impliedWord (cfg.coeff 10) ⟨cfg.a10, a9, cfg.c, cfg.c, a6, ~~~cfg.c, cfg.a4, cfg.c⟩ a11; rfl
  · change impliedWord (cfg.coeff 11) ⟨a11, cfg.a10, a9, cfg.c, cfg.c, a6, ~~~cfg.c, cfg.a4⟩ a12 =
      impliedWord (cfg.coeff 11) ⟨a11, cfg.a10, a9, cfg.c, cfg.c, a6, ~~~cfg.c, cfg.a4⟩ a12; rfl
  · change impliedWord (cfg.coeff 12) ⟨a12, a11, cfg.a10, a9, cfg.c, cfg.c, a6, ~~~cfg.c⟩ ht.x7 =
      impliedWord (cfg.coeff 12) ⟨a12, a11, cfg.a10, a9, cfg.c, cfg.c, a6, ~~~cfg.c⟩ ht.x7; rfl
  · change impliedWord (cfg.coeff 14) ⟨ht.x6, ht.x7, a12, a11, cfg.a10, a9, cfg.c, cfg.c⟩ ht.x5 =
      impliedWord (cfg.coeff 14) ⟨ht.x6, ht.x7, a12, a11, cfg.a10, a9, cfg.c, cfg.c⟩ ht.x5; rfl
  · change impliedWord (cfg.coeff 15) ⟨ht.x5, ht.x6, ht.x7, a12, a11, cfg.a10, a9, cfg.c⟩ ht.x4 =
      impliedWord (cfg.coeff 15) ⟨ht.x5, ht.x6, ht.x7, a12, a11, cfg.a10, a9, cfg.c⟩ ht.x4; rfl
  · change impliedWord (cfg.coeff 16) ⟨ht.x4, ht.x5, ht.x6, ht.x7, a12, a11, cfg.a10, a9⟩ ht.x3 =
      impliedWord (cfg.coeff 16) ⟨ht.x4, ht.x5, ht.x6, ht.x7, a12, a11, cfg.a10, a9⟩ ht.x3; rfl
  · change impliedWord (cfg.coeff 17) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12, a11, cfg.a10⟩ ht.x2 =
      impliedWord (cfg.coeff 17) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12, a11, cfg.a10⟩ ht.x2; rfl
  · change impliedWord (cfg.coeff 18) ⟨ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12, a11⟩ ht.x1 =
      impliedWord (cfg.coeff 18) ⟨ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12, a11⟩ ht.x1; rfl
  · change impliedWord (cfg.coeff 19) ⟨ht.x1, ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12⟩ ht.x0 =
      impliedWord (cfg.coeff 19) ⟨ht.x1, ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a12⟩ ht.x0; rfl

private theorem e1_eq_allOnes (cfg : FreeStartNoDM20) :
    cfg.hD + (cfg.a1 - temp2 cfg.hA cfg.hB cfg.hC) = 0xffffffff#32 := by
  unfold a1
  simp only [BitVec.sub_eq_add_neg]
  calc cfg.hD + (0xffffffff#32 + temp2 cfg.hA cfg.hB cfg.hC + -cfg.hD + -temp2 cfg.hA cfg.hB cfg.hC)
      = 0xffffffff#32 + (cfg.hD + -cfg.hD) + (temp2 cfg.hA cfg.hB cfg.hC + -temp2 cfg.hA cfg.hB cfg.hC) := by ac_rfl
    _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem w0_linear_hH (cfg : FreeStartNoDM20) (a6 hF hG hH : Word) :
    (cfg.toLinearA6 hF hG hH).w cfg.a1 cfg.a2 cfg.a4 a6 0 =
      (cfg.toLinearA6 hF hG 0#32).w cfg.a1 cfg.a2 cfg.a4 a6 0 - hH := by
  have heval (z : Word) :
      (cfg.toLinearA6 hF hG z).w cfg.a1 cfg.a2 cfg.a4 a6 0 =
        (cfg.a1 - temp2 cfg.hA cfg.hB cfg.hC) -
          (z + (bigSigma1 0xffffffff#32 + hF + cfg.coeff 0)) := by
    change impliedWord (cfg.coeff 0) (historyOf (cfg.initState hF hG z)) cfg.a1 = _
    simp only [impliedWord, temp1Base, stateOf_historyOf, initState, choose_allOnes']
    rfl
  rw [heval hH, heval 0#32, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem w1_linear_hG (cfg : FreeStartNoDM20) (a6 hF hG hH : Word) :
    (cfg.toLinearA6 hF hG hH).w cfg.a1 cfg.a2 cfg.a4 a6 1 =
      (cfg.toLinearA6 hF 0#32 0#32).w cfg.a1 cfg.a2 cfg.a4 a6 1 - hG := by
  have hpush (zF zG zH : Word) :
      stateOf (push (historyOf (cfg.initState zF zG zH)) cfg.a1) =
        ⟨cfg.a1, cfg.hA, cfg.hB, cfg.hC, 0xffffffff#32, 0xffffffff#32, zF, zG⟩ := by
    have hhi := stateOf_historyOf (cfg.initState zF zG zH)
    have he0 : (historyOf (cfg.initState zF zG zH)).x4 +
        (cfg.hA - temp2 cfg.hB cfg.hC cfg.hD) = 0xffffffff#32 := congrArg State.e hhi
    have hf0 : (historyOf (cfg.initState zF zG zH)).x5 +
        (cfg.hB - temp2 cfg.hC cfg.hD (historyOf (cfg.initState zF zG zH)).x4) = zF :=
      congrArg State.f hhi
    have hg0 : (historyOf (cfg.initState zF zG zH)).x6 +
        (cfg.hC - temp2 cfg.hD (historyOf (cfg.initState zF zG zH)).x4
          (historyOf (cfg.initState zF zG zH)).x5) = zG := congrArg State.g hhi
    change (⟨cfg.a1, cfg.hA, cfg.hB, cfg.hC,
      cfg.hD + (cfg.a1 - temp2 cfg.hA cfg.hB cfg.hC),
      (historyOf (cfg.initState zF zG zH)).x4 + (cfg.hA - temp2 cfg.hB cfg.hC cfg.hD),
      (historyOf (cfg.initState zF zG zH)).x5 +
        (cfg.hB - temp2 cfg.hC cfg.hD (historyOf (cfg.initState zF zG zH)).x4),
      (historyOf (cfg.initState zF zG zH)).x6 +
        (cfg.hC - temp2 cfg.hD (historyOf (cfg.initState zF zG zH)).x4
          (historyOf (cfg.initState zF zG zH)).x5)⟩ : State) = _
    rw [cfg.e1_eq_allOnes, he0, hf0, hg0]
  have heval (zF zG zH : Word) :
      (cfg.toLinearA6 zF zG zH).w cfg.a1 cfg.a2 cfg.a4 a6 1 =
        (cfg.a2 - temp2 cfg.a1 cfg.hA cfg.hB) -
          (zG + (bigSigma1 0xffffffff#32 + 0xffffffff#32 + cfg.coeff 1)) := by
    change impliedWord (cfg.coeff 1) (push (historyOf (cfg.initState zF zG zH)) cfg.a1) cfg.a2 = _
    simp only [impliedWord, temp1Base, hpush, choose_allOnes']
    rfl
  rw [heval hF hG hH, heval hF 0#32 0#32, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem w2_linear_hF (cfg : FreeStartNoDM20) (a6 hF hG hH : Word) :
    (cfg.toLinearA6 hF hG hH).w cfg.a1 cfg.a2 cfg.a4 a6 2 =
      (cfg.toLinearA6 0#32 0#32 0#32).w cfg.a1 cfg.a2 cfg.a4 a6 2 - hF := by
  have hpush2 (zF zG zH : Word) :
      stateOf (push (push (historyOf (cfg.initState zF zG zH)) cfg.a1) cfg.a2) =
        ⟨cfg.a2, cfg.a1, cfg.hA, cfg.hB,
          cfg.hC + (cfg.a2 - temp2 cfg.a1 cfg.hA cfg.hB),
          0xffffffff#32, 0xffffffff#32, zF⟩ := by
    have hhi := stateOf_historyOf (cfg.initState zF zG zH)
    have he0 : (historyOf (cfg.initState zF zG zH)).x4 +
        (cfg.hA - temp2 cfg.hB cfg.hC cfg.hD) = 0xffffffff#32 := congrArg State.e hhi
    have hf0 : (historyOf (cfg.initState zF zG zH)).x5 +
        (cfg.hB - temp2 cfg.hC cfg.hD (historyOf (cfg.initState zF zG zH)).x4) = zF :=
      congrArg State.f hhi
    change (⟨cfg.a2, cfg.a1, cfg.hA, cfg.hB,
      cfg.hC + (cfg.a2 - temp2 cfg.a1 cfg.hA cfg.hB),
      cfg.hD + (cfg.a1 - temp2 cfg.hA cfg.hB cfg.hC),
      (historyOf (cfg.initState zF zG zH)).x4 + (cfg.hA - temp2 cfg.hB cfg.hC cfg.hD),
      (historyOf (cfg.initState zF zG zH)).x5 +
        (cfg.hB - temp2 cfg.hC cfg.hD (historyOf (cfg.initState zF zG zH)).x4)⟩ : State) = _
    rw [cfg.e1_eq_allOnes, he0, hf0]
  have heval (zF zG zH : Word) :
      (cfg.toLinearA6 zF zG zH).w cfg.a1 cfg.a2 cfg.a4 a6 2 =
        (cfg.c - temp2 cfg.a2 cfg.a1 cfg.hA) -
          (zF + (bigSigma1 (cfg.hC + (cfg.a2 - temp2 cfg.a1 cfg.hA cfg.hB)) +
            0xffffffff#32 + cfg.coeff 2)) := by
    change impliedWord (cfg.coeff 2)
      (push (push (historyOf (cfg.initState zF zG zH)) cfg.a1) cfg.a2) cfg.c = _
    simp only [impliedWord, temp1Base, hpush2, choose_same']
    rfl
  rw [heval hF hG hH, heval 0#32 0#32 0#32, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

end FreeStartNoDM20

private theorem freeStart_noDM_r20_O1_aux (cfg : FreeStartNoDM20) (a6 hF hG hH : Word)
    (ha6 : a6 = cfg.solveA6)
    (hhF : hF = cfg.solveHFOf a6)
    (hhG : hG = cfg.solveHGOf a6 hF)
    (hhH : hH = cfg.solveHHOf a6 hF hG) :
    state (word ((cfg.toLinearA6 hF hG hH).seedBlock cfg.a1 cfg.a2 cfg.a4 a6))
      cfg.coeff (cfg.initState hF hG hH) 20 = cfg.target := by
  let s := cfg.toLinearA6 hF hG hH
  let s0 := cfg.toLinearA6 0#32 0#32 0#32
  let sF := cfg.toLinearA6 hF 0#32 0#32
  let sFG := cfg.toLinearA6 hF hG 0#32
  have hw_ge3 (z6 : Word) (i : Nat)
      (hi : i = 3 ∨ i = 4 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
        i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19) :
      s.w cfg.a1 cfg.a2 cfg.a4 z6 i = s0.w cfg.a1 cfg.a2 cfg.a4 z6 i :=
    cfg.w_ge3_indep_fgh z6 hF hG hH 0#32 0#32 0#32 i hi
  have hw_ge3_F (z6 : Word) (i : Nat)
      (hi : i = 3 ∨ i = 4 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
        i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19) :
      sF.w cfg.a1 cfg.a2 cfg.a4 z6 i = s0.w cfg.a1 cfg.a2 cfg.a4 z6 i :=
    cfg.w_ge3_indep_fgh z6 hF 0#32 0#32 0#32 0#32 0#32 i hi
  have hw_ge3_FG (z6 : Word) (i : Nat)
      (hi : i = 3 ∨ i = 4 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
        i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19) :
      sFG.w cfg.a1 cfg.a2 cfg.a4 z6 i = s0.w cfg.a1 cfg.a2 cfg.a4 z6 i :=
    cfg.w_ge3_indep_fgh z6 hF hG 0#32 0#32 0#32 0#32 i hi
  have hlin : s.solveA6 cfg.a1 cfg.a2 cfg.a4 = a6 := by
    rw [ha6]
    unfold FreeStartNoDM20.solveA6 LinearA6_20.solveA6 LinearA6_20.localRes
    change -(s.w cfg.a1 cfg.a2 cfg.a4 0#32 19 -
      (smallSigma1 (s.w cfg.a1 cfg.a2 cfg.a4 0#32 17) + s.w cfg.a1 cfg.a2 cfg.a4 0#32 12 +
        smallSigma0 (s.w cfg.a1 cfg.a2 cfg.a4 0#32 4) + s.w cfg.a1 cfg.a2 cfg.a4 0#32 3)) =
      -(s0.w cfg.a1 cfg.a2 cfg.a4 0#32 19 -
      (smallSigma1 (s0.w cfg.a1 cfg.a2 cfg.a4 0#32 17) + s0.w cfg.a1 cfg.a2 cfg.a4 0#32 12 +
        smallSigma0 (s0.w cfg.a1 cfg.a2 cfg.a4 0#32 4) + s0.w cfg.a1 cfg.a2 cfg.a4 0#32 3))
    rw [hw_ge3 0#32 19 (by omega), hw_ge3 0#32 17 (by omega),
      hw_ge3 0#32 12 (by omega), hw_ge3 0#32 4 (by omega),
      hw_ge3 0#32 3 (by omega)]
  have hsub_zero (A B C D E : Word) (h : E = A - B - C - D) : A - (B + C + D + E) = 0#32 := by
    rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc A + (-B + -C + -D + (-A + B + C + D))
        = (A + -A) + (-B + B) + (-C + C) + (-D + D) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero]
  have h18 : s.localRes cfg.a1 cfg.a2 cfg.a4 a6 18 = 0#32 := by
    change s.w cfg.a1 cfg.a2 cfg.a4 a6 18 -
      (smallSigma1 (s.w cfg.a1 cfg.a2 cfg.a4 a6 16) +
        s.w cfg.a1 cfg.a2 cfg.a4 a6 11 +
        smallSigma0 (s.w cfg.a1 cfg.a2 cfg.a4 a6 3) +
        s.w cfg.a1 cfg.a2 cfg.a4 a6 2) = 0#32
    rw [hw_ge3 a6 18 (by omega), hw_ge3 a6 16 (by omega),
      hw_ge3 a6 11 (by omega), hw_ge3 a6 3 (by omega),
      cfg.w2_linear_hF a6 hF hG hH]
    apply hsub_zero
    rw [hhF]; unfold FreeStartNoDM20.solveHFOf; exact sub_cancel_self_sub (s0.w cfg.a1 cfg.a2 cfg.a4 a6 2) _
  have hw2_F : s.w cfg.a1 cfg.a2 cfg.a4 a6 2 = sF.w cfg.a1 cfg.a2 cfg.a4 a6 2 := by
    rw [cfg.w2_linear_hF a6 hF hG hH, cfg.w2_linear_hF a6 hF 0#32 0#32]
  have h17 : s.localRes cfg.a1 cfg.a2 cfg.a4 a6 17 = 0#32 := by
    change s.w cfg.a1 cfg.a2 cfg.a4 a6 17 -
      (smallSigma1 (s.w cfg.a1 cfg.a2 cfg.a4 a6 15) +
        s.w cfg.a1 cfg.a2 cfg.a4 a6 10 +
        smallSigma0 (s.w cfg.a1 cfg.a2 cfg.a4 a6 2) +
        s.w cfg.a1 cfg.a2 cfg.a4 a6 1) = 0#32
    rw [hw_ge3 a6 17 (by omega), ← hw_ge3_F a6 17 (by omega),
      hw_ge3 a6 15 (by omega), ← hw_ge3_F a6 15 (by omega),
      hw_ge3 a6 10 (by omega), ← hw_ge3_F a6 10 (by omega),
      hw2_F, cfg.w1_linear_hG a6 hF hG hH]
    apply hsub_zero
    rw [hhG]; unfold FreeStartNoDM20.solveHGOf; exact sub_cancel_self_sub (sF.w cfg.a1 cfg.a2 cfg.a4 a6 1) _
  have hw1_FG : s.w cfg.a1 cfg.a2 cfg.a4 a6 1 = sFG.w cfg.a1 cfg.a2 cfg.a4 a6 1 := by
    rw [cfg.w1_linear_hG a6 hF hG hH, cfg.w1_linear_hG a6 hF hG 0#32]
  have h16 : s.localRes cfg.a1 cfg.a2 cfg.a4 a6 16 = 0#32 := by
    change s.w cfg.a1 cfg.a2 cfg.a4 a6 16 -
      (smallSigma1 (s.w cfg.a1 cfg.a2 cfg.a4 a6 14) +
        s.w cfg.a1 cfg.a2 cfg.a4 a6 9 +
        smallSigma0 (s.w cfg.a1 cfg.a2 cfg.a4 a6 1) +
        s.w cfg.a1 cfg.a2 cfg.a4 a6 0) = 0#32
    rw [hw_ge3 a6 16 (by omega), ← hw_ge3_FG a6 16 (by omega),
      hw_ge3 a6 14 (by omega), ← hw_ge3_FG a6 14 (by omega),
      hw_ge3 a6 9 (by omega), ← hw_ge3_FG a6 9 (by omega),
      hw1_FG, cfg.w0_linear_hH a6 hF hG hH]
    apply hsub_zero
    rw [hhH]; unfold FreeStartNoDM20.solveHHOf; exact sub_cancel_self_sub (sFG.w cfg.a1 cfg.a2 cfg.a4 a6 0) _
  exact ((round20_linearA6_iff s cfg.a1 cfg.a2 cfg.a4 a6).mpr
    ⟨(Step20CrossSigmaAndLinearA6.e16_iff_q0_a2 s cfg.a1 cfg.a2 cfg.a4 a6).mp h16,
     (Step20CrossSigmaAndLinearA6.e18_iff_q0_a4 s cfg.a1 cfg.a2 cfg.a4 a6).mp h18,
     hlin.symm,
     hlin.symm ▸ h17⟩).2

/-- **CONSTRUCTIVE BREAKTHROUGH — Exact `O(1)` Purely Linear 20-Round Free-Start Solver (No Feed-Forward)**:
Without Davies–Meyer feed-forward (`state (word blk) coeff H0 20 = target`), ALL FOUR Round-20
schedule equations `(E16, E17, E18, E19)` are solved in **closed-form `O(1)`** via four pure
subtractions (`a6 → E19`, `H0.f → E18`, `H0.g → E17`, `H0.h → E16`, ZERO search, ZERO `q0`!),
unconditionally across ALL `2^{256}` targets and ALL `2^{256}` free parameter choices
`(hA, hB, hC, hD, c, a10, a2, a4)`! -/
theorem freeStart_noDM_r20_O1_exact (cfg : FreeStartNoDM20) :
    state (word cfg.solvedBlock) cfg.coeff cfg.solvedH0 20 = cfg.target ∧
    cfg.solvedH0.a = cfg.hA ∧ cfg.solvedH0.b = cfg.hB ∧
    cfg.solvedH0.c = cfg.hC ∧ cfg.solvedH0.d = cfg.hD :=
  ⟨freeStart_noDM_r20_O1_aux cfg cfg.solveA6 cfg.solveHF cfg.solveHG cfg.solveHH rfl rfl rfl rfl,
   rfl, rfl, rfl, rfl⟩

/-! ### Part 1B: Universal Davies–Meyer Free-Start / Pseudo-Preimage R=20 Obstructions -/

private theorem dm20_no_pair_two_kills_fin :
    ∀ e0 e1 : Fin 4, e0 ≠ e1 →
      ∀ v1 v2 : Fin 20, v1 ≠ v2 →
        ¬ (canKillVarInEqDM20 v1.val (e0.val + 16) = true ∧
           canKillVarInEqDM20 v1.val (e1.val + 16) = true ∧
           canKillVarInEqDM20 v2.val (e0.val + 16) = true ∧
           canKillVarInEqDM20 v2.val (e1.val + 16) = true) := by
  decide

/-- **Universal Free-Start DM20 No-Pair-Two-Kills Theorem**:
Even with ALL 8 words of `H0` completely free on the 20-variable Davies–Meyer circle `Fin 20`,
NO two distinct variables can both be killed from the same pair of distinct equations in `{E16..E19}`. -/
theorem dm20_no_pair_with_two_kills (e0 e1 : Nat) (v1 v2 : Fin 20)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 19) (he1 : 16 ≤ e1 ∧ e1 ≤ 19) (hne_e : e0 ≠ e1) (hne_v : v1 ≠ v2) :
    ¬ (canKillVarInEqDM20 v1.val e0 = true ∧ canKillVarInEqDM20 v1.val e1 = true ∧
       canKillVarInEqDM20 v2.val e0 = true ∧ canKillVarInEqDM20 v2.val e1 = true) := by
  have h := dm20_no_pair_two_kills_fin
    ⟨e0 - 16, by omega⟩ ⟨e1 - 16, by omega⟩
    (fun heq => hne_e (by have := congrArg Fin.val heq; dsimp at this; omega))
    v1 v2 hne_v
  simpa [Nat.sub_add_cancel he0.1, Nat.sub_add_cancel he1.1] using h

/-- A 4-of-4 triangular elimination chain on the 20-variable Davies–Meyer circle `Fin 20`. -/
def IsTriangular4DM20 (e0 e1 e2 e3 : Nat) (v0 v1 v2 v3 : Fin 20) : Prop :=
  e0 ≠ e1 ∧ e0 ≠ e2 ∧ e0 ≠ e3 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
  v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
  canKillVarInEqDM20 v1.val e0 = true ∧
  canKillVarInEqDM20 v2.val e0 = true ∧ canKillVarInEqDM20 v2.val e1 = true ∧
  canKillVarInEqDM20 v3.val e0 = true ∧ canKillVarInEqDM20 v3.val e1 = true ∧
  canKillVarInEqDM20 v3.val e2 = true

/-- **Universal Free-Start DM20 4-of-4 Triangular Obstruction**:
ZERO 4-of-4 single-word triangular elimination chains exist across ALL `24 × 20^4` orderings
on the 20-variable Davies–Meyer Free-Start circle! -/
theorem dm20_no_four_of_four_triangular (e0 e1 e2 e3 : Nat) (v0 v1 v2 v3 : Fin 20)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 19) (he1 : 16 ≤ e1 ∧ e1 ≤ 19)
    (_he2 : 16 ≤ e2 ∧ e2 ≤ 19) (_he3 : 16 ≤ e3 ∧ e3 ≤ 19) :
    ¬ IsTriangular4DM20 e0 e1 e2 e3 v0 v1 v2 v3 := by
  rintro ⟨he01, _, _, _, _, _, _, _, _, _, _, hv23, _, h20, h21, h30, h31, _⟩
  exact dm20_no_pair_with_two_kills e0 e1 v2 v3 he0 he1 he01 hv23 ⟨h20, h21, h30, h31⟩

/-- An `SCC ≤ 2` block-triangular decomposition on the 20-variable Davies–Meyer circle `Fin 20`. -/
def IsSCC2Decomp4DM20 (e0 e1 e2 e3 : Nat) (v0 v1 v2 v3 : Fin 20) : Prop :=
  e0 ≠ e1 ∧ e0 ≠ e2 ∧ e0 ≠ e3 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
  v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
  ((canKillVarInEqDM20 v2.val e0 = true ∧ canKillVarInEqDM20 v2.val e1 = true ∧
    canKillVarInEqDM20 v3.val e0 = true ∧ canKillVarInEqDM20 v3.val e1 = true) ∨
   (canKillVarInEqDM20 v3.val e0 = true ∧ canKillVarInEqDM20 v3.val e1 = true ∧
    canKillVarInEqDM20 v3.val e2 = true ∧
    isPivotPinned v3.val v1.val = false ∧ isPivotPinned v3.val v2.val = false ∧
    canKillVarInEqDM20 v1.val e0 = true ∧ canKillVarInEqDM20 v2.val e0 = true))

private theorem dm20_triple_kill_pivot_fin :
    ∀ e0 e1 e2 : Fin 4, ∀ v3 : Fin 20,
      (e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 ∧
        canKillVarInEqDM20 v3.val (e0.val + 16) = true ∧
        canKillVarInEqDM20 v3.val (e1.val + 16) = true ∧
        canKillVarInEqDM20 v3.val (e2.val + 16) = true) →
      v3.val = 6 ∧ (e0.val + 16 = 16 ∨ e0.val + 16 = 18 ∨ e0.val + 16 = 19) := by
  decide

private theorem dm20_pivot6_at_most_one_unpinned :
    ∀ e0 : Fin 4, ∀ v1 v2 : Fin 20,
      ((e0.val + 16 = 16 ∨ e0.val + 16 = 18 ∨ e0.val + 16 = 19) ∧
        v1 ≠ v2 ∧ v1.val ≠ 6 ∧ v2.val ≠ 6 ∧
        isPivotPinned 6 v1.val = false ∧ isPivotPinned 6 v2.val = false ∧
        canKillVarInEqDM20 v1.val (e0.val + 16) = true ∧
        canKillVarInEqDM20 v2.val (e0.val + 16) = true) → False := by
  decide

/-- **Universal Free-Start DM20 `SCC ≤ 2` Block-Triangular Obstruction**:
Even with `H0` completely free (`20` variables, including unpinned `a13` in `E18` and `a14` in `E19`!),
ZERO `SCC ≤ 2` block-triangular decompositions exist on Free-Start / Pseudo-Preimage R=20! -/
theorem dm20_no_scc2_four_of_four (e0 e1 e2 e3 : Nat) (v0 v1 v2 v3 : Fin 20)
    (he0 : 16 ≤ e0 ∧ e0 ≤ 19) (he1 : 16 ≤ e1 ∧ e1 ≤ 19)
    (he2 : 16 ≤ e2 ∧ e2 ≤ 19) (_he3 : 16 ≤ e3 ∧ e3 ≤ 19) :
    ¬ IsSCC2Decomp4DM20 e0 e1 e2 e3 v0 v1 v2 v3 := by
  rintro ⟨he01, he02, _, he12, _, _, _, _, _, hv12, hv13, hv23, hbranch⟩
  rcases hbranch with ⟨h20, h21, h30, h31⟩ | ⟨h30, h31, h32, hp1, hp2, h10, h20⟩
  · exact dm20_no_pair_with_two_kills e0 e1 v2 v3 he0 he1 he01 hv23 ⟨h20, h21, h30, h31⟩
  · have ⟨hv3_6, he0_6⟩ := dm20_triple_kill_pivot_fin
      ⟨e0 - 16, by omega⟩ ⟨e1 - 16, by omega⟩ ⟨e2 - 16, by omega⟩ v3
      ⟨fun heq => he01 (by have := congrArg Fin.val heq; dsimp at this; omega),
       fun heq => he02 (by have := congrArg Fin.val heq; dsimp at this; omega),
       fun heq => he12 (by have := congrArg Fin.val heq; dsimp at this; omega),
       by simpa [Nat.sub_add_cancel he0.1] using h30,
       by simpa [Nat.sub_add_cancel he1.1] using h31,
       by simpa [Nat.sub_add_cancel he2.1] using h32⟩
    have hv1_ne6 : v1.val ≠ 6 := fun h => hv13 (Fin.ext (h.trans hv3_6.symm))
    have hv2_ne6 : v2.val ≠ 6 := fun h => hv23 (Fin.ext (h.trans hv3_6.symm))
    rw [hv3_6] at hp1 hp2
    exact dm20_pivot6_at_most_one_unpinned ⟨e0 - 16, by omega⟩ v1 v2
      ⟨he0_6, hv12, hv1_ne6, hv2_ne6, hp1, hp2,
       by simpa [Nat.sub_add_cancel he0.1] using h10,
       by simpa [Nat.sub_add_cancel he0.1] using h20⟩

/-- Number of equations in `{E16..E19}` where coordinate `r : Fin 8` of `H0` (`a_{-r}` coupled with
`a_{20-r}`) hits an unkillable nonlinear offset `d ∈ {0, 1, 2, 4}`! -/
def coordNonlinearEqCountDM20 (r : Fin 8) : Nat :=
  let k := (20 - r.val) % 20
  ([16, 17, 18, 19].filter (fun eq =>
    (eqWords eq).any (fun j =>
      let d := (j + 20 - k) % 20
      d == 0 || d == 1 || d == 2 || d == 4))).length

/-- **Universal All-8-Coordinate Davies–Meyer Nonlinear Diffusion Wall**:
For EVERY coordinate `r : Fin 8` of `H0`, varying `H0`'s `r`-th history coordinate under Davies–Meyer
hits **AT LEAST 2** equations in `{E16..E19}` at unkillable nonlinear offsets `d ∈ {0, 1, 2, 4}`
(and `r ∈ {0, 1, 2, 3, 5, 6}` hit `≥ 3` equations!). -/
theorem dm20_freeStart_all8_coords_hit_unkillable :
    ∀ r : Fin 8, 2 ≤ coordNonlinearEqCountDM20 r := by
  decide

/-- **Exact `BitVec 32` Davies–Meyer Feedback Obstruction on `H0.h`, `H0.g`, `H0.f`**:
The exact three linear pivots `(H0.h, H0.g, H0.f)` that make Free-Start R=20 `O(1)` without
Davies–Meyer (`freeStart_noDM_r20_O1_exact`) ALL become universally non-constant and non-mod-affine
across ALL `2^{256}` `(h0, digest)` once Davies–Meyer `target = digest - H0` is restored:
- `a13(u) = a13_0 - u` (from `H0.h += u`): nonlinear in `W[14]` (`d=1`) and `W[17]` (`d=4`);
- `a14(u) = a14_0 - u` (from `H0.g += u`): nonlinear in `W[14]` (`d=0`), `W[15]` (`d=1`), `W[18]` (`d=4`);
- `a15(u) = a15_0 - u` (from `H0.f += u`): nonlinear in `W[15]` (`d=0`), `W[16]` (`d=1`), `W[19]` (`d=4`)! -/
theorem dm20_freeStart_hf_hg_hh_feedback_obstruction (coeff : Nat → Word)
    (h14 h15 h16 h17 h18 h19 : History) (nxt14 nxt15 nxt16 nxt17 nxt18 nxt19 : Word)
    (c13 c14 c15 : Word) :
    -- `H0.h` (`a13 = c13 - u`) in `W[14]` (`d=1`) & `W[17]` (`d=4`)
    (¬ IsConst (fun u => sliceX1 (coeff 14) h14 nxt14 (c13 - u)) ∧
     ¬ IsModAffine (fun u => sliceX1 (coeff 14) h14 nxt14 (c13 - u)) ∧
     ¬ IsConst (fun u => sliceX4 (coeff 17) h17 nxt17 (c13 - u)) ∧
     ¬ IsModAffine (fun u => sliceX4 (coeff 17) h17 nxt17 (c13 - u))) ∧
    -- `H0.g` (`a14 = c14 - u`) in `W[14]` (`d=0`), `W[15]` (`d=1`), `W[18]` (`d=4`)
    (¬ IsConst (fun u => sliceX0 (coeff 14) h14 nxt14 (c14 - u)) ∧
     ¬ IsModAffine (fun u => sliceX0 (coeff 14) h14 nxt14 (c14 - u)) ∧
     ¬ IsConst (fun u => sliceX1 (coeff 15) h15 nxt15 (c14 - u)) ∧
     ¬ IsModAffine (fun u => sliceX1 (coeff 15) h15 nxt15 (c14 - u)) ∧
     ¬ IsConst (fun u => sliceX4 (coeff 18) h18 nxt18 (c14 - u)) ∧
     ¬ IsModAffine (fun u => sliceX4 (coeff 18) h18 nxt18 (c14 - u))) ∧
    -- `H0.f` (`a15 = c15 - u`) in `W[15]` (`d=0`), `W[16]` (`d=1`), `W[19]` (`d=4`)
    (¬ IsConst (fun u => sliceX0 (coeff 15) h15 nxt15 (c15 - u)) ∧
     ¬ IsModAffine (fun u => sliceX0 (coeff 15) h15 nxt15 (c15 - u)) ∧
     ¬ IsConst (fun u => sliceX1 (coeff 16) h16 nxt16 (c15 - u)) ∧
     ¬ IsModAffine (fun u => sliceX1 (coeff 16) h16 nxt16 (c15 - u)) ∧
     ¬ IsConst (fun u => sliceX4 (coeff 19) h19 nxt19 (c15 - u)) ∧
     ¬ IsModAffine (fun u => sliceX4 (coeff 19) h19 nxt19 (c15 - u))) :=
  ⟨⟨not_isConst_sub_shift (d1_nonConst (coeff 14) h14 nxt14) c13,
    not_isModAffine_sub_shift (d1_not_modAffine (coeff 14) h14 nxt14) c13,
    not_isConst_sub_shift (d4_nonConst (coeff 17) h17 nxt17) c13,
    not_isModAffine_sub_shift (d4_not_modAffine (coeff 17) h17 nxt17) c13⟩,
   ⟨not_isConst_sub_shift (d0_nonConst (coeff 14) h14 nxt14) c14,
    not_isModAffine_sub_shift (d0_not_modAffine (coeff 14) h14 nxt14) c14,
    not_isConst_sub_shift (d1_nonConst (coeff 15) h15 nxt15) c14,
    not_isModAffine_sub_shift (d1_not_modAffine (coeff 15) h15 nxt15) c14,
    not_isConst_sub_shift (d4_nonConst (coeff 18) h18 nxt18) c14,
    not_isModAffine_sub_shift (d4_not_modAffine (coeff 18) h18 nxt18) c14⟩,
   ⟨not_isConst_sub_shift (d0_nonConst (coeff 15) h15 nxt15) c15,
    not_isModAffine_sub_shift (d0_not_modAffine (coeff 15) h15 nxt15) c15,
    not_isConst_sub_shift (d1_nonConst (coeff 16) h16 nxt16) c15,
    not_isModAffine_sub_shift (d1_not_modAffine (coeff 16) h16 nxt16) c15,
    not_isConst_sub_shift (d4_nonConst (coeff 19) h19 nxt19) c15,
    not_isModAffine_sub_shift (d4_not_modAffine (coeff 19) h19 nxt19) c15⟩⟩

end Target1FreeStartR20

/-! ## Section 2: Target 2 — Real FIPS 180-4 Padded 2-Block MD119 R=20
    (End-to-End Fixed-IV `2^{40}`, `959`-Bit `2^{33}`, Positive `a14` Absorption Without DM, & Universal `W[13]` Wall) -/

section Target2FIPSPadded2BlockR20

private def packBlock64 (bytes : Vector (BitVec 8) 64) : Vector Word 16 :=
  Vector.ofFn fun i =>
    bytes[4 * i.val] ++ bytes[4 * i.val + 1] ++ bytes[4 * i.val + 2] ++ bytes[4 * i.val + 3]

private theorem blockByte_packBlock64 (bytes : Vector (BitVec 8) 64) (i : Fin 64) :
    SwanBlockModel.blockByte (packBlock64 bytes) i = bytes[i.val] := by
  simp only [SwanBlockModel.blockByte, packBlock64, Vector.getElem_ofFn]
  rw [SwanBlockModel.unpackAt _ ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩
    ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩]
  simp only [Nat.div_add_mod]

/-- Exact FIPS 180-4 two-block padding for messages of `64 ≤ n ≤ 119` bytes (extending
`SHA256TwoBlockPadding.pad` from `56..63` bytes to the full 2-block message range `64..119`). -/
def padTwoBlockLong {n : Nat} (message : Vector (BitVec 8) n) (hlen : 64 ≤ n ∧ n ≤ 119) :
    Vector Word 16 × Vector Word 16 :=
  let b1Bytes : Vector (BitVec 8) 64 := Vector.ofFn fun i => message[i.val]'(by omega)
  let tail : Vector (BitVec 8) (n - 64) := Vector.ofFn fun i => message[64 + i.val]'(by omega)
  let bitLength : BitVec 64 := BitVec.ofNat 64 (8 * n)
  let lengthBytes : Vector (BitVec 8) 8 := Vector.ofFn fun j =>
    bitLength.extractLsb' (8 * (7 - j.val)) 8
  let b2Bytes : Vector (BitVec 8) 64 :=
    ((tail.push 0x80#8 ++ Vector.replicate (119 - n) 0#8) ++ lengthBytes).cast (by omega)
  ⟨packBlock64 b1Bytes, packBlock64 b2Bytes⟩

/-- **Exact NIST FIPS 180-4 Byte Agreement for `64 ≤ n ≤ 119`-Byte Two-Block Messages**:
Block 1 carries bytes `0..63` verbatim, and Block 2 carries bytes `64..n-1`, followed by `0x80`,
`119 - n` zero bytes, and the 64-bit big-endian bit-length `8 * n`. -/
theorem padTwoBlockLong_byte_eq_nist {n : Nat} (message : Vector (BitVec 8) n)
    (hlen : 64 ≤ n ∧ n ≤ 119) (i : Fin 64) :
    SwanBlockModel.blockByte (padTwoBlockLong message hlen).1 i = message[i.val]'(by omega) ∧
    SwanBlockModel.blockByte (padTwoBlockLong message hlen).2 i =
      (if h : i.val < n - 64 then message[64 + i.val]'(by omega)
       else if i.val = n - 64 then 0x80#8
       else if i.val < 56 then 0#8
       else (BitVec.ofNat 64 (8 * n)).extractLsb' (8 * (63 - i.val)) 8) := by
  simp only [padTwoBlockLong, blockByte_packBlock64, Vector.getElem_ofFn, Vector.getElem_cast, true_and]
  by_cases h1 : i.val < n - 64
  · rw [dite_eq_left h1]
    have hlt56 : i.val < (n - 64 + 1) + (119 - n) := by omega
    rw [Vector.getElem_append_left hlt56,
      Vector.getElem_append_left (show i.val < n - 64 + 1 by omega),
      Vector.getElem_push_lt h1, Vector.getElem_ofFn]
  · rw [dite_eq_right h1]
    by_cases h2 : i.val = n - 64
    · rw [ite_eq_left h2]
      have hlt56 : i.val < (n - 64 + 1) + (119 - n) := by omega
      rw [Vector.getElem_append_left hlt56,
        Vector.getElem_append_left (show i.val < n - 64 + 1 by omega)]
      simp only [h2, Vector.getElem_push_eq]
    · rw [ite_eq_right h2]
      by_cases h3 : i.val < 56
      · rw [ite_eq_left h3]
        have hlt56 : i.val < (n - 64 + 1) + (119 - n) := by omega
        rw [Vector.getElem_append_left hlt56,
          Vector.getElem_append_right _ (show n - 64 + 1 ≤ i.val by omega),
          Vector.getElem_replicate]
      · rw [ite_eq_right h3]
        have hge56 : (n - 64 + 1) + (119 - n) ≤ i.val := by omega
        rw [Vector.getElem_append_right _ hge56, Vector.getElem_ofFn]
        have hidx : 7 - (i.val - (n - 64 + 1 + (119 - n))) = 63 - i.val := by omega
        rw [hidx]

/-- Unpack a 16-word block into its 64 big-endian bytes. -/
private def unpackBlock64 (blk : Vector Word 16) : Vector (BitVec 8) 64 :=
  Vector.ofFn fun i => SwanBlockModel.blockByte blk i

private theorem word_eq_of_extract_bytes (w : Word) (b0 b1 b2 b3 : BitVec 8)
    (h0 : w.extractLsb' 24 8 = b0) (h1 : w.extractLsb' 16 8 = b1)
    (h2 : w.extractLsb' 8 8 = b2) (h3 : w.extractLsb' 0 8 = b3) :
    w = b0 ++ b1 ++ b2 ++ b3 := by
  rw [← h0, ← h1, ← h2, ← h3]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : k < 8
  · simp [h8]
  · by_cases h16 : k < 16
    · simp [h8, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
    · by_cases h24 : k < 24
      · simp [h8, show ¬ (k - 8 < 8) by omega, show k - 8 - 8 < 8 by omega,
          show 16 + (k - 8 - 8) = k by omega]
      · simp [h8, show ¬ (k - 8 < 8) by omega, show ¬ (k - 8 - 8 < 8) by omega,
          show k - 8 - 8 - 8 < 8 by omega, show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem packBlock64_unpackBlock64 (blk : Vector Word 16) :
    packBlock64 (unpackBlock64 blk) = blk := by
  apply Vector.ext; intro i hi
  simp only [packBlock64, unpackBlock64, Vector.getElem_ofFn, SwanBlockModel.blockByte]
  have hd0 : (4 * i) / 4 = i := by omega
  have hd1 : (4 * i + 1) / 4 = i := by omega
  have hd2 : (4 * i + 2) / 4 = i := by omega
  have hd3 : (4 * i + 3) / 4 = i := by omega
  have hm0 : 8 * (3 - (4 * i) % 4) = 24 := by omega
  have hm1 : 8 * (3 - (4 * i + 1) % 4) = 16 := by omega
  have hm2 : 8 * (3 - (4 * i + 2) % 4) = 8 := by omega
  have hm3 : 8 * (3 - (4 * i + 3) % 4) = 0 := by omega
  simp only [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3]
  exact (word_eq_of_extract_bytes blk[i] _ _ _ _ rfl rfl rfl rfl).symm

/-- **Exact Word-Level Characterization of Real FIPS 180-4 119-Byte Two-Block Padding**:
A pair of 16-word blocks `(b1, b2)` is the exact FIPS 180-4 padded representation of some 119-byte
message `msg : Vector (BitVec 8) 119` **IF AND ONLY IF** `b1` is arbitrary and
`b2[13].setWidth 8 = 0x80#8 ∧ b2[14] = 0#32 ∧ b2[15] = 952#32` (`72` padding bits). -/
theorem padTwoBlock119_words_iff (b1 b2 : Vector Word 16) :
    (∃ msg : Vector (BitVec 8) 119, padTwoBlockLong msg ⟨by decide, by decide⟩ = (b1, b2)) ↔
      b2[13].setWidth 8 = 0x80#8 ∧ b2[14] = 0#32 ∧ b2[15] = 952#32 := by
  constructor
  · rintro ⟨msg, hpad⟩
    have hb2 : (padTwoBlockLong msg ⟨by decide, by decide⟩).2 = b2 := congrArg Prod.snd hpad
    have hbyte := fun i : Fin 64 =>
      hb2 ▸ (padTwoBlockLong_byte_eq_nist msg ⟨by decide, by decide⟩ i).2
    refine ⟨?_, ?_, ?_⟩
    · have h55 : b2[13].extractLsb' 0 8 = 0x80#8 := by
        simpa [SwanBlockModel.blockByte] using hbyte ⟨55, by decide⟩
      rw [← h55]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk]
    · apply word_eq_of_extract_bytes b2[14] 0#8 0#8 0#8 0#8
      · simpa [SwanBlockModel.blockByte] using hbyte ⟨56, by decide⟩
      · simpa [SwanBlockModel.blockByte] using hbyte ⟨57, by decide⟩
      · simpa [SwanBlockModel.blockByte] using hbyte ⟨58, by decide⟩
      · simpa [SwanBlockModel.blockByte] using hbyte ⟨59, by decide⟩
    · have h15 := word_eq_of_extract_bytes b2[15] 0#8 0#8 0x03#8 0xb8#8
        (by simpa [SwanBlockModel.blockByte] using hbyte ⟨60, by decide⟩)
        (by simpa [SwanBlockModel.blockByte] using hbyte ⟨61, by decide⟩)
        (by simpa [SwanBlockModel.blockByte] using hbyte ⟨62, by decide⟩)
        (by simpa [SwanBlockModel.blockByte] using hbyte ⟨63, by decide⟩)
      exact h15.trans (by decide)
  · rintro ⟨h13, h14, h15⟩
    let msg : Vector (BitVec 8) 119 := Vector.ofFn fun i =>
      if h : i.val < 64 then SwanBlockModel.blockByte b1 ⟨i.val, h⟩
      else SwanBlockModel.blockByte b2 ⟨i.val - 64, by omega⟩
    refine ⟨msg, ?_⟩
    have hpack : ∀ blk1 blk2 : Vector Word 16,
        (∀ i : Fin 64, SwanBlockModel.blockByte blk1 i = SwanBlockModel.blockByte blk2 i) →
        blk1 = blk2 := fun blk1 blk2 hall => by
      rw [← packBlock64_unpackBlock64 blk1, ← packBlock64_unpackBlock64 blk2]
      exact congrArg packBlock64 (by
        apply Vector.ext; intro i hi
        simp only [unpackBlock64, Vector.getElem_ofFn]; exact hall ⟨i, hi⟩)
    apply Prod.ext
    · apply hpack; intro i
      rw [(padTwoBlockLong_byte_eq_nist msg ⟨by decide, by decide⟩ i).1]
      simp [msg, i.isLt]
    · apply hpack; intro i
      rw [(padTwoBlockLong_byte_eq_nist msg ⟨by decide, by decide⟩ i).2]
      by_cases h55 : i.val < 55
      · rw [dite_eq_left h55]
        simp only [msg, Vector.getElem_ofFn, show ¬ (64 + i.val < 64) by omega, ↓reduceDIte,
          show 64 + i.val - 64 = i.val by omega]
      · rw [dite_eq_right h55]
        by_cases heq55 : i.val = 55
        · rw [ite_eq_left heq55]
          have h55' : i = ⟨55, by decide⟩ := Fin.ext heq55
          subst h55'
          rw [← h13]
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp [SwanBlockModel.blockByte, hk]
        · rw [ite_eq_right heq55, ite_eq_right (by omega)]
          have hcases : i = ⟨56, by decide⟩ ∨ i = ⟨57, by decide⟩ ∨ i = ⟨58, by decide⟩ ∨
              i = ⟨59, by decide⟩ ∨ i = ⟨60, by decide⟩ ∨ i = ⟨61, by decide⟩ ∨
              i = ⟨62, by decide⟩ ∨ i = ⟨63, by decide⟩ := by
            have hv : i.val = 56 ∨ i.val = 57 ∨ i.val = 58 ∨ i.val = 59 ∨
                i.val = 60 ∨ i.val = 61 ∨ i.val = 62 ∨ i.val = 63 := by omega
            rcases hv with h | h | h | h | h | h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))))
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 56 8 = b2[14].extractLsb' 24 8
            rw [h14]; decide
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 48 8 = b2[14].extractLsb' 16 8
            rw [h14]; decide
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 40 8 = b2[14].extractLsb' 8 8
            rw [h14]; decide
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 32 8 = b2[14].extractLsb' 0 8
            rw [h14]; decide
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 24 8 = b2[15].extractLsb' 24 8
            rw [h15]; decide
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 16 8 = b2[15].extractLsb' 16 8
            rw [h15]; decide
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 8 8 = b2[15].extractLsb' 8 8
            rw [h15]; decide
          · change (BitVec.ofNat 64 (8 * 119)).extractLsb' 0 8 = b2[15].extractLsb' 0 8
            rw [h15]; decide

/-- **Minimum Padding Optimality of `n = 119`**:
For EVERY shorter 2-block length `64 ≤ n ≤ 118`, byte `55` of Block 2 is forced to `0#8`
AND byte `n - 64 < 55` is forced to `0x80#8` (strictly more than `72` fixed padding bits!). -/
theorem padTwoBlockLong_shorter_has_extra_zero_byte {n : Nat} (msg : Vector (BitVec 8) n)
    (hlen : 64 ≤ n ∧ n ≤ 118) :
    SwanBlockModel.blockByte (padTwoBlockLong msg ⟨hlen.1, by omega⟩).2 ⟨55, by decide⟩ = 0#8 ∧
    SwanBlockModel.blockByte (padTwoBlockLong msg ⟨hlen.1, by omega⟩).2 ⟨n - 64, by omega⟩ = 0x80#8 := by
  have h1 := (padTwoBlockLong_byte_eq_nist msg ⟨hlen.1, by omega⟩ ⟨55, by decide⟩).2
  have h2 := (padTwoBlockLong_byte_eq_nist msg ⟨hlen.1, by omega⟩ ⟨n - 64, by omega⟩).2
  refine ⟨?_, ?_⟩
  · simpa [show ¬ (55 < n - 64) by omega, show ¬ (55 = n - 64) by omega] using h1
  · simpa [Nat.lt_irrefl] using h2

/-! ### Part 2B: Complete End-to-End Fixed-IV Real FIPS-Padded 119B 2-Block R=20 Theorem (`2^{40}`)
    & Bit-Oriented 959-Bit FIPS 180-4 Bonus (`2^{33}`) -/

/-- Fixed-IV 2-block MD119 plan specifying Block 2's forward-padding suffix `(c, a10, a13, a14, w16, w17, w18)`
and the exact 7-word (224-bit) Block-1 round-19 target `s19Target` (reachable from ANY fixed `iv` in
`~2^{18.5}` ops via `TriFold19(c = 0, a6 ⊆ a4)` + `sigmaDiffSplit15Roots`!). -/
structure MD119TwoBlockPlan where
  coeff : Nat → Word
  iv : State
  digest : State
  bitLen : Word
  c : Word
  a10 : Word
  a13 : Word
  a14 : Word
  w16 : Word
  w17 : Word
  w18 : Word

namespace MD119TwoBlockPlan

def refCfg (p : MD119TwoBlockPlan) (w19 : Word) : MD119Config20 :=
  ⟨p.coeff, p.digest, p.bitLen, p.c, p.a10, p.a13, p.a14, p.w16, p.w17, p.w18, w19⟩

/-- Exact 7-word (224-bit) round-19 state target for Block 1 (`s19.{a..g}` fixed, `s19.h` free)
that places `H1 = compress20 coeff iv b1` onto the exact `line1D` preserving `a13..a19` of `digest - H1`! -/
def s19Target (p : MD119TwoBlockPlan) (s19h : Word) : State :=
  let h0 := (p.refCfg 0#32).h1
  let a := h0.b - p.iv.b
  let b := h0.c - p.iv.c
  let c := h0.d - p.iv.d
  let d := h0.e - p.iv.e - (h0.a - p.iv.a - temp2 a b c)
  let e := h0.f - p.iv.f
  let f := h0.g - p.iv.g
  let g := h0.h - p.iv.h
  ⟨a, b, c, d, e, f, g, s19h⟩

/-- The induced `w19` parameter for Block 2 determined by Block 1's round-19 state `s19` and `word b1 19`. -/
def inducedW19 (p : MD119TwoBlockPlan) (b1 : Vector Word 16) : Word :=
  let s19 := state (word b1) p.coeff p.iv 19
  let h0 := (p.refCfg 0#32).h1
  let u := word b1 19 + s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + p.coeff 19
  let delta := (temp2 s19.a s19.b s19.c + p.iv.a + u) - h0.a
  0#32 - delta

private theorem step_h1_eq_refCfg_h1 (p : MD119TwoBlockPlan) (b1 : Vector Word 16) (s19h : Word)
    (hs19 : state (word b1) p.coeff p.iv 19 = p.s19Target s19h) :
    compress20 p.coeff p.iv b1 = (p.refCfg (p.inducedW19 b1)).h1 := by
  let h0 := (p.refCfg 0#32).h1
  let s19 := p.s19Target s19h
  have h20 : compress20 p.coeff p.iv b1 =
      translateState (step (p.coeff 19) (word b1 19) s19) p.iv := by
    change translateState (step (p.coeff 19) (word b1 19) (state (word b1) p.coeff p.iv 19)) p.iv = _
    rw [hs19]
  rw [h20, block1_r20_from_s19_control_224]
  let u := word b1 19 + s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + p.coeff 19
  let delta := (temp2 s19.a s19.b s19.c + p.iv.a + u) - h0.a
  have hL : line1D ⟨temp2 s19.a s19.b s19.c + p.iv.a, s19.a + p.iv.b, s19.b + p.iv.c, s19.c + p.iv.d,
      s19.d + p.iv.e, s19.e + p.iv.f, s19.f + p.iv.g, s19.g + p.iv.h⟩ u =
      line1D h0 delta := by
    simp only [line1D, s19, s19Target, State.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [delta, s19, s19Target]; rw [add_sub_cancel_left']
    · exact BitVec.sub_add_cancel h0.b p.iv.b
    · exact BitVec.sub_add_cancel h0.c p.iv.c
    · exact BitVec.sub_add_cancel h0.d p.iv.d
    · dsimp only [delta, s19, s19Target]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc h0.e + -p.iv.e + (-h0.a + p.iv.a + temp2 (h0.b + -p.iv.b) (h0.c + -p.iv.c) (h0.d + -p.iv.d)) + p.iv.e + u
          = (p.iv.e + -p.iv.e) + (h0.e + (temp2 (h0.b + -p.iv.b) (h0.c + -p.iv.c) (h0.d + -p.iv.d) + p.iv.a + u + -h0.a)) := by ac_rfl
        _ = h0.e + (temp2 (h0.b + -p.iv.b) (h0.c + -p.iv.c) (h0.d + -p.iv.d) + p.iv.a + u + -h0.a) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
    · exact BitVec.sub_add_cancel h0.f p.iv.f
    · exact BitVec.sub_add_cancel h0.g p.iv.g
    · exact BitVec.sub_add_cancel h0.h p.iv.h
  rw [hL]
  have hw19_shift : ∀ w : Word, (p.refCfg w).h1 = line1D h0 (-w) := by
    intro w
    have hs20 : (p.refCfg w).s20 = line1D (p.refCfg 0#32).s20 w := by
      have hst : ∀ (k x : Word) (h : History),
          stateOf (push h (nextA k x h)) =
            line1D (stateOf (push h (nextA k 0#32 h))) x := fun k x h => by
        simp only [stateOf, push, nextA, line1D, State.mk.injEq, and_true, true_and]
        refine ⟨?_, ?_⟩
        · simp only [BitVec.zero_add]; ac_rfl
        · simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]; ac_rfl
      exact hst (p.coeff 19) w (p.refCfg 0#32).h19
    change untranslateState p.digest (p.refCfg w).s20 =
      line1D (untranslateState p.digest (p.refCfg 0#32).s20) (-w)
    rw [hs20]
    simp only [untranslateState, line1D, State.mk.injEq, BitVec.sub_eq_add_neg, BitVec.neg_add,
      and_true, true_and]
    exact ⟨by ac_rfl, by ac_rfl⟩
  have hind : p.inducedW19 b1 = -delta := by
    unfold inducedW19; rw [hs19, BitVec.zero_sub]
  rw [hind, hw19_shift, BitVec.neg_neg]

end MD119TwoBlockPlan

/-- **END-TO-END FIXED-IV REAL FIPS 180-4 119-BYTE 2-BLOCK ROUND-20 THEOREM (`2^{104} → 2^{40}`)**:
For ANY fixed `iv : State` (e.g. `SHA256_IV`), ANY `digest : State` (all `2^{256}` digests!), and ANY
Block-1 seed `b1` hitting the 7-word `s19Target` (`~2^{18.5}` ops via `TriFold19` + `sigmaDiffSplit15Roots`):
1. Block 2's `LinearA6_20` seed `b2` AUTOMATICALLY satisfies `b2[14] = 0#32 ∧ b2[15] = 952#32` (`64` of `72`
   FIPS 180-4 padding bits eliminated at ZERO Block-2 cost!);
2. Whenever `a2` (`E16`, `O(1)`), `a4` (`E18`, `O(1)`), `a6 = solveA6` (`E19`, `O(1)`), `E17 = 0` (`32` bits),
   and the 8-bit `W[13]` check `(w13Base + localRes 19(a6 = 0)).setWidth 8 = 0x80#8` (`8` bits) hold,
   there EXISTS a genuine 119-byte message `msg : Vector (BitVec 8) 119` whose EXACT NIST FIPS 180-4
   2-block padding `padTwoBlockLong msg` equals `(b1, b2)` AND hashes to `digest` under
   `TwoBlockForward.two_blocks_feed_forward`! -/
theorem twoBlock_md119_from_fixed_iv_sound (p : MD119TwoBlockPlan) (hbl : p.bitLen = 952#32)
    (b1 : Vector Word 16) (s19h : Word)
    (hs19 : state (word b1) p.coeff p.iv 19 = p.s19Target s19h)
    (a1 a2 a4 : Word) :
    let cfg := p.refCfg (p.inducedW19 b1)
    let s := cfg.toLinearA6
    let a6 := s.solveA6 a1 a2 a4
    let b2 := s.seedBlock a1 a2 a4 a6
    (sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 ∧
     sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 ∧
     s.localRes a1 a2 a4 a6 17 = 0#32 ∧
     (cfg.w13Base + s.localRes a1 a2 a4 0#32 19).setWidth 8 = 0x80#8) →
    ∃ msg : Vector (BitVec 8) 119,
      padTwoBlockLong msg ⟨by decide, by decide⟩ = (b1, b2) ∧
      ((((TwoBlockForward.blockSteps 4 b1 p.coeff ++ [TwoBlockForward.Step.feedForward]) ++
          TwoBlockForward.blockSteps 4 b2 p.coeff) ++
          [TwoBlockForward.Step.feedForward]).foldl TwoBlockForward.Step.apply (p.iv, p.iv)).2 =
        p.digest := by
  intro cfg s a6 b2 ⟨h16, h18, h17, h13⟩
  have hpad := (twoBlock_md119_pad_iff cfg a1 a2 a4 a6).mpr ⟨h16, h18, rfl, h17, h13⟩
  have hb1 : compress20 p.coeff p.iv b1 = cfg.h1 :=
    p.step_h1_eq_refCfg_h1 b1 s19h hs19
  have h15 : b2[15] = 952#32 := hpad.2.2.2.2.trans hbl
  obtain ⟨msg, hmsg⟩ := (padTwoBlock119_words_iff b1 b2).mpr ⟨hpad.2.2.1, hpad.2.2.2.1, h15⟩
  refine ⟨msg, hmsg, ?_⟩
  rw [← twoBlockDigest20_eq_twoBlockForward]
  change compress20 p.coeff (compress20 p.coeff p.iv b1) b2 = p.digest
  rw [hb1]
  exact hpad.2.1

/-- **Bit-Oriented 959-Bit FIPS 180-4 Two-Block Bonus (`2^{33}`, `128×` Faster than `2^{40}`)**:
In bit-oriented FIPS 180-4 SHA-256 for a `959`-bit (`119` bytes + `7` bits) message, the `1`-bit
padding marker sits at bit `0` of `W[13]` (`b2[13].getLsbD 0 = true`), leaving ONLY **1 bit**
of padding check on `W[13]` alongside `E17 = 0` (`2^{32} × 2^1 = 2^{33}` total)! -/
theorem twoBlock_md959bit_pad_iff (cfg : MD119Config20) (hbl : cfg.bitLen = 959#32)
    (a1 a2 a4 a6 : Word) :
    let s := cfg.toLinearA6
    let blk := s.seedBlock a1 a2 a4 a6
    ((∀ i, i < 20 → word blk i = s.w a1 a2 a4 a6 i) ∧
     compress20 cfg.coeff cfg.h1 blk = cfg.digest ∧
     blk[13].getLsbD 0 = true ∧ blk[14] = 0#32 ∧ blk[15] = 959#32) ↔
      sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 ∧
      sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 ∧
      a6 = s.solveA6 a1 a2 a4 ∧
      s.localRes a1 a2 a4 (s.solveA6 a1 a2 a4) 17 = 0#32 ∧
      (cfg.w13Base + s.localRes a1 a2 a4 0#32 19).getLsbD 0 = true := by
  dsimp only
  let s := cfg.toLinearA6
  let blk := s.seedBlock a1 a2 a4 a6
  have hpad64 := twoBlock_md119_forward_pad64_free cfg a1 a2 a4 a6
  have hw13 := twoBlock_md119_w13_linear_a6 cfg a1 a2 a4 a6
  have hcomp : compress20 cfg.coeff cfg.h1 blk = cfg.digest ↔
      state (word blk) cfg.coeff cfg.h1 20 = cfg.s20 := by
    rw [compress20]
    have htr : ∀ x h d : State, translateState x h = d ↔ x = untranslateState d h := by
      intro x h d; cases x; cases h; cases d
      simp only [translateState, untranslateState, State.mk.injEq]
      constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | exact (BitVec.add_sub_cancel _ _).symm.trans (congrArg (· - _) ‹_›)
        | exact (congrArg (· + _) ‹_›).trans (BitVec.sub_add_cancel _ _)
    rw [htr]
    have huntr : untranslateState cfg.digest cfg.h1 = cfg.s20 := by
      simp only [MD119Config20.h1, untranslateState]
      cases cfg.digest; cases cfg.s20
      simp only [State.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact sub_cancel_self_sub _ _
    rw [huntr]
  rw [hcomp]
  have hiff := round20_linearA6_iff s a1 a2 a4 a6
  constructor
  · rintro ⟨hw, hst, h13, _, _⟩
    have ⟨h16, h18, ha6, h17⟩ := hiff.mp ⟨hw, hst⟩
    refine ⟨h16, h18, ha6, h17, ?_⟩
    rw [hw13, ha6, LinearA6_20.solveA6, BitVec.sub_neg] at h13
    exact h13
  · rintro ⟨h16, h18, ha6, h17, h13⟩
    have ⟨hw, hst⟩ := hiff.mpr ⟨h16, h18, ha6, h17⟩
    refine ⟨hw, hst, ?_, hpad64.1, hpad64.2.trans hbl⟩
    rw [hw13, ha6, LinearA6_20.solveA6, BitVec.sub_neg]
    exact h13

/-! ### Part 2C: Exact `W[13]` `2^{40}` vs `2^{32}` Structural Dichotomy
    (Positive `a14` Absorption Without DM vs Universal Davies–Meyer & Pivot Obstructions) -/

/-- **Positive `a14` Invariance on `W[9..12], W[14..19]` & Strict `W[13]` Linearity**:
Varying `cfg.a14` in `MD119Config20` leaves ALL TEN schedule words `W[9..12], W[14..19]` 100%
invariant while shifting `W[13]` strictly linearly by `+Δa14` (so without Davies–Meyer coupling
`a14` back into `H1 = digest - s20`, ALL 32 bits of `W[13]` would be absorbed in `O(1)`!). -/
theorem md119_a14_invariance_and_w13_linear (cfg : MD119Config20) (a14' a1 a2 a4 a6 : Word) :
    let cfg' : MD119Config20 := { cfg with a14 := a14' }
    let s := cfg.toLinearA6
    let s' := cfg'.toLinearA6
    (∀ i, (9 ≤ i ∧ i ≤ 12) ∨ (14 ≤ i ∧ i ≤ 19) →
      s'.w a1 a2 a4 a6 i = s.w a1 a2 a4 a6 i) ∧
    s'.w a1 a2 a4 a6 13 - s.w a1 a2 a4 a6 13 = a14' - cfg.a14 := by
  intro cfg' s s'
  have h14_19 : ∀ (c : MD119Config20),
      c.toLinearA6.w a1 a2 a4 a6 14 = 0#32 ∧
      c.toLinearA6.w a1 a2 a4 a6 15 = c.bitLen ∧
      c.toLinearA6.w a1 a2 a4 a6 16 = c.w16 ∧
      c.toLinearA6.w a1 a2 a4 a6 17 = c.w17 ∧
      c.toLinearA6.w a1 a2 a4 a6 18 = c.w18 ∧
      c.toLinearA6.w a1 a2 a4 a6 19 = c.w19 := fun c => by
    have h20 : historyOf c.s20 = c.h20 := historyOf_stateOf c.h20
    have hstep (k w : Word) (h : History) : impliedWord k h (nextA k w h) = w :=
      impliedWord_nextA k w h
    have hx : c.h20.x0 = nextA (c.coeff 19) c.w19 c.h19 ∧
        c.h20.x1 = nextA (c.coeff 18) c.w18 c.h18 ∧
        c.h20.x2 = nextA (c.coeff 17) c.w17 c.h17 ∧
        c.h20.x3 = nextA (c.coeff 16) c.w16 c.h16 ∧
        c.h20.x4 = nextA (c.coeff 15) c.bitLen c.h15 ∧
        c.h20.x5 = nextA (c.coeff 14) 0#32 c.h14 ∧
        c.h20.x6 = c.a14 ∧ c.h20.x7 = c.a13 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hh14 : (⟨c.h20.x6, c.h20.x7, c.a12, c.a11, c.a10, c.a9, c.c, c.c⟩ : History) = c.h14 := by
      rw [hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2]; rfl
    have hh15 : (⟨c.h20.x5, c.h20.x6, c.h20.x7, c.a12, c.a11, c.a10, c.a9, c.c⟩ : History) = c.h15 := by
      rw [hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2]; rfl
    have hh16 : (⟨c.h20.x4, c.h20.x5, c.h20.x6, c.h20.x7, c.a12, c.a11, c.a10, c.a9⟩ : History) = c.h16 := by
      rw [hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2]; rfl
    have hh17 : (⟨c.h20.x3, c.h20.x4, c.h20.x5, c.h20.x6, c.h20.x7, c.a12, c.a11, c.a10⟩ : History) = c.h17 := by
      rw [hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2]; rfl
    have hh18 : (⟨c.h20.x2, c.h20.x3, c.h20.x4, c.h20.x5, c.h20.x6, c.h20.x7, c.a12, c.a11⟩ : History) = c.h18 := by
      rw [hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2]; rfl
    have hh19 : (⟨c.h20.x1, c.h20.x2, c.h20.x3, c.h20.x4, c.h20.x5, c.h20.x6, c.h20.x7, c.a12⟩ : History) = c.h19 := by
      rw [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change impliedWord (c.coeff 14) ⟨(historyOf c.s20).x6, (historyOf c.s20).x7,
        c.a12, c.a11, c.a10, c.a9, c.c, c.c⟩ (historyOf c.s20).x5 = 0#32
      rw [h20, hh14, hx.2.2.2.2.2.1]; exact hstep (c.coeff 14) 0#32 c.h14
    · change impliedWord (c.coeff 15) ⟨(historyOf c.s20).x5, (historyOf c.s20).x6,
        (historyOf c.s20).x7, c.a12, c.a11, c.a10, c.a9, c.c⟩ (historyOf c.s20).x4 = c.bitLen
      rw [h20, hh15, hx.2.2.2.2.1]; exact hstep (c.coeff 15) c.bitLen c.h15
    · change impliedWord (c.coeff 16) ⟨(historyOf c.s20).x4, (historyOf c.s20).x5,
        (historyOf c.s20).x6, (historyOf c.s20).x7, c.a12, c.a11, c.a10, c.a9⟩
        (historyOf c.s20).x3 = c.w16
      rw [h20, hh16, hx.2.2.2.1]; exact hstep (c.coeff 16) c.w16 c.h16
    · change impliedWord (c.coeff 17) ⟨(historyOf c.s20).x3, (historyOf c.s20).x4,
        (historyOf c.s20).x5, (historyOf c.s20).x6, (historyOf c.s20).x7,
        c.a12, c.a11, c.a10⟩ (historyOf c.s20).x2 = c.w17
      rw [h20, hh17, hx.2.2.1]; exact hstep (c.coeff 17) c.w17 c.h17
    · change impliedWord (c.coeff 18) ⟨(historyOf c.s20).x2, (historyOf c.s20).x3,
        (historyOf c.s20).x4, (historyOf c.s20).x5, (historyOf c.s20).x6, (historyOf c.s20).x7,
        c.a12, c.a11⟩ (historyOf c.s20).x1 = c.w18
      rw [h20, hh18, hx.2.1]; exact hstep (c.coeff 18) c.w18 c.h18
    · change impliedWord (c.coeff 19) ⟨(historyOf c.s20).x1, (historyOf c.s20).x2,
        (historyOf c.s20).x3, (historyOf c.s20).x4, (historyOf c.s20).x5, (historyOf c.s20).x6,
        (historyOf c.s20).x7, c.a12⟩ (historyOf c.s20).x0 = c.w19
      rw [h20, hh19, hx.1]; exact hstep (c.coeff 19) c.w19 c.h19
  have h1 := h14_19 cfg
  have h2 := h14_19 cfg'
  constructor
  · intro i hi
    rcases hi with ⟨h9, h12⟩ | ⟨h14, h19⟩
    · have hcases : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · change impliedWord (cfg.coeff 9) ⟨cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c, a4, cfg.c, a2⟩ cfg.a10 =
          impliedWord (cfg.coeff 9) ⟨cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c, a4, cfg.c, a2⟩ cfg.a10; rfl
      · change impliedWord (cfg.coeff 10) ⟨cfg.a10, cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c, a4, cfg.c⟩ cfg.a11 =
          impliedWord (cfg.coeff 10) ⟨cfg.a10, cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c, a4, cfg.c⟩ cfg.a11; rfl
      · change impliedWord (cfg.coeff 11) ⟨cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c, a4⟩ cfg.a12 =
          impliedWord (cfg.coeff 11) ⟨cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c, a4⟩ cfg.a12; rfl
      · change impliedWord (cfg.coeff 12) ⟨cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c⟩
            (historyOf cfg'.s20).x7 =
          impliedWord (cfg.coeff 12) ⟨cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6, ~~~cfg.c⟩
            (historyOf cfg.s20).x7
        have hx7_c (c : MD119Config20) : c.h20.x7 = c.a13 := rfl
        have hx7 : (historyOf cfg'.s20).x7 = (historyOf cfg.s20).x7 := by
          unfold MD119Config20.s20
          rw [historyOf_stateOf cfg'.h20, historyOf_stateOf cfg.h20, hx7_c cfg', hx7_c cfg]
        rw [hx7]
    · have hcases : i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h2.1, h1.1]
      · rw [h2.2.1, h1.2.1]
      · rw [h2.2.2.1, h1.2.2.1]
      · rw [h2.2.2.2.1, h1.2.2.2.1]
      · rw [h2.2.2.2.2.1, h1.2.2.2.2.1]
      · rw [h2.2.2.2.2.2, h1.2.2.2.2.2]
  · have hw13 (c : MD119Config20) :
        c.toLinearA6.w a1 a2 a4 a6 13 =
          c.a14 + impliedWord (c.coeff 13) ⟨c.a13, c.a12, c.a11, c.a10, c.a9, c.c, c.c, a6⟩ 0#32 := by
      have h20 : historyOf c.s20 = c.h20 := by
        unfold MD119Config20.s20; exact historyOf_stateOf c.h20
      change impliedWord (c.coeff 13) ⟨(historyOf c.s20).x7, c.a12, c.a11, c.a10, c.a9, c.c, c.c, a6⟩
          (historyOf c.s20).x6 = _
      rw [h20]
      change impliedWord (c.coeff 13) ⟨c.a13, c.a12, c.a11, c.a10, c.a9, c.c, c.c, a6⟩ c.a14 = _
      simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
    rw [hw13 cfg', hw13 cfg]
    change (a14' + impliedWord (cfg.coeff 13) ⟨cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6⟩ 0#32) -
      (cfg.a14 + impliedWord (cfg.coeff 13) ⟨cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6⟩ 0#32) = _
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    let B := impliedWord (cfg.coeff 13) ⟨cfg.a13, cfg.a12, cfg.a11, cfg.a10, cfg.a9, cfg.c, cfg.c, a6⟩ 0#32
    calc a14' + B + (-cfg.a14 + -B) = (B + -B) + (a14' + -cfg.a14) := by ac_rfl
      _ = a14' + -cfg.a14 := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **Universal `a14` Davies–Meyer Feedback Obstruction on `MD119Config20`**:
Because `a14 = (historyOf s20).x6`, ANY nonzero change `a14' ≠ cfg.a14` strictly changes
`H1 = digest - s20`, which by `dm20_any_nonzero_h1_perturbation_hits_all4` simultaneously hits
ALL FOUR equations `{E16, E17, E18, E19}`! -/
theorem md119_a14_dm_hits_all4 (cfg : MD119Config20) (a14' : Word) (hne : a14' ≠ cfg.a14) :
    let cfg' : MD119Config20 := { cfg with a14 := a14' }
    cfg'.h1 ≠ cfg.h1 ∧
    ∃ r : Fin 8,
      StepLeanFirstR20TwoBlockO1.histCoord (historyOf cfg'.h1) r ≠
        StepLeanFirstR20TwoBlockO1.histCoord (historyOf cfg.h1) r ∧
      StepLeanFirstR20TwoBlockO1.histCoord (historyOf (untranslateState cfg.digest cfg'.h1)) r ≠
        StepLeanFirstR20TwoBlockO1.histCoord (historyOf (untranslateState cfg.digest cfg.h1)) r ∧
      (∀ eq, 16 ≤ eq → eq ≤ 19 → StepLeanFirstR20TwoBlockO1.coordHitsEqDM20 r eq = true) := by
  intro cfg'
  have hs20_ne : cfg'.s20 ≠ cfg.s20 := by
    intro heq
    have hx6 := congrArg (fun st => (historyOf st).x6) heq
    unfold MD119Config20.s20 at hx6
    rw [historyOf_stateOf cfg'.h20, historyOf_stateOf cfg.h20] at hx6
    exact hne hx6
  have hh1_ne : cfg'.h1 ≠ cfg.h1 := by
    intro heq
    apply hs20_ne
    have h1 := congrArg (fun st => untranslateState cfg.digest st) heq
    unfold MD119Config20.h1 at h1
    have hcan (s : State) : untranslateState cfg.digest (untranslateState cfg.digest s) = s := by
      cases cfg.digest; cases s; simp only [untranslateState, State.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact sub_cancel_self_sub _ _
    rwa [hcan, hcan] at h1
  exact ⟨hh1_ne, dm20_any_nonzero_h1_perturbation_hits_all4 cfg.digest cfg'.h1 cfg.h1 hh1_ne⟩

private theorem setWidth8_sub (a b : Word) : (a - b).setWidth 8 = a.setWidth 8 - b.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have ha := a.isLt
  have hb := b.isLt
  have h1 : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 % 2 ^ 8 = (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 8 := by
    have : 2 ^ 32 = 2 ^ 8 * 2 ^ 24 := by decide
    rw [this, Nat.mod_mul_right_mod]
  rw [h1]
  omega

/-- **Universal `W[13]`–`a6` Linear Lock**:
Across ALL possible 20-round trajectories (not restricted to `LinearA6_20`!), `W[13]` depends
strictly linearly (`-a6`) on `a6`, so `W[13].setWidth 8 = 0x80#8` ALWAYS uniquely pins `a6.setWidth 8`! -/
theorem w13_universal_linear_a6_lock (k13 : Word) (h : History) (a14 a6 : Word) :
    impliedWord k13 { h with x7 := a6 } a14 =
      impliedWord k13 { h with x7 := 0#32 } a14 - a6 ∧
    ((impliedWord k13 { h with x7 := a6 } a14).setWidth 8 = 0x80#8 ↔
      a6.setWidth 8 = (impliedWord k13 { h with x7 := 0#32 } a14 - 0x80#32).setWidth 8) := by
  have hlin : impliedWord k13 { h with x7 := a6 } a14 =
      impliedWord k13 { h with x7 := 0#32 } a14 - a6 := by
    have h0 := impliedWord_oldest k13 { h with x7 := 0#32 } a14 a6
    simpa using h0
  refine ⟨hlin, ?_⟩
  rw [hlin, setWidth8_sub, setWidth8_sub]
  have h80 : (0x80#32 : Word).setWidth 8 = 0x80#8 := by decide
  rw [h80]
  have hsub8 (A B : BitVec 8) : A - (A - B) = B := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm B, BitVec.sub_add_cancel]
  constructor
  · intro heq
    have := congrArg (fun z => (impliedWord k13 { h with x7 := 0#32 } a14).setWidth 8 - z) heq
    simpa only [hsub8] using this
  · intro heq
    rw [heq, hsub8]

/-- **Universal `W[13..15]` Invariance Wall (`a6..a12`)**:
For any fixed `H1` (`s20 = digest - H1`), ZERO of the 7 variables `a6..a12` can be killed across
all three padded words `{W[13], W[14], W[15]}`! -/
theorem r20_pad119_no_var_a6_to_a12_killable_in_w13_14_15 :
    ∀ k : Fin 7,
      ¬ (canKillVarInWord (k.val + 6) 13 = true ∧
         canKillVarInWord (k.val + 6) 14 = true ∧
         canKillVarInWord (k.val + 6) 15 = true) := by
  decide

/-- **Universal `a6`-Free 3-of-4 Triangular Classification Under `W[14] = 0`**:
Once `a6` is removed (pinned by `W[13]`) and `a7` is removed (pinned by `W[14] = 0`), the ONLY
variables in `a1..a12` killable in `≥ 2` of `{E16..E19}` are `a4` (killed in `{E16, E17}`) and `a5`
(killed in `{E17, E18}`), AND killing `a4` in `W[9]` pins `a3 = a5` while killing `a5` in `W[10]`
pins `a4 = a6`! -/
theorem r20_pad119_nonA6_twoKill_only_a4_a5 :
    (∀ e0 e1 : Fin 4, ∀ v : Fin 12,
      e0 ≠ e1 → v.val + 1 ≠ 6 → v.val + 1 ≠ 7 →
      canKillVarInEq (v.val + 1) (e0.val + 16) = true →
      canKillVarInEq (v.val + 1) (e1.val + 16) = true →
      (v.val + 1 = 4 ∧ (e0.val + 16 = 16 ∨ e0.val + 16 = 17) ∧ (e1.val + 16 = 16 ∨ e1.val + 16 = 17)) ∨
      (v.val + 1 = 5 ∧ (e0.val + 16 = 17 ∨ e0.val + 16 = 18) ∧ (e1.val + 16 = 17 ∨ e1.val + 16 = 18))) ∧
    (∀ a4 a6 : Word, (∀ a5 : Word, majority a6 a5 a4 = majority a6 0#32 a4) ↔ a4 = a6) :=
  ⟨by decide, fun a4 a6 => StepLeanFirstR20TwoBlockO1.r19_kill_a4_w9_pins_a3 a4 a6⟩

end Target2FIPSPadded2BlockR20

/-! ## Section 3: Target 3 — Unified Round-19 `TriFold19(c = 0, a6 ⊆ a4)` with `2^{15}` Split-Carry
    + New `2^{10} = 1,024` (`mask24Low`) & `2^8 = 256` (`mask20Low`) Masked Split-Carry Solvers -/

section Target3UnifiedR19SplitCarry

/-! ### Part 3A: Unconditional `8×` Tighter Round-19 `TriFold19(c = 0, a6 ⊆ a4)` (`≤ 32,768` = `2^{15}`) -/

/-- Executable Stage-3 solver for `TriFold19(c = 0, a6 ⊆ a4)` powered directly by `sigmaDiffSplit15Roots`
(`≤ 32,768` evaluations unconditionally for ANY `a4 : Word`, `8×` tighter than `262,144`!). -/
def trifold19C0Stage3Split15Roots (p : TriFold19) (a2 a4 : Word) : List Word :=
  (sigmaDiffSplit15Roots (p.Y17 a2 0#32)).filter (fun x => (x &&& ~~~a4) == 0#32)

/-- **Exact Soundness & Completeness of `trifold19C0Stage3Split15Roots`** (for EVERY `a4 : Word`). -/
theorem mem_trifold19C0Stage3Split15Roots_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) :
    a6 ∈ trifold19C0Stage3Split15Roots p a2 a4 ↔
      a6 &&& ~~~a4 = 0#32 ∧ p.localRes a2 a4 a6 17 = 0#32 := by
  simp only [trifold19C0Stage3Split15Roots, List.mem_filter, mem_sigmaDiffSplit15Roots_iff, beq_iff_eq]
  constructor
  · rintro ⟨hsd, hsub⟩
    refine ⟨hsub, ?_⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4]
    exact hsd
  · rintro ⟨hsub, h17⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4] at h17
    exact ⟨h17, hsub⟩

/-- **Unconditional `2^{15} = 32,768` Worst-Case Bound for Round-19 `TriFold19(c = 0, a6 ⊆ a4)`**
(`8×` tighter unconditionally than `trifold19C0Stage3Roots_length_le`'s `262,144`!). -/
theorem trifold19C0Stage3Split15Roots_length_le (p : TriFold19) (a2 a4 : Word) :
    (trifold19C0Stage3Split15Roots p a2 a4).length ≤ 32768 :=
  Nat.le_trans (List.length_filter_le _ _) (sigmaDiffSplit15Roots_length_le _)

/-- **Full End-to-End Round-19 `TriFold19(c = 0, a6 ⊆ a4)` + `2^{15}` Split-Carry Theorem**:
Connects Stage 1 (`q0(a2)`), Stage 2 (`q0(a4)`), and Stage 3 (`trifold19C0Stage3Split15Roots`,
`≤ 32,768` unconditionally) directly to exact 19-round SHA-256 preimages. -/
theorem trifold19_c0_split15_full_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) (hsub : a6 &&& ~~~a4 = 0#32) :
    (sigma0Difference (a2 + p.b1) = p.rhs16 ∧
      sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2 ∧
      a6 ∈ trifold19C0Stage3Split15Roots p a2 a4) ↔
      (∀ i, i < 19 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
        state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 19 = p.target := by
  rw [← trifold19_c0_subset_full_reduction_iff p hc a2 a4 a6 hsub]
  simp only [trifold19C0Stage3Split15Roots, List.mem_filter, mem_sigmaDiffSplit15Roots_iff,
    beq_iff_eq, hsub, and_true]

/-! ### Shared Split-Carry Bit-Step Helpers for Masked Solvers -/

private theorem borSub_zero' (a b : Word) : borSub a b 0 = false := by
  simp [borSub, BitVec.carry_zero]

private theorem borSub_succ' (a b : Word) (i : Nat) (hi : i < 32) :
    borSub a b (i + 1) = nextBor (a.getLsbD i) (b.getLsbD i) (borSub a b i) := by
  simp only [borSub, nextBor, BitVec.carry_succ, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

private theorem sub_getLsbD_borSub' (a b : Word) (i : Nat) (hi : i < 32) :
    (a - b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i ^^ borSub a b i) := by
  rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a b i hi]
  simp only [borSub]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

private theorem bitFromA_eq {A B y : Word} (hB : B = A - y) (i : Nat) (hi : i < 32) :
    (A.getLsbD i ^^ y.getLsbD i ^^ borSub A y i) = B.getLsbD i := by
  rw [hB, sub_getLsbD_borSub' A y i hi]

private theorem bitFromB_eq {A B y : Word} (hB : B = A - y) (i : Nat) (hi : i < 32) :
    (B.getLsbD i ^^ y.getLsbD i ^^ borSub A y i) = A.getLsbD i := by
  rw [hB, sub_getLsbD_borSub' A y i hi]
  cases A.getLsbD i <;> cases y.getLsbD i <;> cases borSub A y i <;> rfl

private theorem word_parity_bit_eq (m cA cB x : Word) (isA : Bool) (p : Nat) (hp : p < 32)
    (hchk : IsMaskedParityCheck m (if isA then cA ^^^ (1#32 <<< p) else cA)
      (if isA then cB else cB ^^^ (1#32 <<< p)) = true)
    (hsub : x &&& ~~~m = 0#32)
    (hdisj : (if isA then cA else cB).getLsbD p = false) :
    (if isA then (bigSigma0 x).getLsbD p else (bigSigma1 x).getLsbD p) =
      (wordParity (bigSigma0 x &&& cA) ^^ wordParity (bigSigma1 x &&& cB)) := by
  have hsound := masked_gf2_parity_sound m _ _ x hchk hsub
  have hbit_par : ∀ w : Word, wordParity (w &&& (1#32 <<< p)) = w.getLsbD p := fun w => by
    unfold wordParity
    have hfold : ∀ (l : List (Fin 32)) (acc : Bool), l.Nodup →
        l.foldl (fun a i => a ^^ (w &&& (1#32 <<< p)).getLsbD i.val) acc =
          if ⟨p, hp⟩ ∈ l then acc ^^ w.getLsbD p else acc := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons j js ih =>
        intro acc hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        have h1 : (1#32 <<< p).getLsbD j.val = decide (j.val = p) :=
          StepLeanFirstImpliedWord.one_shl_getLsbD p j.val hp j.isLt
        by_cases hj : ⟨p, hp⟩ = j
        · subst hj
          have hmem : (⟨p, hp⟩ : Fin 32) ∉ js := hnd.1
          simp [hmem, BitVec.getLsbD_and, h1]
        · have hne : j.val ≠ p := fun h => hj (Fin.ext h.symm)
          have h0 : (w &&& (1#32 <<< p)).getLsbD j.val = false := by
            rw [BitVec.getLsbD_and, h1, decide_eq_false hne, Bool.and_false]
          rw [h0, Bool.xor_false]
          simp [hj]
    simpa [List.mem_finRange] using hfold (List.finRange 32) false (List.nodup_finRange 32)
  have hxor_par : ∀ w M : Word, wordParity (w &&& (M ^^^ (1#32 <<< p))) =
      (wordParity (w &&& M) ^^ w.getLsbD p) := fun w M => by
    have hdist : w &&& (M ^^^ (1#32 <<< p)) = (w &&& M) ^^^ (w &&& (1#32 <<< p)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases w.getLsbD i <;> cases M.getLsbD i <;> cases (1#32 <<< p).getLsbD i <;> rfl
    rw [hdist]
    have hpx : ∀ u v : Word, wordParity (u ^^^ v) = (wordParity u ^^ wordParity v) := by
      intro u v
      unfold wordParity
      have hfold : ∀ (l : List (Fin 32)) (a1 a2 : Bool),
          l.foldl (fun a i => a ^^ (u ^^^ v).getLsbD i.val) (a1 ^^ a2) =
            (l.foldl (fun a i => a ^^ u.getLsbD i.val) a1 ^^
             l.foldl (fun a i => a ^^ v.getLsbD i.val) a2) := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons i is ih =>
          intro a1 a2
          simp only [List.foldl_cons, BitVec.getLsbD_xor]
          have hr : ((a1 ^^ a2) ^^ (u.getLsbD i.val ^^ v.getLsbD i.val)) =
              ((a1 ^^ u.getLsbD i.val) ^^ (a2 ^^ v.getLsbD i.val)) := by
            cases a1 <;> cases a2 <;> cases u.getLsbD i.val <;> cases v.getLsbD i.val <;> rfl
          rw [hr]; simpa only [BitVec.getLsbD_xor] using ih (a1 ^^ u.getLsbD i.val) (a2 ^^ v.getLsbD i.val)
      simpa only [Bool.false_xor] using hfold (List.finRange 32) false false
    rw [hpx, hbit_par]
  have hbool_xor (a b c : Bool) : a = (b ^^ c) → c = (a ^^ b) := by
    cases a <;> cases b <;> cases c <;> decide
  have hbool_xor' (a b c : Bool) : (a ^^ c) = b → c = (a ^^ b) := by
    cases a <;> cases b <;> cases c <;> decide
  cases isA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsound ⊢
    rw [hxor_par] at hsound
    exact hbool_xor _ _ _ hsound
  · simp only [↓reduceIte] at hsound ⊢
    rw [hxor_par] at hsound
    exact hbool_xor' _ _ _ hsound

private def bit32 (b : Bool) (sh : Nat) : Word :=
  if b then 1#32 <<< sh else 0#32

private theorem bit32_getLsbD (b : Bool) (sh k : Nat) (hsh : sh < 32) (hk : k < 32) :
    (bit32 b sh).getLsbD k = (b && decide (k = sh)) := by
  unfold bit32
  cases b
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    rw [StepLeanFirstImpliedWord.one_shl_getLsbD sh k hsh hk]

private theorem xor_and_dist' (a b m : Word) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem and_mask_congr' {a b m : Word}
    (h : ∀ i : Nat, i < 32 → m.getLsbD i = true → a.getLsbD i = b.getLsbD i) :
    a &&& m = b &&& m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases hm : m.getLsbD i
  · simp
  · simp [h i hi hm]

/-! ### Part 3B: BREAKTHROUGH — `2^{10} = 1,024` 2-Split Masked `sigmaDiff` Solver for `mask24Low`
    (`8×` Tighter than `mask24LowRoots`'s `8,192`, `256×` Tighter than `R20SigmaSolver.roots`'s `262,144`!) -/

/-- Exact 24-bit linear projection for `mask24Low = 0x00ffffff#32`:
packs `A[0..3]` (0..3), `A[21..25]` (4..8), `B[0..3]` (9..12), `B[21..25]` (13..17),
and `(B[4], B[5], A[6], B[26], A[7], A[8])` (18..23). -/
def mask24Split10Proj (a b : Word) : Word :=
  (a &&& 0x0000000f#32) ^^^
  (((a >>> 21) &&& 0x0000001f#32) <<< 4) ^^^
  ((b &&& 0x0000000f#32) <<< 9) ^^^
  (((b >>> 21) &&& 0x0000001f#32) <<< 13) ^^^
  bit32 (b.getLsbD 4) 18 ^^^ bit32 (b.getLsbD 5) 19 ^^^
  bit32 (a.getLsbD 6) 20 ^^^ bit32 (b.getLsbD 26) 21 ^^^
  bit32 (a.getLsbD 7) 22 ^^^ bit32 (a.getLsbD 8) 23

/-- Exact 24-column `GF(2)` inverse matrix for `mask24Split10Proj` on `V_{0x00ffffff}`. -/
def mask24Split10InvCols : Vector Word 32 :=
  #v[0x00400000#32, 0x00021088#32, 0x0073deef#32, 0x001252a9#32,
     0x00821088#32, 0x00001080#32, 0x0077deff#32, 0x002dad76#32,
     0x00535aed#32, 0x00535aad#32, 0x00000080#32, 0x0037feff#32,
     0x00100200#32, 0x003ffffe#32, 0x00000002#32, 0x00c2108c#32,
     0x00020000#32, 0x00040000#32, 0x00200400#32, 0x00d14225#32,
     0x0037ffff#32, 0x003fffff#32, 0x00100000#32, 0x00200000#32,
     0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]

def mask24Split10Inv (v : Word) : Word := gf2Apply mask24Split10InvCols v

private theorem bit32_xor (b1 b2 : Bool) (sh : Nat) :
    bit32 (b1 ^^ b2) sh = bit32 b1 sh ^^^ bit32 b2 sh := by
  cases b1 <;> cases b2 <;> simp [bit32]

private theorem mask24Split10Proj_xor (a1 a2 b1 b2 : Word) :
    mask24Split10Proj (a1 ^^^ a2) (b1 ^^^ b2) =
      mask24Split10Proj a1 b1 ^^^ mask24Split10Proj a2 b2 := by
  have hushr (x y : Word) (n : Nat) : (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  have hshl (x y : Word) (n : Nat) : (x ^^^ y) <<< n = (x <<< n) ^^^ (y <<< n) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h : i < n <;> simp [h]
  unfold mask24Split10Proj
  simp only [xor_and_dist', hushr, hshl, BitVec.getLsbD_xor, bit32_xor]
  ac_rfl

/-- Exact `GF(2)` inversion of `mask24Split10Proj` on ALL `2^{24}` words `x ⊆ 0x00ffffff#32`. -/
theorem mask24Split10Inv_left (x : Word) (hsub : x &&& ~~~mask24Low = 0#32) :
    mask24Split10Inv (mask24Split10Proj (bigSigma0 x) (bigSigma1 x)) = x := by
  have heq : mask24Split10Inv
      (mask24Split10Proj (bigSigma0 (x &&& mask24Low)) (bigSigma1 (x &&& mask24Low))) =
      x &&& mask24Low := by
    apply gf2_linear_ext_basis
      (f := fun z => mask24Split10Inv
        (mask24Split10Proj (bigSigma0 (z &&& mask24Low)) (bigSigma1 (z &&& mask24Low))))
      (g := fun z => z &&& mask24Low)
    · intro u v
      simp only [xor_and_dist', bigSigma0_xor, bigSigma1_xor, mask24Split10Proj_xor,
        mask24Split10Inv, gf2Apply_xor]
    · intro u v; exact xor_and_dist' u v mask24Low
    · decide
  have hx : x &&& mask24Low = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD i) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h0 ⊢
    cases hxi : x.getLsbD i <;> cases hmi : mask24Low.getLsbD i <;> simp_all
  simpa only [hx] using heq

/-- **10-Bit (`2^{10} = 1,024`) 2-Split Masked Reconstructor for `sigmaDiff x = y ∧ x ⊆ 0x00ffffff#32`**:
Input `seed : BitVec 10` encodes `(A[0..3] : 4b, A[21..25] : 5b, c21 : 1b)`.
Deterministically unzips 6 sequential bits `(A[4], A[5], B[6], A[26], B[7], B[8])` via exact
masked `GF(2)` parities + 1-bit borrow steps and inverts `mask24Split10Proj`! -/
def mask24LowSplit10Reconstruct (y : Word) (seed : BitVec 10) : Word :=
  let a0 := seed.getLsbD 0; let a1 := seed.getLsbD 1
  let a2 := seed.getLsbD 2; let a3 := seed.getLsbD 3
  let a21 := seed.getLsbD 4; let a22 := seed.getLsbD 5
  let a23 := seed.getLsbD 6; let a24 := seed.getLsbD 7; let a25 := seed.getLsbD 8
  let c21 := seed.getLsbD 9
  -- Window 1: bits 0..3 from bor0 = false
  let b0 := a0 ^^ y.getLsbD 0 ^^ false; let bor1 := nextBor a0 (y.getLsbD 0) false
  let b1 := a1 ^^ y.getLsbD 1 ^^ bor1;  let bor2 := nextBor a1 (y.getLsbD 1) bor1
  let b2 := a2 ^^ y.getLsbD 2 ^^ bor2;  let bor3 := nextBor a2 (y.getLsbD 2) bor2
  let b3 := a3 ^^ y.getLsbD 3 ^^ bor3;  let bor4 := nextBor a3 (y.getLsbD 3) bor3
  -- Window 2: bits 21..25 from guessed c21
  let b21 := a21 ^^ y.getLsbD 21 ^^ c21;   let bor22 := nextBor a21 (y.getLsbD 21) c21
  let b22 := a22 ^^ y.getLsbD 22 ^^ bor22; let bor23 := nextBor a22 (y.getLsbD 22) bor22
  let b23 := a23 ^^ y.getLsbD 23 ^^ bor23; let bor24 := nextBor a23 (y.getLsbD 23) bor23
  let b24 := a24 ^^ y.getLsbD 24 ^^ bor24; let bor25 := nextBor a24 (y.getLsbD 24) bor24
  let b25 := a25 ^^ y.getLsbD 25 ^^ bor25; let bor26 := nextBor a25 (y.getLsbD 25) bor25
  -- Partial words carrying known bits of A and B
  let A0 : Word :=
    bit32 a0 0 ||| bit32 a1 1 ||| bit32 a2 2 ||| bit32 a3 3 |||
    bit32 a21 21 ||| bit32 a22 22 ||| bit32 a23 23 ||| bit32 a24 24 ||| bit32 a25 25
  let B0 : Word :=
    bit32 b0 0 ||| bit32 b1 1 ||| bit32 b2 2 ||| bit32 b3 3 |||
    bit32 b21 21 ||| bit32 b22 22 ||| bit32 b23 23 ||| bit32 b24 24 ||| bit32 b25 25
  -- Step 1: A[4] -> B[4], bor5
  let a4 := wordParity (A0 &&& 0x0120000a#32) ^^ wordParity (B0 &&& 0x01800001#32)
  let b4 := a4 ^^ y.getLsbD 4 ^^ bor4; let bor5 := nextBor a4 (y.getLsbD 4) bor4
  -- Step 2: A[5] -> B[5], bor6
  let a5 := wordParity (A0 &&& 0x0360000e#32) ^^ wordParity (B0 &&& 0x02800003#32)
  let b5 := a5 ^^ y.getLsbD 5 ^^ bor5; let bor6 := nextBor a5 (y.getLsbD 5) bor5
  let B2 : Word := B0 ||| bit32 b5 5
  -- Step 3: B[6] -> A[6], bor7
  let b6 := wordParity (A0 &&& 0x00400000#32) ^^ wordParity (B0 &&& 0x01000000#32)
  let a6 := b6 ^^ y.getLsbD 6 ^^ bor6; let bor7 := nextBor a6 (y.getLsbD 6) bor6
  let A3 : Word := A0 ||| bit32 a6 6
  -- Step 4: A[26] -> B[26]
  let a26 := wordParity (A0 &&& 0x0160000a#32) ^^ wordParity (B2 &&& 0x00800022#32)
  let b26 := a26 ^^ y.getLsbD 26 ^^ bor26
  let B4 : Word := B2 ||| bit32 b26 26
  -- Step 5: B[7] -> A[7], bor8
  let b7 := wordParity (A3 &&& 0x0200004c#32) ^^ wordParity (B4 &&& 0x06000025#32)
  let a7 := b7 ^^ y.getLsbD 7 ^^ bor7; let bor8 := nextBor a7 (y.getLsbD 7) bor7
  -- Step 6: B[8] -> A[8]
  let b8 := wordParity (A0 &&& 0x02000008#32) ^^ wordParity (B4 &&& 0x04600021#32)
  let a8 := b8 ^^ y.getLsbD 8 ^^ bor8
  let proj : Word :=
    (A0 &&& 0x0000000f#32) ^^^
    (((A0 >>> 21) &&& 0x0000001f#32) <<< 4) ^^^
    ((B0 &&& 0x0000000f#32) <<< 9) ^^^
    (((B0 >>> 21) &&& 0x0000001f#32) <<< 13) ^^^
    bit32 b4 18 ^^^ bit32 b5 19 ^^^ bit32 a6 20 ^^^ bit32 b26 21 ^^^
    bit32 a7 22 ^^^ bit32 a8 23
  mask24Split10Inv proj

private def bit10 (b : Bool) (sh : Nat) : BitVec 10 :=
  if b then 1#10 <<< sh else 0#10

private theorem bit10_getLsbD (b : Bool) (sh k : Nat) (hsh : sh < 10) :
    (bit10 b sh).getLsbD k = (b && decide (sh = k)) := by
  unfold bit10
  cases b
  · simp
  · by_cases hk : k < 10
    · have hall : ∀ j m : Fin 10, (1#10 <<< j.val).getLsbD m.val = decide (j.val = m.val) := by decide
      simpa using hall ⟨sh, hsh⟩ ⟨k, hk⟩
    · simp only [↓reduceIte, Bool.true_and, BitVec.getLsbD_shiftLeft, show ¬ k < 10 by omega,
        decide_false, Bool.false_and]
      exact (decide_eq_false (by omega)).symm

/-- True 10-bit 2-split seed of `x` for `sigmaDiff x = y ∧ x ⊆ mask24Low`. -/
def mask24LowSplit10Seed (x y : Word) : BitVec 10 :=
  let A := bigSigma0 x
  bit10 (A.getLsbD 0) 0 ||| bit10 (A.getLsbD 1) 1 |||
  bit10 (A.getLsbD 2) 2 ||| bit10 (A.getLsbD 3) 3 |||
  bit10 (A.getLsbD 21) 4 ||| bit10 (A.getLsbD 22) 5 |||
  bit10 (A.getLsbD 23) 6 ||| bit10 (A.getLsbD 24) 7 |||
  bit10 (A.getLsbD 25) 8 ||| bit10 (borSub A y 21) 9

private theorem mask24LowSplit10Seed_bits (x y : Word) :
    let s := mask24LowSplit10Seed x y
    let A := bigSigma0 x
    s.getLsbD 0 = A.getLsbD 0 ∧ s.getLsbD 1 = A.getLsbD 1 ∧
    s.getLsbD 2 = A.getLsbD 2 ∧ s.getLsbD 3 = A.getLsbD 3 ∧
    s.getLsbD 4 = A.getLsbD 21 ∧ s.getLsbD 5 = A.getLsbD 22 ∧
    s.getLsbD 6 = A.getLsbD 23 ∧ s.getLsbD 7 = A.getLsbD 24 ∧
    s.getLsbD 8 = A.getLsbD 25 ∧ s.getLsbD 9 = borSub A y 21 := by
  unfold mask24LowSplit10Seed
  have h0 := fun b k => bit10_getLsbD b 0 k (by decide)
  have h1 := fun b k => bit10_getLsbD b 1 k (by decide)
  have h2 := fun b k => bit10_getLsbD b 2 k (by decide)
  have h3 := fun b k => bit10_getLsbD b 3 k (by decide)
  have h4 := fun b k => bit10_getLsbD b 4 k (by decide)
  have h5 := fun b k => bit10_getLsbD b 5 k (by decide)
  have h6 := fun b k => bit10_getLsbD b 6 k (by decide)
  have h7 := fun b k => bit10_getLsbD b 7 k (by decide)
  have h8 := fun b k => bit10_getLsbD b 8 k (by decide)
  have h9 := fun b k => bit10_getLsbD b 9 k (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BitVec.getLsbD_or, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;>
    simp

private theorem partial9_getLsbD (w : Word) (k : Nat) (hk : k < 32)
    (hmem : k < 4 ∨ (21 ≤ k ∧ k ≤ 25)) :
    (bit32 (w.getLsbD 0) 0 ||| bit32 (w.getLsbD 1) 1 ||| bit32 (w.getLsbD 2) 2 ||| bit32 (w.getLsbD 3) 3 |||
     bit32 (w.getLsbD 21) 21 ||| bit32 (w.getLsbD 22) 22 ||| bit32 (w.getLsbD 23) 23 |||
     bit32 (w.getLsbD 24) 24 ||| bit32 (w.getLsbD 25) 25).getLsbD k = w.getLsbD k := by
  simp only [BitVec.getLsbD_or,
    bit32_getLsbD _ 0 k (by decide) hk, bit32_getLsbD _ 1 k (by decide) hk,
    bit32_getLsbD _ 2 k (by decide) hk, bit32_getLsbD _ 3 k (by decide) hk,
    bit32_getLsbD _ 21 k (by decide) hk, bit32_getLsbD _ 22 k (by decide) hk,
    bit32_getLsbD _ 23 k (by decide) hk, bit32_getLsbD _ 24 k (by decide) hk,
    bit32_getLsbD _ 25 k (by decide) hk]
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨
      k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem mask24LowSplit10Reconstruct_of_root (x y : Word)
    (hsd : sigmaDiff x = y) (hsub : x &&& ~~~mask24Low = 0#32) :
    mask24LowSplit10Reconstruct y (mask24LowSplit10Seed x y) = x := by
  let A := bigSigma0 x
  let B := bigSigma1 x
  have hB : B = A - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp hsd).trans (BitVec.add_comm _ _))).symm
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩ := mask24LowSplit10Seed_bits x y
  have hb0 : (A.getLsbD 0 ^^ y.getLsbD 0 ^^ false) = B.getLsbD 0 := by
    rw [← borSub_zero' A y]; exact bitFromA_eq hB 0 (by decide)
  have hbor1 : nextBor (A.getLsbD 0) (y.getLsbD 0) false = borSub A y 1 := by
    rw [← borSub_zero' A y]; exact (borSub_succ' A y 0 (by decide)).symm
  have hb1 : (A.getLsbD 1 ^^ y.getLsbD 1 ^^ borSub A y 1) = B.getLsbD 1 := bitFromA_eq hB 1 (by decide)
  have hbor2 : nextBor (A.getLsbD 1) (y.getLsbD 1) (borSub A y 1) = borSub A y 2 := (borSub_succ' A y 1 (by decide)).symm
  have hb2 : (A.getLsbD 2 ^^ y.getLsbD 2 ^^ borSub A y 2) = B.getLsbD 2 := bitFromA_eq hB 2 (by decide)
  have hbor3 : nextBor (A.getLsbD 2) (y.getLsbD 2) (borSub A y 2) = borSub A y 3 := (borSub_succ' A y 2 (by decide)).symm
  have hb3 : (A.getLsbD 3 ^^ y.getLsbD 3 ^^ borSub A y 3) = B.getLsbD 3 := bitFromA_eq hB 3 (by decide)
  have hbor4 : nextBor (A.getLsbD 3) (y.getLsbD 3) (borSub A y 3) = borSub A y 4 := (borSub_succ' A y 3 (by decide)).symm
  have hb21 : (A.getLsbD 21 ^^ y.getLsbD 21 ^^ borSub A y 21) = B.getLsbD 21 := bitFromA_eq hB 21 (by decide)
  have hbor22 : nextBor (A.getLsbD 21) (y.getLsbD 21) (borSub A y 21) = borSub A y 22 := (borSub_succ' A y 21 (by decide)).symm
  have hb22 : (A.getLsbD 22 ^^ y.getLsbD 22 ^^ borSub A y 22) = B.getLsbD 22 := bitFromA_eq hB 22 (by decide)
  have hbor23 : nextBor (A.getLsbD 22) (y.getLsbD 22) (borSub A y 22) = borSub A y 23 := (borSub_succ' A y 22 (by decide)).symm
  have hb23 : (A.getLsbD 23 ^^ y.getLsbD 23 ^^ borSub A y 23) = B.getLsbD 23 := bitFromA_eq hB 23 (by decide)
  have hbor24 : nextBor (A.getLsbD 23) (y.getLsbD 23) (borSub A y 23) = borSub A y 24 := (borSub_succ' A y 23 (by decide)).symm
  have hb24 : (A.getLsbD 24 ^^ y.getLsbD 24 ^^ borSub A y 24) = B.getLsbD 24 := bitFromA_eq hB 24 (by decide)
  have hbor25 : nextBor (A.getLsbD 24) (y.getLsbD 24) (borSub A y 24) = borSub A y 25 := (borSub_succ' A y 24 (by decide)).symm
  have hb25 : (A.getLsbD 25 ^^ y.getLsbD 25 ^^ borSub A y 25) = B.getLsbD 25 := bitFromA_eq hB 25 (by decide)
  have hbor26 : nextBor (A.getLsbD 25) (y.getLsbD 25) (borSub A y 25) = borSub A y 26 := (borSub_succ' A y 25 (by decide)).symm
  let A0 : Word :=
    bit32 (A.getLsbD 0) 0 ||| bit32 (A.getLsbD 1) 1 ||| bit32 (A.getLsbD 2) 2 ||| bit32 (A.getLsbD 3) 3 |||
    bit32 (A.getLsbD 21) 21 ||| bit32 (A.getLsbD 22) 22 ||| bit32 (A.getLsbD 23) 23 |||
    bit32 (A.getLsbD 24) 24 ||| bit32 (A.getLsbD 25) 25
  let B0 : Word :=
    bit32 (B.getLsbD 0) 0 ||| bit32 (B.getLsbD 1) 1 ||| bit32 (B.getLsbD 2) 2 ||| bit32 (B.getLsbD 3) 3 |||
    bit32 (B.getLsbD 21) 21 ||| bit32 (B.getLsbD 22) 22 ||| bit32 (B.getLsbD 23) 23 |||
    bit32 (B.getLsbD 24) 24 ||| bit32 (B.getLsbD 25) 25
  have hA0_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → j.val < 4 ∨ (21 ≤ j.val ∧ j.val ≤ 25)) :
      A0 &&& m = A &&& m :=
    and_mask_congr' (fun i hi hmi => partial9_getLsbD A i hi (hm ⟨i, hi⟩ hmi))
  have hB0_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → j.val < 4 ∨ (21 ≤ j.val ∧ j.val ≤ 25)) :
      B0 &&& m = B &&& m :=
    and_mask_congr' (fun i hi hmi => partial9_getLsbD B i hi (hm ⟨i, hi⟩ hmi))
  have hpar9_false (w : Word) (k : Nat) (hk : k < 32)
      (hnot : ¬ (k < 4 ∨ (21 ≤ k ∧ k ≤ 25))) :
      (bit32 (w.getLsbD 0) 0 ||| bit32 (w.getLsbD 1) 1 ||| bit32 (w.getLsbD 2) 2 ||| bit32 (w.getLsbD 3) 3 |||
       bit32 (w.getLsbD 21) 21 ||| bit32 (w.getLsbD 22) 22 ||| bit32 (w.getLsbD 23) 23 |||
       bit32 (w.getLsbD 24) 24 ||| bit32 (w.getLsbD 25) 25).getLsbD k = false := by
    simp only [BitVec.getLsbD_or,
      bit32_getLsbD _ 0 k (by decide) hk, bit32_getLsbD _ 1 k (by decide) hk,
      bit32_getLsbD _ 2 k (by decide) hk, bit32_getLsbD _ 3 k (by decide) hk,
      bit32_getLsbD _ 21 k (by decide) hk, bit32_getLsbD _ 22 k (by decide) hk,
      bit32_getLsbD _ 23 k (by decide) hk, bit32_getLsbD _ 24 k (by decide) hk,
      bit32_getLsbD _ 25 k (by decide) hk]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      show k ≠ 21 by omega, show k ≠ 22 by omega, show k ≠ 23 by omega, show k ≠ 24 by omega,
      show k ≠ 25 by omega]
  have ha4_par : (wordParity (A0 &&& 0x0120000a#32) ^^ wordParity (B0 &&& 0x01800001#32)) = A.getLsbD 4 := by
    rw [hA0_m 0x0120000a#32 (by decide), hB0_m 0x01800001#32 (by decide)]
    exact (word_parity_bit_eq mask24Low 0x0120000a#32 0x01800001#32 x true 4 (by decide) (by decide) hsub (by decide)).symm
  have hb4 : (A.getLsbD 4 ^^ y.getLsbD 4 ^^ borSub A y 4) = B.getLsbD 4 := bitFromA_eq hB 4 (by decide)
  have hbor5 : nextBor (A.getLsbD 4) (y.getLsbD 4) (borSub A y 4) = borSub A y 5 := (borSub_succ' A y 4 (by decide)).symm
  have ha5_par : (wordParity (A0 &&& 0x0360000e#32) ^^ wordParity (B0 &&& 0x02800003#32)) = A.getLsbD 5 := by
    rw [hA0_m 0x0360000e#32 (by decide), hB0_m 0x02800003#32 (by decide)]
    exact (word_parity_bit_eq mask24Low 0x0360000e#32 0x02800003#32 x true 5 (by decide) (by decide) hsub (by decide)).symm
  have hb5 : (A.getLsbD 5 ^^ y.getLsbD 5 ^^ borSub A y 5) = B.getLsbD 5 := bitFromA_eq hB 5 (by decide)
  have hbor6 : nextBor (A.getLsbD 5) (y.getLsbD 5) (borSub A y 5) = borSub A y 6 := (borSub_succ' A y 5 (by decide)).symm
  have hb6_par : (wordParity (A0 &&& 0x00400000#32) ^^ wordParity (B0 &&& 0x01000000#32)) = B.getLsbD 6 := by
    rw [hA0_m 0x00400000#32 (by decide), hB0_m 0x01000000#32 (by decide)]
    exact (word_parity_bit_eq mask24Low 0x00400000#32 0x01000000#32 x false 6 (by decide) (by decide) hsub (by decide)).symm
  have ha6 : (B.getLsbD 6 ^^ y.getLsbD 6 ^^ borSub A y 6) = A.getLsbD 6 := bitFromB_eq hB 6 (by decide)
  have hbor7 : nextBor (A.getLsbD 6) (y.getLsbD 6) (borSub A y 6) = borSub A y 7 := (borSub_succ' A y 6 (by decide)).symm
  have hB2_m : (B0 ||| bit32 (B.getLsbD 5) 5) &&& 0x00800022#32 = B &&& 0x00800022#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hc : i = 1 ∨ i = 5 ∨ i = 23 := by
      have hall : ∀ j : Fin 32, (0x00800022#32 : Word).getLsbD j.val = true → j.val = 1 ∨ j.val = 5 ∨ j.val = 23 := by decide
      exact hall ⟨i, hi⟩ hmi
    rcases hc with rfl | rfl | rfl
    · rw [BitVec.getLsbD_or, partial9_getLsbD B 1 (by decide) (by omega),
        bit32_getLsbD _ 5 1 (by decide) (by decide)]; simp
    · rw [BitVec.getLsbD_or, hpar9_false B 5 (by decide) (by omega),
        bit32_getLsbD _ 5 5 (by decide) (by decide)]; simp
    · rw [BitVec.getLsbD_or, partial9_getLsbD B 23 (by decide) (by omega),
        bit32_getLsbD _ 5 23 (by decide) (by decide)]; simp
  have ha26_par : (wordParity (A0 &&& 0x0160000a#32) ^^
      wordParity ((B0 ||| bit32 (B.getLsbD 5) 5) &&& 0x00800022#32)) = A.getLsbD 26 := by
    rw [hA0_m 0x0160000a#32 (by decide), hB2_m]
    exact (word_parity_bit_eq mask24Low 0x0160000a#32 0x00800022#32 x true 26 (by decide) (by decide) hsub (by decide)).symm
  have hb26 : (A.getLsbD 26 ^^ y.getLsbD 26 ^^ borSub A y 26) = B.getLsbD 26 := bitFromA_eq hB 26 (by decide)
  have hA3_m : (A0 ||| bit32 (A.getLsbD 6) 6) &&& 0x0200004c#32 = A &&& 0x0200004c#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hc : i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 25 := by
      have hall : ∀ j : Fin 32, (0x0200004c#32 : Word).getLsbD j.val = true → j.val = 2 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 25 := by decide
      exact hall ⟨i, hi⟩ hmi
    rcases hc with rfl | rfl | rfl | rfl
    · rw [BitVec.getLsbD_or, partial9_getLsbD A 2 (by decide) (by omega),
        bit32_getLsbD _ 6 2 (by decide) (by decide)]; simp
    · rw [BitVec.getLsbD_or, partial9_getLsbD A 3 (by decide) (by omega),
        bit32_getLsbD _ 6 3 (by decide) (by decide)]; simp
    · rw [BitVec.getLsbD_or, hpar9_false A 6 (by decide) (by omega),
        bit32_getLsbD _ 6 6 (by decide) (by decide)]; simp
    · rw [BitVec.getLsbD_or, partial9_getLsbD A 25 (by decide) (by omega),
        bit32_getLsbD _ 6 25 (by decide) (by decide)]; simp
  have hB4_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true →
      j.val < 4 ∨ j.val = 5 ∨ (21 ≤ j.val ∧ j.val ≤ 26)) :
      ((B0 ||| bit32 (B.getLsbD 5) 5) ||| bit32 (B.getLsbD 26) 26) &&& m = B &&& m := by
    apply and_mask_congr'; intro i hi hmi
    have hc : i < 4 ∨ i = 5 ∨ (21 ≤ i ∧ i ≤ 26) := hm ⟨i, hi⟩ hmi
    rcases hc with h4 | rfl | h21
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, partial9_getLsbD B i hi (by omega),
        bit32_getLsbD _ 5 i (by decide) hi, bit32_getLsbD _ 26 i (by decide) hi]
      simp [show i ≠ 5 by omega, show i ≠ 26 by omega]
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hpar9_false B 5 (by decide) (by omega),
        bit32_getLsbD _ 5 5 (by decide) (by decide), bit32_getLsbD _ 26 5 (by decide) (by decide)]
      simp
    · by_cases h26 : i = 26
      · subst h26
        rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hpar9_false B 26 (by decide) (by omega),
          bit32_getLsbD _ 5 26 (by decide) (by decide), bit32_getLsbD _ 26 26 (by decide) (by decide)]
        simp
      · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, partial9_getLsbD B i hi (by omega),
          bit32_getLsbD _ 5 i (by decide) hi, bit32_getLsbD _ 26 i (by decide) hi]
        simp [show i ≠ 5 by omega, h26]
  have hb7_par : (wordParity ((A0 ||| bit32 (A.getLsbD 6) 6) &&& 0x0200004c#32) ^^
      wordParity (((B0 ||| bit32 (B.getLsbD 5) 5) ||| bit32 (B.getLsbD 26) 26) &&& 0x06000025#32)) =
      B.getLsbD 7 := by
    rw [hA3_m, hB4_m 0x06000025#32 (by decide)]
    exact (word_parity_bit_eq mask24Low 0x0200004c#32 0x06000025#32 x false 7 (by decide) (by decide) hsub (by decide)).symm
  have ha7 : (B.getLsbD 7 ^^ y.getLsbD 7 ^^ borSub A y 7) = A.getLsbD 7 := bitFromB_eq hB 7 (by decide)
  have hbor8 : nextBor (A.getLsbD 7) (y.getLsbD 7) (borSub A y 7) = borSub A y 8 := (borSub_succ' A y 7 (by decide)).symm
  have hb8_par : (wordParity (A0 &&& 0x02000008#32) ^^
      wordParity (((B0 ||| bit32 (B.getLsbD 5) 5) ||| bit32 (B.getLsbD 26) 26) &&& 0x04600021#32)) =
      B.getLsbD 8 := by
    rw [hA0_m 0x02000008#32 (by decide), hB4_m 0x04600021#32 (by decide)]
    exact (word_parity_bit_eq mask24Low 0x02000008#32 0x04600021#32 x false 8 (by decide) (by decide) hsub (by decide)).symm
  have ha8 : (B.getLsbD 8 ^^ y.getLsbD 8 ^^ borSub A y 8) = A.getLsbD 8 := bitFromB_eq hB 8 (by decide)
  have hA0_lo : A0 &&& 0x0000000f#32 = A &&& 0x0000000f#32 := hA0_m 0x0000000f#32 (by decide)
  have hB0_lo : B0 &&& 0x0000000f#32 = B &&& 0x0000000f#32 := hB0_m 0x0000000f#32 (by decide)
  have hA0_hi : (A0 >>> 21) &&& 0x0000001f#32 = (A >>> 21) &&& 0x0000001f#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hi5 : i < 5 := by
      have hall : ∀ j : Fin 32, (0x0000001f#32 : Word).getLsbD j.val = true → j.val < 5 := by decide
      exact hall ⟨i, hi⟩ hmi
    simp only [BitVec.getLsbD_ushiftRight]
    exact partial9_getLsbD A (21 + i) (by omega) (by omega)
  have hB0_hi : (B0 >>> 21) &&& 0x0000001f#32 = (B >>> 21) &&& 0x0000001f#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hi5 : i < 5 := by
      have hall : ∀ j : Fin 32, (0x0000001f#32 : Word).getLsbD j.val = true → j.val < 5 := by decide
      exact hall ⟨i, hi⟩ hmi
    simp only [BitVec.getLsbD_ushiftRight]
    exact partial9_getLsbD B (21 + i) (by omega) (by omega)
  unfold mask24LowSplit10Reconstruct
  dsimp only
  have hs0' : (mask24LowSplit10Seed x y).getLsbD 0 = A.getLsbD 0 := hs0
  have hs1' : (mask24LowSplit10Seed x y).getLsbD 1 = A.getLsbD 1 := hs1
  have hs2' : (mask24LowSplit10Seed x y).getLsbD 2 = A.getLsbD 2 := hs2
  have hs3' : (mask24LowSplit10Seed x y).getLsbD 3 = A.getLsbD 3 := hs3
  have hs4' : (mask24LowSplit10Seed x y).getLsbD 4 = A.getLsbD 21 := hs4
  have hs5' : (mask24LowSplit10Seed x y).getLsbD 5 = A.getLsbD 22 := hs5
  have hs6' : (mask24LowSplit10Seed x y).getLsbD 6 = A.getLsbD 23 := hs6
  have hs7' : (mask24LowSplit10Seed x y).getLsbD 7 = A.getLsbD 24 := hs7
  have hs8' : (mask24LowSplit10Seed x y).getLsbD 8 = A.getLsbD 25 := hs8
  have hs9' : (mask24LowSplit10Seed x y).getLsbD 9 = borSub A y 21 := hs9
  rw [hs0', hs1', hs2', hs3', hs4', hs5', hs6', hs7', hs8', hs9',
    hb0, hbor1, hb1, hbor2, hb2, hbor3, hb3, hbor4,
    hb21, hbor22, hb22, hbor23, hb23, hbor24, hb24, hbor25, hb25, hbor26]
  change mask24Split10Inv _ = x
  rw [ha4_par, hb4, hbor5, ha5_par, hb5, hbor6, hb6_par, ha6, hbor7,
    ha26_par, hb26, hb7_par, ha7, hbor8, hb8_par, ha8, hA0_lo, hB0_lo, hA0_hi, hB0_hi]
  exact mask24Split10Inv_left x hsub

/-- **Executable `2^{10} = 1,024` 2-Split Masked `sigmaDiff` Solver for `mask24Low = 0x00ffffff#32`**
(`8×` smaller than `mask24LowRoots`'s `8,192`, `256×` smaller than `R20SigmaSolver.roots`'s `262,144`!). -/
def mask24LowSplit10Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 10)).map (fun i => mask24LowSplit10Reconstruct y (BitVec.ofFin i))).filter
    (fun x => (sigmaDiff x == y) && ((x &&& ~~~mask24Low) == 0#32))

theorem mem_mask24LowSplit10Roots_iff (x y : Word) :
    x ∈ mask24LowSplit10Roots y ↔ sigmaDiff x = y ∧ x &&& ~~~mask24Low = 0#32 := by
  simp only [mask24LowSplit10Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun h => h.2, fun ⟨hsd, hsub⟩ => ⟨⟨(mask24LowSplit10Seed x y).toFin, ?_⟩, hsd, hsub⟩⟩
  rw [BitVec.ofFin_toFin]
  exact mask24LowSplit10Reconstruct_of_root x y hsd hsub

theorem mask24LowSplit10Roots_length_le (y : Word) : (mask24LowSplit10Roots y).length ≤ 1024 := by
  have h1 := List.length_filter_le (fun x => (sigmaDiff x == y) && ((x &&& ~~~mask24Low) == 0#32))
    ((List.finRange (2 ^ 10)).map (fun i => mask24LowSplit10Reconstruct y (BitVec.ofFin i)))
  simpa only [mask24LowSplit10Roots, List.length_map, List.length_finRange] using h1

/-- **Round-19 `TriFold19(c = 0, a6 ⊆ a4)` Hook for `a4 ⊆ 0x00ffffff#32` (`≤ 1,024` Evaluations!)**. -/
def trifold19C0Mask24LowSplit10Roots (p : TriFold19) (a2 a4 : Word) : List Word :=
  (mask24LowSplit10Roots (p.Y17 a2 0#32)).filter (fun x => (x &&& ~~~a4) == 0#32)

theorem mem_trifold19C0Mask24LowSplit10Roots_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) (ha4 : a4 &&& ~~~mask24Low = 0#32) :
    a6 ∈ trifold19C0Mask24LowSplit10Roots p a2 a4 ↔
      a6 &&& ~~~a4 = 0#32 ∧ p.localRes a2 a4 a6 17 = 0#32 := by
  have htrans : a6 &&& ~~~a4 = 0#32 → a6 &&& ~~~mask24Low = 0#32 := fun hsub => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun w : Word => w.getLsbD i) hsub
    have h2 := congrArg (fun w : Word => w.getLsbD i) ha4
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h1 h2 ⊢
    cases h6 : a6.getLsbD i <;> cases h4 : a4.getLsbD i <;> cases hm : mask24Low.getLsbD i <;> simp_all
  simp only [trifold19C0Mask24LowSplit10Roots, List.mem_filter, mem_mask24LowSplit10Roots_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨hsd, _⟩, hsub⟩
    refine ⟨hsub, ?_⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4]
    exact hsd
  · rintro ⟨hsub, h17⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4] at h17
    exact ⟨⟨h17, htrans hsub⟩, hsub⟩

theorem trifold19C0Mask24LowSplit10Roots_length_le (p : TriFold19) (a2 a4 : Word) :
    (trifold19C0Mask24LowSplit10Roots p a2 a4).length ≤ 1024 :=
  Nat.le_trans (List.length_filter_le _ _) (mask24LowSplit10Roots_length_le _)

/-! ### Part 3C: BREAKTHROUGH — `2^8 = 256` 1-Split Masked `sigmaDiff` Solver for `mask20Low`
    (`1,024×` Tighter than `R20SigmaSolver.roots`'s `262,144`!) -/

/-- Concrete 20-bit mask `0x000fffff#32` (`w = 20`, low 20 bits active). -/
def mask20Low : Word := 0x000fffff#32

/-- Exact 20-bit linear projection for `mask20Low = 0x000fffff#32`:
packs `A[16..22]` (0..6), `B[16..22]` (7..13), and `(B[0], B[1], A[2], A[3], A[4], B[5])` (14..19). -/
def mask20Split8Proj (a b : Word) : Word :=
  ((a >>> 16) &&& 0x0000007f#32) ^^^
  (((b >>> 16) &&& 0x0000007f#32) <<< 7) ^^^
  bit32 (b.getLsbD 0) 14 ^^^ bit32 (b.getLsbD 1) 15 ^^^
  bit32 (a.getLsbD 2) 16 ^^^ bit32 (a.getLsbD 3) 17 ^^^
  bit32 (a.getLsbD 4) 18 ^^^ bit32 (b.getLsbD 5) 19

/-- Exact 20-column `GF(2)` inverse matrix for `mask20Split8Proj` on `V_{0x000fffff}`. -/
def mask20Split8InvCols : Vector Word 32 :=
  #v[0x00040000#32, 0x00080000#32, 0x00000100#32, 0x00004001#32,
     0x00008012#32, 0x00000004#32, 0x00000008#32, 0x00004201#32,
     0x00008412#32, 0x00070864#32, 0x00081088#32, 0x00002000#32,
     0x00004000#32, 0x00008010#32, 0x00060040#32, 0x00080080#32,
     0x00000010#32, 0x00000020#32, 0x00020000#32, 0x00010020#32,
     0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
     0#32, 0#32, 0#32, 0#32]

def mask20Split8Inv (v : Word) : Word := gf2Apply mask20Split8InvCols v

private theorem mask20Split8Proj_xor (a1 a2 b1 b2 : Word) :
    mask20Split8Proj (a1 ^^^ a2) (b1 ^^^ b2) =
      mask20Split8Proj a1 b1 ^^^ mask20Split8Proj a2 b2 := by
  have hushr (x y : Word) (n : Nat) : (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  have hshl (x y : Word) (n : Nat) : (x ^^^ y) <<< n = (x <<< n) ^^^ (y <<< n) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h : i < n <;> simp [h]
  unfold mask20Split8Proj
  simp only [xor_and_dist', hushr, hshl, BitVec.getLsbD_xor, bit32_xor]
  ac_rfl

/-- Exact `GF(2)` inversion of `mask20Split8Proj` on ALL `2^{20}` words `x ⊆ 0x000fffff#32`. -/
theorem mask20Split8Inv_left (x : Word) (hsub : x &&& ~~~mask20Low = 0#32) :
    mask20Split8Inv (mask20Split8Proj (bigSigma0 x) (bigSigma1 x)) = x := by
  have heq : mask20Split8Inv
      (mask20Split8Proj (bigSigma0 (x &&& mask20Low)) (bigSigma1 (x &&& mask20Low))) =
      x &&& mask20Low := by
    apply gf2_linear_ext_basis
      (f := fun z => mask20Split8Inv
        (mask20Split8Proj (bigSigma0 (z &&& mask20Low)) (bigSigma1 (z &&& mask20Low))))
      (g := fun z => z &&& mask20Low)
    · intro u v
      simp only [xor_and_dist', bigSigma0_xor, bigSigma1_xor, mask20Split8Proj_xor,
        mask20Split8Inv, gf2Apply_xor]
    · intro u v; exact xor_and_dist' u v mask20Low
    · decide
  have hx : x &&& mask20Low = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD i) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h0 ⊢
    cases hxi : x.getLsbD i <;> cases hmi : mask20Low.getLsbD i <;> simp_all
  simpa only [hx] using heq

/-- **8-Bit (`2^8 = 256`) 1-Split Masked Reconstructor for `sigmaDiff x = y ∧ x ⊆ 0x000fffff#32`**:
Input `seed : BitVec 8` encodes `(A[16..22] : 7b, c16 : 1b)`.
Deterministically unzips bits `0..5` from `bor0 = false` via ultra-sparse 2-bit/3-bit parities
and inverts `mask20Split8Proj`! -/
def mask20LowSplit8Reconstruct (y : Word) (seed : BitVec 8) : Word :=
  let a16 := seed.getLsbD 0; let a17 := seed.getLsbD 1; let a18 := seed.getLsbD 2
  let a19 := seed.getLsbD 3; let a20 := seed.getLsbD 4; let a21 := seed.getLsbD 5
  let a22 := seed.getLsbD 6; let c16 := seed.getLsbD 7
  let b16 := a16 ^^ y.getLsbD 16 ^^ c16;   let bor17 := nextBor a16 (y.getLsbD 16) c16
  let b17 := a17 ^^ y.getLsbD 17 ^^ bor17; let bor18 := nextBor a17 (y.getLsbD 17) bor17
  let b18 := a18 ^^ y.getLsbD 18 ^^ bor18; let bor19 := nextBor a18 (y.getLsbD 18) bor18
  let b19 := a19 ^^ y.getLsbD 19 ^^ bor19; let bor20 := nextBor a19 (y.getLsbD 19) bor19
  let b20 := a20 ^^ y.getLsbD 20 ^^ bor20; let bor21 := nextBor a20 (y.getLsbD 20) bor20
  let b21 := a21 ^^ y.getLsbD 21 ^^ bor21; let bor22 := nextBor a21 (y.getLsbD 21) bor21
  let b22 := a22 ^^ y.getLsbD 22 ^^ bor22
  let A0 : Word :=
    bit32 a16 16 ||| bit32 a17 17 ||| bit32 a18 18 ||| bit32 a19 19 |||
    bit32 a20 20 ||| bit32 a21 21 ||| bit32 a22 22
  let B0 : Word :=
    bit32 b16 16 ||| bit32 b17 17 ||| bit32 b18 18 ||| bit32 b19 19 |||
    bit32 b20 20 ||| bit32 b21 21 ||| bit32 b22 22
  let a0 := wordParity (A0 &&& 0x00200000#32) ^^ wordParity (B0 &&& 0x00140000#32)
  let b0 := a0 ^^ y.getLsbD 0 ^^ false; let bor1 := nextBor a0 (y.getLsbD 0) false
  let a1 := wordParity (A0 &&& 0x00480000#32) ^^ wordParity (B0 &&& 0x00290000#32)
  let b1 := a1 ^^ y.getLsbD 1 ^^ bor1; let bor2 := nextBor a1 (y.getLsbD 1) bor1
  let b2 := wordParity (A0 &&& 0x00040000#32) ^^ wordParity (B0 &&& 0x00100000#32)
  let a2 := b2 ^^ y.getLsbD 2 ^^ bor2; let bor3 := nextBor a2 (y.getLsbD 2) bor2
  let b3 := wordParity (A0 &&& 0x00080000#32) ^^ wordParity (B0 &&& 0x00200000#32)
  let a3 := b3 ^^ y.getLsbD 3 ^^ bor3; let bor4 := nextBor a3 (y.getLsbD 3) bor3
  let b4 := wordParity (A0 &&& 0x00100000#32) ^^ wordParity (B0 &&& 0x00400000#32)
  let a4 := b4 ^^ y.getLsbD 4 ^^ bor4; let bor5 := nextBor a4 (y.getLsbD 4) bor4
  let B2 : Word := B0 ||| bit32 b0 0 ||| bit32 b1 1
  let a5 := wordParity (A0 &&& 0x00010000#32) ^^ wordParity (B2 &&& 0x000c0003#32)
  let b5 := a5 ^^ y.getLsbD 5 ^^ bor5
  let proj : Word :=
    ((A0 >>> 16) &&& 0x0000007f#32) ^^^
    (((B0 >>> 16) &&& 0x0000007f#32) <<< 7) ^^^
    bit32 b0 14 ^^^ bit32 b1 15 ^^^ bit32 a2 16 ^^^ bit32 a3 17 ^^^ bit32 a4 18 ^^^ bit32 b5 19
  mask20Split8Inv proj

private def bit8 (b : Bool) (sh : Nat) : BitVec 8 :=
  if b then 1#8 <<< sh else 0#8

private theorem bit8_getLsbD (b : Bool) (sh k : Nat) (hsh : sh < 8) :
    (bit8 b sh).getLsbD k = (b && decide (sh = k)) := by
  unfold bit8
  cases b
  · simp
  · by_cases hk : k < 8
    · have hall : ∀ j m : Fin 8, (1#8 <<< j.val).getLsbD m.val = decide (j.val = m.val) := by decide
      simpa using hall ⟨sh, hsh⟩ ⟨k, hk⟩
    · simp only [↓reduceIte, Bool.true_and, BitVec.getLsbD_shiftLeft, show ¬ k < 8 by omega,
        decide_false, Bool.false_and]
      exact (decide_eq_false (by omega)).symm

/-- True 8-bit 1-split seed of `x` for `sigmaDiff x = y ∧ x ⊆ mask20Low`. -/
def mask20LowSplit8Seed (x y : Word) : BitVec 8 :=
  let A := bigSigma0 x
  bit8 (A.getLsbD 16) 0 ||| bit8 (A.getLsbD 17) 1 ||| bit8 (A.getLsbD 18) 2 |||
  bit8 (A.getLsbD 19) 3 ||| bit8 (A.getLsbD 20) 4 ||| bit8 (A.getLsbD 21) 5 |||
  bit8 (A.getLsbD 22) 6 ||| bit8 (borSub A y 16) 7

private theorem mask20LowSplit8Seed_bits (x y : Word) :
    let s := mask20LowSplit8Seed x y
    let A := bigSigma0 x
    s.getLsbD 0 = A.getLsbD 16 ∧ s.getLsbD 1 = A.getLsbD 17 ∧
    s.getLsbD 2 = A.getLsbD 18 ∧ s.getLsbD 3 = A.getLsbD 19 ∧
    s.getLsbD 4 = A.getLsbD 20 ∧ s.getLsbD 5 = A.getLsbD 21 ∧
    s.getLsbD 6 = A.getLsbD 22 ∧ s.getLsbD 7 = borSub A y 16 := by
  unfold mask20LowSplit8Seed
  have h0 := fun b k => bit8_getLsbD b 0 k (by decide)
  have h1 := fun b k => bit8_getLsbD b 1 k (by decide)
  have h2 := fun b k => bit8_getLsbD b 2 k (by decide)
  have h3 := fun b k => bit8_getLsbD b 3 k (by decide)
  have h4 := fun b k => bit8_getLsbD b 4 k (by decide)
  have h5 := fun b k => bit8_getLsbD b 5 k (by decide)
  have h6 := fun b k => bit8_getLsbD b 6 k (by decide)
  have h7 := fun b k => bit8_getLsbD b 7 k (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BitVec.getLsbD_or, h0, h1, h2, h3, h4, h5, h6, h7] <;>
    simp

private theorem partial7_getLsbD (w : Word) (k : Nat) (hk : k < 32)
    (hmem : 16 ≤ k ∧ k ≤ 22) :
    (bit32 (w.getLsbD 16) 16 ||| bit32 (w.getLsbD 17) 17 ||| bit32 (w.getLsbD 18) 18 |||
     bit32 (w.getLsbD 19) 19 ||| bit32 (w.getLsbD 20) 20 ||| bit32 (w.getLsbD 21) 21 |||
     bit32 (w.getLsbD 22) 22).getLsbD k = w.getLsbD k := by
  simp only [BitVec.getLsbD_or,
    bit32_getLsbD _ 16 k (by decide) hk, bit32_getLsbD _ 17 k (by decide) hk,
    bit32_getLsbD _ 18 k (by decide) hk, bit32_getLsbD _ 19 k (by decide) hk,
    bit32_getLsbD _ 20 k (by decide) hk, bit32_getLsbD _ 21 k (by decide) hk,
    bit32_getLsbD _ 22 k (by decide) hk]
  have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem mask20LowSplit8Reconstruct_of_root (x y : Word)
    (hsd : sigmaDiff x = y) (hsub : x &&& ~~~mask20Low = 0#32) :
    mask20LowSplit8Reconstruct y (mask20LowSplit8Seed x y) = x := by
  let A := bigSigma0 x
  let B := bigSigma1 x
  have hB : B = A - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp hsd).trans (BitVec.add_comm _ _))).symm
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := mask20LowSplit8Seed_bits x y
  have hb16 : (A.getLsbD 16 ^^ y.getLsbD 16 ^^ borSub A y 16) = B.getLsbD 16 := bitFromA_eq hB 16 (by decide)
  have hbor17 : nextBor (A.getLsbD 16) (y.getLsbD 16) (borSub A y 16) = borSub A y 17 := (borSub_succ' A y 16 (by decide)).symm
  have hb17 : (A.getLsbD 17 ^^ y.getLsbD 17 ^^ borSub A y 17) = B.getLsbD 17 := bitFromA_eq hB 17 (by decide)
  have hbor18 : nextBor (A.getLsbD 17) (y.getLsbD 17) (borSub A y 17) = borSub A y 18 := (borSub_succ' A y 17 (by decide)).symm
  have hb18 : (A.getLsbD 18 ^^ y.getLsbD 18 ^^ borSub A y 18) = B.getLsbD 18 := bitFromA_eq hB 18 (by decide)
  have hbor19 : nextBor (A.getLsbD 18) (y.getLsbD 18) (borSub A y 18) = borSub A y 19 := (borSub_succ' A y 18 (by decide)).symm
  have hb19 : (A.getLsbD 19 ^^ y.getLsbD 19 ^^ borSub A y 19) = B.getLsbD 19 := bitFromA_eq hB 19 (by decide)
  have hbor20 : nextBor (A.getLsbD 19) (y.getLsbD 19) (borSub A y 19) = borSub A y 20 := (borSub_succ' A y 19 (by decide)).symm
  have hb20 : (A.getLsbD 20 ^^ y.getLsbD 20 ^^ borSub A y 20) = B.getLsbD 20 := bitFromA_eq hB 20 (by decide)
  have hbor21 : nextBor (A.getLsbD 20) (y.getLsbD 20) (borSub A y 20) = borSub A y 21 := (borSub_succ' A y 20 (by decide)).symm
  have hb21 : (A.getLsbD 21 ^^ y.getLsbD 21 ^^ borSub A y 21) = B.getLsbD 21 := bitFromA_eq hB 21 (by decide)
  have hbor22 : nextBor (A.getLsbD 21) (y.getLsbD 21) (borSub A y 21) = borSub A y 22 := (borSub_succ' A y 21 (by decide)).symm
  have hb22 : (A.getLsbD 22 ^^ y.getLsbD 22 ^^ borSub A y 22) = B.getLsbD 22 := bitFromA_eq hB 22 (by decide)
  let A0 : Word :=
    bit32 (A.getLsbD 16) 16 ||| bit32 (A.getLsbD 17) 17 ||| bit32 (A.getLsbD 18) 18 |||
    bit32 (A.getLsbD 19) 19 ||| bit32 (A.getLsbD 20) 20 ||| bit32 (A.getLsbD 21) 21 |||
    bit32 (A.getLsbD 22) 22
  let B0 : Word :=
    bit32 (B.getLsbD 16) 16 ||| bit32 (B.getLsbD 17) 17 ||| bit32 (B.getLsbD 18) 18 |||
    bit32 (B.getLsbD 19) 19 ||| bit32 (B.getLsbD 20) 20 ||| bit32 (B.getLsbD 21) 21 |||
    bit32 (B.getLsbD 22) 22
  have hA0_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → 16 ≤ j.val ∧ j.val ≤ 22) :
      A0 &&& m = A &&& m :=
    and_mask_congr' (fun i hi hmi => partial7_getLsbD A i hi (hm ⟨i, hi⟩ hmi))
  have hB0_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → 16 ≤ j.val ∧ j.val ≤ 22) :
      B0 &&& m = B &&& m :=
    and_mask_congr' (fun i hi hmi => partial7_getLsbD B i hi (hm ⟨i, hi⟩ hmi))
  have hpar7_false (w : Word) (k : Nat) (hk : k < 32)
      (hnot : ¬ (16 ≤ k ∧ k ≤ 22)) :
      (bit32 (w.getLsbD 16) 16 ||| bit32 (w.getLsbD 17) 17 ||| bit32 (w.getLsbD 18) 18 |||
       bit32 (w.getLsbD 19) 19 ||| bit32 (w.getLsbD 20) 20 ||| bit32 (w.getLsbD 21) 21 |||
       bit32 (w.getLsbD 22) 22).getLsbD k = false := by
    simp only [BitVec.getLsbD_or,
      bit32_getLsbD _ 16 k (by decide) hk, bit32_getLsbD _ 17 k (by decide) hk,
      bit32_getLsbD _ 18 k (by decide) hk, bit32_getLsbD _ 19 k (by decide) hk,
      bit32_getLsbD _ 20 k (by decide) hk, bit32_getLsbD _ 21 k (by decide) hk,
      bit32_getLsbD _ 22 k (by decide) hk]
    simp [show k ≠ 16 by omega, show k ≠ 17 by omega, show k ≠ 18 by omega, show k ≠ 19 by omega,
      show k ≠ 20 by omega, show k ≠ 21 by omega, show k ≠ 22 by omega]
  have ha0_par : (wordParity (A0 &&& 0x00200000#32) ^^ wordParity (B0 &&& 0x00140000#32)) = A.getLsbD 0 := by
    rw [hA0_m 0x00200000#32 (by decide), hB0_m 0x00140000#32 (by decide)]
    exact (word_parity_bit_eq mask20Low 0x00200000#32 0x00140000#32 x true 0 (by decide) (by decide) hsub (by decide)).symm
  have hb0 : (A.getLsbD 0 ^^ y.getLsbD 0 ^^ false) = B.getLsbD 0 := by
    rw [← borSub_zero' A y]; exact bitFromA_eq hB 0 (by decide)
  have hbor1 : nextBor (A.getLsbD 0) (y.getLsbD 0) false = borSub A y 1 := by
    rw [← borSub_zero' A y]; exact (borSub_succ' A y 0 (by decide)).symm
  have ha1_par : (wordParity (A0 &&& 0x00480000#32) ^^ wordParity (B0 &&& 0x00290000#32)) = A.getLsbD 1 := by
    rw [hA0_m 0x00480000#32 (by decide), hB0_m 0x00290000#32 (by decide)]
    exact (word_parity_bit_eq mask20Low 0x00480000#32 0x00290000#32 x true 1 (by decide) (by decide) hsub (by decide)).symm
  have hb1 : (A.getLsbD 1 ^^ y.getLsbD 1 ^^ borSub A y 1) = B.getLsbD 1 := bitFromA_eq hB 1 (by decide)
  have hbor2 : nextBor (A.getLsbD 1) (y.getLsbD 1) (borSub A y 1) = borSub A y 2 := (borSub_succ' A y 1 (by decide)).symm
  have hb2_par : (wordParity (A0 &&& 0x00040000#32) ^^ wordParity (B0 &&& 0x00100000#32)) = B.getLsbD 2 := by
    rw [hA0_m 0x00040000#32 (by decide), hB0_m 0x00100000#32 (by decide)]
    exact (word_parity_bit_eq mask20Low 0x00040000#32 0x00100000#32 x false 2 (by decide) (by decide) hsub (by decide)).symm
  have ha2 : (B.getLsbD 2 ^^ y.getLsbD 2 ^^ borSub A y 2) = A.getLsbD 2 := bitFromB_eq hB 2 (by decide)
  have hbor3 : nextBor (A.getLsbD 2) (y.getLsbD 2) (borSub A y 2) = borSub A y 3 := (borSub_succ' A y 2 (by decide)).symm
  have hb3_par : (wordParity (A0 &&& 0x00080000#32) ^^ wordParity (B0 &&& 0x00200000#32)) = B.getLsbD 3 := by
    rw [hA0_m 0x00080000#32 (by decide), hB0_m 0x00200000#32 (by decide)]
    exact (word_parity_bit_eq mask20Low 0x00080000#32 0x00200000#32 x false 3 (by decide) (by decide) hsub (by decide)).symm
  have ha3 : (B.getLsbD 3 ^^ y.getLsbD 3 ^^ borSub A y 3) = A.getLsbD 3 := bitFromB_eq hB 3 (by decide)
  have hbor4 : nextBor (A.getLsbD 3) (y.getLsbD 3) (borSub A y 3) = borSub A y 4 := (borSub_succ' A y 3 (by decide)).symm
  have hb4_par : (wordParity (A0 &&& 0x00100000#32) ^^ wordParity (B0 &&& 0x00400000#32)) = B.getLsbD 4 := by
    rw [hA0_m 0x00100000#32 (by decide), hB0_m 0x00400000#32 (by decide)]
    exact (word_parity_bit_eq mask20Low 0x00100000#32 0x00400000#32 x false 4 (by decide) (by decide) hsub (by decide)).symm
  have ha4 : (B.getLsbD 4 ^^ y.getLsbD 4 ^^ borSub A y 4) = A.getLsbD 4 := bitFromB_eq hB 4 (by decide)
  have hbor5 : nextBor (A.getLsbD 4) (y.getLsbD 4) (borSub A y 4) = borSub A y 5 := (borSub_succ' A y 4 (by decide)).symm
  have hB2_m : ((B0 ||| bit32 (B.getLsbD 0) 0) ||| bit32 (B.getLsbD 1) 1) &&& 0x000c0003#32 =
      B &&& 0x000c0003#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hc : i = 0 ∨ i = 1 ∨ i = 18 ∨ i = 19 := by
      have hall : ∀ j : Fin 32, (0x000c0003#32 : Word).getLsbD j.val = true →
          j.val = 0 ∨ j.val = 1 ∨ j.val = 18 ∨ j.val = 19 := by decide
      exact hall ⟨i, hi⟩ hmi
    rcases hc with rfl | rfl | rfl | rfl
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hpar7_false B 0 (by decide) (by omega),
        bit32_getLsbD _ 0 0 (by decide) (by decide), bit32_getLsbD _ 1 0 (by decide) (by decide)]
      simp
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hpar7_false B 1 (by decide) (by omega),
        bit32_getLsbD _ 0 1 (by decide) (by decide), bit32_getLsbD _ 1 1 (by decide) (by decide)]
      simp
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, partial7_getLsbD B 18 (by decide) (by omega),
        bit32_getLsbD _ 0 18 (by decide) (by decide), bit32_getLsbD _ 1 18 (by decide) (by decide)]
      simp
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, partial7_getLsbD B 19 (by decide) (by omega),
        bit32_getLsbD _ 0 19 (by decide) (by decide), bit32_getLsbD _ 1 19 (by decide) (by decide)]
      simp
  have ha5_par : (wordParity (A0 &&& 0x00010000#32) ^^
      wordParity (((B0 ||| bit32 (B.getLsbD 0) 0) ||| bit32 (B.getLsbD 1) 1) &&& 0x000c0003#32)) =
      A.getLsbD 5 := by
    rw [hA0_m 0x00010000#32 (by decide), hB2_m]
    exact (word_parity_bit_eq mask20Low 0x00010000#32 0x000c0003#32 x true 5 (by decide) (by decide) hsub (by decide)).symm
  have hb5 : (A.getLsbD 5 ^^ y.getLsbD 5 ^^ borSub A y 5) = B.getLsbD 5 := bitFromA_eq hB 5 (by decide)
  have hA0_hi : (A0 >>> 16) &&& 0x0000007f#32 = (A >>> 16) &&& 0x0000007f#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hi7 : i < 7 := by
      have hall : ∀ j : Fin 32, (0x0000007f#32 : Word).getLsbD j.val = true → j.val < 7 := by decide
      exact hall ⟨i, hi⟩ hmi
    simp only [BitVec.getLsbD_ushiftRight]
    exact partial7_getLsbD A (16 + i) (by omega) (by omega)
  have hB0_hi : (B0 >>> 16) &&& 0x0000007f#32 = (B >>> 16) &&& 0x0000007f#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hi7 : i < 7 := by
      have hall : ∀ j : Fin 32, (0x0000007f#32 : Word).getLsbD j.val = true → j.val < 7 := by decide
      exact hall ⟨i, hi⟩ hmi
    simp only [BitVec.getLsbD_ushiftRight]
    exact partial7_getLsbD B (16 + i) (by omega) (by omega)
  unfold mask20LowSplit8Reconstruct
  dsimp only
  have hs0' : (mask20LowSplit8Seed x y).getLsbD 0 = A.getLsbD 16 := hs0
  have hs1' : (mask20LowSplit8Seed x y).getLsbD 1 = A.getLsbD 17 := hs1
  have hs2' : (mask20LowSplit8Seed x y).getLsbD 2 = A.getLsbD 18 := hs2
  have hs3' : (mask20LowSplit8Seed x y).getLsbD 3 = A.getLsbD 19 := hs3
  have hs4' : (mask20LowSplit8Seed x y).getLsbD 4 = A.getLsbD 20 := hs4
  have hs5' : (mask20LowSplit8Seed x y).getLsbD 5 = A.getLsbD 21 := hs5
  have hs6' : (mask20LowSplit8Seed x y).getLsbD 6 = A.getLsbD 22 := hs6
  have hs7' : (mask20LowSplit8Seed x y).getLsbD 7 = borSub A y 16 := hs7
  rw [hs0', hs1', hs2', hs3', hs4', hs5', hs6', hs7',
    hb16, hbor17, hb17, hbor18, hb18, hbor19, hb19, hbor20, hb20, hbor21, hb21, hbor22, hb22]
  change mask20Split8Inv _ = x
  rw [ha0_par, hb0, hbor1, ha1_par, hb1, hbor2, hb2_par, ha2, hbor3,
    hb3_par, ha3, hbor4, hb4_par, ha4, hbor5, ha5_par, hb5, hA0_hi, hB0_hi]
  exact mask20Split8Inv_left x hsub

/-- **Executable `2^8 = 256` 1-Split Masked `sigmaDiff` Solver for `mask20Low = 0x000fffff#32`**
(`1,024×` smaller than `R20SigmaSolver.roots`'s `262,144`!). -/
def mask20LowSplit8Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 8)).map (fun i => mask20LowSplit8Reconstruct y (BitVec.ofFin i))).filter
    (fun x => (sigmaDiff x == y) && ((x &&& ~~~mask20Low) == 0#32))

theorem mem_mask20LowSplit8Roots_iff (x y : Word) :
    x ∈ mask20LowSplit8Roots y ↔ sigmaDiff x = y ∧ x &&& ~~~mask20Low = 0#32 := by
  simp only [mask20LowSplit8Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun h => h.2, fun ⟨hsd, hsub⟩ => ⟨⟨(mask20LowSplit8Seed x y).toFin, ?_⟩, hsd, hsub⟩⟩
  rw [BitVec.ofFin_toFin]
  exact mask20LowSplit8Reconstruct_of_root x y hsd hsub

theorem mask20LowSplit8Roots_length_le (y : Word) : (mask20LowSplit8Roots y).length ≤ 256 := by
  have h1 := List.length_filter_le (fun x => (sigmaDiff x == y) && ((x &&& ~~~mask20Low) == 0#32))
    ((List.finRange (2 ^ 8)).map (fun i => mask20LowSplit8Reconstruct y (BitVec.ofFin i)))
  simpa only [mask20LowSplit8Roots, List.length_map, List.length_finRange] using h1

/-- **Round-19 `TriFold19(c = 0, a6 ⊆ a4)` Hook for `a4 ⊆ 0x000fffff#32` (`≤ 256` Evaluations!)**. -/
def trifold19C0Mask20LowSplit8Roots (p : TriFold19) (a2 a4 : Word) : List Word :=
  (mask20LowSplit8Roots (p.Y17 a2 0#32)).filter (fun x => (x &&& ~~~a4) == 0#32)

theorem mem_trifold19C0Mask20LowSplit8Roots_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) (ha4 : a4 &&& ~~~mask20Low = 0#32) :
    a6 ∈ trifold19C0Mask20LowSplit8Roots p a2 a4 ↔
      a6 &&& ~~~a4 = 0#32 ∧ p.localRes a2 a4 a6 17 = 0#32 := by
  have htrans : a6 &&& ~~~a4 = 0#32 → a6 &&& ~~~mask20Low = 0#32 := fun hsub => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun w : Word => w.getLsbD i) hsub
    have h2 := congrArg (fun w : Word => w.getLsbD i) ha4
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h1 h2 ⊢
    cases h6 : a6.getLsbD i <;> cases h4 : a4.getLsbD i <;> cases hm : mask20Low.getLsbD i <;> simp_all
  simp only [trifold19C0Mask20LowSplit8Roots, List.mem_filter, mem_mask20LowSplit8Roots_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨hsd, _⟩, hsub⟩
    refine ⟨hsub, ?_⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4]
    exact hsd
  · rintro ⟨hsub, h17⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4] at h17
    exact ⟨⟨h17, htrans hsub⟩, hsub⟩

theorem trifold19C0Mask20LowSplit8Roots_length_le (p : TriFold19) (a2 a4 : Word) :
    (trifold19C0Mask20LowSplit8Roots p a2 a4).length ≤ 256 :=
  Nat.le_trans (List.length_filter_le _ _) (mask20LowSplit8Roots_length_le _)

end Target3UnifiedR19SplitCarry

end WordRecurrences.StepLeanFirstR20FreeStartAndPad
