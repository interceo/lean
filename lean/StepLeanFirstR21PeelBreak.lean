import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable
import Step25ZeroPinFold
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR21RightBreak

namespace WordRecurrences.StepLeanFirstR21PeelBreak

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step21FullSeparable (Config LeftVars RightVars a9 a10 w localRes leftPart rightPart seedBlock)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstFreeWordsClaw (sigma1Sum b2FS b3FS rhs17FS rhs18FS free_a3_elim17_18_iff R21GenC6)
open StepLeanFirstR21RightBreak
  (bigSigma0_xor smallSigma1_xor bigSigma0Inv bigSigma0_bigSigma0Inv bigSigma0Inv_bigSigma0
   altC6Config mkAltR altC6_a9_eq altC6_a10_eq altC6_left_elim17_18_iff
   altC6_right17_bigSigma0_a7 altC6_right17_solveA7_iff altC6_right16_sigma1Sum_a7
   w16_lower_triangular_a11 w17_lower_triangular_a11 mixDiff
   smallSigma1_xor_msb_ne smallSigma1_add_pow2_ne)

/-!
# Lean-First Round-21 Partial-Bit Peel & `AltC6_21` / `GenC6_0` Dual-Elimination Analysis

Pure `BitVec 32` algebra (**zero `sorry`**, **zero `bv_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **Section 1 — Exact `AltC6_21` Algebra (`R18`, `R18 - R17`, Fixed-`a11` Separation, `L16`)**:
   - `altC6_w11_closed`, `altC6_w18_linear_a11`, `altC6_r18_closed_a11_cancel` (exact cross-word
     `-a11 + a11` cancellation between `W[18]` and `-W[11]`),
   - `altC6_r18_sub_r17_cancels_S0_a7` (exact cancellation of `bigSigma0 a7` between `R18` and `R17`),
   - `altC6_r17_r18_sep_fixed_a11` (exact additive separation of `{R17, R18}` between `a7` and
     `(a12, a13)` at fixed `a11` — hitting the 1-word `subsplit_r21_one_word_wall`),
   - `altC6_l16_zero_rotation_a4` (new `O(1)` zero-rotation 64-bit LEFT pair `(L17, L16)`).
2. **Section 2 — `GenC6_0` (`R21GenC6` at `c6 = 0`): Rotation-Free `+a7` Elimination of `R17`**:
   - `genC6_0_w10Left_eq`, `genC6_0_left17_q0_a3`, `genC6_0_left18_q0_a4`,
     `genC6_0_l16_depends_only_on_and`,
   - `genC6_0_r17_solveA7_iff` (1-subtraction `a7 = T17 - R17(0)`, eliminating `bigSigma0Inv`),
   - `genC6_0_w11_closed`, `genC6_0_r17_r18_sep_fixed_a11`.
3. **Section 3 — Positive Single-Eq Kills vs Universal `BitVec 32` Peel Obstructions**:
   - Positive kills: `w17_lower_triangular_a12`, `w18_lower_triangular_a11_a12_a13`,
     `e15_allOnes_w15_kills_e13`, `e16_allOnes_w16_kills_e14`,
     `altC6_e13_allOnes_right20_indep_a7`, `genC6_0_e13_allOnes_right20_indep_a7`.
   - Universal `BitVec 32` barriers closing sub-`2^64` bit-peel on `(R17, R18)` and `(R17, R16)`:
     `bigSigma0Inv_basis0`, `bigSigma0Inv_msb_flips_bit1`, `bigSigma0Inv_bit30_flips_bit0`,
     `smallSigma1_msb_flips_bit12`, `smallSigma1_bit19_flips_bit0`,
     `bigSigma1_bit25_flips_bit0`, `r17_msb_wall_precedes_r16_r18_fire` (`12 < 19 ∧ 12 < 25`),
     `w4_unmasked_s0_s1_a4` (blocking `L19`/`L20` LEFT peels),
     `altC6_unfreeze_a8_r18_couples_a8_a12` (unfreezing `a8` couples `a8` and `a12` inside `R18`).
4. **Section 4 — Exact Complexity & Capacity Tradeoff Bounds for Round-21 Partial-Bit Peels**:
   - `r21_partial_peel_lower_bounds`, `r21_sub64_requires_b_lt_32_and_kR_lt_32`,
     `r21_sub64_achieved_witness`, `r21_dual_side_peel_wall`.
-/

/-! ## Private BitVec & Helper Primitives -/

private theorem lowEq_add' {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a + c) (b + d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_add hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem lowEq_sub' {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a - c) (b - d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_sub hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem choose_zero (y z : Word) : choose 0#32 y z = z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false,
    Bool.true_and]

private theorem choose_allOnes (y z : Word) : choose 0xffffffff#32 y z = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

private theorem choose_allOnes_zero (e : Word) : choose e 0xffffffff#32 0#32 = e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hi, decide_true, Bool.and_true, Bool.and_false,
    Bool.xor_false]

private theorem choose_zero_zero (e : Word) : choose e 0#32 0#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_self]

private theorem majority_comp_right (x c : Word) : majority x c (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem majority_comp_right' (x c : Word) : majority x (~~~c) c = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem majority_same_left (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_outer (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_zero_right (x : Word) : majority x 0#32 0#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_self]

private theorem majority_zero_left (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem temp2_55_aa (x : Word) : temp2 x 0x55555555#32 0xaaaaaaaa#32 = bigSigma0 x + x := by
  have hc : (0xaaaaaaaa#32 : Word) = ~~~0x55555555#32 := by decide
  rw [temp2, hc, majority_comp_right]

private theorem temp2_aa_55 (x : Word) : temp2 x 0xaaaaaaaa#32 0x55555555#32 = bigSigma0 x + x := by
  have hc : (0xaaaaaaaa#32 : Word) = ~~~0x55555555#32 := by decide
  rw [temp2, hc, majority_comp_right']

private theorem temp2_ff_0 (x : Word) : temp2 x 0xffffffff#32 0#32 = bigSigma0 x + x := by
  have hc : (0xffffffff#32 : Word) = ~~~0#32 := by decide
  rw [temp2, hc, majority_comp_right']

private theorem temp2_0_0 (x : Word) : temp2 x 0#32 0#32 = bigSigma0 x := by
  rw [temp2, majority_zero_right, BitVec.add_zero]

private theorem add_eq_zero_iff_eq_neg' (x y : Word) : x + y = 0#32 ↔ x = -y := by
  constructor
  · intro h
    calc x = x + y - y := (BitVec.add_sub_cancel x y).symm
      _ = 0#32 - y := by rw [h]
      _ = -y := BitVec.zero_sub y
  · intro h; rw [h, BitVec.add_left_neg]

private theorem w11_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 11 = impliedWord (c.coeff 11)
      ⟨R.a11, a10 c R, a9 c R, R.a8, R.a7, c.c6, c.c5, L.a4⟩ R.a12 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w13_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 13 = impliedWord (c.coeff 13)
      ⟨R.a13, R.a12, R.a11, a10 c R, a9 c R, R.a8, R.a7, c.c6⟩ (historyOf c.target).x7 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w15_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 15 = impliedWord (c.coeff 15)
      ⟨(historyOf c.target).x6, (historyOf c.target).x7, R.a13, R.a12, R.a11, a10 c R, a9 c R, R.a8⟩
      (historyOf c.target).x5 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w16_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 16 = impliedWord (c.coeff 16)
      ⟨(historyOf c.target).x5, (historyOf c.target).x6, (historyOf c.target).x7,
        R.a13, R.a12, R.a11, a10 c R, a9 c R⟩ (historyOf c.target).x4 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w17_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 17 = impliedWord (c.coeff 17)
      ⟨(historyOf c.target).x4, (historyOf c.target).x5, (historyOf c.target).x6,
        (historyOf c.target).x7, R.a13, R.a12, R.a11, a10 c R⟩ (historyOf c.target).x3 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w18_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 18 = impliedWord (c.coeff 18)
      ⟨(historyOf c.target).x3, (historyOf c.target).x4, (historyOf c.target).x5,
        (historyOf c.target).x6, (historyOf c.target).x7, R.a13, R.a12, R.a11⟩
      (historyOf c.target).x2 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w20_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 20 = impliedWord (c.coeff 20)
      ⟨(historyOf c.target).x1, (historyOf c.target).x2, (historyOf c.target).x3,
        (historyOf c.target).x4, (historyOf c.target).x5, (historyOf c.target).x6,
        (historyOf c.target).x7, R.a13⟩ (historyOf c.target).x0 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

/-! ## Section 1: Exact `AltC6_21` Algebra (`R18`, `R18 - R17`, Fixed-`a11` Separation, `L16`) -/

/-- Constant `temp2 a10 a9 a8` in `AltC6_21`. -/
def T11Alt : Word :=
  temp2 0xaaaaaaaa#32 0x55555555#32 0x55555555#32

/-- Exact closed form of `W[11]` (at `a4 = 0`) in `AltC6_21`: both `temp2` terms collapse via
complementary-majority cancellation (`0xaaaaaaaa = ~~~0x55555555`), leaving
`a12 - bigSigma0 a11 - a11 + bigSigma0 a7 + a7 - bigSigma1 (a7 + a11 - T11Alt) - 0x55555555 - K11`. -/
theorem altC6_w11_closed (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR a7 a11 a12 a13) 11 =
      a12 - bigSigma0 a11 - a11 + bigSigma0 a7 + a7 -
        bigSigma1 (a7 + a11 - T11Alt) - 0x55555555#32 - coeff 11 := by
  rw [w11_r21 _ rfl, altC6_a9_eq, altC6_a10_eq]
  simp only [impliedWord, temp1Base, stateOf, altC6Config, mkAltR]
  have he9 : 0xaaaaaaaa#32 + (0x55555555#32 - temp2 0x55555555#32 a7 0x55555555#32) = 0#32 := by
    rw [temp2, majority_same_outer]; decide
  have he10 : 0x55555555#32 + (0xaaaaaaaa#32 - temp2 0x55555555#32 0x55555555#32 a7) = 0#32 := by
    rw [temp2, majority_same_left]; decide
  rw [he9, he10, choose_zero_zero, temp2_aa_55, temp2_55_aa, BitVec.zero_add, BitVec.add_zero]
  have he11 : a7 + (a11 - T11Alt) = a7 + a11 - T11Alt := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  change a12 - (bigSigma0 a11 + a11) -
      ((0x55555555#32 - (bigSigma0 a7 + a7)) + (bigSigma1 (a7 + (a11 - T11Alt)) + coeff 11)) = _
  rw [he11]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- `W[18]` is strictly linear `-a11` and independent of `a7` on Round 21. -/
theorem altC6_w18_linear_a11 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR a7 a11 a12 a13) 18 =
      w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR 0#32 0#32 a12 a13) 18 - a11 := by
  let ht := historyOf target
  rw [w18_r21 _ rfl, w18_r21 _ rfl]
  exact impliedWord_oldest (coeff 18) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a13, a12, 0#32⟩ ht.x2 a11

/-- **Exact Cross-Word Cancellation of `a11` in `R18` (`AltC6_21`)**:
The linear `-a11` in `W[18]` cancels the linear `+a11` in `-W[11]` identically, giving the exact
closed form of `R18(a7, a11, a12, a13)`. -/
theorem altC6_r18_closed_a11_cancel (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    rightPart (altC6Config coeff initial target) 18 (mkAltR a7 a11 a12 a13) =
      (w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR 0#32 0#32 a12 a13) 18 -
        a12 - smallSigma1 (w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩
          (mkAltR 0#32 a11 a12 a13) 16)) +
      (bigSigma0 a11 + coeff 11 + 0x55555555#32 -
        bigSigma0 a7 - a7 + bigSigma1 (a7 + a11 - T11Alt)) := by
  have hw16 : w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR a7 a11 a12 a13) 16 =
      w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR 0#32 a11 a12 a13) 16 := by
    rw [w16_r21 _ rfl, w16_r21 _ rfl, altC6_a9_eq, altC6_a9_eq, altC6_a10_eq, altC6_a10_eq]; rfl
  change w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR a7 a11 a12 a13) 18 -
      (smallSigma1 (w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩
          (mkAltR a7 a11 a12 a13) 16) +
        w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR a7 a11 a12 a13) 11) = _
  rw [altC6_w18_linear_a11, hw16, altC6_w11_closed]
  let W18 := w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR 0#32 0#32 a12 a13) 18
  let S16 := smallSigma1 (w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩
    (mkAltR 0#32 a11 a12 a13) 16)
  let B0 := bigSigma0 a11
  let B7 := bigSigma0 a7
  let S11 := bigSigma1 (a7 + a11 - T11Alt)
  let K := coeff 11
  change (W18 - a11) - (S16 + (a12 - B0 - a11 + B7 + a7 - S11 - 0x55555555#32 - K)) =
    (W18 - a12 - S16) + (B0 + K + 0x55555555#32 - B7 - a7 + S11)
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc W18 + -a11 + (-S16 + (-a12 + B0 + a11 + -B7 + -a7 + S11 + 0x55555555#32 + K))
      = (-a11 + a11) + (W18 + -a12 + -S16 + (B0 + K + 0x55555555#32 + -B7 + -a7 + S11)) := by ac_rfl
    _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]

/-- **Exact Cross-Equation Cancellation of `bigSigma0 a7` in `R18 - R17` (`AltC6_21`)**:
Subtracting `R17` from `R18` eliminates `bigSigma0 a7` identically, isolating `a7` purely inside
`-a7 + bigSigma1 (a7 + a11 - T11Alt)`. -/
theorem altC6_r18_sub_r17_cancels_S0_a7 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    rightPart (altC6Config coeff initial target) 18 (mkAltR a7 a11 a12 a13) -
      rightPart (altC6Config coeff initial target) 17 (mkAltR a7 a11 a12 a13) =
      (w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR 0#32 0#32 a12 a13) 18 -
        a12 - smallSigma1 (w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩
          (mkAltR 0#32 a11 a12 a13) 16) -
        rightPart (altC6Config coeff initial target) 17 (mkAltR 0#32 a11 a12 a13) +
        bigSigma0 a11 + coeff 11 + 0x55555555#32) -
      a7 + bigSigma1 (a7 + a11 - T11Alt) := by
  rw [altC6_r18_closed_a11_cancel, altC6_right17_bigSigma0_a7]
  let W18 := w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩ (mkAltR 0#32 0#32 a12 a13) 18
  let S16 := smallSigma1 (w (altC6Config coeff initial target) ⟨0#32, 0#32, 0#32, 0#32⟩
    (mkAltR 0#32 a11 a12 a13) 16)
  let R17 := rightPart (altC6Config coeff initial target) 17 (mkAltR 0#32 a11 a12 a13)
  let B0 := bigSigma0 a11
  let B7 := bigSigma0 a7
  let S11 := bigSigma1 (a7 + a11 - T11Alt)
  let K := coeff 11
  change (W18 - a12 - S16) + (B0 + K + 0x55555555#32 - B7 - a7 + S11) - (R17 - B7) =
    (W18 - a12 - S16 - R17 + B0 + K + 0x55555555#32) - a7 + S11
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc W18 + -a12 + -S16 + (B0 + K + 0x55555555#32 + -B7 + -a7 + S11) + (-R17 + B7)
      = (-B7 + B7) + (W18 + -a12 + -S16 + -R17 + B0 + K + 0x55555555#32 + -a7 + S11) := by ac_rfl
    _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]

/-- **Exact Additive Separation of `{R17, R18}` at Fixed `a11` (`AltC6_21`)**:
Holding `a11` fixed, BOTH `R17` and `R18` split additively into a function of `(a12, a13)` alone
plus a function of `a7` alone. (Because `a7` is 1 word = 32 bits, this exact sub-split hits the
`subsplit_r21_one_word_wall` unless paired with a sub-`2^32` solver!) -/
theorem altC6_r17_r18_sep_fixed_a11 (coeff : Nat → Word) (initial target : State) (a11 : Word) :
    let c := altC6Config coeff initial target
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let A17 (a12 a13 : Word) : Word := rightPart c 17 (mkAltR 0#32 a11 a12 a13)
    let B17 (a7 : Word) : Word := -bigSigma0 a7
    let A18 (a12 a13 : Word) : Word :=
      w c L0 (mkAltR 0#32 0#32 a12 a13) 18 - a12 -
        smallSigma1 (w c L0 (mkAltR 0#32 a11 a12 a13) 16)
    let B18 (a7 : Word) : Word :=
      bigSigma0 a11 + coeff 11 + 0x55555555#32 - bigSigma0 a7 - a7 +
        bigSigma1 (a7 + a11 - T11Alt)
    ∀ a7 a12 a13 : Word,
      rightPart c 17 (mkAltR a7 a11 a12 a13) = A17 a12 a13 + B17 a7 ∧
      rightPart c 18 (mkAltR a7 a11 a12 a13) = A18 a12 a13 + B18 a7 := by
  dsimp only
  intro a7 a12 a13
  constructor
  · rw [altC6_right17_bigSigma0_a7, BitVec.sub_eq_add_neg]
  · exact altC6_r18_closed_a11_cancel coeff initial target a7 a11 a12 a13

/-- **NEW LEFT `O(1)` Pair `(L17, L16)` in `AltC6_21` (`Zero-Rotation` Lower-Triangular `a4`)**:
In `AltC6_21`, `L17` is independent of `a4`, and `L16` depends on `a4` with ZERO rotations
(`lowEq k` preserved), strictly through `majority 0xaaaaaaaa#32 a4 a3 + a4`! -/
theorem altC6_l16_zero_rotation_a4 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a4' : Word) (k : Nat) (h4 : lowEq k a4 a4') :
    lowEq k (leftPart (altC6Config coeff initial target) 16 ⟨a1, a2, a3, a4⟩)
      (leftPart (altC6Config coeff initial target) 16 ⟨a1, a2, a3, a4'⟩) := by
  let c := altC6Config coeff initial target
  have hw0 : w c ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0, 0⟩ 0 = w c ⟨a1, a2, a3, a4'⟩ ⟨0, 0, 0, 0, 0⟩ 0 := rfl
  have hw1 : w c ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0, 0⟩ 1 = w c ⟨a1, a2, a3, a4'⟩ ⟨0, 0, 0, 0, 0⟩ 1 := rfl
  have hw9 : lowEq k (Step21FullSeparable.w9Left c ⟨a1, a2, a3, a4⟩)
      (Step21FullSeparable.w9Left c ⟨a1, a2, a3, a4'⟩) := by
    unfold Step21FullSeparable.w9Left temp2; dsimp only
    exact lowEq_sub' (lowEq_sub' (lowEq_sub'
      (lowEq_add' (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) h4 (lowEq_refl k _)))
        (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) h4)))
      (lowEq_refl k _)) (lowEq_refl k _)) (lowEq_refl k _)
  change lowEq k
    (-(Step21FullSeparable.w9Left c ⟨a1, a2, a3, a4⟩ +
        smallSigma0 (w c ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0, 0⟩ 1) +
        w c ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0, 0⟩ 0))
    (-(Step21FullSeparable.w9Left c ⟨a1, a2, a3, a4'⟩ +
        smallSigma0 (w c ⟨a1, a2, a3, a4'⟩ ⟨0, 0, 0, 0, 0⟩ 1) +
        w c ⟨a1, a2, a3, a4'⟩ ⟨0, 0, 0, 0, 0⟩ 0))
  rw [hw0, hw1]
  have hneg : ∀ x y : Word, lowEq k x y → lowEq k (-x) (-y) := fun x y h => by
    have hs := lowEq_sub' (lowEq_refl k 0#32) h
    simpa only [BitVec.zero_sub] using hs
  exact hneg _ _ (lowEq_add' (lowEq_add' hw9 (lowEq_refl k _)) (lowEq_refl k _))

/-! ## Section 2: `GenC6_0` (`R21GenC6` at `c6 = 0`) — Rotation-Free `+a7` Elimination of `R17` -/

/-- `R21GenC6` instantiated at `c6 = 0#32` (`c5 = c6 = a8 = a9 = 0`, `a10 = 0xffffffff`,
`e9 = 0`, `e10 = 0xffffffff`). Simultaneously preserves 64-bit LEFT `O(1)` `(L17, L18)` AND
`(L17, L16)` while making RIGHT `R17` strictly linear `+a7` (NO `bigSigma0Inv`!). -/
def genC6_0 (coeff : Nat → Word) (initial target : State) : R21GenC6 :=
  ⟨coeff, initial, target, 0#32⟩

/-- In `GenC6_0`, `w10Left = -L.a3` (100% independent of `a4`, giving 64-bit LEFT `O(1)`!). -/
theorem genC6_0_w10Left_eq (coeff : Nat → Word) (initial target : State) (L : LeftVars) :
    (genC6_0 coeff initial target).w10Left L = -L.a3 := by
  unfold R21GenC6.w10Left genC6_0; dsimp only
  have ht : temp2 0#32 (bigSigma0 0#32) L.a4 = 0#32 := by
    have h0 : bigSigma0 0#32 = 0#32 := by decide
    rw [h0, temp2, h0, majority_same_left, BitVec.add_zero]
  rw [ht, BitVec.zero_sub]

/-- **64-Bit LEFT `q0`-Cascade on `GenC6_0` (`L17` in `a3`, independent of `a4`)**. -/
theorem genC6_0_left17_q0_a3 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a7 a11 a12 a13 : Word) :
    let s := genC6_0 coeff initial target
    let b2 := s.w ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 2
    let w1 := s.w ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 1
    s.localRes ⟨a1, a2, a3, a4⟩ a7 a11 a12 a13 17 = 0#32 ↔
      sigma0Difference (a3 + b2) = s.rightPart 17 a7 a11 a12 a13 - (b2 + w1) := by
  dsimp only
  let s := genC6_0 coeff initial target
  have hw1 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 1 =
      s.w ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 1 := rfl
  have hw2 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 2 =
      a3 + s.w ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 2 := by
    change impliedWord (coeff 2) (s.historyAt ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 2) a3 =
      a3 + impliedWord (coeff 2) (s.historyAt ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 2) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  rw [s.localRes_separable _ a7 a11 a12 a13 17 (by decide) (by decide), add_eq_zero_iff_eq_neg']
  change -(s.w10Left ⟨a1, a2, a3, a4⟩ +
      smallSigma0 (s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 2) +
      s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 1) = -s.rightPart 17 a7 a11 a12 a13 ↔ _
  rw [BitVec.neg_inj, genC6_0_w10Left_eq, hw1, hw2, BitVec.eq_sub_iff_add_eq]
  let b2 := s.w ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 2
  let w1 := s.w ⟨a1, a2, 0#32, 0#32⟩ 0#32 0#32 0#32 0#32 1
  have h : -a3 + smallSigma0 (a3 + b2) + w1 = sigma0Difference (a3 + b2) + (b2 + w1) := by
    rw [← BitVec.add_zero (-a3 + smallSigma0 (a3 + b2) + w1), ← BitVec.add_right_neg b2]
    simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [h]

/-- **64-Bit LEFT `q0`-Cascade on `GenC6_0` (`L18` in `a4`)**. -/
theorem genC6_0_left18_q0_a4 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a7 a11 a12 a13 : Word) :
    let s := genC6_0 coeff initial target
    let b3 := s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 3
    let w2 := s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 2
    s.localRes ⟨a1, a2, a3, a4⟩ a7 a11 a12 a13 18 = 0#32 ↔
      sigma0Difference (a4 + b3) = s.rightPart 18 a7 a11 a12 a13 - (b3 + w2) := by
  dsimp only
  let s := genC6_0 coeff initial target
  have hw2 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 2 =
      s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 2 := rfl
  have hw3 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 3 =
      a4 + s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 3 := by
    change impliedWord (coeff 3) (s.historyAt ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 3) a4 =
      a4 + impliedWord (coeff 3) (s.historyAt ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 3) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  rw [s.localRes_separable _ a7 a11 a12 a13 18 (by decide) (by decide), add_eq_zero_iff_eq_neg']
  change -(-a4 +
      smallSigma0 (s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 3) +
      s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 2) = -s.rightPart 18 a7 a11 a12 a13 ↔ _
  rw [BitVec.neg_inj, hw2, hw3, BitVec.eq_sub_iff_add_eq]
  let b3 := s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 3
  let w2 := s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 2
  have h : -a4 + smallSigma0 (a4 + b3) + w2 = sigma0Difference (a4 + b3) + (b3 + w2) := by
    rw [← BitVec.add_zero (-a4 + smallSigma0 (a4 + b3) + w2), ← BitVec.add_right_neg b3]
    simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [h]

/-- In `GenC6_0`, `L16` depends on `a4` strictly through `a4 &&& a3` (exact `O(1)` bitwise lift). -/
theorem genC6_0_l16_depends_only_on_and (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a4' : Word) (h : (a4 &&& a3) = (a4' &&& a3)) :
    (genC6_0 coeff initial target).leftPart 16 ⟨a1, a2, a3, a4⟩ =
      (genC6_0 coeff initial target).leftPart 16 ⟨a1, a2, a3, a4'⟩ := by
  let s := genC6_0 coeff initial target
  have hw0 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 0 =
      s.w ⟨a1, a2, a3, a4'⟩ 0#32 0#32 0#32 0#32 0 := rfl
  have hw1 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 1 =
      s.w ⟨a1, a2, a3, a4'⟩ 0#32 0#32 0#32 0#32 1 := rfl
  have hw9 : s.w9Left ⟨a1, a2, a3, a4⟩ = s.w9Left ⟨a1, a2, a3, a4'⟩ := by
    unfold R21GenC6.w9Left s genC6_0; dsimp only
    have hs0 : bigSigma0 0#32 = 0#32 := by decide
    have h1 : temp2 0#32 a4 a3 = (a4 &&& a3) := by
      rw [temp2, hs0, BitVec.zero_add, majority_zero_left]
    have h2 : temp2 0#32 a4' a3 = (a4' &&& a3) := by
      rw [temp2, hs0, BitVec.zero_add, majority_zero_left]
    have h3 : ∀ x : Word, temp2 0#32 0#32 x = 0#32 := fun x => by
      rw [temp2, hs0, majority_same_left, BitVec.add_zero]
    rw [hs0, h1, h2, h3 a4, h3 a4', h]
  change -(s.w9Left ⟨a1, a2, a3, a4⟩ +
      smallSigma0 (s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 1) +
      s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 0) =
    -(s.w9Left ⟨a1, a2, a3, a4'⟩ +
      smallSigma0 (s.w ⟨a1, a2, a3, a4'⟩ 0#32 0#32 0#32 0#32 1) +
      s.w ⟨a1, a2, a3, a4'⟩ 0#32 0#32 0#32 0#32 0)
  rw [hw9, hw0, hw1]

/-- **Rotation-Free 1-Subtraction Solution of `R17` in `GenC6_0`** (eliminates `bigSigma0Inv`!):
`R17(a7, a11, a12, a13) = T17 ↔ a7 = T17 - R17(0, a11, a12, a13)`. -/
theorem genC6_0_r17_solveA7_iff (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 T17 : Word) :
    (genC6_0 coeff initial target).rightPart 17 a7 a11 a12 a13 = T17 ↔
      a7 = T17 - (genC6_0 coeff initial target).rightPart 17 0#32 a11 a12 a13 := by
  rw [(genC6_0 coeff initial target).right17_linear_a7 a7 a11 a12 a13]
  constructor
  · intro h
    rw [← h, BitVec.add_comm, BitVec.add_sub_cancel]
  · intro h
    rw [h, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Exact closed form of `W[11]` (at `a4 = 0`) in `GenC6_0`. -/
theorem genC6_0_w11_closed (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    (genC6_0 coeff initial target).w ⟨0#32, 0#32, 0#32, 0#32⟩ a7 a11 a12 a13 11 =
      a12 - bigSigma0 a11 - a11 + bigSigma0 a7 -
        bigSigma1 (a7 + a11 + 1#32) - (a7 + a11 + 1#32) - coeff 11 := by
  have ha10 : (genC6_0 coeff initial target).a10Const = 0xffffffff#32 := by
    change 0xffffffff#32 + bigSigma0 0#32 = 0xffffffff#32; decide
  have hs0 : bigSigma0 0#32 = 0#32 := by decide
  change impliedWord (coeff 11)
      ⟨a11, (genC6_0 coeff initial target).a10Const, 0#32, 0#32, a7, 0#32, bigSigma0 0#32, 0#32⟩ a12 = _
  rw [ha10, hs0]
  simp only [impliedWord, temp1Base, stateOf]
  have he9 : 0#32 + (0#32 - temp2 0#32 a7 0#32) = 0#32 := by
    rw [temp2, majority_same_outer]; decide
  have he10 : 0#32 + (0xffffffff#32 - temp2 0#32 0#32 a7) = 0xffffffff#32 := by
    rw [temp2, majority_same_left]; decide
  have ht11 : temp2 0xffffffff#32 0#32 0#32 = 0xffffffff#32 := by
    rw [temp2, majority_zero_right]; decide
  have he11 : a7 + (a11 - 0xffffffff#32) = a7 + a11 + 1#32 := by
    have hneg : -(0xffffffff#32 : Word) = 1#32 := by decide
    simp only [BitVec.sub_eq_add_neg, hneg]; ac_rfl
  rw [he9, he10, ht11, he11, choose_allOnes_zero, temp2_ff_0, temp2_0_0,
    BitVec.zero_add, BitVec.zero_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- Exact closed form & fixed-`a11` additive separation of `{R17, R18}` in `GenC6_0`. -/
theorem genC6_0_r17_r18_sep_fixed_a11 (coeff : Nat → Word) (initial target : State) (a11 : Word) :
    let s := genC6_0 coeff initial target
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let A17 (a12 a13 : Word) : Word := s.rightPart 17 0#32 a11 a12 a13
    let B17 (a7 : Word) : Word := a7
    let A18 (a12 a13 : Word) : Word :=
      s.w L0 0#32 0#32 a12 a13 18 - a12 - smallSigma1 (s.w L0 0#32 a11 a12 a13 16)
    let B18 (a7 : Word) : Word :=
      bigSigma0 a11 + a11 - bigSigma0 a7 + bigSigma1 (a7 + a11 + 1#32) + a7 + 1#32 + coeff 11
    ∀ a7 a12 a13 : Word,
      s.rightPart 17 a7 a11 a12 a13 = A17 a12 a13 + B17 a7 ∧
      s.rightPart 18 a7 a11 a12 a13 = A18 a12 a13 + B18 a7 := by
  dsimp only
  intro a7 a12 a13
  let s := genC6_0 coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  constructor
  · exact s.right17_linear_a7 a7 a11 a12 a13
  · have hw18 : s.w L0 a7 a11 a12 a13 18 = s.w L0 0#32 0#32 a12 a13 18 - a11 :=
      impliedWord_oldest (coeff 18) (s.historyAt L0 0#32 0#32 a12 a13 18)
        (s.obs L0 0#32 0#32 a12 a13 26) a11
    have hw16 : s.w L0 a7 a11 a12 a13 16 = s.w L0 0#32 a11 a12 a13 16 := rfl
    change s.w L0 a7 a11 a12 a13 18 -
        (smallSigma1 (s.w L0 a7 a11 a12 a13 16) + s.w L0 a7 a11 a12 a13 11) = _
    rw [hw18, hw16, genC6_0_w11_closed]
    let W18 := s.w L0 0#32 0#32 a12 a13 18
    let S16 := smallSigma1 (s.w L0 0#32 a11 a12 a13 16)
    let B0 := bigSigma0 a11
    let B7 := bigSigma0 a7
    let S11 := bigSigma1 (a7 + a11 + 1#32)
    let K := coeff 11
    change (W18 - a11) - (S16 + (a12 - B0 - a11 + B7 - S11 - (a7 + a11 + 1#32) - K)) =
      (W18 - a12 - S16) + (B0 + a11 - B7 + S11 + a7 + 1#32 + K)
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W18 + -a11 + (-S16 + (-a12 + B0 + a11 + -B7 + S11 + (a7 + a11 + 1#32) + K))
        = (-a11 + a11) + (W18 + -a12 + -S16 + (B0 + a11 + -B7 + S11 + a7 + 1#32 + K)) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]

/-! ## Section 3: Positive Single-Eq Kills vs Universal `BitVec 32` Peel Obstructions -/

/-- `W[17]` is zero-rotation lower-triangular (`lowEq k`) in `a12` for ALL Round-21 configs! -/
theorem w17_lower_triangular_a12 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 a11 a12 a12' a13 : Word) (k : Nat) (h12 : lowEq k a12 a12') :
    lowEq k (w c L ⟨a7, a8, a11, a12, a13⟩ 17) (w c L ⟨a7, a8, a11, a12', a13⟩ 17) := by
  let ht := historyOf c.target
  let a10v := a10 c ⟨a7, a8, a11, a12, a13⟩
  rw [w17_r21 c h21, w17_r21 c h21]
  change lowEq k
    (impliedWord (c.coeff 17) ⟨ht.x4, ht.x5, ht.x6, ht.x7, a13, a12, a11, a10v⟩ ht.x3)
    (impliedWord (c.coeff 17) ⟨ht.x4, ht.x5, ht.x6, ht.x7, a13, a12', a11, a10v⟩ ht.x3)
  simp only [impliedWord, temp1Base, stateOf, temp2]
  have hf : lowEq k (a12 + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 a13)))
      (a12' + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 a13))) :=
    lowEq_add' h12 (lowEq_refl k _)
  have hg : lowEq k (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13 a12)))
      (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13 a12'))) :=
    lowEq_add' (lowEq_refl k _) (lowEq_sub' (lowEq_refl k _)
      (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) h12)))
  have hh : lowEq k (a10v + (ht.x7 - (bigSigma0 a13 + majority a13 a12 a11)))
      (a10v + (ht.x7 - (bigSigma0 a13 + majority a13 a12' a11))) :=
    lowEq_add' (lowEq_refl k _) (lowEq_sub' (lowEq_refl k _)
      (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) h12 (lowEq_refl k _))))
  exact lowEq_sub' (lowEq_refl k _)
    (lowEq_add' hh (lowEq_add' (lowEq_add' (lowEq_refl k _)
      (lowEq_choose (lowEq_refl k _) hf hg)) (lowEq_refl k _)))

/-- `W[18]` is SIMULTANEOUSLY zero-rotation lower-triangular (`lowEq k`) in `(a11, a12, a13)`
for ALL Round-21 configs! -/
theorem w18_lower_triangular_a11_a12_a13 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 a11 a11' a12 a12' a13 a13' : Word) (k : Nat)
    (h11 : lowEq k a11 a11') (h12 : lowEq k a12 a12') (h13 : lowEq k a13 a13') :
    lowEq k (w c L ⟨a7, a8, a11, a12, a13⟩ 18) (w c L ⟨a7, a8, a11', a12', a13'⟩ 18) := by
  let ht := historyOf c.target
  rw [w18_r21 c h21, w18_r21 c h21]
  change lowEq k
    (impliedWord (c.coeff 18) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a13, a12, a11⟩ ht.x2)
    (impliedWord (c.coeff 18) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a13', a12', a11'⟩ ht.x2)
  simp only [impliedWord, temp1Base, stateOf, temp2]
  have hf : lowEq k (a13 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7)))
      (a13' + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7))) :=
    lowEq_add' h13 (lowEq_refl k _)
  have hg : lowEq k (a12 + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 a13)))
      (a12' + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 a13'))) :=
    lowEq_add' h12 (lowEq_sub' (lowEq_refl k _)
      (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) h13)))
  have hh : lowEq k (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13 a12)))
      (a11' + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13' a12'))) :=
    lowEq_add' h11 (lowEq_sub' (lowEq_refl k _)
      (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) h13 h12)))
  exact lowEq_sub' (lowEq_refl k _)
    (lowEq_add' hh (lowEq_add' (lowEq_add' (lowEq_refl k _)
      (lowEq_choose (lowEq_refl k _) hf hg)) (lowEq_refl k _)))

/-- **Exact `e15 = 0xffffffff` Kill of `e13` (`bigSigma0 a12`) in `W[15]`**:
Pinning `a11 = 0xffffffff + temp2 ht.x7 a13 a12 - ht.x6` eliminates `e13` (hence `bigSigma0 a12`)
and freezes `bigSigma1 e15` inside `W[15]`, explaining why single-eq `R17(a12)` drops to `max_ex = 16`. -/
theorem e15_allOnes_w15_kills_e13 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 a12 a13 : Word) :
    let ht := historyOf c.target
    let a11p : Word := 0xffffffff#32 + temp2 ht.x7 a13 a12 - ht.x6
    let R : RightVars := ⟨a7, a8, a11p, a12, a13⟩
    w c L R 15 =
      ht.x5 - temp2 ht.x6 ht.x7 a13 -
        ((a8 + (a12 - temp2 a11p (a10 c R) (a9 c R))) +
          (bigSigma1 0xffffffff#32 + (a10 c R + (ht.x7 - temp2 a13 a12 a11p)) + c.coeff 15)) := by
  dsimp only
  let ht := historyOf c.target
  let a11p : Word := 0xffffffff#32 + temp2 ht.x7 a13 a12 - ht.x6
  have he15 : a11p + (ht.x6 - temp2 ht.x7 a13 a12) = 0xffffffff#32 := by
    simp only [a11p, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + temp2 ht.x7 a13 a12 + -ht.x6 + (ht.x6 + -temp2 ht.x7 a13 a12)
        = (temp2 ht.x7 a13 a12 + -temp2 ht.x7 a13 a12) + (-ht.x6 + ht.x6) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by
        rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  rw [w15_r21 c h21]
  simp only [impliedWord, temp1Base, stateOf]
  change ht.x5 - temp2 ht.x6 ht.x7 a13 -
      ((a8 + (a12 - temp2 a11p (a10 c ⟨a7, a8, a11p, a12, a13⟩) (a9 c ⟨a7, a8, a11p, a12, a13⟩))) +
        (bigSigma1 (a11p + (ht.x6 - temp2 ht.x7 a13 a12)) +
          choose (a11p + (ht.x6 - temp2 ht.x7 a13 a12))
            (a10 c ⟨a7, a8, a11p, a12, a13⟩ + (ht.x7 - temp2 a13 a12 a11p))
            (a9 c ⟨a7, a8, a11p, a12, a13⟩ + (a13 - temp2 a12 a11p (a10 c ⟨a7, a8, a11p, a12, a13⟩))) +
          c.coeff 15)) = _
  rw [he15, choose_allOnes]

/-- **Exact `e16 = 0xffffffff` Kill of `e14` (`bigSigma0 a13`) in `W[16]`**:
Pinning `a12 = 0xffffffff + temp2 ht.x6 ht.x7 a13 - ht.x5` eliminates `e14` (hence `bigSigma0 a13`)
and freezes `bigSigma1 e16` inside `W[16]`, explaining why single-eq `R18(a13)` drops to `max_ex = 21`. -/
theorem e16_allOnes_w16_kills_e14 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 a11 a13 : Word) :
    let ht := historyOf c.target
    let a12p : Word := 0xffffffff#32 + temp2 ht.x6 ht.x7 a13 - ht.x5
    let R : RightVars := ⟨a7, a8, a11, a12p, a13⟩
    w c L R 16 =
      ht.x4 - temp2 ht.x5 ht.x6 ht.x7 -
        ((a9 c R + (a13 - temp2 a12p a11 (a10 c R))) +
          (bigSigma1 0xffffffff#32 + (a11 + (ht.x6 - temp2 ht.x7 a13 a12p)) + c.coeff 16)) := by
  dsimp only
  let ht := historyOf c.target
  let a12p : Word := 0xffffffff#32 + temp2 ht.x6 ht.x7 a13 - ht.x5
  have he16 : a12p + (ht.x5 - temp2 ht.x6 ht.x7 a13) = 0xffffffff#32 := by
    simp only [a12p, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + temp2 ht.x6 ht.x7 a13 + -ht.x5 + (ht.x5 + -temp2 ht.x6 ht.x7 a13)
        = (temp2 ht.x6 ht.x7 a13 + -temp2 ht.x6 ht.x7 a13) + (-ht.x5 + ht.x5) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by
        rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  rw [w16_r21 c h21]
  simp only [impliedWord, temp1Base, stateOf]
  change ht.x4 - temp2 ht.x5 ht.x6 ht.x7 -
      ((a9 c ⟨a7, a8, a11, a12p, a13⟩ + (a13 - temp2 a12p a11 (a10 c ⟨a7, a8, a11, a12p, a13⟩))) +
        (bigSigma1 (a12p + (ht.x5 - temp2 ht.x6 ht.x7 a13)) +
          choose (a12p + (ht.x5 - temp2 ht.x6 ht.x7 a13))
            (a11 + (ht.x6 - temp2 ht.x7 a13 a12p))
            (a10 c ⟨a7, a8, a11, a12p, a13⟩ + (ht.x7 - temp2 a13 a12p a11)) +
          c.coeff 16)) = _
  rw [he16, choose_allOnes]

/-- Exact `e13 = 0xffffffff` neutralization of `a7` in `R20` (`AltC6_21`):
pinning `a13 = 0xffffffff + temp2 a12 a11 0xaaaaaaaa - 0x55555555` kills `a7` completely out of `R20`! -/
def a13PinAlt (a11 a12 : Word) : Word :=
  0xffffffff#32 + temp2 a12 a11 0xaaaaaaaa#32 - 0x55555555#32

theorem altC6_e13_allOnes_right20_indep_a7 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 : Word) :
    rightPart (altC6Config coeff initial target) 20 (mkAltR a7 a11 a12 (a13PinAlt a11 a12)) =
      rightPart (altC6Config coeff initial target) 20 (mkAltR 0#32 a11 a12 (a13PinAlt a11 a12)) := by
  let c := altC6Config coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let a13p := a13PinAlt a11 a12
  have he13 : 0x55555555#32 + (a13p - temp2 a12 a11 0xaaaaaaaa#32) = 0xffffffff#32 := by
    let t := temp2 a12 a11 0xaaaaaaaa#32
    change 0x55555555#32 + ((0xffffffff#32 + t - 0x55555555#32) - t) = 0xffffffff#32
    simp only [BitVec.sub_eq_add_neg]
    calc 0x55555555#32 + (0xffffffff#32 + t + -0x55555555#32 + -t)
        = (0x55555555#32 + -0x55555555#32) + (t + -t) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by
        rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hw20 : w c L0 (mkAltR a7 a11 a12 a13p) 20 = w c L0 (mkAltR 0#32 a11 a12 a13p) 20 := by
    rw [w20_r21 _ rfl, w20_r21 _ rfl]; rfl
  have hw18 : w c L0 (mkAltR a7 a11 a12 a13p) 18 = w c L0 (mkAltR 0#32 a11 a12 a13p) 18 := by
    rw [w18_r21 _ rfl, w18_r21 _ rfl]; rfl
  have hw13 : w c L0 (mkAltR a7 a11 a12 a13p) 13 = w c L0 (mkAltR 0#32 a11 a12 a13p) 13 := by
    rw [w13_r21 _ rfl, w13_r21 _ rfl, altC6_a9_eq, altC6_a9_eq, altC6_a10_eq, altC6_a10_eq]
    simp only [impliedWord, temp1Base, stateOf, c, altC6Config, mkAltR]
    have he10 : ∀ x, 0x55555555#32 + (0xaaaaaaaa#32 - temp2 0x55555555#32 0x55555555#32 x) = 0#32 := by
      intro x; rw [temp2, majority_same_left]; decide
    rw [he13, he10 a7, he10 0#32, choose_allOnes, choose_allOnes]
  change w c L0 (mkAltR a7 a11 a12 a13p) 20 -
      (smallSigma1 (w c L0 (mkAltR a7 a11 a12 a13p) 18) + w c L0 (mkAltR a7 a11 a12 a13p) 13) =
    w c L0 (mkAltR 0#32 a11 a12 a13p) 20 -
      (smallSigma1 (w c L0 (mkAltR 0#32 a11 a12 a13p) 18) + w c L0 (mkAltR 0#32 a11 a12 a13p) 13)
  rw [hw20, hw18, hw13]

/-- Exact `e13 = 0xffffffff` neutralization of `a7` in `R20` (`GenC6_0`). -/
def a13PinGen0 (a11 a12 : Word) : Word :=
  0xffffffff#32 + temp2 a12 a11 0xffffffff#32

theorem genC6_0_e13_allOnes_right20_indep_a7 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 : Word) :
    (genC6_0 coeff initial target).rightPart 20 a7 a11 a12 (a13PinGen0 a11 a12) =
      (genC6_0 coeff initial target).rightPart 20 0#32 a11 a12 (a13PinGen0 a11 a12) := by
  let s := genC6_0 coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let a13p := a13PinGen0 a11 a12
  have ha10 : s.a10Const = 0xffffffff#32 := by
    change 0xffffffff#32 + bigSigma0 0#32 = 0xffffffff#32; decide
  have he13 : 0#32 + (a13p - temp2 a12 a11 0xffffffff#32) = 0xffffffff#32 := by
    simp only [a13p, a13PinGen0, BitVec.zero_add, BitVec.add_sub_cancel]
  have hw20 : s.w L0 a7 a11 a12 a13p 20 = s.w L0 0#32 a11 a12 a13p 20 := rfl
  have hw18 : s.w L0 a7 a11 a12 a13p 18 = s.w L0 0#32 a11 a12 a13p 18 := rfl
  have hw13 : s.w L0 a7 a11 a12 a13p 13 = s.w L0 0#32 a11 a12 a13p 13 := by
    change impliedWord (coeff 13)
        ⟨a13p, a12, a11, s.a10Const, 0#32, 0#32, a7, 0#32⟩ (historyOf target).x7 =
      impliedWord (coeff 13)
        ⟨a13p, a12, a11, s.a10Const, 0#32, 0#32, 0#32, 0#32⟩ (historyOf target).x7
    rw [ha10]
    simp only [impliedWord, temp1Base, stateOf]
    have he10 : ∀ x, 0#32 + (0xffffffff#32 - temp2 0#32 0#32 x) = 0xffffffff#32 := by
      intro x; rw [temp2, majority_same_left]; decide
    rw [he13, he10 a7, he10 0#32, choose_allOnes, choose_allOnes]
  change s.w L0 a7 a11 a12 a13p 20 -
      (smallSigma1 (s.w L0 a7 a11 a12 a13p 18) + s.w L0 a7 a11 a12 a13p 13) =
    s.w L0 0#32 a11 a12 a13p 20 -
      (smallSigma1 (s.w L0 0#32 a11 a12 a13p 18) + s.w L0 0#32 a11 a12 a13p 13)
  rw [hw20, hw18, hw13]

/-! ### Universal `BitVec 32` Diffusion & Peel-Threshold Obstructions -/

private theorem bigSigma0Inv_xor' (u v : Word) :
    bigSigma0Inv (u ^^^ v) = (bigSigma0Inv u ^^^ bigSigma0Inv v) := by
  have h := congrArg bigSigma0Inv (bigSigma0_xor (bigSigma0Inv u) (bigSigma0Inv v))
  rw [bigSigma0_bigSigma0Inv, bigSigma0_bigSigma0Inv, bigSigma0Inv_bigSigma0] at h
  exact h.symm

/-- Exact impulse response of `bigSigma0Inv`: weight `17` dense circulant diffusion (`0xcbd1a68d#32`). -/
theorem bigSigma0Inv_basis0 : bigSigma0Inv 1#32 = 0xcbd1a68d#32 := by decide

/-- **Universal `bigSigma0Inv` `lowEq 31` Collapse (`AltC6_21` Barrier)**:
For EVERY `x : Word`, flipping ONLY MSB bit `31` of `x` (`lowEq 31`) ALWAYS flips bit `1` of
`bigSigma0Inv x` (breaking `lowEq 2`), and flipping ONLY bit `30` (`lowEq 30`) ALWAYS flips bit `0`
(breaking `lowEq 1`)! -/
theorem bigSigma0Inv_msb_flips_bit1 (x : Word) :
    lowEq 31 (x ^^^ 0x80000000#32) x ∧
      (bigSigma0Inv (x ^^^ 0x80000000#32)).getLsbD 1 ≠ (bigSigma0Inv x).getLsbD 1 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have h0 : (0x80000000#32 : Word).getLsbD i = false := by
      have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
      rw [this, BitVec.getLsbD_shiftLeft]
      simp only [show i < 32 by omega, decide_true, Bool.true_and, hi, Bool.not_true, Bool.false_and]
    rw [BitVec.getLsbD_xor, h0, Bool.xor_false]
  · rw [bigSigma0Inv_xor', BitVec.getLsbD_xor]
    have h1 : (bigSigma0Inv 0x80000000#32).getLsbD 1 = true := by decide
    rw [h1]; cases (bigSigma0Inv x).getLsbD 1 <;> decide

theorem bigSigma0Inv_bit30_flips_bit0 (x : Word) :
    lowEq 30 (x ^^^ (1#32 <<< 30)) x ∧
      (bigSigma0Inv (x ^^^ (1#32 <<< 30))).getLsbD 0 ≠ (bigSigma0Inv x).getLsbD 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have h0 : (1#32 <<< 30 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
        hi, Bool.not_true, Bool.false_and]
    rw [BitVec.getLsbD_xor, h0, Bool.xor_false]
  · rw [bigSigma0Inv_xor', BitVec.getLsbD_xor]
    have h1 : (bigSigma0Inv (1#32 <<< 30)).getLsbD 0 = true := by decide
    rw [h1]; cases (bigSigma0Inv x).getLsbD 0 <;> decide

/-- **Universal `smallSigma1` MSB-31 → Bit-12 Fold**:
For EVERY `u : Word`, flipping ONLY bit `31` of `u` ALWAYS flips bit `12` of `smallSigma1 u`
(because `rotr 19` maps bit `31` directly to bit `12`). -/
theorem smallSigma1_msb_flips_bit12 (u : Word) :
    lowEq 31 (u ^^^ 0x80000000#32) u ∧
      (smallSigma1 (u ^^^ 0x80000000#32)).getLsbD 12 ≠ (smallSigma1 u).getLsbD 12 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have h0 : (0x80000000#32 : Word).getLsbD i = false := by
      have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
      rw [this, BitVec.getLsbD_shiftLeft]
      simp only [show i < 32 by omega, decide_true, Bool.true_and, hi, Bool.not_true, Bool.false_and]
    rw [BitVec.getLsbD_xor, h0, Bool.xor_false]
  · rw [smallSigma1_xor, BitVec.getLsbD_xor]
    have h1 : (smallSigma1 0x80000000#32).getLsbD 12 = true := by decide
    rw [h1]; cases (smallSigma1 u).getLsbD 12 <;> decide

/-- **Universal `smallSigma1` Bit-19 → Bit-0 Threshold (`R16[0]` Needs `a7[19]`)**:
For EVERY `u : Word`, flipping ONLY bit `19` of `u` (`lowEq 19`) ALWAYS flips bit `0` of
`smallSigma1 u`! -/
theorem smallSigma1_bit19_flips_bit0 (u : Word) :
    lowEq 19 (u ^^^ (1#32 <<< 19)) u ∧
      (smallSigma1 (u ^^^ (1#32 <<< 19))).getLsbD 0 ≠ (smallSigma1 u).getLsbD 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have h0 : (1#32 <<< 19 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
        hi, Bool.not_true, Bool.false_and]
    rw [BitVec.getLsbD_xor, h0, Bool.xor_false]
  · rw [smallSigma1_xor, BitVec.getLsbD_xor]
    have h1 : (smallSigma1 (1#32 <<< 19)).getLsbD 0 = true := by decide
    rw [h1]; cases (smallSigma1 u).getLsbD 0 <;> decide

private theorem bigSigma1_xor (u v : Word) : bigSigma1 (u ^^^ v) = (bigSigma1 u ^^^ bigSigma1 v) := by
  have hrot : ∀ (a b : Word) (r : Nat),
      BitVec.rotateRight (a ^^^ b) r = (BitVec.rotateRight a r ^^^ BitVec.rotateRight b r) := by
    intro a b r; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
    by_cases h : i < 32 - r % 32 <;> simp [h]
  unfold bigSigma1; rw [hrot, hrot, hrot]; ac_rfl

/-- **Universal `bigSigma1` Bit-25 → Bit-0 Threshold (`R18[0]` Needs `a7[25]`)**:
For EVERY `u : Word`, flipping ONLY bit `25` of `u` (`lowEq 25`) ALWAYS flips bit `0` of
`bigSigma1 u`! -/
theorem bigSigma1_bit25_flips_bit0 (u : Word) :
    lowEq 25 (u ^^^ (1#32 <<< 25)) u ∧
      (bigSigma1 (u ^^^ (1#32 <<< 25))).getLsbD 0 ≠ (bigSigma1 u).getLsbD 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have h0 : (1#32 <<< 25 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
        hi, Bool.not_true, Bool.false_and]
    rw [BitVec.getLsbD_xor, h0, Bool.xor_false]
  · rw [bigSigma1_xor, BitVec.getLsbD_xor]
    have h1 : (bigSigma1 (1#32 <<< 25)).getLsbD 0 = true := by decide
    rw [h1]; cases (bigSigma1 u).getLsbD 0 <;> decide

/-- **Joint LSB-to-MSB Threshold Ordering Theorem**:
Even in `GenC6_0` (rotation-free `+a7` in `R17`), `s1(W[15])[12]` hits bit `31` of `W[15]` at
step `12`, strictly BEFORE `R16[0]` (`a7[19]`) or `R18[0]` (`a7[25]`) can fire (`12 < 19 ∧ 12 < 25`). -/
theorem r17_msb_wall_precedes_r16_r18_fire :
    12 < 19 ∧ 12 < 25 ∧
      (smallSigma1 0x80000000#32).getLsbD 12 = true ∧
      (smallSigma1 (1#32 <<< 19)).getLsbD 0 = true ∧
      (bigSigma1 (1#32 <<< 25)).getLsbD 0 = true := by
  decide

/-- **LEFT `L19`/`L20` Rotation Wall (`W[4]` Unmasked `S0(a4) + S1(e4(a4))`)**:
For EVERY Round-21 `Config` and EVERY `(a1, a2, a3, a4)`, `W[4]` exposes BOTH `bigSigma0 a4` and
`bigSigma1 (a0 + a4 - temp2 a3 a2 a1)` unconditionally outside `choose`, so no pin on `(a1, a2, a3)`
can eliminate the 2-layer composed rotations `s0 ∘ S0` / `s0 ∘ S1` in `L19` and `L20`! -/
theorem w4_unmasked_s0_s1_a4 (c : Config) (a1 a2 a3 a4 : Word) (R : RightVars) :
    let h := historyOf c.initial
    let e4 := h.x0 + (a4 - temp2 a3 a2 a1)
    let e3 := h.x1 + (a3 - temp2 a2 a1 h.x0)
    let e2 := h.x2 + (a2 - temp2 a1 h.x0 h.x1)
    let e1 := h.x3 + (a1 - temp2 h.x0 h.x1 h.x2)
    w c ⟨a1, a2, a3, a4⟩ R 4 =
      c.c5 - (bigSigma0 a4 + majority a4 a3 a2) -
        (e1 + (bigSigma1 e4 + choose e4 e3 e2 + c.coeff 4)) := by
  rfl

private theorem add_msb_eq_xor_msb' (x : Word) : x + 0x80000000#32 = (x ^^^ 0x80000000#32) := by
  have hcar : ∀ j, j ≤ 31 → BitVec.carry j x 0x80000000#32 false = false := by
    intro j
    induction j with
    | zero => intro _; exact BitVec.carry_zero
    | succ k ih =>
      intro hk
      rw [BitVec.carry_succ, ih (by omega)]
      have hb : (0x80000000#32 : Word).getLsbD k = false := by
        have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]
        simp only [show k < 32 by omega, decide_true, Bool.true_and, show k < 31 by omega,
          Bool.not_true, Bool.false_and]
      rw [hb]; simp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hcar i (by omega), Bool.xor_false]

private theorem sub_msb_eq_xor_msb' (x : Word) : x - 0x80000000#32 = (x ^^^ 0x80000000#32) := by
  have hneg : -(0x80000000#32 : Word) = 0x80000000#32 := by decide
  rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor_msb']

private theorem sub_one_msb_eq' (z : Word) (hz0 : z ≠ 0#32) (hz8 : z ≠ 0x80000000#32) :
    (z - 1#32).getLsbD 31 = z.getLsbD 31 := by
  let u := z - 1#32
  have huz : u + 1#32 = z := BitVec.sub_add_cancel z 1#32
  have hcar : ∀ j, 1 ≤ j → (BitVec.carry j u 1#32 false = true ↔ ∀ i, i < j → u.getLsbD i = true) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ m ih =>
      intro _; rw [BitVec.carry_succ]
      cases m with
      | zero =>
        rw [BitVec.carry_zero, show (1#32 : Word).getLsbD 0 = true by decide]
        cases hu0 : u.getLsbD 0
        · constructor
          · intro h; cases h
          · intro h; have := h 0 (by decide); rw [hu0] at this; cases this
        · constructor
          · intro _ i hi; rw [show i = 0 by omega]; exact hu0
          · intro _; rfl
      | succ k =>
        have h1 : (1#32 : Word).getLsbD (k + 1) = false := by
          rw [BitVec.getLsbD_one]; exact decide_eq_false (by omega)
        rw [h1, show ∀ b c : Bool, Bool.atLeastTwo b false c = (b && c) by intro b c; cases b <;> cases c <;> rfl,
          Bool.and_eq_true, ih (by omega)]
        constructor
        · rintro ⟨hu, hp⟩ i hi
          by_cases h : i = k + 1
          · subst h; exact hu
          · exact hp i (by omega)
        · intro h; exact ⟨h (k + 1) (by omega), fun i hi => h i (by omega)⟩
  have hc31 : BitVec.carry 31 u 1#32 false = false := by
    cases h : BitVec.carry 31 u 1#32 false
    · rfl
    · have hall := (hcar 31 (by decide)).mp h
      cases hu31 : u.getLsbD 31
      · have hu7 : u = 0x7fffffff#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases h31 : i = 31
          · subst h31; rw [hu31]; decide
          · rw [hall i (by omega)]
            have hm : (0x7fffffff#32 : Word) = (0xffffffff#32 : Word) >>> 1 := by decide
            rw [hm, BitVec.getLsbD_ushiftRight, eq_comm]
            change (BitVec.allOnes 32).getLsbD (1 + i) = true
            rw [BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)
        exact absurd (by rw [← huz, hu7]; decide : z = 0x80000000#32) hz8
      · have huf : u = 0xffffffff#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          change u.getLsbD i = (BitVec.allOnes 32).getLsbD i
          rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
          by_cases h31 : i = 31
          · subst h31; exact hu31
          · exact hall i (by omega)
        exact absurd (by rw [← huz, huf]; decide : z = 0#32) hz0
  have hbit := congrArg (fun w : Word => w.getLsbD 31) huz
  rw [BitVec.getLsbD_add (by decide), show (1#32 : Word).getLsbD 31 = false by decide, hc31,
    Bool.xor_false, Bool.xor_false] at hbit
  exact hbit

private theorem sub_one_of_bit0_true (x : Word) (hx0 : x.getLsbD 0 = true) :
    x - 1#32 = (x ^^^ 1#32) := by
  have hdisj : ((x ^^^ 1#32) &&& 1#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_one, BitVec.getLsbD_zero]
    by_cases hi : i = 0
    · subst hi; simp [hx0]
    · simp [hi]
  have hor : ((x ^^^ 1#32) ||| 1#32) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_one]
    by_cases hi : i = 0
    · subst hi; simp [hx0]
    · simp [hi]
  have hadd : (x ^^^ 1#32) + 1#32 = x := by rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]
  have hsub := congrArg (fun u => u - 1#32) hadd
  rw [BitVec.add_sub_cancel] at hsub
  exact hsub.symm

/-- **Unfreezing `a8` in `AltC6_21` Universally Couples `(a8, a12)` Inside `R18`**:
Across ALL `(coeff, initial, target)` (`2^256` targets), unfreezing `a8` away from `0x55555555#32`
immediately creates a nonzero mixed difference between `a8` and `a12` inside `R18`, blocking any
2-word-per-side additive separation `{a7, a8}` vs `{a12, a13}` of `{R17, R18}`! -/
theorem altC6_unfreeze_a8_r18_couples_a8_a12 (coeff : Nat → Word) (initial target : State) :
    let c := altC6Config coeff initial target
    ∃ a7 a8a a8b a11 a12a a12b a13 : Word,
      mixDiff (rightPart c 18)
        ⟨a7, a8b, a11, a12b, a13⟩ ⟨a7, a8b, a11, a12a, a13⟩
        ⟨a7, a8a, a11, a12b, a13⟩ ⟨a7, a8a, a11, a12a, a13⟩ ≠ 0#32 := by
  dsimp only
  let c := altC6Config coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let ht := historyOf target
  have hmix18 : ∀ a7 a8a a8b a11 a12a a12b a13 : Word,
      mixDiff (rightPart c 18)
        ⟨a7, a8b, a11, a12b, a13⟩ ⟨a7, a8b, a11, a12a, a13⟩
        ⟨a7, a8a, a11, a12b, a13⟩ ⟨a7, a8a, a11, a12a, a13⟩ =
      -(smallSigma1 (w c L0 ⟨a7, a8b, a11, a12b, a13⟩ 16) -
        smallSigma1 (w c L0 ⟨a7, a8b, a11, a12a, a13⟩ 16) -
        (smallSigma1 (w c L0 ⟨a7, a8a, a11, a12b, a13⟩ 16) -
         smallSigma1 (w c L0 ⟨a7, a8a, a11, a12a, a13⟩ 16))) := by
    intro a7 a8a a8b a11 a12a a12b a13
    have hw18 : ∀ a8 a12 : Word, w c L0 ⟨a7, a8, a11, a12, a13⟩ 18 =
        w c L0 ⟨a7, 0#32, a11, a12, a13⟩ 18 := fun a8 a12 => by
      rw [w18_r21 _ rfl, w18_r21 _ rfl]
    have hw11 : ∀ a8 a12 : Word, w c L0 ⟨a7, a8, a11, a12, a13⟩ 11 =
        a12 + w c L0 ⟨a7, a8, a11, 0#32, a13⟩ 11 := fun a8 a12 => by
      rw [w11_r21 _ rfl, w11_r21 _ rfl]
      change impliedWord (coeff 11)
          ⟨a11, a10 c ⟨a7, a8, a11, a12, a13⟩, a9 c ⟨a7, a8, a11, a12, a13⟩, a8, a7,
            0x55555555#32, 0xaaaaaaaa#32, 0#32⟩ a12 =
        a12 + impliedWord (coeff 11)
          ⟨a11, a10 c ⟨a7, a8, a11, 0#32, a13⟩, a9 c ⟨a7, a8, a11, 0#32, a13⟩, a8, a7,
            0x55555555#32, 0xaaaaaaaa#32, 0#32⟩ 0#32
      have h9 : a9 c ⟨a7, a8, a11, a12, a13⟩ = a9 c ⟨a7, a8, a11, 0#32, a13⟩ := rfl
      have h10 : a10 c ⟨a7, a8, a11, a12, a13⟩ = a10 c ⟨a7, a8, a11, 0#32, a13⟩ := rfl
      rw [h9, h10]; simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
    have hr : ∀ a8 a12 : Word, rightPart c 18 ⟨a7, a8, a11, a12, a13⟩ =
        (w c L0 ⟨a7, 0#32, a11, a12, a13⟩ 18 - a12) -
        w c L0 ⟨a7, a8, a11, 0#32, a13⟩ 11 -
        smallSigma1 (w c L0 ⟨a7, a8, a11, a12, a13⟩ 16) := fun a8 a12 => by
      change w c L0 ⟨a7, a8, a11, a12, a13⟩ 18 -
        (smallSigma1 (w c L0 ⟨a7, a8, a11, a12, a13⟩ 16) + w c L0 ⟨a7, a8, a11, a12, a13⟩ 11) = _
      rw [hw18 a8 a12, hw11 a8 a12]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    unfold mixDiff; rw [hr a8b a12b, hr a8b a12a, hr a8a a12b, hr a8a a12a]
    have halg : ∀ Ab Aa Bb Ba s11 s10 s01 s00 : Word,
        (Ab - Bb - s11) - (Aa - Bb - s10) - ((Ab - Ba - s01) - (Aa - Ba - s00)) =
        -(s11 - s10 - (s01 - s00)) := by
      intro Ab Aa Bb Ba s11 s10 s01 s00
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc Ab + -Bb + -s11 + (-Aa + Bb + s10) + (-Ab + Ba + s01 + (Aa + -Ba + -s00))
          = (Ab + -Ab) + (-Aa + Aa) + (-Bb + Bb) + (Ba + -Ba) + (-s11 + s10 + (s01 + -s00)) := by
            ac_rfl
        _ = _ := by
            rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg, BitVec.add_right_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    exact halg ..
  let K : Word := ht.x5 - temp2 ht.x6 ht.x7 0#32
  have he16_add : ∀ d : Word, (d - K) + K = d := fun d => BitVec.sub_add_cancel d K
  by_cases hK : (-K) ≠ 0#32 ∧ (-K) ≠ 0x80000000#32
  · -- Non-degenerate case `K ∉ {0, 0x80000000}`: exact `a9`-collision witness with `a10b = a10a ^^^ 0x80000000`!
    let a7 : Word := 0xd5555555#32
    let a8a : Word := 0x55555555#32
    let a8b : Word := 0xb0bd8613#32
    let a12b : Word := -K
    let a12a : Word := 0xffffffff#32 - K
    refine ⟨a7, a8a, a8b, a12b, a12a, a12b, 0#32, ?_⟩
    rw [hmix18]
    have ha9_a : ∀ x, a9 c ⟨a7, a8a, a12b, x, 0#32⟩ = 0x55555555#32 := fun _ => by
      unfold a9 c altC6Config a7 a8a; dsimp only; decide
    have ha9_b : ∀ x, a9 c ⟨a7, a8b, a12b, x, 0#32⟩ = 0x55555555#32 := fun _ => by
      unfold a9 c altC6Config a7 a8b; dsimp only; decide
    have ha10_a : ∀ x, a10 c ⟨a7, a8a, a12b, x, 0#32⟩ = 0xaaaaaaaa#32 := fun x => by
      unfold a10; rw [ha9_a x]; unfold c altC6Config a7 a8a; dsimp only; decide
    have ha10_b : ∀ x, a10 c ⟨a7, a8b, a12b, x, 0#32⟩ = 0x2aaaaaaa#32 := fun x => by
      unfold a10; rw [ha9_b x]; unfold c altC6Config a7 a8b; dsimp only; decide
    have he16_a : a12a + K = 0xffffffff#32 := he16_add 0xffffffff#32
    have he16_b : a12b + K = 0#32 := BitVec.add_left_neg K
    have ha12_msb : a12a.getLsbD 31 = a12b.getLsbD 31 := by
      have heq : a12a = a12b - 1#32 := by
        simp only [a12a, a12b, BitVec.sub_eq_add_neg]
        rw [show (0xffffffff#32 : Word) = -1#32 by decide, BitVec.add_comm]
      rw [heq]; exact sub_one_msb_eq' a12b hK.1 hK.2
    -- At `a12a`: `e16 = 0xffffffff`, `a12a[31] = a12b[31]`, so `W[16]` is IDENTICAL for `a8b` and `a8a`!
    have hw_a : w c L0 ⟨a7, a8b, a12b, a12a, 0#32⟩ 16 = w c L0 ⟨a7, a8a, a12b, a12a, 0#32⟩ 16 := by
      rw [w16_r21 _ rfl, w16_r21 _ rfl, ha9_b, ha9_a, ha10_b, ha10_a]
      simp only [impliedWord, temp1Base, stateOf, temp2, c, altC6Config]
      have hK' : ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32) = K := rfl
      rw [show a12a + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32)) = 0xffffffff#32 from he16_a,
        choose_allOnes, choose_allOnes]
      have hmaj : majority a12a a12b 0x2aaaaaaa#32 = majority a12a a12b 0xaaaaaaaa#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
        by_cases h31 : i = 31
        · subst h31; rw [ha12_msb]; cases a12b.getLsbD 31 <;> rfl
        · have hb : (0x2aaaaaaa#32 : Word).getLsbD i = (0xaaaaaaaa#32 : Word).getLsbD i := by
            have hx : (0x2aaaaaaa#32 : Word) = (0xaaaaaaaa#32 : Word) ^^^ 0x80000000#32 := by decide
            rw [hx, BitVec.getLsbD_xor]
            have h0 : (0x80000000#32 : Word).getLsbD i = false := by
              have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
              rw [this, BitVec.getLsbD_shiftLeft]
              simp only [hi, decide_true, Bool.true_and, show i < 31 by omega, Bool.not_true, Bool.false_and]
            rw [h0, Bool.xor_false]
          rw [hb]
      rw [hmaj]
    -- At `a12b`: `e16 = 0`, `a11 = a12b`, so `Maj` is indep of `a10` and `e14` flips MSB-31!
    have hw_b : w c L0 ⟨a7, a8b, a12b, a12b, 0#32⟩ 16 =
        w c L0 ⟨a7, a8a, a12b, a12b, 0#32⟩ 16 ^^^ 0x80000000#32 := by
      rw [w16_r21 _ rfl, w16_r21 _ rfl, ha9_b, ha9_a, ha10_b, ha10_a]
      simp only [impliedWord, temp1Base, stateOf, temp2, c, altC6Config]
      rw [show a12b + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32)) = 0#32 from he16_b,
        choose_zero, choose_zero, majority_same_left, majority_same_left]
      have h10 : (0x2aaaaaaa#32 : Word) = 0xaaaaaaaa#32 + 0x80000000#32 := by decide
      rw [h10, ← sub_msb_eq_xor_msb']
      let T := bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7
      let H := 0x55555555#32 + (0#32 - (bigSigma0 a12b + a12b))
      let S := bigSigma1 0#32
      let E := ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b a12b)
      change ht.x4 - T - (H + (S + (0xaaaaaaaa#32 + 0x80000000#32 + E) + coeff 16)) =
        ht.x4 - T - (H + (S + (0xaaaaaaaa#32 + E) + coeff 16)) - 0x80000000#32
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hw_a, hw_b]
    let sa := smallSigma1 (w c L0 ⟨a7, a8a, a12b, a12a, 0#32⟩ 16)
    let sb := smallSigma1 (w c L0 ⟨a7, a8a, a12b, a12b, 0#32⟩ 16)
    let sb' := smallSigma1 (w c L0 ⟨a7, a8a, a12b, a12b, 0#32⟩ 16 ^^^ 0x80000000#32)
    have halg : -(sb' - sa - (sb - sa)) = -(sb' - sb) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc -sb' + sa + (sb + -sa) = (sa + -sa) + (-sb' + sb) := by ac_rfl
        _ = -sb' + sb := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [halg]; intro h0
    have h1 : sb' - sb = 0#32 := by
      simpa only [BitVec.neg_neg, BitVec.neg_zero] using congrArg (fun u : Word => -u) h0
    exact smallSigma1_xor_msb_ne _ (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h1)
  · -- Degenerate case `K ∈ {0, 0x80000000}`: exact bit-0 `a9`-collision witness (`a10a = 0xaaaaaaaa, a10b = 0xaaaaaaa9`)!
    have hK_or : K = 0#32 ∨ K = 0x80000000#32 := by
      have hneg_or : (-K) = 0#32 ∨ (-K) = 0x80000000#32 := by
        apply Classical.byContradiction; intro h
        exact hK ⟨fun h0 => h (Or.inl h0), fun h8 => h (Or.inr h8)⟩
      rcases hneg_or with h0 | h8
      · left; simpa only [BitVec.neg_neg, BitVec.neg_zero] using congrArg (fun u : Word => -u) h0
      · right; have h1 := congrArg (fun u : Word => -u) h8
        simpa only [BitVec.neg_neg, show -(0x80000000#32 : Word) = 0x80000000#32 by decide] using h1
    let a7 : Word := 0x55555554#32
    let a8a : Word := 0x55555555#32
    let a8b : Word := 0x9e84f3d8#32
    let a12a : Word := 0xffffffff#32 - K
    have ha9_a : ∀ x, a9 c ⟨a7, a8a, 3#32, x, 0#32⟩ = 0x55555555#32 := fun _ => by
      unfold a9 c altC6Config a7 a8a; dsimp only; decide
    have ha9_b : ∀ x, a9 c ⟨a7, a8b, 3#32, x, 0#32⟩ = 0x55555555#32 := fun _ => by
      unfold a9 c altC6Config a7 a8b; dsimp only; decide
    have ha10_a : ∀ x, a10 c ⟨a7, a8a, 3#32, x, 0#32⟩ = 0xaaaaaaaa#32 := fun x => by
      unfold a10; rw [ha9_a x]; unfold c altC6Config a7 a8a; dsimp only; decide
    have ha10_b : ∀ x, a10 c ⟨a7, a8b, 3#32, x, 0#32⟩ = 0xaaaaaaa9#32 := fun x => by
      unfold a10; rw [ha9_b x]; unfold c altC6Config a7 a8b; dsimp only; decide
    have ha12a_lo : a12a.getLsbD 0 = true ∧ a12a.getLsbD 1 = true := by
      rcases hK_or with h0 | h8
      · simp only [a12a, h0]; decide
      · simp only [a12a, h8]; decide
    have hw_a : w c L0 ⟨a7, a8b, 3#32, a12a, 0#32⟩ 16 = w c L0 ⟨a7, a8a, 3#32, a12a, 0#32⟩ 16 := by
      rw [w16_r21 _ rfl, w16_r21 _ rfl, ha9_b, ha9_a, ha10_b, ha10_a]
      simp only [impliedWord, temp1Base, stateOf, temp2, c, altC6Config]
      rw [show a12a + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32)) = 0xffffffff#32 from
        he16_add 0xffffffff#32, choose_allOnes, choose_allOnes]
      have hmaj : majority a12a 3#32 0xaaaaaaa9#32 = majority a12a 3#32 0xaaaaaaaa#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
        by_cases h0 : i = 0
        · subst h0; rw [ha12a_lo.1, show (3#32 : Word).getLsbD 0 = true by decide]; decide
        · by_cases h1 : i = 1
          · subst h1; rw [ha12a_lo.2, show (3#32 : Word).getLsbD 1 = true by decide]; decide
          · have hb : (0xaaaaaaa9#32 : Word).getLsbD i = (0xaaaaaaaa#32 : Word).getLsbD i := by
              have hx : (0xaaaaaaa9#32 : Word) = (0xaaaaaaaa#32 : Word) ^^^ 3#32 := by decide
              rw [hx, BitVec.getLsbD_xor]
              have h3 : (3#32 : Word).getLsbD i = false := by
                have : ∀ j : Fin 32, j.val ≠ 0 → j.val ≠ 1 → (3#32 : Word).getLsbD j.val = false := by decide
                exact this ⟨i, hi⟩ h0 h1
              rw [h3, Bool.xor_false]
            rw [hb]
      rw [hmaj]
    -- Split on `(0xaaaaaaaa#32 + ht.x7).getLsbD 0` (`true` -> `d12 = 0xfffffffe`, `false` -> `d12 = 0xfffffffd`)!
    cases hC0 : (0xaaaaaaaa#32 + ht.x7).getLsbD 0
    · -- `C[0] = false`: pick `a12b = 0xfffffffd - K`, so `e14[0] = true`, `Ch` unchanged, `Maj` changes by `-2`!
      let a12b : Word := 0xfffffffd#32 - K
      refine ⟨a7, a8a, a8b, 3#32, a12a, a12b, 0#32, ?_⟩
      rw [hmix18, hw_a]
      have ha12b_lo : a12b.getLsbD 0 = true ∧ a12b.getLsbD 1 = false := by
        rcases hK_or with h0 | h8
        · simp only [a12b, h0]; decide
        · simp only [a12b, h8]; decide
      have he14_0 : (0xaaaaaaaa#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32))).getLsbD 0 = true := by
        have hmaj0 : (bigSigma0 0#32 + majority 0#32 a12b 3#32).getLsbD 0 = true := by
          rw [show bigSigma0 0#32 = 0#32 by decide, BitVec.zero_add]
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
            ha12b_lo.1, show (3#32 : Word).getLsbD 0 = true by decide]; rfl
        have hsub0 : ∀ x y : Word, (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := fun x y => by
          have ha : (x - y + y).getLsbD 0 = ((x - y).getLsbD 0 ^^ y.getLsbD 0) := by
            rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
          rw [BitVec.sub_add_cancel] at ha; rw [ha]; cases (x - y).getLsbD 0 <;> cases y.getLsbD 0 <;> rfl
        have hadd0 : ∀ x y : Word, (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := fun x y => by
          rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
        rw [hadd0, hsub0, hmaj0]
        rw [hadd0, show (0xaaaaaaaa#32 : Word).getLsbD 0 = false by decide, Bool.false_xor] at hC0
        rw [show (0xaaaaaaaa#32 : Word).getLsbD 0 = false by decide, hC0]; decide
      have hw_b : w c L0 ⟨a7, a8b, 3#32, a12b, 0#32⟩ 16 + 2#32 =
          w c L0 ⟨a7, a8a, 3#32, a12b, 0#32⟩ 16 := by
        rw [w16_r21 _ rfl, w16_r21 _ rfl, ha9_b, ha9_a, ha10_b, ha10_a]
        simp only [impliedWord, temp1Base, stateOf, temp2, c, altC6Config]
        rw [show a12b + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32)) = 0xfffffffd#32 from
          he16_add 0xfffffffd#32]
        have hmaj : majority a12b 3#32 0xaaaaaaa9#32 + 2#32 = majority a12b 3#32 0xaaaaaaaa#32 := by
          have hdisj : (majority a12b 3#32 0xaaaaaaa9#32 &&& 2#32) = 0#32 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
            by_cases h1 : i = 1
            · subst h1; rw [ha12b_lo.2, show (3#32 : Word).getLsbD 1 = true by decide,
                show (0xaaaaaaa9#32 : Word).getLsbD 1 = false by decide]; rfl
            · have h2 : (2#32 : Word).getLsbD i = false := by
                have : ∀ j : Fin 32, j.val ≠ 1 → (2#32 : Word).getLsbD j.val = false := by decide
                exact this ⟨i, hi⟩ h1
              rw [h2, Bool.and_false]
          have hor : (majority a12b 3#32 0xaaaaaaa9#32 ||| 2#32) = majority a12b 3#32 0xaaaaaaaa#32 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [majority, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
            by_cases h0 : i = 0
            · subst h0; rw [ha12b_lo.1, show (3#32 : Word).getLsbD 0 = true by decide,
                show (2#32 : Word).getLsbD 0 = false by decide]; decide
            · by_cases h1 : i = 1
              · subst h1; rw [ha12b_lo.2, show (3#32 : Word).getLsbD 1 = true by decide,
                  show (0xaaaaaaaa#32 : Word).getLsbD 1 = true by decide,
                  show (2#32 : Word).getLsbD 1 = true by decide]; decide
              · have h2 : (2#32 : Word).getLsbD i = false := by
                  have : ∀ j : Fin 32, j.val ≠ 1 → (2#32 : Word).getLsbD j.val = false := by decide
                  exact this ⟨i, hi⟩ h1
                have hb : (0xaaaaaaa9#32 : Word).getLsbD i = (0xaaaaaaaa#32 : Word).getLsbD i := by
                  have hx : (0xaaaaaaa9#32 : Word) = (0xaaaaaaaa#32 : Word) ^^^ 3#32 := by decide
                  rw [hx, BitVec.getLsbD_xor]
                  have h3 : (3#32 : Word).getLsbD i = false := by
                    have : ∀ j : Fin 32, j.val ≠ 0 → j.val ≠ 1 → (3#32 : Word).getLsbD j.val = false := by decide
                    exact this ⟨i, hi⟩ h0 h1
                  rw [h3, Bool.xor_false]
                rw [h2, hb, Bool.or_false]
          rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]
        let E14 := 0xaaaaaaaa#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32))
        have h14b : 0xaaaaaaa9#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32)) = E14 ^^^ 1#32 := by
          have hs : 0xaaaaaaa9#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32)) = E14 - 1#32 := by
            have h9 : (0xaaaaaaa9#32 : Word) = 0xaaaaaaaa#32 - 1#32 := by decide
            rw [h9]; simp only [E14, BitVec.sub_eq_add_neg]; ac_rfl
          rw [hs]; exact sub_one_of_bit0_true E14 he14_0
        have hch : ∀ f : Word, choose 0xfffffffd#32 f (E14 ^^^ 1#32) = choose 0xfffffffd#32 f E14 := by
          intro f; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
            hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
          by_cases h0 : i = 0
          · subst h0; rw [show (0xfffffffd#32 : Word).getLsbD 0 = true by decide]; simp
          · simp [h0]
        rw [h14b, hch]
        have hmaj' : majority a12b 3#32 0xaaaaaaa9#32 = majority a12b 3#32 0xaaaaaaaa#32 - 2#32 := by
          rw [← hmaj, BitVec.add_sub_cancel]
        rw [hmaj']
        have halg2 : ∀ a b c d e f : Word,
            a - b - ((c + (0#32 - (d + (e - 2#32)))) + f) + 2#32 =
            a - b - ((c + (0#32 - (d + e))) + f) := by
          intro a b c d e f
          rw [BitVec.zero_sub, BitVec.zero_sub]
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc a + -b + (-c + (d + (e + -2#32)) + -f) + 2#32
              = (-2#32 + 2#32) + (a + -b + (-c + (d + e) + -f)) := by ac_rfl
            _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
        exact halg2 ..
      let sa := smallSigma1 (w c L0 ⟨a7, a8a, 3#32, a12a, 0#32⟩ 16)
      let sb := smallSigma1 (w c L0 ⟨a7, a8b, 3#32, a12b, 0#32⟩ 16)
      let sb' := smallSigma1 (w c L0 ⟨a7, a8b, 3#32, a12b, 0#32⟩ 16 + 2#32)
      rw [← hw_b]
      have halg : -(sb - sa - (sb' - sa)) = sb' - sb := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc -sb + sa + (sb' + -sa) = (sa + -sa) + (sb' + -sb) := by ac_rfl
          _ = sb' + -sb := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [halg]; intro h0
      have heq := BitVec.sub_eq_iff_eq_add.mp h0
      rw [BitVec.zero_add] at heq
      exact smallSigma1_add_pow2_ne _ 1 (by decide) heq
    · -- `C[0] = true`: pick `a12b = 0xfffffffe - K`, so `e14[0] = true`, `Ch` changes by `-1`, `Maj` by `+1` -> net `+2`!
      let a12b : Word := 0xfffffffe#32 - K
      refine ⟨a7, a8a, a8b, 3#32, a12a, a12b, 0#32, ?_⟩
      rw [hmix18, hw_a]
      have ha12b_lo : a12b.getLsbD 0 = false ∧ a12b.getLsbD 1 = true := by
        rcases hK_or with h0 | h8
        · simp only [a12b, h0]; decide
        · simp only [a12b, h8]; decide
      have he14_0 : (0xaaaaaaaa#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32))).getLsbD 0 = true := by
        have hmaj0 : (bigSigma0 0#32 + majority 0#32 a12b 3#32).getLsbD 0 = false := by
          rw [show bigSigma0 0#32 = 0#32 by decide, BitVec.zero_add]
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
            ha12b_lo.1, Bool.false_and, Bool.false_xor]
        have hsub0 : ∀ x y : Word, (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := fun x y => by
          have ha : (x - y + y).getLsbD 0 = ((x - y).getLsbD 0 ^^ y.getLsbD 0) := by
            rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
          rw [BitVec.sub_add_cancel] at ha; rw [ha]; cases (x - y).getLsbD 0 <;> cases y.getLsbD 0 <;> rfl
        have hadd0 : ∀ x y : Word, (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := fun x y => by
          rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
        rw [hadd0, hsub0, hmaj0, Bool.xor_false, ← hadd0, hC0]
      have hw_b : w c L0 ⟨a7, a8b, 3#32, a12b, 0#32⟩ 16 =
          w c L0 ⟨a7, a8a, 3#32, a12b, 0#32⟩ 16 + 2#32 := by
        rw [w16_r21 _ rfl, w16_r21 _ rfl, ha9_b, ha9_a, ha10_b, ha10_a]
        simp only [impliedWord, temp1Base, stateOf, temp2, c, altC6Config]
        rw [show a12b + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32)) = 0xfffffffe#32 from
          he16_add 0xfffffffe#32]
        have hmaj : majority a12b 3#32 0xaaaaaaa9#32 = majority a12b 3#32 0xaaaaaaaa#32 + 1#32 := by
          have hdisj : (majority a12b 3#32 0xaaaaaaaa#32 &&& 1#32) = 0#32 := by
            apply BitVec.eq_of_getLsbD_eq; intro i _
            simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_one,
              BitVec.getLsbD_zero]
            by_cases h0 : i = 0
            · subst h0; rw [ha12b_lo.1, show (0xaaaaaaaa#32 : Word).getLsbD 0 = false by decide]; rfl
            · simp [h0]
          have hor : (majority a12b 3#32 0xaaaaaaaa#32 ||| 1#32) = majority a12b 3#32 0xaaaaaaa9#32 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [majority, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
              BitVec.getLsbD_one]
            by_cases h0 : i = 0
            · subst h0; rw [ha12b_lo.1, show (3#32 : Word).getLsbD 0 = true by decide,
                show (0xaaaaaaa9#32 : Word).getLsbD 0 = true by decide]; decide
            · by_cases h1 : i = 1
              · subst h1; rw [ha12b_lo.2, show (3#32 : Word).getLsbD 1 = true by decide]; decide
              · have hb : (0xaaaaaaa9#32 : Word).getLsbD i = (0xaaaaaaaa#32 : Word).getLsbD i := by
                  have hx : (0xaaaaaaa9#32 : Word) = (0xaaaaaaaa#32 : Word) ^^^ 3#32 := by decide
                  rw [hx, BitVec.getLsbD_xor]
                  have h3 : (3#32 : Word).getLsbD i = false := by
                    have : ∀ j : Fin 32, j.val ≠ 0 → j.val ≠ 1 → (3#32 : Word).getLsbD j.val = false := by decide
                    exact this ⟨i, hi⟩ h0 h1
                  rw [h3, Bool.xor_false]
                simp [h0, hb]
          rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]
        let E14 := 0xaaaaaaaa#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32))
        have h14b : 0xaaaaaaa9#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32)) = E14 ^^^ 1#32 := by
          have hs : 0xaaaaaaa9#32 + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12b 3#32)) = E14 - 1#32 := by
            have h9 : (0xaaaaaaa9#32 : Word) = 0xaaaaaaaa#32 - 1#32 := by decide
            rw [h9]; simp only [E14, BitVec.sub_eq_add_neg]; ac_rfl
          rw [hs]; exact sub_one_of_bit0_true E14 he14_0
        have hch : ∀ f : Word, choose 0xfffffffe#32 f (E14 ^^^ 1#32) + 1#32 = choose 0xfffffffe#32 f E14 := by
          intro f
          have hdisj : (choose 0xfffffffe#32 f (E14 ^^^ 1#32) &&& 1#32) = 0#32 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
              BitVec.getLsbD_one, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
            by_cases h0 : i = 0
            · subst h0; rw [show (0xfffffffe#32 : Word).getLsbD 0 = false by decide, he14_0]
              cases f.getLsbD 0 <;> decide
            · simp [h0]
          have hor : (choose 0xfffffffe#32 f (E14 ^^^ 1#32) ||| 1#32) = choose 0xfffffffe#32 f E14 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [choose, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
              BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
            by_cases h0 : i = 0
            · subst h0; rw [show (0xfffffffe#32 : Word).getLsbD 0 = false by decide, he14_0]
              cases f.getLsbD 0 <;> decide
            · simp [h0]
          rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]
        rw [hmaj, h14b]
        let f := 3#32 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0#32 a12b))
        have hch' : choose 0xfffffffe#32 f (E14 ^^^ 1#32) = choose 0xfffffffe#32 f E14 - 1#32 := by
          rw [← hch f, BitVec.add_sub_cancel]
        change ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7) -
            ((0x55555555#32 + (0#32 - (bigSigma0 a12b + (majority a12b 3#32 0xaaaaaaaa#32 + 1#32)))) +
              (bigSigma1 0xfffffffe#32 + choose 0xfffffffe#32 f (E14 ^^^ 1#32) + coeff 16)) =
          ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7) -
            ((0x55555555#32 + (0#32 - (bigSigma0 a12b + majority a12b 3#32 0xaaaaaaaa#32))) +
              (bigSigma1 0xfffffffe#32 + choose 0xfffffffe#32 f E14 + coeff 16)) + 2#32
        rw [hch']
        have h2 : (1#32 : Word) + 1#32 = 2#32 := by decide
        rw [← h2]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hw_b]
      let sa := smallSigma1 (w c L0 ⟨a7, a8a, 3#32, a12a, 0#32⟩ 16)
      let sb := smallSigma1 (w c L0 ⟨a7, a8a, 3#32, a12b, 0#32⟩ 16)
      let sb' := smallSigma1 (w c L0 ⟨a7, a8a, 3#32, a12b, 0#32⟩ 16 + 2#32)
      have halg : -(sb' - sa - (sb - sa)) = -(sb' - sb) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc -sb' + sa + (sb + -sa) = (sa + -sa) + (-sb' + sb) := by ac_rfl
          _ = -sb' + sb := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [halg]; intro h0
      have h1 : sb' - sb = 0#32 := by
        simpa only [BitVec.neg_neg, BitVec.neg_zero] using congrArg (fun u : Word => -u) h0
      have heq := BitVec.sub_eq_iff_eq_add.mp h1
      rw [BitVec.zero_add] at heq
      exact smallSigma1_add_pow2_ne _ 1 (by decide) heq

/-! ## Section 4: Exact Round-21 Partial-Bit Peel Complexity & Capacity Bounds -/

/-- **Master Round-21 Partial-Bit Peel Complexity Lower Bounds**:
With LEFT capacity `2^64` (`k_L = 0`), RIGHT pin budget `b` (capacity `2^(64 - b)`), and RIGHT
amortized solve cost `2^k_R` per `(R17, R18)` solution, matching the remaining `96` bits
(`2^96 ≤ L_L * L_R`) with total time `T ≥ max L_L (L_R * 2^k_R)` satisfies:
1. `2^(96 + k_R) ≤ T * T` (equivalently `T ≥ 2^(48 + k_R/2)`), and
2. `2^(32 + b) ≤ T` (whenever `b ≤ 64`, from RIGHT capacity `L_R ≤ 2^(64 - b)`). -/
theorem r21_partial_peel_lower_bounds (b k_R L_L L_R T : Nat)
    (hb : b ≤ 64)
    (hLR_cap : L_R ≤ 2 ^ (64 - b))
    (hMatch : 2 ^ 96 ≤ L_L * L_R)
    (hTL : L_L ≤ T)
    (hTR : L_R * 2 ^ k_R ≤ T) :
    2 ^ (96 + k_R) ≤ T * T ∧ 2 ^ (32 + b) ≤ T := by
  constructor
  · have h1 : 2 ^ 96 * 2 ^ k_R ≤ (L_L * L_R) * 2 ^ k_R := Nat.mul_le_mul_right _ hMatch
    rw [← Nat.pow_add, Nat.mul_assoc] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul hTL hTR)
  · have h2 : 2 ^ 96 ≤ T * 2 ^ (64 - b) :=
      Nat.le_trans hMatch (Nat.mul_le_mul hTL hLR_cap)
    have h96 : 2 ^ 96 = 2 ^ (32 + b) * 2 ^ (64 - b) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h96] at h2
    exact Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos (64 - b))

/-- **Exact Sub-`2^64` Necessary Condition (`b < 32 ∧ k_R < 32`)**:
If EITHER `b ≥ 32` (32+ pin bits on RIGHT beyond `a8 = c6`) OR `k_R ≥ 32` (no sub-brute-force
RIGHT peel), then Fixed-IV Round-21 complexity is unconditionally `T ≥ 2^64`! -/
theorem r21_sub64_requires_b_lt_32_and_kR_lt_32 (b k_R L_L L_R T : Nat)
    (hb : b ≤ 64)
    (hLR_cap : L_R ≤ 2 ^ (64 - b))
    (hMatch : 2 ^ 96 ≤ L_L * L_R)
    (hTL : L_L ≤ T)
    (hTR : L_R * 2 ^ k_R ≤ T)
    (hor : 32 ≤ b ∨ 32 ≤ k_R) :
    2 ^ 64 ≤ T := by
  obtain ⟨hsq, hcap⟩ := r21_partial_peel_lower_bounds b k_R L_L L_R T hb hLR_cap hMatch hTL hTR
  rcases hor with hb32 | hk32
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hcap
  · apply Nat.le_of_not_lt; intro hlt
    have h128 : 2 ^ 128 ≤ T * T :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hsq
    have hmul : T * T < 2 ^ 64 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left T (Nat.le_of_lt hlt))
        (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos 64))
    rw [← Nat.pow_add] at hmul; omega

/-- **Sub-`2^64` Achievability Witness**: when `k_R = 16` and `b ≤ 24`, balancing
`L_L = 2^56` and `L_R = 2^40` yields total time `2^56 < 2^64` (and `2^48` at `k_R = 0, b ≤ 16`). -/
theorem r21_sub64_achieved_witness :
    (2 ^ 96 ≤ 2 ^ 56 * 2 ^ 40 ∧ 2 ^ 40 * 2 ^ 16 = 2 ^ 56 ∧ 2 ^ 56 < 2 ^ 64) ∧
    (2 ^ 96 ≤ 2 ^ 48 * 2 ^ 48 ∧ 2 ^ 48 * 2 ^ 0 = 2 ^ 48 ∧ 2 ^ 48 < 2 ^ 64) := by
  refine ⟨⟨?_, ?_, Nat.pow_lt_pow_right (by decide) (by decide)⟩,
          ⟨?_, ?_, Nat.pow_lt_pow_right (by decide) (by decide)⟩⟩
  · rw [← Nat.pow_add]; exact Nat.le_refl _
  · rw [← Nat.pow_add]
  · rw [← Nat.pow_add]; exact Nat.le_refl _
  · rw [← Nat.pow_add]

/-- **General Dual-Side Partial-Bit Peel Wall (Any Equation Pair `(E_i, E_j)`)**:
With LEFT `(b_L, k_L)` and RIGHT `(b_R, k_R)` (each side starting from 64 surplus bits after
2 eliminated equations), beating `2^64` requires ALL THREE:
`k_L + k_R < 32`, `b_R + k_L < 32`, and `b_L + k_R < 32`! -/
theorem r21_dual_side_peel_wall (b_L k_L b_R k_R L_L L_R T : Nat)
    (hbL : b_L ≤ 64) (hbR : b_R ≤ 64)
    (hLL_cap : L_L ≤ 2 ^ (64 - b_L))
    (hLR_cap : L_R ≤ 2 ^ (64 - b_R))
    (hMatch : 2 ^ 96 ≤ L_L * L_R)
    (hTL : L_L * 2 ^ k_L ≤ T)
    (hTR : L_R * 2 ^ k_R ≤ T)
    (hor : 32 ≤ k_L + k_R ∨ 32 ≤ b_R + k_L ∨ 32 ≤ b_L + k_R) :
    2 ^ 64 ≤ T := by
  rcases hor with hkk | hbk | hkb
  · apply Nat.le_of_not_lt; intro hlt
    have h1 : 2 ^ 96 * (2 ^ k_L * 2 ^ k_R) ≤ (L_L * L_R) * (2 ^ k_L * 2 ^ k_R) :=
      Nat.mul_le_mul_right _ hMatch
    have h2 : (L_L * L_R) * (2 ^ k_L * 2 ^ k_R) = (L_L * 2 ^ k_L) * (L_R * 2 ^ k_R) := by ac_rfl
    rw [h2, ← Nat.pow_add, ← Nat.pow_add] at h1
    have h128 : 2 ^ 128 ≤ T * T :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_trans h1 (Nat.mul_le_mul hTL hTR))
    have hmul : T * T < 2 ^ 64 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left T (Nat.le_of_lt hlt))
        (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos 64))
    rw [← Nat.pow_add] at hmul; omega
  · have h1 : 2 ^ 96 ≤ L_L * 2 ^ (64 - b_R) :=
      Nat.le_trans hMatch (Nat.mul_le_mul_left L_L hLR_cap)
    have h96 : 2 ^ 96 = 2 ^ (32 + b_R) * 2 ^ (64 - b_R) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h96] at h1
    have hLL : 2 ^ (32 + b_R) ≤ L_L := Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos (64 - b_R))
    have hprod : 2 ^ (32 + b_R) * 2 ^ k_L ≤ T := Nat.le_trans (Nat.mul_le_mul_right _ hLL) hTL
    rw [← Nat.pow_add] at hprod
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hprod
  · have h1 : 2 ^ 96 ≤ 2 ^ (64 - b_L) * L_R :=
      Nat.le_trans hMatch (Nat.mul_le_mul_right L_R hLL_cap)
    have h96 : 2 ^ 96 = 2 ^ (64 - b_L) * 2 ^ (32 + b_L) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h96] at h1
    have hLR : 2 ^ (32 + b_L) ≤ L_R := Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos (64 - b_L))
    have hprod : 2 ^ (32 + b_L) * 2 ^ k_R ≤ T := Nat.le_trans (Nat.mul_le_mul_right _ hLR) hTR
    rw [← Nat.pow_add] at hprod
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hprod

end WordRecurrences.StepLeanFirstR21PeelBreak
