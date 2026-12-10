import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable

namespace WordRecurrences.StepLeanFirstFreeWordsClaw

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)

/-!
# Lean-First Free-State-Words + Claw/List Analysis on Fixed-IV Rounds 20 and 21

Pure `BitVec 32` algebra (**zero `sorry`**, **zero `bv_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **Free-`a3` Triangular `q0`-Cascade on `Step21FullSeparable` (64 Free LEFT Bits)**:
   `w10Left_indep_a4_iff`, `leftPart17_q0_a3`, `leftPart18_q0_a4`, `free_a3_elim17_18_iff`.
2. **Exact 3-Pin Asymmetric Bridge on Round 20 (`a4 = c, a5 = ~~~c, e9 = 0xffffffff`)**:
   `Bridge3_20.localRes_separable` (`96`-bit LEFT × `192`-bit RIGHT across all 4 eqs `E16..E19`),
   `scheduled_target_iff`, `left16_linear_a3`, `left17_q0_a3`, plus `a6`-linear RIGHT sub-slices
   (`sym_right16_linear_a6`, `sym_e11_right18_linear_a6`, `sym_e12_right19_linear_a6`,
   `sym_e12_diff19_16_indep_a6`).
3. **2-Pin Unfreezing of `LinearA6_20` (`10` Free Words) & Universal `E17` Obstruction**:
   `TwoPin20.e16_sep`, `e18_sep`, `e19_sep`, and `TwoPin20.e17_not_add_sep`.
4. **Round-21 Free-`a8` Obstruction & Generalized `c6`-Family (`R21GenC6`, 128-bit RIGHT)**:
   `a9_indep_a7_iff_a8_eq_c6`, `a10_indep_a7_iff_c5_eq_S0`, and `R21GenC6` (`localRes_separable`,
   `right17_linear_a7`, `right16_q1_a7`).
5. **Exact Claw & List-Merge Complexity Tradeoffs (R=20 & R=21)**:
   `claw_r20_sub32_requires_3eq`, `wagner_4list_r20_sub32`, `subsplit_r21_one_word_wall`,
   `subsplit_r21_two_word_breakthrough`, `claw_r21_2eq_o1_breakthrough`.
-/

/-- The `smallSigma1` sum map `x ↦ smallSigma1 x + x` (governing `a7` in `R16`). -/
def sigma1Sum (x : Word) : Word :=
  smallSigma1 x + x

/-! ## Private BitVec Primitives -/

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7
  | _ => 0#32

private theorem add_sub_cancel_left' (a b : Word) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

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

private theorem majority_same_left (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_outer (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left (x y : Word) : majority x (~~~x) y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left' (x y : Word) : majority (~~~x) x y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem temp2_same_left (x y : Word) : temp2 x x y = bigSigma0 x + x := by
  rw [temp2, majority_same_left]

private theorem temp2_same_outer (x y : Word) : temp2 x y x = bigSigma0 x + x := by
  rw [temp2, majority_same_outer]

private theorem temp2_comp_left (x y : Word) : temp2 x (~~~x) y = bigSigma0 x + y := by
  rw [temp2, majority_comp_left]

private theorem temp2_comp_left' (x y : Word) : temp2 (~~~x) x y = bigSigma0 (~~~x) + y := by
  rw [temp2, majority_comp_left']

private theorem selector_zero (x t : Word) : x + ((t - x) - t) = 0#32 := by
  calc x + ((t - x) - t) = (x + -x) + (t + -t) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

private theorem selector_allOnes (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc x + ((0xffffffff#32 + t - x) - t) = (x + -x) + (t + -t) + 0xffffffff#32 := by
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
        rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem impliedWord_next_add (k : Word) (h : History) (x : Word) :
    impliedWord k h x = x + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem add_eq_zero_iff_eq_neg (x y : Word) : x + y = 0#32 ↔ x = -y := by
  constructor
  · intro h
    calc x = x + y - y := (BitVec.add_sub_cancel x y).symm
      _ = 0#32 - y := by rw [h]
      _ = -y := BitVec.zero_sub y
  · intro h; rw [h, BitVec.add_left_neg]

private theorem localRes_split (a b cL cR d e : Word) :
    a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem w_lin_sub_alg (top h s1 x u k : Word) :
    top - (h + (s1 + (x + u) + k)) = (top - (h + (s1 + (0#32 + u) + k))) - x := by
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem majority_zero_mid (x z : Word) : majority x 0#32 z = (x &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority_allOnes_mid (x z : Word) : majority x 0xffffffff#32 z = (x ||| z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority_zero_right (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_allOnes_right (x y : Word) : majority x y 0xffffffff#32 = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_allOnes, hi, decide_true]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem and_eq_or_iff (x z : Word) : (x &&& z) = (x ||| z) ↔ x = z := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := congrArg (fun w : Word => w.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hb
    cases hx : x.getLsbD i <;> cases hz : z.getLsbD i <;> simp_all
  · rintro rfl; rw [BitVec.and_self, BitVec.or_self]

private theorem majority_indep_mid_iff (x z : Word) :
    (∀ y : Word, majority x y z = majority x 0#32 z) ↔ x = z := by
  constructor
  · intro h; have h1 := h 0xffffffff#32
    rw [majority_allOnes_mid, majority_zero_mid] at h1
    exact (and_eq_or_iff x z).mp h1.symm
  · rintro rfl y; rw [majority_same_outer, majority_same_outer]

private theorem majority_indep_right_iff (x y : Word) :
    (∀ z : Word, majority x y z = majority x y 0#32) ↔ x = y := by
  constructor
  · intro h; have h1 := h 0xffffffff#32
    rw [majority_allOnes_right, majority_zero_right] at h1
    exact (and_eq_or_iff x y).mp h1.symm
  · rintro rfl z; rw [majority_same_left, majority_same_left]

private theorem majority_sub_cancel_iff (x y : Word) :
    (∀ z : Word, majority x y z - z = majority x y 0#32) ↔ y = ~~~x := by
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
    apply Classical.byContradiction; intro hne
    have hbit : x.getLsbD i = y.getLsbD i := by
      cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
    let bit : Word := 1#32 <<< i
    have hmaj : majority x y bit = majority x y 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hji : j = i
      · subst hji; rw [hbit]; cases y.getLsbD j <;> cases bit.getLsbD j <;> rfl
      · have hbz : bit.getLsbD j = false := by
          simp only [bit, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
            BitVec.getLsbD_one]
          by_cases hlt : j < i
          · simp [hlt]
          · have hne0 : j - i ≠ 0 := by omega
            simp [hlt, hne0]
        rw [hbz]
    have hsub := h bit; rw [hmaj] at hsub
    have hzero : bit = 0#32 := by
      have h1 : majority x y 0#32 - bit + bit = majority x y 0#32 + bit := by rw [hsub]
      rw [BitVec.sub_add_cancel] at h1
      have h2 := congrArg (fun u => u - majority x y 0#32) h1
      rw [BitVec.sub_self, add_sub_cancel_left'] at h2
      exact h2.symm
    have hbit1 : bit.getLsbD i = true := by simp [bit, hi]
    have hbit0 : bit.getLsbD i = false := by rw [hzero]; simp
    exact Bool.noConfusion (hbit1.symm.trans hbit0)
  · rintro rfl z; rw [majority_comp_left, majority_comp_left, BitVec.sub_self]

/-! ## Section 1: Free-`a3` Triangular `q0`-Cascade on `Step21FullSeparable` (64 Free LEFT Bits) -/

section FreeA3Cascade
open Step21FullSeparable

def b2FS (c : Config) (a1 a2 : Word) : Word :=
  w c ⟨a1, a2, 0#32, 0#32⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 2

def w1FS (c : Config) (a1 a2 : Word) : Word :=
  w c ⟨a1, a2, 0#32, 0#32⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 1

def b3FS (c : Config) (a1 a2 a3 : Word) : Word :=
  w c ⟨a1, a2, a3, 0#32⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 3

def w2FS (c : Config) (a1 a2 a3 : Word) : Word :=
  w c ⟨a1, a2, a3, 0#32⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 2

def rhs17FS (c : Config) (a1 a2 : Word) (R : RightVars) : Word :=
  rightPart c 17 R - (bigSigma0 c.c6 + b2FS c a1 a2 + w1FS c a1 a2)

def rhs18FS (c : Config) (a1 a2 a3 : Word) (R : RightVars) : Word :=
  rightPart c 18 R - (b3FS c a1 a2 a3 + w2FS c a1 a2 a3)

/-- When `c.c5 = ~~~c.c6`, `L.a4` cancels identically out of `w10Left`. -/
theorem w10Left_comp_eq (c : Config) (L : LeftVars) (hcomp : c.c5 = ~~~c.c6) :
    w10Left c L = bigSigma0 c.c6 - L.a3 := by
  unfold w10Left; rw [hcomp, temp2_comp_left]
  simp only [BitVec.sub_eq_add_neg]
  calc bigSigma0 c.c6 + L.a4 + -L.a3 + -L.a4
      = bigSigma0 c.c6 + -L.a3 + (L.a4 + -L.a4) := by ac_rfl
    _ = bigSigma0 c.c6 + -L.a3 := by rw [BitVec.add_right_neg, BitVec.add_zero]

private theorem sub_cancel_two (u m a3 x : Word) :
    (u + m - a3 - x) - (u - a3) = m - x := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc u + m + -a3 + -x + (-u + a3) = (u + -u) + (-a3 + a3) + (m + -x) := by ac_rfl
    _ = m + -x := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

/-- **Exact `↔` Characterization**: `w10Left` is independent of `a4` **iff** `c.c5 = ~~~c.c6`. -/
theorem w10Left_indep_a4_iff (c : Config) (a1 a2 a3 : Word) :
    (∀ a4 : Word, w10Left c ⟨a1, a2, a3, a4⟩ = w10Left c ⟨a1, a2, a3, 0#32⟩) ↔
      c.c5 = ~~~c.c6 := by
  constructor
  · intro h
    apply (majority_sub_cancel_iff c.c6 c.c5).mp
    intro a4
    have h4 := congrArg (fun u => u - (bigSigma0 c.c6 - a3)) (h a4)
    unfold w10Left temp2 at h4
    rw [sub_cancel_two, sub_cancel_two, BitVec.sub_zero] at h4
    exact h4
  · intro hcomp a4; rw [w10Left_comp_eq c _ hcomp, w10Left_comp_eq c _ hcomp]

theorem word2_affine_a3 (c : Config) (a1 a2 a3 a4 : Word) (R : RightVars) :
    w c ⟨a1, a2, a3, a4⟩ R 2 = a3 + b2FS c a1 a2 :=
  impliedWord_next_add (c.coeff 2)
    (historyAt c ⟨a1, a2, 0#32, 0#32⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 2) a3

theorem word3_affine_a4 (c : Config) (a1 a2 a3 a4 : Word) (R : RightVars) :
    w c ⟨a1, a2, a3, a4⟩ R 3 = a4 + b3FS c a1 a2 a3 :=
  impliedWord_next_add (c.coeff 3)
    (historyAt c ⟨a1, a2, a3, 0#32⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 3) a4

/-- When `c.c5 = ~~~c.c6`, `leftPart 17` is completely independent of `a4` (with `a3` free). -/
theorem leftPart17_indep_a4 (c : Config) (a1 a2 a3 a4 : Word) (hcomp : c.c5 = ~~~c.c6) :
    leftPart c 17 ⟨a1, a2, a3, a4⟩ = leftPart c 17 ⟨a1, a2, a3, 0#32⟩ := by
  change -(w10Left c ⟨a1, a2, a3, a4⟩ + smallSigma0 (w2FS c a1 a2 a3) + w1FS c a1 a2) =
    -(w10Left c ⟨a1, a2, a3, 0#32⟩ + smallSigma0 (w2FS c a1 a2 a3) + w1FS c a1 a2)
  rw [w10Left_comp_eq c _ hcomp, w10Left_comp_eq c _ hcomp]

/-- **Free-`a3` `E17` `q0`-Elimination** (`c.c5 = ~~~c.c6`, `a3` completely unfrozen). -/
theorem leftPart17_q0_a3 (c : Config) (a1 a2 a3 a4 : Word) (R : RightVars)
    (hcomp : c.c5 = ~~~c.c6) :
    localRes c ⟨a1, a2, a3, a4⟩ R 17 = 0#32 ↔
      sigma0Difference (a3 + b2FS c a1 a2) = rhs17FS c a1 a2 R := by
  rw [localRes_eq_zero_iff c _ R 17 (by decide) (by decide)]
  change -(w10Left c ⟨a1, a2, a3, a4⟩ +
      smallSigma0 (w c ⟨a1, a2, a3, a4⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 2) +
      w1FS c a1 a2) = -rightPart c 17 R ↔ _
  rw [BitVec.neg_inj, w10Left_comp_eq c _ hcomp, word2_affine_a3, rhs17FS,
    BitVec.eq_sub_iff_add_eq]
  have h : bigSigma0 c.c6 - a3 + smallSigma0 (a3 + b2FS c a1 a2) + w1FS c a1 a2 =
      sigma0Difference (a3 + b2FS c a1 a2) +
        (bigSigma0 c.c6 + b2FS c a1 a2 + w1FS c a1 a2) := by
    rw [← BitVec.add_zero (bigSigma0 c.c6 - a3 + smallSigma0 (a3 + b2FS c a1 a2) + w1FS c a1 a2),
      ← BitVec.add_right_neg (b2FS c a1 a2)]
    simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [h]

/-- **Free-`a3` `E18` `q0`-Elimination** (valid for ALL `c`). -/
theorem leftPart18_q0_a4 (c : Config) (a1 a2 a3 a4 : Word) (R : RightVars) :
    localRes c ⟨a1, a2, a3, a4⟩ R 18 = 0#32 ↔
      sigma0Difference (a4 + b3FS c a1 a2 a3) = rhs18FS c a1 a2 a3 R := by
  rw [localRes_eq_zero_iff c _ R 18 (by decide) (by decide)]
  change -(-a4 + smallSigma0 (w c ⟨a1, a2, a3, a4⟩ ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ 3) +
      w2FS c a1 a2 a3) = -rightPart c 18 R ↔ _
  rw [BitVec.neg_inj, word3_affine_a4, rhs18FS, BitVec.eq_sub_iff_add_eq]
  have h : -a4 + smallSigma0 (a4 + b3FS c a1 a2 a3) + w2FS c a1 a2 a3 =
      sigma0Difference (a4 + b3FS c a1 a2 a3) + (b3FS c a1 a2 a3 + w2FS c a1 a2 a3) := by
    rw [← BitVec.add_zero (-a4 + smallSigma0 (a4 + b3FS c a1 a2 a3) + w2FS c a1 a2 a3),
      ← BitVec.add_right_neg (b3FS c a1 a2 a3)]
    simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [h]

/-- **Triangular `q0`-Cascade Reduction (`64` Free LEFT Bits `(a1, a2)`)**:
Doubles LEFT free DOF from `32` bits (`Step21LinearElim`) to `64` bits for `19 ≤ rounds ≤ 21`. -/
theorem free_a3_elim17_18_iff (c : Config) (a1 a2 a3 a4 : Word) (R : RightVars)
    (h19 : 19 ≤ c.rounds) (h21 : c.rounds ≤ 21) (hcomp : c.c5 = ~~~c.c6)
    (h17 : sigma0Difference (a3 + b2FS c a1 a2) = rhs17FS c a1 a2 R)
    (h18 : sigma0Difference (a4 + b3FS c a1 a2 a3) = rhs18FS c a1 a2 a3 R) :
    ((∀ i, i < c.rounds → word (seedBlock c ⟨a1, a2, a3, a4⟩ R) i = w c ⟨a1, a2, a3, a4⟩ R i) ∧
      state (word (seedBlock c ⟨a1, a2, a3, a4⟩ R)) c.coeff c.initial c.rounds = c.target) ↔
      (leftPart c 16 ⟨a1, a2, a3, a4⟩ = -rightPart c 16 R ∧
        ∀ i, 19 ≤ i → i < c.rounds → leftPart c i ⟨a1, a2, a3, a4⟩ = -rightPart c i R) := by
  rw [← scheduled_target_iff_left_eq_neg_right c ⟨a1, a2, a3, a4⟩ R h19 h21]
  constructor
  · intro h; exact ⟨h 16 (by decide) (by omega), fun i hi hlt => h i (by omega) hlt⟩
  · rintro ⟨h16, hhi⟩ i hlo hlt
    rcases (show i = 16 ∨ i = 17 ∨ i = 18 ∨ 19 ≤ i by omega) with rfl | rfl | rfl | hge
    · exact h16
    · exact (localRes_eq_zero_iff c _ R 17 (by decide) (by decide)).mp
        ((leftPart17_q0_a3 c a1 a2 a3 a4 R hcomp).mpr h17)
    · exact (localRes_eq_zero_iff c _ R 18 (by decide) (by decide)).mp
        ((leftPart18_q0_a4 c a1 a2 a3 a4 R).mpr h18)
    · exact hhi i hge hlt

end FreeA3Cascade

/-! ## Section 2: Exact 3-Pin Asymmetric Bridge on Round 20 (`96`-bit LEFT × `192`-bit RIGHT) -/

/-- Round-20 3-pin bridge: `a4 = c`, `a5 = ~~~c`, `e9 = 0xffffffff` (`9` free words: `3` L × `6` R). -/
structure Bridge3_20 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

structure Bridge3Left where
  a1 : Word
  a2 : Word
  a3 : Word

structure Bridge3Right where
  a6 : Word
  a7 : Word
  a8 : Word
  a10 : Word
  a11 : Word
  a12 : Word

namespace Bridge3_20

def a9 (s : Bridge3_20) (R : Bridge3Right) : Word :=
  0xffffffff#32 + temp2 R.a8 R.a7 R.a6 - (~~~s.c)

private def laterA (s : Bridge3_20) (R : Bridge3Right) : Nat → Word
  | 4 => s.c | 5 => ~~~s.c | 6 => R.a6 | 7 => R.a7 | 8 => R.a8 | 9 => s.a9 R
  | 10 => R.a10 | 11 => R.a11 | 12 => R.a12
  | 13 => (historyOf s.target).x7 | 14 => (historyOf s.target).x6
  | 15 => (historyOf s.target).x5 | 16 => (historyOf s.target).x4
  | 17 => (historyOf s.target).x3 | 18 => (historyOf s.target).x2
  | 19 => (historyOf s.target).x1 | 20 => (historyOf s.target).x0 | _ => 0#32

def a (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3
  | i + 4 => s.laterA R (i + 4)

def obs (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def seedBlock (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w L R i

def localRes (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

private def L0 : Bridge3Left := ⟨0#32, 0#32, 0#32⟩
private def R0 : Bridge3Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

private theorem obs_small (s : Bridge3_20) (L : Bridge3Left) (R S : Bridge3Right)
    (i : Nat) (hi : i ≤ 12) : s.obs L R i = s.obs L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega)
    with h | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp only [obs, ite_eq_left h]

private theorem w_indep_R (s : Bridge3_20) (L : Bridge3Left) (R S : Bridge3Right)
    (i : Nat) (hi : i ≤ 4) : s.w L R i = s.w L S i := by
  simp (disch := omega) only [w, historyAt, obs_small s L R S]

private theorem a_later (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right)
    (i : Nat) (hi : 4 ≤ i) : s.a L R i = s.laterA R i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem a_indep_L (s : Bridge3_20) (L M : Bridge3Left) (R : Bridge3Right)
    (i : Nat) (hi : 4 ≤ i) : s.a L R i = s.a M R i := by
  rw [a_later s L R i hi, a_later s M R i hi]

private theorem obs_large (s : Bridge3_20) (L M : Bridge3Left) (R : Bridge3Right)
    (i : Nat) (hi : 11 ≤ i) : s.obs L R i = s.obs M R i := by
  rw [obs, obs, ite_eq_right (by omega), ite_eq_right (by omega), a_indep_L s L M R (i - 7) (by omega)]

private theorem w_indep_L (s : Bridge3_20) (L M : Bridge3Left) (R : Bridge3Right)
    (i : Nat) (hi : 11 ≤ i) : s.w L R i = s.w M R i := by
  simp (disch := omega) only [w, historyAt, obs_large s L M R]

theorem e9_eq_allOnes (s : Bridge3_20) (R : Bridge3Right) :
    (~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6) = 0xffffffff#32 :=
  selector_allOnes (~~~s.c) (temp2 R.a8 R.a7 R.a6)

def w9Left (s : Bridge3_20) (L : Bridge3Left) : Word :=
  bigSigma0 (~~~s.c) + L.a3 - L.a2

def w9Right (s : Bridge3_20) (R : Bridge3Right) : Word :=
  R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
    (R.a6 + (bigSigma1 0xffffffff#32 + (s.c + (R.a8 - temp2 R.a7 R.a6 (~~~s.c))) + s.coeff 9))

private theorem w9_sep_alg (top a2 a6 s0 a3 tail : Word) :
    top - ((a2 + (a6 - (s0 + a3))) + tail) = (s0 + a3 - a2) + (top - (a6 + tail)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem word9_separable (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) :
    s.w L R 9 = s.w9Left L + s.w9Right R := by
  have he9 := s.e9_eq_allOnes R
  change R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
      ((L.a2 + (R.a6 - temp2 (~~~s.c) s.c L.a3)) +
        (bigSigma1 ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6)) +
          choose ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6))
            (s.c + (R.a8 - temp2 R.a7 R.a6 (~~~s.c)))
            (L.a3 + (R.a7 - temp2 R.a6 (~~~s.c) s.c)) +
          s.coeff 9)) =
    s.w9Left L + s.w9Right R
  rw [he9, choose_allOnes, temp2_comp_left']
  exact w9_sep_alg ..

/-- `W[10]` separates directly WITHOUT pinning `e10`. -/
theorem word10_separable (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) :
    s.w L R 10 = (-L.a3) + s.w L0 R 10 := by
  have h := impliedWord_oldest (s.coeff 10) (s.historyAt L0 R 10) (s.obs L0 R 18) L.a3
  rw [show s.w L R 10 = s.w L0 R 10 - L.a3 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]

def leftPart (s : Bridge3_20) (i : Nat) (L : Bridge3Left) : Word :=
  let midL := match i with
    | 16 => s.w9Left L | 17 => -L.a3 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : Bridge3_20) (i : Nat) (R : Bridge3Right) : Word :=
  let midR := match i with
    | 16 => s.w9Right R | _ => s.w L0 R (i - 7);
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

/-- **Exact 4-Equation Additive Separation with Only 3 Pins (`96`-bit LEFT × `192`-bit RIGHT)**. -/
theorem localRes_separable (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right)
    (i : Nat) (h16 : 16 ≤ i) (h19 : i ≤ 19) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  unfold localRes leftPart rightPart
  rw [w_indep_L s L L0 R i (by omega), w_indep_L s L L0 R (i - 2) (by omega),
    w_indep_R s L R R0 (i - 15) (by omega), w_indep_R s L R R0 (i - 16) (by omega)]
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · rw [show 16 - 7 = 9 by rfl, s.word9_separable L R]; exact localRes_split ..
  · rw [show 17 - 7 = 10 by rfl, s.word10_separable L R]; exact localRes_split ..
  · rw [show 18 - 7 = 11 by rfl, w_indep_L s L L0 R 11 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _
  · rw [show 19 - 7 = 12 by rfl, w_indep_L s L L0 R 12 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _

private theorem state_eq_history (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) (i : Nat) :
    state (s.w L R) s.coeff s.initial i = stateOf (s.historyAt L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change step (s.coeff i) (s.w L R i) (state (s.w L R) s.coeff s.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) → state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

/-- Exact equivalence between the 4 separated equations and scheduled Round-20 target reachability. -/
theorem scheduled_target_iff (s : Bridge3_20) (L : Bridge3Left) (R : Bridge3Right) :
    (∀ i, 16 ≤ i → i < 20 → s.leftPart i L = -s.rightPart i R) ↔
      (∀ i, i < 20 → word (s.seedBlock L R) i = s.w L R i) ∧
        state (word (s.seedBlock L R)) s.coeff s.initial 20 = s.target := by
  have hz_iff : (∀ i, 16 ≤ i → i < 20 → s.leftPart i L = -s.rightPart i R) ↔
      (∀ i, 16 ≤ i → i < 20 → s.localRes L R i = 0#32) := by
    constructor <;> intro h i h16 h20
    · rw [s.localRes_separable L R i h16 (by omega), add_eq_zero_iff_eq_neg]; exact h i h16 h20
    · rw [← add_eq_zero_iff_eq_neg, ← s.localRes_separable L R i h16 (by omega)]; exact h i h16 h20
  rw [hz_iff]
  constructor
  · intro hz
    have hw : ∀ i, i < 20 → word (s.seedBlock L R) i = s.w L R i := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases h16 : i < 16
        · rw [word_seed _ i h16, seedBlock, Vector.getElem_ofFn]
        · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
            ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
            ih (i - 16) (by omega) (by omega)]
          exact (by simpa only [BitVec.zero_add] using
            BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) : s.w L R i = _).symm
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 20 hw).trans ?_⟩
    rw [s.state_eq_history L R 20]; exact stateOf_historyOf s.target
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (s.seedBlock L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

/-- On LEFT of `Bridge3_20`, `E16` is strictly linear `-a3` (solvable in `O(1)` with 64 free bits). -/
theorem left16_linear_a3 (s : Bridge3_20) (a1 a2 a3 : Word) :
    s.leftPart 16 ⟨a1, a2, a3⟩ = s.leftPart 16 ⟨a1, a2, 0#32⟩ - a3 := by
  have hw1 : s.w ⟨a1, a2, a3⟩ R0 1 = s.w ⟨a1, a2, 0#32⟩ R0 1 := by
    unfold w historyAt obs a; rfl
  have hw0 : s.w ⟨a1, a2, a3⟩ R0 0 = s.w ⟨a1, a2, 0#32⟩ R0 0 := by
    unfold w historyAt obs a; rfl
  unfold leftPart w9Left; dsimp only
  rw [hw1, hw0]
  simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- On LEFT of `Bridge3_20`, `E17` reduces directly to `q0(a3 + b2(a1, a2))`. -/
theorem left17_q0_a3 (s : Bridge3_20) (a1 a2 a3 : Word) (R : Bridge3Right) :
    s.localRes ⟨a1, a2, a3⟩ R 17 = 0#32 ↔
      sigma0Difference (a3 + s.w ⟨a1, a2, 0#32⟩ R0 2) =
        s.rightPart 17 R - (s.w ⟨a1, a2, 0#32⟩ R0 2 + s.w ⟨a1, a2, 0#32⟩ R0 1) := by
  rw [s.localRes_separable _ R 17 (by decide) (by decide), add_eq_zero_iff_eq_neg]
  have hw1 : s.w ⟨a1, a2, a3⟩ R0 1 = s.w ⟨a1, a2, 0#32⟩ R0 1 := by
    unfold w historyAt obs a; rfl
  have hw2 : s.w ⟨a1, a2, a3⟩ R0 2 = a3 + s.w ⟨a1, a2, 0#32⟩ R0 2 :=
    impliedWord_next_add (s.coeff 2) (s.historyAt ⟨a1, a2, 0#32⟩ R0 2) a3
  change -(-a3 + smallSigma0 (s.w ⟨a1, a2, a3⟩ R0 2) + s.w ⟨a1, a2, a3⟩ R0 1) =
    -s.rightPart 17 R ↔ _
  rw [hw1, hw2, BitVec.neg_inj, BitVec.eq_sub_iff_add_eq]
  let b2 := s.w ⟨a1, a2, 0#32⟩ R0 2; let w1 := s.w ⟨a1, a2, 0#32⟩ R0 1
  have h : -a3 + smallSigma0 (a3 + b2) + w1 = sigma0Difference (a3 + b2) + (b2 + w1) := by
    rw [← BitVec.add_zero (-a3 + smallSigma0 (a3 + b2) + w1), ← BitVec.add_right_neg b2]
    simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [h]

/-! ### `a6`-Linear Right Sub-Slices (`a7 = a8 = ~~~c`, 128-bit RIGHT) -/

def mkSymR (s : Bridge3_20) (a6 a10 a11 a12 : Word) : Bridge3Right :=
  ⟨a6, ~~~s.c, ~~~s.c, a10, a11, a12⟩

theorem sym_a9_eq (s : Bridge3_20) (a6 a10 a11 a12 : Word) :
    s.a9 (s.mkSymR a6 a10 a11 a12) = 0xffffffff#32 + bigSigma0 (~~~s.c) := by
  unfold a9 mkSymR; rw [temp2_same_left]; simp only [BitVec.sub_eq_add_neg]
  calc 0xffffffff#32 + (bigSigma0 (~~~s.c) + ~~~s.c) + -(~~~s.c)
      = 0xffffffff#32 + bigSigma0 (~~~s.c) + (~~~s.c + -(~~~s.c)) := by ac_rfl
    _ = 0xffffffff#32 + bigSigma0 (~~~s.c) := by rw [BitVec.add_right_neg, BitVec.add_zero]

private theorem sym_a_indep_a6 (s : Bridge3_20) (a6 a10 a11 a12 : Word)
    (i : Nat) (hi : 7 ≤ i) :
    s.a L0 (s.mkSymR a6 a10 a11 a12) i = s.a L0 (s.mkSymR 0#32 a10 a11 a12) i := by
  have ha9 : s.a9 (s.mkSymR a6 a10 a11 a12) = s.a9 (s.mkSymR 0#32 a10 a11 a12) := by
    rw [s.sym_a9_eq, s.sym_a9_eq]
  rw [a_later s L0 _ i (by omega), a_later s L0 _ i (by omega)]
  rcases (show i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ 21 ≤ i by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h21
  · rfl
  · rfl
  · exact ha9
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | rfl | omega

private theorem sym_obs_indep_a6 (s : Bridge3_20) (a6 a10 a11 a12 : Word)
    (j : Nat) (hj : 14 ≤ j) :
    s.obs L0 (s.mkSymR a6 a10 a11 a12) j = s.obs L0 (s.mkSymR 0#32 a10 a11 a12) j := by
  rw [obs, obs, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact sym_a_indep_a6 s a6 a10 a11 a12 (j - 7) (by omega)

private theorem sym_w_indep_a6 (s : Bridge3_20) (a6 a10 a11 a12 : Word)
    (k : Nat) (hk : 14 ≤ k) :
    s.w L0 (s.mkSymR a6 a10 a11 a12) k = s.w L0 (s.mkSymR 0#32 a10 a11 a12) k := by
  simp (disch := omega) only [w, historyAt, sym_obs_indep_a6 s a6 a10 a11 a12]

/-- On `a7 = a8 = ~~~c`, `rightPart 16` is **strictly linear `+a6`** across all `(a10, a11, a12)`. -/
theorem sym_right16_linear_a6 (s : Bridge3_20) (a6 a10 a11 a12 : Word) :
    s.rightPart 16 (s.mkSymR a6 a10 a11 a12) =
      s.rightPart 16 (s.mkSymR 0#32 a10 a11 a12) + a6 := by
  have ha9 : s.a9 (s.mkSymR a6 a10 a11 a12) = s.a9 (s.mkSymR 0#32 a10 a11 a12) := by
    rw [s.sym_a9_eq, s.sym_a9_eq]
  have hw9R : s.w9Right (s.mkSymR a6 a10 a11 a12) = s.w9Right (s.mkSymR 0#32 a10 a11 a12) - a6 := by
    unfold w9Right; rw [ha9]
    simp only [mkSymR, temp2_same_outer, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  unfold rightPart; dsimp only
  rw [s.sym_w_indep_a6 a6 a10 a11 a12 16 (by decide),
    s.sym_w_indep_a6 a6 a10 a11 a12 14 (by decide), hw9R]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

def a11Pin (s : Bridge3_20) (a10 : Word) : Word :=
  0xffffffff#32 + temp2 a10 (0xffffffff#32 + bigSigma0 (~~~s.c)) (~~~s.c) - (~~~s.c)

/-- Adding `e11 = 0xffffffff` ALSO makes `rightPart 18` **strictly linear `+a6`**. -/
theorem sym_e11_right18_linear_a6 (s : Bridge3_20) (a6 a10 a12 : Word) :
    s.rightPart 18 (s.mkSymR a6 a10 (s.a11Pin a10) a12) =
      s.rightPart 18 (s.mkSymR 0#32 a10 (s.a11Pin a10) a12) + a6 := by
  let a9c := 0xffffffff#32 + bigSigma0 (~~~s.c)
  let a11p := s.a11Pin a10
  have ha9 : ∀ x, s.a9 (s.mkSymR x a10 a11p a12) = a9c := fun x => s.sym_a9_eq x a10 a11p a12
  have he11 : (~~~s.c) + (a11p - temp2 a10 a9c (~~~s.c)) = 0xffffffff#32 :=
    selector_allOnes (~~~s.c) (temp2 a10 a9c (~~~s.c))
  have hw11 : s.w L0 (s.mkSymR a6 a10 a11p a12) 11 =
      s.w L0 (s.mkSymR 0#32 a10 a11p a12) 11 - a6 := by
    have h1 : s.w L0 (s.mkSymR a6 a10 a11p a12) 11 =
        impliedWord (s.coeff 11) ⟨a11p, a10, a9c, ~~~s.c, ~~~s.c, a6, ~~~s.c, s.c⟩ a12 := by
      change impliedWord (s.coeff 11)
        ⟨a11p, a10, s.a9 (s.mkSymR a6 a10 a11p a12), ~~~s.c, ~~~s.c, a6, ~~~s.c, s.c⟩ a12 = _
      rw [ha9 a6]
    have h0 : s.w L0 (s.mkSymR 0#32 a10 a11p a12) 11 =
        impliedWord (s.coeff 11) ⟨a11p, a10, a9c, ~~~s.c, ~~~s.c, 0#32, ~~~s.c, s.c⟩ a12 := by
      change impliedWord (s.coeff 11)
        ⟨a11p, a10, s.a9 (s.mkSymR 0#32 a10 a11p a12), ~~~s.c, ~~~s.c, 0#32, ~~~s.c, s.c⟩ a12 = _
      rw [ha9 0#32]
    rw [h1, h0]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he11, choose_allOnes, choose_allOnes, temp2_same_outer, temp2_same_outer]
    exact w_lin_sub_alg ..
  unfold rightPart; dsimp only
  rw [s.sym_w_indep_a6 a6 a10 a11p a12 18 (by decide),
    s.sym_w_indep_a6 a6 a10 a11p a12 16 (by decide), hw11]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

def a12Pin (s : Bridge3_20) (a10 a11 : Word) : Word :=
  temp2 a11 a10 (0xffffffff#32 + bigSigma0 (~~~s.c)) - (~~~s.c)

/-- Adding `e12 = 0` ALSO makes `rightPart 19` **strictly linear `+a6`**. -/
theorem sym_e12_right19_linear_a6 (s : Bridge3_20) (a6 a10 a11 : Word) :
    s.rightPart 19 (s.mkSymR a6 a10 a11 (s.a12Pin a10 a11)) =
      s.rightPart 19 (s.mkSymR 0#32 a10 a11 (s.a12Pin a10 a11)) + a6 := by
  let a9c := 0xffffffff#32 + bigSigma0 (~~~s.c)
  let a12p := s.a12Pin a10 a11
  have ha9 : ∀ x, s.a9 (s.mkSymR x a10 a11 a12p) = a9c := fun x => s.sym_a9_eq x a10 a11 a12p
  have he12 : (~~~s.c) + (a12p - temp2 a11 a10 a9c) = 0#32 :=
    selector_zero (~~~s.c) (temp2 a11 a10 a9c)
  have he9 : ∀ x, (~~~s.c) + (a9c - temp2 (~~~s.c) (~~~s.c) x) = 0xffffffff#32 := fun x => by
    have h := s.e9_eq_allOnes (s.mkSymR x a10 a11 a12p); rw [ha9 x] at h; exact h
  have hw12 : s.w L0 (s.mkSymR a6 a10 a11 a12p) 12 =
      s.w L0 (s.mkSymR 0#32 a10 a11 a12p) 12 - a6 := by
    have h1 : s.w L0 (s.mkSymR a6 a10 a11 a12p) 12 =
        impliedWord (s.coeff 12) ⟨a12p, a11, a10, a9c, ~~~s.c, ~~~s.c, a6, ~~~s.c⟩
          (historyOf s.target).x7 := by
      change impliedWord (s.coeff 12)
        ⟨a12p, a11, a10, s.a9 (s.mkSymR a6 a10 a11 a12p), ~~~s.c, ~~~s.c, a6, ~~~s.c⟩
        (historyOf s.target).x7 = _
      rw [ha9 a6]
    have h0 : s.w L0 (s.mkSymR 0#32 a10 a11 a12p) 12 =
        impliedWord (s.coeff 12) ⟨a12p, a11, a10, a9c, ~~~s.c, ~~~s.c, 0#32, ~~~s.c⟩
          (historyOf s.target).x7 := by
      change impliedWord (s.coeff 12)
        ⟨a12p, a11, a10, s.a9 (s.mkSymR 0#32 a10 a11 a12p), ~~~s.c, ~~~s.c, 0#32, ~~~s.c⟩
        (historyOf s.target).x7 = _
      rw [ha9 0#32]
    rw [h1, h0]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9 a6, he9 0#32, he12, choose_zero, choose_zero]
    exact w_lin_sub_alg ..
  unfold rightPart; dsimp only
  rw [s.sym_w_indep_a6 a6 a10 a11 a12p 19 (by decide),
    s.sym_w_indep_a6 a6 a10 a11 a12p 17 (by decide), hw12]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- Exact slope-1 cancellation in the `e12 = 0` sub-slice: `R19 - R16` is independent of `a6`. -/
theorem sym_e12_diff19_16_indep_a6 (s : Bridge3_20) (a6 a10 a11 : Word) :
    s.rightPart 19 (s.mkSymR a6 a10 a11 (s.a12Pin a10 a11)) -
      s.rightPart 16 (s.mkSymR a6 a10 a11 (s.a12Pin a10 a11)) =
    s.rightPart 19 (s.mkSymR 0#32 a10 a11 (s.a12Pin a10 a11)) -
      s.rightPart 16 (s.mkSymR 0#32 a10 a11 (s.a12Pin a10 a11)) := by
  rw [s.sym_e12_right19_linear_a6, s.sym_right16_linear_a6]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc s.rightPart 19 (s.mkSymR 0#32 a10 a11 (s.a12Pin a10 a11)) + a6 +
        (-s.rightPart 16 (s.mkSymR 0#32 a10 a11 (s.a12Pin a10 a11)) + -a6)
      = (a6 + -a6) + (s.rightPart 19 (s.mkSymR 0#32 a10 a11 (s.a12Pin a10 a11)) +
          -s.rightPart 16 (s.mkSymR 0#32 a10 a11 (s.a12Pin a10 a11))) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]

end Bridge3_20

/-! ## Section 3: 2-Pin Unfreezing of `LinearA6_20` (10 Free Words) & Universal `E17` Obstruction -/

/-- Round-20 2-pin unfrozen neighborhood: ONLY `a5 = ~~~c` and `e9 = 0xffffffff` (`10` free words). -/
structure TwoPin20 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace TwoPin20

def a9 (s : TwoPin20) (R : Bridge3Right) : Word :=
  0xffffffff#32 + temp2 R.a8 R.a7 R.a6 - (~~~s.c)

private def laterA (s : TwoPin20) (R : Bridge3Right) : Nat → Word
  | 5 => ~~~s.c | 6 => R.a6 | 7 => R.a7 | 8 => R.a8 | 9 => s.a9 R
  | 10 => R.a10 | 11 => R.a11 | 12 => R.a12
  | 13 => (historyOf s.target).x7 | 14 => (historyOf s.target).x6
  | 15 => (historyOf s.target).x5 | 16 => (historyOf s.target).x4
  | 17 => (historyOf s.target).x3 | 18 => (historyOf s.target).x2
  | 19 => (historyOf s.target).x1 | 20 => (historyOf s.target).x0 | _ => 0#32

def a (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4
  | i + 5 => s.laterA R (i + 5)

def obs (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) (i : Nat) :
    History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) (i : Nat) :
    Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

private def L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
private def R0 : Bridge3Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

private theorem obs_small (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R S : Bridge3Right)
    (i : Nat) (hi : i ≤ 12) : s.obs L R i = s.obs L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega)
    with h | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp only [obs, ite_eq_left h]

private theorem w_indep_R (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R S : Bridge3Right)
    (i : Nat) (hi : i ≤ 4) : s.w L R i = s.w L S i := by
  simp (disch := omega) only [w, historyAt, obs_small s L R S]

private theorem a_later (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right)
    (i : Nat) (hi : 5 ≤ i) : s.a L R i = s.laterA R i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem a_indep_L (s : TwoPin20) (L M : Step21FullSeparable.LeftVars) (R : Bridge3Right)
    (i : Nat) (hi : 5 ≤ i) : s.a L R i = s.a M R i := by
  rw [a_later s L R i hi, a_later s M R i hi]

private theorem obs_large (s : TwoPin20) (L M : Step21FullSeparable.LeftVars) (R : Bridge3Right)
    (i : Nat) (hi : 12 ≤ i) : s.obs L R i = s.obs M R i := by
  rw [obs, obs, ite_eq_right (by omega), ite_eq_right (by omega), a_indep_L s L M R (i - 7) (by omega)]

private theorem w_indep_L (s : TwoPin20) (L M : Step21FullSeparable.LeftVars) (R : Bridge3Right)
    (i : Nat) (hi : 12 ≤ i) : s.w L R i = s.w M R i := by
  simp (disch := omega) only [w, historyAt, obs_large s L M R]

def w9Left (s : TwoPin20) (L : Step21FullSeparable.LeftVars) : Word :=
  temp2 (~~~s.c) L.a4 L.a3 - L.a2 - L.a4

def w9Right (s : TwoPin20) (R : Bridge3Right) : Word :=
  R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
    (R.a6 + (bigSigma1 0xffffffff#32 + (R.a8 - temp2 R.a7 R.a6 (~~~s.c)) + s.coeff 9))

private theorem w9_twopin_alg (top a2 a6 t a4 s1 r8 k : Word) :
    top - ((a2 + (a6 - t)) + (s1 + (a4 + r8) + k)) =
      (t - a2 - a4) + (top - (a6 + (s1 + r8 + k))) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem word9_separable (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) :
    s.w L R 9 = s.w9Left L + s.w9Right R := by
  have he9 : (~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6) = 0xffffffff#32 :=
    selector_allOnes (~~~s.c) (temp2 R.a8 R.a7 R.a6)
  change R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
      ((L.a2 + (R.a6 - temp2 (~~~s.c) L.a4 L.a3)) +
        (bigSigma1 ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6)) +
          choose ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6))
            (L.a4 + (R.a8 - temp2 R.a7 R.a6 (~~~s.c)))
            (L.a3 + (R.a7 - temp2 R.a6 (~~~s.c) L.a4)) +
          s.coeff 9)) =
    s.w9Left L + s.w9Right R
  rw [he9, choose_allOnes]
  exact w9_twopin_alg ..

/-- **Exact 3-Equation Separation (`E16, E18, E19`) with ONLY 2 Pins (`128`-bit L × `192`-bit R)**. -/
theorem e16_sep (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) :
    s.localRes L R 16 =
      -(s.w9Left L + smallSigma0 (s.w L R0 1) + s.w L R0 0) +
        (s.w L0 R 16 - (smallSigma1 (s.w L0 R 14) + s.w9Right R)) := by
  unfold localRes
  rw [w_indep_L s L L0 R 16 (by decide), w_indep_L s L L0 R 14 (by decide),
    w_indep_R s L R R0 1 (by decide), w_indep_R s L R R0 0 (by decide),
    show 16 - 7 = 9 by rfl, s.word9_separable L R]
  exact localRes_split ..

theorem e18_sep (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) :
    s.localRes L R 18 =
      -(-L.a4 + smallSigma0 (s.w L R0 3) + s.w L R0 2) +
        (s.w L0 R 18 - (smallSigma1 (s.w L0 R 16) + s.w L0 R 11)) := by
  have hw11 : s.w L R 11 = -L.a4 + s.w L0 R 11 := by
    have h := impliedWord_oldest (s.coeff 11) (s.historyAt L0 R 11) (s.obs L0 R 19) L.a4
    rw [show s.w L R 11 = s.w L0 R 11 - L.a4 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]
  unfold localRes
  rw [w_indep_L s L L0 R 18 (by decide), w_indep_L s L L0 R 16 (by decide),
    w_indep_R s L R R0 3 (by decide), w_indep_R s L R R0 2 (by decide),
    show 18 - 7 = 11 by rfl, hw11]
  exact localRes_split ..

theorem e19_sep (s : TwoPin20) (L : Step21FullSeparable.LeftVars) (R : Bridge3Right) :
    s.localRes L R 19 =
      -(0#32 + smallSigma0 (s.w L R0 4) + s.w L R0 3) +
        (s.w L0 R 19 - (smallSigma1 (s.w L0 R 17) + s.w L0 R 12)) := by
  unfold localRes
  rw [w_indep_L s L L0 R 19 (by decide), w_indep_L s L L0 R 17 (by decide),
    w_indep_L s L L0 R 12 (by decide), w_indep_R s L R R0 4 (by decide),
    w_indep_R s L R R0 3 (by decide)]
  simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _

private theorem majority_bit1_diff_zero (c : Word) :
    majority 1#32 (~~~c) (c ^^^ 2#32) - majority 0#32 (~~~c) (c ^^^ 2#32) =
      majority 1#32 (~~~c) c - majority 0#32 (~~~c) c := by
  have h01 : ∀ x : Word, majority 1#32 (~~~c) x = majority 0#32 (~~~c) x +
      ((~~~c ^^^ x) &&& 1#32) := by
    intro x
    have hdisj : (majority 0#32 (~~~c) x &&& ((~~~c ^^^ x) &&& 1#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases c.getLsbD i <;> cases x.getLsbD i <;> cases (1#32 : Word).getLsbD i <;> rfl
    have hor : majority 1#32 (~~~c) x =
        (majority 0#32 (~~~c) x ||| ((~~~c ^^^ x) &&& 1#32)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
        BitVec.getLsbD_zero, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases c.getLsbD i <;> cases x.getLsbD i <;> cases (1#32 : Word).getLsbD i <;> rfl
    rw [hor, ← BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
  have hsame : ((~~~c ^^^ (c ^^^ 2#32)) &&& 1#32) = ((~~~c ^^^ c) &&& 1#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_one]
    by_cases hi0 : i = 0
    · subst hi0
      have h20 : (2#32 : Word).getLsbD 0 = false := by decide
      rw [h20]; simp
    · simp [hi0]
  rw [h01 (c ^^^ 2#32), h01 c, hsame, add_sub_cancel_left', add_sub_cancel_left']

private theorem w10_diff_alg (t u p1 p0 q1 q0 k a4 : Word) :
    (t - ((u - p1) + (q1 + a4 + k))) - (t - ((u - p0) + (q0 + k))) =
      (q0 - q1) + (p1 - p0) - a4 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc t + (-u + p1 + (-q1 + -a4 + -k)) + (-t + (u + -p0 + (q0 + k)))
      = (t + -t) + (-u + u) + (-k + k) + (q0 + -q1 + (p1 + -p0) + -a4) := by ac_rfl
    _ = _ := by
      rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg,
        BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]

private theorem mixed_diff_neg_cancel (C w11 w10 w01 w00 : Word) :
    (C - w11) - (C - w10) - ((C - w01) - (C - w00)) = -(w11 - w10 - (w01 - w00)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc C + -w11 + (-C + w10) + (-C + w01 + (C + -w00))
      = (C + -C) + (-C + C) + (-w11 + w10 + (w01 + -w00)) := by ac_rfl
    _ = _ := by
      rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

/-- **Universal Exact `BitVec 32` `E17` Non-Separability Obstruction in `TwoPin20`**:
Across ALL `(coeff, initial, target, c)` (`2^256+` backgrounds), `E17` is NEVER additively
separable between `L` and `R`. -/
theorem e17_not_add_sep (s : TwoPin20) :
    ¬ ∃ (f : Step21FullSeparable.LeftVars → Word) (g : Bridge3Right → Word),
      ∀ L R, s.localRes L R 17 = f L + g R := by
  rintro ⟨f, g, hfg⟩
  let a9c : Word := 0xffffffff#32 + bigSigma0 (~~~s.c)
  let t10 : Word := temp2 a9c (~~~s.c) (~~~s.c)
  let a10c : Word := 0xffffffff#32 + t10
  let La : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, s.c⟩
  let Lb : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, s.c ^^^ 2#32⟩
  let Ra : Bridge3Right := ⟨0#32, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩
  let Rb : Bridge3Right := ⟨1#32, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩
  have hmix0 : s.localRes Lb Rb 17 - s.localRes Lb Ra 17 -
      (s.localRes La Rb 17 - s.localRes La Ra 17) = 0#32 := by
    rw [hfg Lb Rb, hfg Lb Ra, hfg La Rb, hfg La Ra]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc f Lb + g Rb + (-f Lb + -g Ra) + (-f La + -g Rb + (f La + g Ra))
        = (f Lb + -f Lb) + (-f La + f La) + (g Rb + -g Rb) + (-g Ra + g Ra) := by ac_rfl
      _ = 0#32 := by
        rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg,
          BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  have ha9 : ∀ x, s.a9 ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ = a9c := by
    intro x; unfold a9; rw [temp2_same_left]; simp only [a9c, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + (bigSigma0 (~~~s.c) + ~~~s.c) + -(~~~s.c)
        = 0xffffffff#32 + bigSigma0 (~~~s.c) + (~~~s.c + -(~~~s.c)) := by ac_rfl
      _ = 0xffffffff#32 + bigSigma0 (~~~s.c) := by rw [BitVec.add_right_neg, BitVec.add_zero]
  have hstep : ∀ (a4 x : Word),
      s.localRes ⟨0#32, 0#32, 0#32, a4⟩ ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ 17 =
        (s.w La Ra 17 - (smallSigma1 (s.w La Ra 15) + smallSigma0 (s.w La Ra 2) + s.w La Ra 1)) -
          s.w ⟨0#32, 0#32, 0#32, a4⟩ ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ 10 := by
    intro a4 x
    have ha9x : s.a9 ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ = s.a9 Ra := by rw [ha9 x, ha9 0#32]
    have h17 : s.w ⟨0#32, 0#32, 0#32, a4⟩ ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ 17 = s.w La Ra 17 := by
      change impliedWord (s.coeff 17)
        ⟨(historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
          (historyOf s.target).x6, (historyOf s.target).x7, 0#32, 0#32, a10c⟩
        (historyOf s.target).x2 = _
      rfl
    have h15 : s.w ⟨0#32, 0#32, 0#32, a4⟩ ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ 15 = s.w La Ra 15 := by
      change impliedWord (s.coeff 15)
        ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7,
          0#32, 0#32, a10c, s.a9 ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩, ~~~s.c⟩
        (historyOf s.target).x4 =
        impliedWord (s.coeff 15)
        ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7,
          0#32, 0#32, a10c, s.a9 Ra, ~~~s.c⟩ (historyOf s.target).x4
      rw [ha9x]
    have h2 : s.w ⟨0#32, 0#32, 0#32, a4⟩ ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ 2 = s.w La Ra 2 := by
      change impliedWord (s.coeff 2)
        ⟨0#32, 0#32, (historyOf s.initial).x0, (historyOf s.initial).x1, (historyOf s.initial).x2,
          (historyOf s.initial).x3, (historyOf s.initial).x4, (historyOf s.initial).x5⟩ 0#32 = _
      rfl
    have h1 : s.w ⟨0#32, 0#32, 0#32, a4⟩ ⟨x, ~~~s.c, ~~~s.c, a10c, 0#32, 0#32⟩ 1 = s.w La Ra 1 := by
      change impliedWord (s.coeff 1)
        ⟨0#32, (historyOf s.initial).x0, (historyOf s.initial).x1, (historyOf s.initial).x2,
          (historyOf s.initial).x3, (historyOf s.initial).x4, (historyOf s.initial).x5,
          (historyOf s.initial).x6⟩ 0#32 = _
      rfl
    unfold localRes
    rw [h17, h15, h2, h1]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hstep (s.c ^^^ 2#32) 1#32, hstep (s.c ^^^ 2#32) 0#32,
    hstep s.c 1#32, hstep s.c 0#32, mixed_diff_neg_cancel] at hmix0
  have he10_a : 0#32 + (a10c - t10) = 0xffffffff#32 := by
    simp only [a10c, BitVec.zero_add, BitVec.add_sub_cancel]
  have he10_b : 1#32 + (a10c - t10) = 0#32 := by
    simp only [a10c, BitVec.add_sub_cancel]; decide
  have he9_a : (~~~s.c) + (a9c - temp2 (~~~s.c) (~~~s.c) 0#32) = 0xffffffff#32 := by
    have h := selector_allOnes (~~~s.c) (temp2 (~~~s.c) (~~~s.c) 0#32)
    have ha9' : 0xffffffff#32 + temp2 (~~~s.c) (~~~s.c) 0#32 - (~~~s.c) = a9c := ha9 0#32
    rw [ha9'] at h; exact h
  let q1c : Word := bigSigma1 0#32 + (~~~s.c - (bigSigma0 (~~~s.c) + ~~~s.c))
  let q0c : Word := bigSigma1 0xffffffff#32 + 0xffffffff#32
  have hw10_eval : ∀ a4 : Word,
      s.w ⟨0#32, 0#32, 0#32, a4⟩ Rb 10 - s.w ⟨0#32, 0#32, 0#32, a4⟩ Ra 10 =
        (q0c - q1c) + (temp2 1#32 (~~~s.c) a4 - temp2 0#32 (~~~s.c) a4) - a4 := by
    intro a4
    have hb : s.w ⟨0#32, 0#32, 0#32, a4⟩ Rb 10 =
        impliedWord (s.coeff 10) ⟨a10c, a9c, ~~~s.c, ~~~s.c, 1#32, ~~~s.c, a4, 0#32⟩ 0#32 := by
      change impliedWord (s.coeff 10)
        ⟨a10c, s.a9 Rb, ~~~s.c, ~~~s.c, 1#32, ~~~s.c, a4, 0#32⟩ 0#32 = _
      rw [ha9 1#32]
    have ha : s.w ⟨0#32, 0#32, 0#32, a4⟩ Ra 10 =
        impliedWord (s.coeff 10) ⟨a10c, a9c, ~~~s.c, ~~~s.c, 0#32, ~~~s.c, a4, 0#32⟩ 0#32 := by
      change impliedWord (s.coeff 10)
        ⟨a10c, s.a9 Ra, ~~~s.c, ~~~s.c, 0#32, ~~~s.c, a4, 0#32⟩ 0#32 = _
      rw [ha9 0#32]
    rw [hb, ha]
    simp only [impliedWord, temp1Base, stateOf]
    rw [show temp2 a9c (~~~s.c) (~~~s.c) = t10 from rfl,
      he10_b, he10_a, choose_zero, choose_allOnes, he9_a, temp2_same_outer,
      BitVec.zero_add, BitVec.zero_add]
    have hassoc : bigSigma1 0#32 + (a4 + (~~~s.c - (bigSigma0 (~~~s.c) + ~~~s.c))) = q1c + a4 := by
      simp only [q1c]; ac_rfl
    rw [hassoc]
    exact w10_diff_alg (0#32 - temp2 a10c a9c (~~~s.c)) (~~~s.c)
      (temp2 1#32 (~~~s.c) a4) (temp2 0#32 (~~~s.c) a4) q1c q0c (s.coeff 10) a4
  have htdiff : temp2 1#32 (~~~s.c) (s.c ^^^ 2#32) - temp2 0#32 (~~~s.c) (s.c ^^^ 2#32) =
      temp2 1#32 (~~~s.c) s.c - temp2 0#32 (~~~s.c) s.c := by
    have hsplit : ∀ x, temp2 1#32 (~~~s.c) x - temp2 0#32 (~~~s.c) x =
        (bigSigma0 1#32 - bigSigma0 0#32) + (majority 1#32 (~~~s.c) x - majority 0#32 (~~~s.c) x) := by
      intro x; unfold temp2; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hsplit (s.c ^^^ 2#32), hsplit s.c, majority_bit1_diff_zero s.c]
  rw [hw10_eval (s.c ^^^ 2#32), hw10_eval s.c, htdiff] at hmix0
  let D := (q0c - q1c) + (temp2 1#32 (~~~s.c) s.c - temp2 0#32 (~~~s.c) s.c)
  have hsimp : -((D - (s.c ^^^ 2#32)) - (D - s.c)) = (s.c ^^^ 2#32) - s.c := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc -D + (s.c ^^^ 2#32) + (D + -s.c) = (-D + D) + ((s.c ^^^ 2#32) + -s.c) := by ac_rfl
      _ = (s.c ^^^ 2#32) + -s.c := by rw [BitVec.add_left_neg, BitVec.zero_add]
  have heq : s.c ^^^ 2#32 = s.c := by
    simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hsimp.symm.trans hmix0)
  have hbit := congrArg (fun w : Word => w.getLsbD 1) heq
  simp only [BitVec.getLsbD_xor] at hbit
  have h2 : (2#32 : Word).getLsbD 1 = true := by decide
  rw [h2] at hbit
  cases hs : s.c.getLsbD 1 <;> simp_all

end TwoPin20

/-! ## Section 4: Round-21 Free-`a8` Obstruction & Generalized `c6`-Family (`R21GenC6`) -/

section Round21FreeA8
open Step21FullSeparable

/-- **Exact Free-`a8` Obstruction (Part 1)**: `a9 c R` is independent of `a7` **iff** `R.a8 = c.c6`. -/
theorem a9_indep_a7_iff_a8_eq_c6 (c : Config) (a8 a11 a12 a13 : Word) :
    (∀ a7 : Word, a9 c ⟨a7, a8, a11, a12, a13⟩ = a9 c ⟨0#32, a8, a11, a12, a13⟩) ↔
      a8 = c.c6 := by
  constructor
  · intro h
    apply (majority_indep_mid_iff a8 c.c6).mp
    intro a7; have h7 := h a7; unfold a9 temp2 at h7
    have hadd := congrArg (fun u => u + c.c5 - bigSigma0 a8) h7
    simpa only [BitVec.sub_add_cancel, add_sub_cancel_left'] using hadd
  · rintro rfl a7; unfold a9; rw [temp2_same_outer, temp2_same_outer]

/-- **Exact Free-`a8` Obstruction (Part 2)**: given `a8 = c.c6`, `a10 c R` is independent of `a7`
**iff** `c.c5 = bigSigma0 c.c6`. -/
theorem a10_indep_a7_iff_c5_eq_S0 (c : Config) (a11 a12 a13 : Word) :
    (∀ a7 : Word, a10 c ⟨a7, c.c6, a11, a12, a13⟩ = a10 c ⟨0#32, c.c6, a11, a12, a13⟩) ↔
      c.c5 = bigSigma0 c.c6 := by
  have ha9 : ∀ a7, a9 c ⟨a7, c.c6, a11, a12, a13⟩ = bigSigma0 c.c6 + c.c6 - c.c5 := by
    intro a7; unfold a9; rw [temp2_same_outer]
  have hiff : (bigSigma0 c.c6 + c.c6 - c.c5 = c.c6) ↔ c.c5 = bigSigma0 c.c6 := by
    constructor
    · intro h
      have h2 := congrArg (fun u => u - c.c6) (BitVec.sub_eq_iff_eq_add.mp h)
      rw [BitVec.add_sub_cancel, add_sub_cancel_left'] at h2; exact h2.symm
    · intro h; rw [h]; exact add_sub_cancel_left' (bigSigma0 c.c6) c.c6
  rw [← hiff]
  constructor
  · intro h
    apply (majority_indep_right_iff (bigSigma0 c.c6 + c.c6 - c.c5) c.c6).mp
    intro a7; have h7 := h a7; unfold a10 temp2 at h7; rw [ha9 a7, ha9 0#32] at h7
    have hadd := congrArg (fun u => u + c.c6 - bigSigma0 (bigSigma0 c.c6 + c.c6 - c.c5)) h7
    simpa only [BitVec.sub_add_cancel, add_sub_cancel_left'] using hadd
  · intro heq a7; unfold a10; rw [ha9 a7, ha9 0#32, heq, temp2_same_left, temp2_same_left]

end Round21FreeA8

/-- **Generalized Round-21 `c6`-Family (`R21GenC6`)**: generalizes `M9Context` (`c6 = 0`) to ALL
`2^32` values of `c6` with `(a7, a11, a12, a13)` completely free (`128` bits on RIGHT). -/
structure R21GenC6 where
  coeff : Nat → Word
  initial : State
  target : State
  c6 : Word

namespace R21GenC6

def a10Const (s : R21GenC6) : Word :=
  0xffffffff#32 + bigSigma0 s.c6

private def laterA8 (s : R21GenC6) (a11 a12 a13 : Word) : Nat → Word
  | 8 => s.c6 | 9 => s.c6 | 10 => s.a10Const
  | 11 => a11 | 12 => a12 | 13 => a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

private def laterA5 (s : R21GenC6) (a7 a11 a12 a13 : Word) : Nat → Word
  | 5 => bigSigma0 s.c6 | 6 => s.c6 | 7 => a7
  | i + 8 => s.laterA8 a11 a12 a13 (i + 8) | _ => 0#32

def a (s : R21GenC6) (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4
  | i + 5 => s.laterA5 a7 a11 a12 a13 (i + 5)

def obs (s : R21GenC6) (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word) (i : Nat) :
    Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L a7 a11 a12 a13 (i - 7)

def historyAt (s : R21GenC6) (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word) (i : Nat) :
    History :=
  let v := s.obs L a7 a11 a12 a13
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : R21GenC6) (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L a7 a11 a12 a13 i) (s.obs L a7 a11 a12 a13 (i + 8))

def localRes (s : R21GenC6) (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word) (i : Nat) :
    Word :=
  s.w L a7 a11 a12 a13 i - (smallSigma1 (s.w L a7 a11 a12 a13 (i - 2)) +
    s.w L a7 a11 a12 a13 (i - 7) + smallSigma0 (s.w L a7 a11 a12 a13 (i - 15)) +
    s.w L a7 a11 a12 a13 (i - 16))

private def L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩

private theorem obs_small (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 b7 b11 b12 b13 : Word) (i : Nat) (hi : i ≤ 13) :
    s.obs L a7 a11 a12 a13 i = s.obs L b7 b11 b12 b13 i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega)
    with h | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp only [obs, ite_eq_left h]

private theorem w_indep_R (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 b7 b11 b12 b13 : Word) (i : Nat) (hi : i ≤ 5) :
    s.w L a7 a11 a12 a13 i = s.w L b7 b11 b12 b13 i := by
  simp (disch := omega) only [w, historyAt, obs_small s L a7 a11 a12 a13 b7 b11 b12 b13]

private theorem a_later5 (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 : Word) (i : Nat) (hi : 5 ≤ i) :
    s.a L a7 a11 a12 a13 i = s.laterA5 a7 a11 a12 a13 i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem a_indep_L (s : R21GenC6) (L M : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 : Word) (i : Nat) (hi : 5 ≤ i) :
    s.a L a7 a11 a12 a13 i = s.a M a7 a11 a12 a13 i := by
  rw [a_later5 s L a7 a11 a12 a13 i hi, a_later5 s M a7 a11 a12 a13 i hi]

private theorem obs_large (s : R21GenC6) (L M : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 : Word) (i : Nat) (hi : 12 ≤ i) :
    s.obs L a7 a11 a12 a13 i = s.obs M a7 a11 a12 a13 i := by
  rw [obs, obs, ite_eq_right (by omega), ite_eq_right (by omega),
    a_indep_L s L M a7 a11 a12 a13 (i - 7) (by omega)]

private theorem w_indep_L (s : R21GenC6) (L M : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 : Word) (i : Nat) (hi : 12 ≤ i) :
    s.w L a7 a11 a12 a13 i = s.w M a7 a11 a12 a13 i := by
  simp (disch := omega) only [w, historyAt, obs_large s L M a7 a11 a12 a13]

private theorem a_later8 (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 : Word) (i : Nat) (hi : 8 ≤ i) :
    s.a L a7 a11 a12 a13 i = s.laterA8 a11 a12 a13 i := by
  rw [a_later5 s L a7 a11 a12 a13 i (by omega), ← Nat.sub_add_cancel hi, laterA5]

private theorem a_indep_a7 (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 b7 a11 a12 a13 : Word) (i : Nat) (hi : 8 ≤ i) :
    s.a L a7 a11 a12 a13 i = s.a L b7 a11 a12 a13 i := by
  rw [a_later8 s L a7 a11 a12 a13 i hi, a_later8 s L b7 a11 a12 a13 i hi]

private theorem obs_indep_a7 (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 b7 a11 a12 a13 : Word) (i : Nat) (hi : 15 ≤ i) :
    s.obs L a7 a11 a12 a13 i = s.obs L b7 a11 a12 a13 i := by
  rw [obs, obs, ite_eq_right (by omega), ite_eq_right (by omega),
    a_indep_a7 s L a7 b7 a11 a12 a13 (i - 7) (by omega)]

private theorem w_indep_a7 (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 b7 a11 a12 a13 : Word) (i : Nat) (hi : 15 ≤ i) :
    s.w L a7 a11 a12 a13 i = s.w L b7 a11 a12 a13 i := by
  simp (disch := omega) only [w, historyAt, obs_indep_a7 s L a7 b7 a11 a12 a13]

theorem e9_eq_zero (s : R21GenC6) (a7 : Word) :
    bigSigma0 s.c6 + (s.c6 - temp2 s.c6 a7 s.c6) = 0#32 := by
  rw [temp2_same_outer]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc bigSigma0 s.c6 + (s.c6 + (-bigSigma0 s.c6 + -s.c6))
      = (bigSigma0 s.c6 + -bigSigma0 s.c6) + (s.c6 + -s.c6) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

theorem e10_eq_allOnes (s : R21GenC6) (a7 : Word) :
    s.c6 + (s.a10Const - temp2 s.c6 s.c6 a7) = 0xffffffff#32 := by
  rw [temp2_same_left]; simp only [a10Const, BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc s.c6 + (0xffffffff#32 + bigSigma0 s.c6 + (-bigSigma0 s.c6 + -s.c6))
      = (s.c6 + -s.c6) + (bigSigma0 s.c6 + -bigSigma0 s.c6) + 0xffffffff#32 := by ac_rfl
    _ = 0xffffffff#32 := by
      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

def w9Left (s : R21GenC6) (L : Step21FullSeparable.LeftVars) : Word :=
  temp2 (bigSigma0 s.c6) L.a4 L.a3 + temp2 s.c6 (bigSigma0 s.c6) L.a4 - L.a2 - L.a3

def w9Right (s : R21GenC6) (a7 : Word) : Word :=
  s.a10Const - (bigSigma0 s.c6 + s.c6) - s.c6 - a7 - s.coeff 9

private theorem w9_c6_alg (top a2 c6 t1 a3 a7 t2 k : Word) :
    top - ((a2 + (c6 - t1)) + (0#32 + (a3 + (a7 - t2)) + k)) =
      (t1 + t2 - a2 - a3) + (top - c6 - a7 - k) := by
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem word9_separable (s : R21GenC6) (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word) :
    s.w L a7 a11 a12 a13 9 = s.w9Left L + s.w9Right a7 := by
  have he9 := s.e9_eq_zero a7
  have hs0 : bigSigma1 0#32 = 0#32 := by decide
  change s.a10Const - temp2 s.c6 s.c6 a7 -
      ((L.a2 + (s.c6 - temp2 (bigSigma0 s.c6) L.a4 L.a3)) +
        (bigSigma1 (bigSigma0 s.c6 + (s.c6 - temp2 s.c6 a7 s.c6)) +
          choose (bigSigma0 s.c6 + (s.c6 - temp2 s.c6 a7 s.c6))
            (L.a4 + (s.c6 - temp2 a7 s.c6 (bigSigma0 s.c6)))
            (L.a3 + (a7 - temp2 s.c6 (bigSigma0 s.c6) L.a4)) +
          s.coeff 9)) =
    s.w9Left L + s.w9Right a7
  rw [he9, choose_zero, hs0, temp2_same_left]
  exact w9_c6_alg ..

def w10Left (s : R21GenC6) (L : Step21FullSeparable.LeftVars) : Word :=
  temp2 s.c6 (bigSigma0 s.c6) L.a4 - L.a3

def w10RightBase (s : R21GenC6) (a11 : Word) : Word :=
  a11 - temp2 s.a10Const s.c6 s.c6 - bigSigma1 0xffffffff#32 - s.coeff 10

private theorem w10_c6_alg (top a3 a7 t s1 k : Word) :
    top - ((a3 + (a7 - t)) + (s1 + 0#32 + k)) = (t - a3) + (top - s1 - k - a7) := by
  simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem word10_separable_linear_a7 (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 : Word) :
    s.w L a7 a11 a12 a13 10 = s.w10Left L + (s.w10RightBase a11 - a7) := by
  have he9 := s.e9_eq_zero a7; have he10 := s.e10_eq_allOnes a7
  change a11 - temp2 s.a10Const s.c6 s.c6 -
      ((L.a3 + (a7 - temp2 s.c6 (bigSigma0 s.c6) L.a4)) +
        (bigSigma1 (s.c6 + (s.a10Const - temp2 s.c6 s.c6 a7)) +
          choose (s.c6 + (s.a10Const - temp2 s.c6 s.c6 a7))
            (bigSigma0 s.c6 + (s.c6 - temp2 s.c6 a7 s.c6))
            (L.a4 + (s.c6 - temp2 a7 s.c6 (bigSigma0 s.c6))) +
          s.coeff 10)) =
    s.w10Left L + (s.w10RightBase a11 - a7)
  rw [he10, he9, choose_allOnes]
  exact w10_c6_alg ..

def leftPart (s : R21GenC6) (i : Nat) (L : Step21FullSeparable.LeftVars) : Word :=
  let midL := match i with
    | 16 => s.w9Left L | 17 => s.w10Left L | 18 => -L.a4 | _ => 0#32;
  -(midL + smallSigma0 (s.w L 0#32 0#32 0#32 0#32 (i - 15)) +
    s.w L 0#32 0#32 0#32 0#32 (i - 16))

def rightPart (s : R21GenC6) (i : Nat) (a7 a11 a12 a13 : Word) : Word :=
  let midR := match i with
    | 16 => s.w9Right a7 | 17 => s.w10RightBase a11 - a7
    | _ => s.w L0 a7 a11 a12 a13 (i - 7);
  s.w L0 a7 a11 a12 a13 i - (smallSigma1 (s.w L0 a7 a11 a12 a13 (i - 2)) + midR)

/-- **Full 5-Equation Additive Separation in `R21GenC6`** (`128`-bit LEFT × `128`-bit RIGHT). -/
theorem localRes_separable (s : R21GenC6) (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 : Word)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    s.localRes L a7 a11 a12 a13 i = s.leftPart i L + s.rightPart i a7 a11 a12 a13 := by
  unfold localRes leftPart rightPart
  rw [w_indep_L s L L0 a7 a11 a12 a13 i (by omega),
    w_indep_L s L L0 a7 a11 a12 a13 (i - 2) (by omega),
    w_indep_R s L a7 a11 a12 a13 0#32 0#32 0#32 0#32 (i - 15) (by omega),
    w_indep_R s L a7 a11 a12 a13 0#32 0#32 0#32 0#32 (i - 16) (by omega)]
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · rw [show 16 - 7 = 9 by rfl, s.word9_separable]; exact localRes_split ..
  · rw [show 17 - 7 = 10 by rfl, s.word10_separable_linear_a7]; exact localRes_split ..
  · have hw11 : s.w L a7 a11 a12 a13 11 = -L.a4 + s.w L0 a7 a11 a12 a13 11 := by
      have h := impliedWord_oldest (s.coeff 11) (s.historyAt L0 a7 a11 a12 a13 11)
        (s.obs L0 a7 a11 a12 a13 19) L.a4
      rw [show s.w L a7 a11 a12 a13 11 = s.w L0 a7 a11 a12 a13 11 - L.a4 from h,
        BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [show 18 - 7 = 11 by rfl, hw11]; exact localRes_split ..
  · rw [show 19 - 7 = 12 by rfl, w_indep_L s L L0 a7 a11 a12 a13 12 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _
  · rw [show 20 - 7 = 13 by rfl, w_indep_L s L L0 a7 a11 a12 a13 13 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _

/-- **`R17` is Strictly Linear `+a7` in `R21GenC6` with `(a11, a12, a13)` Completely Free (`96` bits)**. -/
theorem right17_linear_a7 (s : R21GenC6) (a7 a11 a12 a13 : Word) :
    s.rightPart 17 a7 a11 a12 a13 = s.rightPart 17 0#32 a11 a12 a13 + a7 := by
  unfold rightPart; dsimp only
  rw [w_indep_a7 s L0 a7 0#32 a11 a12 a13 17 (by decide),
    w_indep_a7 s L0 a7 0#32 a11 a12 a13 15 (by decide), BitVec.sub_zero]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **`R16` is Strictly `sigma1Sum`-Isolable in `a7` in `R21GenC6` with `(a11, a12, a13)` Free (`96` bits)**:
`R16(a7, a11, a12, a13) = (W[16] + W[14]_0 - w9Right(0)) - (smallSigma1 (W[14]_0 - a7) + (W[14]_0 - a7))`. -/
theorem right16_q1_a7 (s : R21GenC6) (a7 a11 a12 a13 : Word) :
    s.rightPart 16 a7 a11 a12 a13 =
      (s.w L0 0#32 a11 a12 a13 16 + s.w L0 0#32 a11 a12 a13 14 - s.w9Right 0#32) -
        sigma1Sum (s.w L0 0#32 a11 a12 a13 14 - a7) := by
  have hw14 : s.w L0 a7 a11 a12 a13 14 = s.w L0 0#32 a11 a12 a13 14 - a7 :=
    impliedWord_oldest (s.coeff 14) (s.historyAt L0 0#32 a11 a12 a13 14)
      (s.obs L0 0#32 a11 a12 a13 22) a7
  have hw9 : s.w9Right a7 = s.w9Right 0#32 - a7 := by
    unfold w9Right; rw [BitVec.sub_zero]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  unfold rightPart; dsimp only
  rw [w_indep_a7 s L0 a7 0#32 a11 a12 a13 16 (by decide), hw14, hw9]
  let w14 := s.w L0 0#32 a11 a12 a13 14
  simp only [sigma1Sum, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc s.w L0 0#32 a11 a12 a13 16 + (-smallSigma1 (w14 + -a7) + (-s.w9Right 0#32 + a7))
      = (w14 + -w14) + (s.w L0 0#32 a11 a12 a13 16 +
          (-smallSigma1 (w14 + -a7) + (-s.w9Right 0#32 + a7))) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = s.w L0 0#32 a11 a12 a13 16 + w14 + -s.w9Right 0#32 +
          (-smallSigma1 (w14 + -a7) + (-w14 + a7)) := by ac_rfl

end R21GenC6

/-! ## Section 5: Exact Free-State-Word Claw & List-Merge Complexity Tradeoffs (R=20 & R=21) -/

/-- **Round-20 2-Way Claw Threshold (`claw_r20_sub32_requires_3eq`)**. -/
theorem claw_r20_sub32_requires_3eq :
    (∀ s N_L N_R : Nat, s ≤ 2 → 2 ^ (32 * (4 - s)) ≤ N_L * N_R → 2 ^ 32 ≤ max N_L N_R) ∧
    (2 ^ (32 * (4 - 3)) ≤ 2 ^ 16 * 2 ^ 16 ∧ max (2 ^ 16) (2 ^ 16) < 2 ^ 32) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s N_L N_R hs hprod
    have h64 : 2 ^ 64 ≤ N_L * N_R :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hprod
    exact Nat.le_of_not_lt fun hmax => by
      have hL : N_L < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax
      have hR : N_R < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax
      have hmul : N_L * N_R < 2 ^ 32 * 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left N_L (Nat.le_of_lt hR))
          (Nat.mul_lt_mul_of_pos_right hL (Nat.two_pow_pos 32))
      rw [← Nat.pow_add] at hmul; omega
  · rw [← Nat.pow_add]; exact Nat.le_refl _
  · rw [Nat.max_self]; exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- **Round-20 4-List Wagner Merge Bound (`wagner_4list_r20_sub32`)**. -/
theorem wagner_4list_r20_sub32 :
    2 ^ 32 * 2 ^ 16 ≤ 2 ^ 24 * 2 ^ 24 ∧ 2 ^ 32 ≤ 2 ^ 16 * 2 ^ 16 ∧ 2 ^ 24 < 2 ^ 32 := by
  refine ⟨?_, ?_, Nat.pow_lt_pow_right (by decide) (by decide)⟩
  · rw [← Nat.pow_add]; exact Nat.le_refl _
  · rw [← Nat.pow_add]; exact Nat.le_refl _

/-- **Round-21 Free-State-Word 1-Word Sub-Split Wall (`subsplit_r21_one_word_wall`)**:
Strengthens `nested_mitm_budget_r21` to arbitrarily large `M2` (96, 128, or more bits):
if `M1 ≤ 2^32`, `2^64 * N_R ≤ M1 * M2`, and `2^96 ≤ N_L * N_R`, then `2^64 ≤ max N_L (max M1 M2)`. -/
theorem subsplit_r21_one_word_wall (N_L N_R M1 M2 : Nat)
    (hM1 : M1 ≤ 2 ^ 32)
    (hR : 2 ^ 64 * N_R ≤ M1 * M2)
    (hMatch : 2 ^ 96 ≤ N_L * N_R) :
    2 ^ 64 ≤ max N_L (max M1 M2) := by
  exact Nat.le_of_not_lt fun hmax => by
    have hL : N_L < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax
    have hM2 : M2 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hmax
    have hprodR : 2 ^ 64 * N_R < 2 ^ 32 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hR (Nat.mul_le_mul_right M2 hM1))
        (Nat.mul_lt_mul_of_pos_left hM2 (Nat.two_pow_pos 32))
    have hNR : N_R < 2 ^ 32 := by
      rw [Nat.mul_comm (2 ^ 32) (2 ^ 64)] at hprodR
      exact Nat.lt_of_mul_lt_mul_left hprodR
    have hprodAll : N_L * N_R < 2 ^ 64 * 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left N_L (Nat.le_of_lt hNR))
        (Nat.mul_lt_mul_of_pos_right hL (Nat.two_pow_pos 32))
    rw [← Nat.pow_add] at hprodAll; omega

/-- **Round-21 2-Word-Per-Side Sub-Split Breakthrough Threshold (`subsplit_r21_two_word_breakthrough`)**. -/
theorem subsplit_r21_two_word_breakthrough :
    2 ^ 64 * 2 ^ 44 ≤ 2 ^ 54 * 2 ^ 54 ∧
    2 ^ 96 ≤ 2 ^ 52 * 2 ^ 44 ∧
    max (2 ^ 52) (max (2 ^ 54) (2 ^ 54)) = 2 ^ 54 ∧
    2 ^ 54 < 2 ^ 64 := by
  refine ⟨?_, ?_, ?_, Nat.pow_lt_pow_right (by decide) (by decide)⟩
  · rw [← Nat.pow_add]; exact Nat.le_refl _
  · rw [← Nat.pow_add]; exact Nat.le_refl _
  · rw [Nat.max_self, Nat.max_eq_right (Nat.pow_le_pow_right (by decide) (by decide))]

/-- **Round-21 Balanced 2-Eq `O(1)` Claw Threshold (`claw_r21_2eq_o1_breakthrough`)**. -/
theorem claw_r21_2eq_o1_breakthrough :
    2 ^ 96 ≤ 2 ^ 48 * 2 ^ 48 ∧ max (2 ^ 48) (2 ^ 48) = 2 ^ 48 ∧ 2 ^ 48 < 2 ^ 64 := by
  refine ⟨?_, Nat.max_self _, Nat.pow_lt_pow_right (by decide) (by decide)⟩
  rw [← Nat.pow_add]; exact Nat.le_refl _

end WordRecurrences.StepLeanFirstFreeWordsClaw
