import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step19FiberAlgebra
import StepSatCarryElim

namespace WordRecurrences.Step20CrossSigmaAndLinearA6

private def historyWord (h : History) : Nat → Word
  | 0 => h.x0
  | 1 => h.x1
  | 2 => h.x2
  | 3 => h.x3
  | 4 => h.x4
  | 5 => h.x5
  | 6 => h.x6
  | 7 => h.x7
  | _ => 0

/-! ### Bit-level `choose`, `majority`, and `BitVec` cancellation helpers -/

private theorem choose_zero (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

private theorem choose_allOnes (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_same (e f : Word) : choose e f f = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> rfl

private theorem majority_repeat_left (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_repeat_right (x y : Word) : majority x y y = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_repeat_outer (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_left (c y : Word) : majority (~~~c) y c = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_right (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_zero_allOnes (x : Word) : majority x 0#32 0xffffffff#32 = x := by
  have hnot : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
  rw [← hnot]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

private theorem add_not_self (y : Word) : y + ~~~y = 0xffffffff#32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : y.toNat < 2 ^ 32 := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 32 - 1 - y.toNat := by
    simp only [BitVec.toNat_not]
  simp only [BitVec.toNat_add, hnot]
  have hpow : (0xffffffff#32 : Word).toNat = 2 ^ 32 - 1 := by decide
  rw [hpow]
  omega

private theorem bigSigma0_zero : bigSigma0 0#32 = 0#32 := by decide

private theorem bigSigma1_zero : bigSigma1 0#32 = 0#32 := by decide

private theorem temp2_repeat_left (x y : Word) : temp2 x x y = bigSigma0 x + x := by
  simp only [temp2, majority_repeat_left]

private theorem temp2_repeat_right (x y : Word) : temp2 x y y = bigSigma0 x + y := by
  simp only [temp2, majority_repeat_right]

private theorem temp2_repeat_outer (x y : Word) : temp2 x y x = bigSigma0 x + x := by
  simp only [temp2, majority_repeat_outer]

private theorem temp2_comp_outer_left (c y : Word) : temp2 (~~~c) y c = bigSigma0 (~~~c) + y := by
  simp only [temp2, majority_comp_outer_left]

private theorem temp2_comp_outer_right (c y : Word) : temp2 c y (~~~c) = bigSigma0 c + y := by
  simp only [temp2, majority_comp_outer_right]

private theorem temp2_zero_left (y : Word) : temp2 0#32 0#32 y = 0#32 := by
  simp only [temp2_repeat_left, bigSigma0_zero, BitVec.add_zero]

private theorem temp2_zero_outer (y : Word) : temp2 0#32 y 0#32 = 0#32 := by
  simp only [temp2_repeat_outer, bigSigma0_zero, BitVec.add_zero]

private theorem temp2_zero_right (x : Word) : temp2 x 0#32 0#32 = bigSigma0 x := by
  simp only [temp2_repeat_right, BitVec.add_zero]

private theorem temp2_x_zero_allOnes (x : Word) :
    temp2 x 0#32 0xffffffff#32 = bigSigma0 x + x := by
  simp only [temp2, majority_zero_allOnes]

private theorem selector_allOnes_cancel (x y : Word) :
    x + ((0xffffffff#32 + y - x) - y) = 0xffffffff#32 := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    x + (0xffffffff#32 + y + -x + -y) = 0xffffffff#32 + (x + -x) + (y + -y) := by ac_rfl
    _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem selector_zero_cancel (x y : Word) :
    x + ((y - x) - y) = 0#32 := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    x + (y + -x + -y) = (x + -x) + (y + -y) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  constructor
  · intro h
    simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h
  · intro h
    rw [h, BitVec.sub_self]

private theorem add_eq_zero_iff (x y : Word) : x + y = 0#32 ↔ y = -x := by
  constructor
  · intro h
    calc
      y = -x + (x + y) := by
        rw [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]
      _ = -x + 0#32 := by rw [h]
      _ = -x := BitVec.add_zero (-x)
  · intro h
    rw [h, BitVec.add_right_neg]

/-! ### Part 1: Five Exact Cross-Sigma Kill Laws inside `impliedWord` (`CS-1..CS-5`)

These laws break all four previously unkillable single-word offsets `d ∈ {0, 1, 2, 4}`
inside a single `impliedWord` via GF(2)-invertible cross-sigma cancellations. -/

/-- Auxiliary `d = 4` coordinate for Law CS-1 (`S0 ↔ S1` cancellation). -/
def cs1D4 (c x : Word) : Word :=
  StepSatCarryElim.bigSigma1Inv (~~~bigSigma0 x) - x + temp2 c c c

/-- History template for Law CS-1 on offsets `{0, 4, 7}`. -/
def cs1History (c v x : Word) : History :=
  ⟨x, c, c, c, cs1D4 c x, c, c, bigSigma0 (cs1D4 c x) + v⟩

/-- **Law CS-1 (`{0, 4, 7}`, `S0 ↔ S1`)**: setting `x4 = S1⁻¹(~S0(x)) - x + T2(c,c,c)`
    forces `S0(x) + S1(e_j) = 0xffffffff`, while `x7 = S0(x4) + v` absorbs `e_{j-3}`
    and `e_{j-1} = e_{j-2}` kills `e_j` inside `Ch`. -/
theorem impliedWord_cs1_s0_s1_kill (k c v nxt x : Word) :
    impliedWord k (cs1History c v x) nxt = impliedWord k (cs1History c v 0#32) nxt := by
  have he (z : Word) : cs1D4 c z + (z - temp2 c c c) =
      StepSatCarryElim.bigSigma1Inv (~~~bigSigma0 z) := by
    simp only [cs1D4, BitVec.sub_eq_add_neg]
    calc
      StepSatCarryElim.bigSigma1Inv (~~~bigSigma0 z) + -z + temp2 c c c + (z + -temp2 c c c)
        = StepSatCarryElim.bigSigma1Inv (~~~bigSigma0 z) + (-z + z) +
            (temp2 c c c + -temp2 c c c) := by ac_rfl
      _ = StepSatCarryElim.bigSigma1Inv (~~~bigSigma0 z) := by
        simp only [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_zero]
  have hh (z : Word) :
      bigSigma0 (cs1D4 c z) + v + (c - temp2 (cs1D4 c z) c c) = v := by
    rw [temp2_repeat_right]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc
      bigSigma0 (cs1D4 c z) + v + (c + (-bigSigma0 (cs1D4 c z) + -c))
        = v + (bigSigma0 (cs1D4 c z) + -bigSigma0 (cs1D4 c z)) + (c + -c) := by ac_rfl
      _ = v := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  have heval (z : Word) :
      impliedWord k (cs1History c v z) nxt =
        nxt - (c + v + (0xffffffff#32 + (c + (c - (bigSigma0 c + c))) + k)) := by
    simp only [impliedWord, cs1History, temp1Base, stateOf]
    rw [he z, StepSatCarryElim.bigSigma1_inv,
      temp2_repeat_right z c, temp2_repeat_left c (cs1D4 c z), temp2_repeat_outer c (cs1D4 c z),
      choose_same, hh z]
    have hsum : bigSigma0 z + ~~~bigSigma0 z = 0xffffffff#32 := add_not_self (bigSigma0 z)
    have hpack (N A B C D F K : Word) (h : A + B = 0xffffffff#32) :
        N - (A + C) - (D + (B + F + K)) = N - (C + D + (0xffffffff#32 + F + K)) := by
      rw [← h]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    exact hpack nxt (bigSigma0 z) (~~~bigSigma0 z) c v (c + (c - (bigSigma0 c + c))) k hsum
  rw [heval x, heval 0#32]

/-- History template for Law CS-2a (pure 2-word `{2, 5}` cross-sigma kill). -/
def cs2aHistory (u x7 x : Word) : History :=
  ⟨0#32, 0#32, x, 0#32, 0xffffffff#32, bigSigma0 x + x + u, 0xffffffff#32, x7⟩

/-- **Law CS-2a (pure 2-word `{2, 5}`)**: setting `x2 = x, x5 = S0(x) + x + u` with
    `x0=x1=x3=0, x4=x6=0xffffffff` kills offset `d = 2` with zero `d = -1` or `d = 7` absorption. -/
theorem impliedWord_cs2a_d2_d5_kill (k u x7 nxt x : Word) :
    impliedWord k (cs2aHistory u x7 x) nxt = impliedWord k (cs2aHistory u x7 0#32) nxt := by
  have he (z : Word) : 0xffffffff#32 + (0#32 - temp2 0#32 z 0#32) = 0xffffffff#32 := by
    rw [temp2_zero_outer]
    decide
  have hf (z : Word) :
      bigSigma0 z + z + u + (0#32 - temp2 z 0#32 0xffffffff#32) = u := by
    rw [temp2_x_zero_allOnes]
    simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_add]
    calc
      bigSigma0 z + z + u + (-bigSigma0 z + -z) =
          u + (bigSigma0 z + -bigSigma0 z) + (z + -z) := by ac_rfl
      _ = u := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  have heval (z : Word) :
      impliedWord k (cs2aHistory u x7 z) nxt =
        nxt - 0#32 -
          (x7 + (0#32 - (bigSigma0 0xffffffff#32 + 0xffffffff#32)) +
            (bigSigma1 0xffffffff#32 + u + k)) := by
    simp only [impliedWord, cs2aHistory, temp1Base, stateOf]
    rw [he z, choose_allOnes, hf z, temp2_zero_left z,
      temp2_repeat_outer 0xffffffff#32 (bigSigma0 z + z + u)]
  rw [heval x, heval 0#32]

/-- History template for Law CS-3 (`{1, 4, 7}` cross-sigma kill for `d = 1`). -/
def cs3History (c v x : Word) : History :=
  ⟨c, x, c, c, bigSigma0 x, c, c, bigSigma0 (bigSigma0 x) + v⟩

/-- **Law CS-3 (`{1, 4, 7}`)**: setting `x1 = x, x4 = S0(x), x7 = S0(S0(x)) + v` forces
    `e_j = 0`, killing `x` in `T2`, `Ch`, `S1`, and `e_{j-3}` simultaneously. -/
theorem impliedWord_cs3_d1_d4_d7_kill (k c v nxt x : Word) :
    impliedWord k (cs3History c v x) nxt = impliedWord k (cs3History c v 0#32) nxt := by
  have he (z : Word) : bigSigma0 z + (c - temp2 z c c) = 0#32 := by
    rw [temp2_repeat_right]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc
      bigSigma0 z + (c + (-bigSigma0 z + -c)) =
          (bigSigma0 z + -bigSigma0 z) + (c + -c) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  have hh (z : Word) :
      bigSigma0 (bigSigma0 z) + v + (c - temp2 (bigSigma0 z) c c) = v := by
    rw [temp2_repeat_right]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc
      bigSigma0 (bigSigma0 z) + v + (c + (-bigSigma0 (bigSigma0 z) + -c)) =
          v + (bigSigma0 (bigSigma0 z) + -bigSigma0 (bigSigma0 z)) + (c + -c) := by ac_rfl
      _ = v := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  have heval (z : Word) :
      impliedWord k (cs3History c v z) nxt =
        nxt - (bigSigma0 c + c) - (v + (bigSigma1 0#32 + (c + (c - (bigSigma0 c + c))) + k)) := by
    simp only [impliedWord, cs3History, temp1Base, stateOf]
    rw [he z, choose_zero, temp2_repeat_outer c z, temp2_repeat_outer c (bigSigma0 z), hh z]
  rw [heval x, heval 0#32]

/-- History template for Law CS-4 (pure 2-word `{4, 7}` cross-sigma kill for `d = 4`). -/
def cs4History (u x : Word) : History :=
  ⟨0#32, 0#32, 0#32, 0#32, x, 0#32, 0#32, bigSigma0 x - bigSigma1 x + u⟩

/-- **Law CS-4 (pure 2-word `{4, 7}`)**: setting `x4 = x, x7 = S0(x) - S1(x) + u` kills
    offset `d = 4` by canceling both `S0(x)` in `e_{j-3}` and `S1(x)` in `temp1Base`. -/
theorem impliedWord_cs4_d4_d7_kill (k u nxt x : Word) :
    impliedWord k (cs4History u x) nxt = impliedWord k (cs4History u 0#32) nxt := by
  have heval (z : Word) :
      impliedWord k (cs4History u z) nxt = nxt - (u + k) := by
    simp only [impliedWord, cs4History, temp1Base, stateOf]
    rw [temp2_zero_left 0#32, temp2_zero_left z, temp2_zero_outer z, temp2_zero_right z]
    have h0 : (0#32 : Word) + (0#32 - 0#32) = 0#32 := by decide
    have hz : z + (0#32 - 0#32) = z := by
      simp only [BitVec.sub_self, BitVec.add_zero]
    rw [h0, hz, choose_same]
    simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_zero, BitVec.neg_zero]
    have hc : bigSigma0 z + -bigSigma1 z + u + -bigSigma0 z + (bigSigma1 z + k) = u + k := by
      calc
        bigSigma0 z + -bigSigma1 z + u + -bigSigma0 z + (bigSigma1 z + k) =
            (bigSigma0 z + -bigSigma0 z) + (-bigSigma1 z + bigSigma1 z) + (u + k) := by ac_rfl
        _ = u + k := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
    rw [hc]
  rw [heval x, heval 0#32]

/-- History template for Law CS-5 (pure 2-word `{0, 7}` cross-sigma kill for `d = 0`). -/
def cs5History (u x : Word) : History :=
  ⟨x, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, -bigSigma0 x - bigSigma1 x + u⟩

/-- **Law CS-5 (pure 2-word `{0, 7}`)**: setting `x0 = x, x7 = -S0(x) - S1(x) + u` kills
    offset `d = 0` by absorbing both `S0(x)` and `S1(x)` linearly in `x7`. -/
theorem impliedWord_cs5_d0_d7_kill (k u nxt x : Word) :
    impliedWord k (cs5History u x) nxt = impliedWord k (cs5History u 0#32) nxt := by
  have heval (z : Word) :
      impliedWord k (cs5History u z) nxt = nxt - (u + k) := by
    simp only [impliedWord, cs5History, temp1Base, stateOf]
    rw [temp2_zero_right z, temp2_zero_left 0#32]
    have h0 : (0#32 : Word) + (0#32 - 0#32) = 0#32 := by decide
    have hz : (0#32 : Word) + (z - 0#32) = z := by
      simp only [BitVec.sub_zero, BitVec.zero_add]
    rw [h0, hz, choose_same]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_zero, BitVec.neg_zero,
      BitVec.neg_add, BitVec.neg_neg]
    calc
      nxt + -bigSigma0 z + (bigSigma0 z + bigSigma1 z + -u + (-bigSigma1 z + -k)) =
          nxt + (-bigSigma0 z + bigSigma0 z) + (bigSigma1 z + -bigSigma1 z) + (-u + -k) := by ac_rfl
      _ = nxt + (-u + -k) := by
        simp only [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_zero]
  rw [heval x, heval 0#32]

/-! ### Part 2: `CompKill20-LinearA6` (`e9 = -1, e11 = -1, e12 = 0`, `a10` COMPLETELY FREE)

Relaxing `C10 = 0` frees `a10` completely while keeping `w9` and `w11` independent of `a6`.
Flipping `e12 = 0xffffffff → 0` turns `w12` into `w12(0) - a6`, so `localRes 19` becomes
exact affine `+a6` (eliminating the Stage-3 bit-peel and its `63.2%` root-existence attrition). -/

def a9Free (c : Word) : Word :=
  0xffffffff#32 + (bigSigma0 c + c) - (~~~c)

def a11Free (c a10 : Word) : Word :=
  0xffffffff#32 + temp2 a10 (a9Free c) c - c

def a12LinearA6 (c a10 : Word) : Word :=
  temp2 (a11Free c a10) a10 (a9Free c) - c

private theorem e9_free_cancel (c a6 : Word) :
    ~~~c + (a9Free c - temp2 c c a6) = 0xffffffff#32 := by
  rw [temp2_repeat_left]
  exact selector_allOnes_cancel (~~~c) (bigSigma0 c + c)

private theorem e11_free_cancel (c a10 : Word) :
    c + (a11Free c a10 - temp2 a10 (a9Free c) c) = 0xffffffff#32 :=
  selector_allOnes_cancel c (temp2 a10 (a9Free c) c)

private theorem e12_linear_cancel (c a10 : Word) :
    c + (a12LinearA6 c a10 - temp2 (a11Free c a10) a10 (a9Free c)) = 0#32 :=
  selector_zero_cancel c (temp2 (a11Free c a10) a10 (a9Free c))

private theorem w9_affine_a2_freeA10 (k c a10 a2 a4 a6 : Word) :
    impliedWord k ⟨a9Free c, c, c, a6, ~~~c, a4, c, a2⟩ a10 =
      impliedWord k ⟨a9Free c, c, c, 0, ~~~c, 0, c, 0⟩ a10 - a2 := by
  have he9 : ~~~c + (a9Free c - temp2 c c a6) = 0xffffffff#32 := e9_free_cancel c a6
  have he9_0 : ~~~c + (a9Free c - temp2 c c 0) = 0xffffffff#32 := e9_free_cancel c 0
  have cancel (T A B C D K a2 a4 a6 : Word) :
      T - (a2 + (a6 - (A + a4)) + (B + (a4 + (C - (D + a6))) + K)) =
        T - (0 + (0 - (A + 0)) + (B + (0 + (C - (D + 0))) + K)) - a2 := by
    have hz : (0 : Word) = 0#32 := rfl
    simp only [hz, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
      BitVec.zero_add, BitVec.add_zero]
    calc
      T + (-a2 + (-a6 + (A + a4)) + (-B + (-a4 + (-C + (D + a6))) + -K))
        = (a6 + -a6) + (a4 + -a4) + (T + (A + (-B + (-C + D) + -K)) + -a2) := by ac_rfl
      _ = _ := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he9, he9_0, choose_allOnes, choose_allOnes,
    temp2_comp_outer_left, temp2_comp_outer_left,
    temp2_comp_outer_right, temp2_comp_outer_right]
  exact cancel (a10 - temp2 (a9Free c) c c) (bigSigma0 (~~~c))
    (bigSigma1 0xffffffff#32) c (bigSigma0 c) k a2 a4 a6

private theorem w11_affine_a4_freeA10 (k c a10 a4 a6 : Word) :
    impliedWord k ⟨a11Free c a10, a10, a9Free c, c, c, a6, ~~~c, a4⟩ (a12LinearA6 c a10) =
      impliedWord k ⟨a11Free c a10, a10, a9Free c, c, c, 0, ~~~c, 0⟩ (a12LinearA6 c a10) - a4 := by
  have he11 : c + (a11Free c a10 - temp2 a10 (a9Free c) c) = 0xffffffff#32 :=
    e11_free_cancel c a10
  have cancel (T B C D E K a4 a6 : Word) :
      T - (a4 + (C - (D + a6)) + (B + (a6 + E) + K)) =
        T - (0 + (C - (D + 0)) + (B + (0 + E) + K)) - a4 := by
    have hz : (0 : Word) = 0#32 := rfl
    simp only [hz, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
      BitVec.zero_add, BitVec.add_zero]
    calc
      T + (-a4 + (-C + (D + a6)) + (-B + (-a6 + -E) + -K))
        = (a6 + -a6) + (T + ((-C + D) + (-B + -E + -K)) + -a4) := by ac_rfl
      _ = _ := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he11, choose_allOnes, choose_allOnes,
    temp2_comp_outer_right, temp2_comp_outer_right]
  exact cancel (a12LinearA6 c a10 - temp2 (a11Free c a10) a10 (a9Free c))
    (bigSigma1 0xffffffff#32) c (bigSigma0 c) (a10 - temp2 (a9Free c) c c) k a4 a6

private theorem w12_linear_a6_freeA10 (k c a10 a6 a13 : Word) :
    impliedWord k ⟨a12LinearA6 c a10, a11Free c a10, a10, a9Free c, c, c, a6, ~~~c⟩ a13 =
      impliedWord k ⟨a12LinearA6 c a10, a11Free c a10, a10, a9Free c, c, c, 0, ~~~c⟩ a13 - a6 := by
  have he12 : c + (a12LinearA6 c a10 - temp2 (a11Free c a10) a10 (a9Free c)) = 0#32 :=
    e12_linear_cancel c a10
  have he9 : ~~~c + (a9Free c - temp2 c c a6) = 0xffffffff#32 := e9_free_cancel c a6
  have he9_0 : ~~~c + (a9Free c - temp2 c c 0) = 0xffffffff#32 := e9_free_cancel c 0
  have cancel (T H B E K a6 : Word) :
      T - (H + (B + (a6 + E) + K)) = T - (H + (B + (0 + E) + K)) - a6 := by
    have hz : (0 : Word) = 0#32 := rfl
    simp only [hz, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
    ac_rfl
  simp only [impliedWord, temp1Base, stateOf]
  rw [he12, he9, he9_0, choose_zero, choose_zero]
  exact cancel (a13 - temp2 (a12LinearA6 c a10) (a11Free c a10) a10)
    0xffffffff#32 (bigSigma1 0#32) (a10 - temp2 (a9Free c) c c) k a6

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      ReferenceRoundState.state u coeff initial n = ReferenceRoundState.state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [ReferenceRoundState.state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private theorem q0_sub_eq_zero_iff (u b rhs : Word) :
    rhs - (smallSigma0 (u + b) - u) = 0#32 ↔ sigma0Difference (u + b) = rhs - b := by
  rw [sub_eq_zero_iff]
  constructor
  · intro h
    calc
      sigma0Difference (u + b) = (smallSigma0 (u + b) - u) - b := by
        simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = rhs - b := by rw [← h]
  · intro h
    calc
      rhs = (rhs - b) + b := (BitVec.sub_add_cancel rhs b).symm
      _ = sigma0Difference (u + b) + b := by rw [← h]
      _ = smallSigma0 (u + b) - u := by
        simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc
          smallSigma0 (u + b) + (-u + -b) + b = (smallSigma0 (u + b) + -u) + (-b + b) := by ac_rfl
          _ = smallSigma0 (u + b) + -u := by simp only [BitVec.add_left_neg, BitVec.add_zero]

/-- Round-20 `CompKill20-LinearA6` configuration with completely free `a10 : Word`. -/
structure LinearA6_20 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  a10 : Word

namespace LinearA6_20

def a9 (s : LinearA6_20) : Word := a9Free s.c
def a11 (s : LinearA6_20) : Word := a11Free s.c s.a10
def a12 (s : LinearA6_20) : Word := a12LinearA6 s.c s.a10

def a (s : LinearA6_20) (a1 a2 a4 a6 : Word) : Nat → Word
  | 0 => (historyOf s.initial).x0
  | 1 => a1
  | 2 => a2
  | 3 => s.c
  | 4 => a4
  | 5 => ~~~s.c
  | 6 => a6
  | 7 => s.c
  | 8 => s.c
  | 9 => s.a9
  | 10 => s.a10
  | 11 => s.a11
  | 12 => s.a12
  | i + 13 => historyWord (historyOf s.target) (20 - (i + 13))

private def observations (s : LinearA6_20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf s.initial) (7 - i)
  else s.a a1 a2 a4 a6 (i - 7)

def historyAt (s : LinearA6_20) (a1 a2 a4 a6 : Word) (i : Nat) : History :=
  let v := s.observations a1 a2 a4 a6
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def e (s : LinearA6_20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  (stateOf (s.historyAt a1 a2 a4 a6 i)).e

def w (s : LinearA6_20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt a1 a2 a4 a6 i) (s.observations a1 a2 a4 a6 (i + 8))

def seedBlock (s : LinearA6_20) (a1 a2 a4 a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w a1 a2 a4 a6 i

def localRes (s : LinearA6_20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  s.w a1 a2 a4 a6 i - (smallSigma1 (s.w a1 a2 a4 a6 (i - 2)) + s.w a1 a2 a4 a6 (i - 7) +
    smallSigma0 (s.w a1 a2 a4 a6 (i - 15)) + s.w a1 a2 a4 a6 (i - 16))

def b1 (s : LinearA6_20) (a1 : Word) : Word :=
  s.w a1 0 0 0 1

def rhs16 (s : LinearA6_20) (a1 : Word) : Word :=
  s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0 - s.b1 a1

def b3 (s : LinearA6_20) (a1 a2 : Word) : Word :=
  s.w a1 a2 0 0 3

def rhs18 (s : LinearA6_20) (a1 a2 : Word) : Word :=
  s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 0 0 11 - s.w a1 a2 0 0 2 -
    s.b3 a1 a2

/-- Exact 1-negation (0-search) closed-form solution of `localRes 19 = 0` for `a6`. -/
def solveA6 (s : LinearA6_20) (a1 a2 a4 : Word) : Word :=
  -(s.localRes a1 a2 a4 0 19)

private theorem state_eq_history (s : LinearA6_20) (a1 a2 a4 a6 : Word) (i : Nat) :
    ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial i =
      stateOf (s.historyAt a1 a2 a4 a6 i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change ReferenceRoundState.step (s.coeff i) (s.w a1 a2 a4 a6 i)
      (ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

private theorem expanded_word_eq (s : LinearA6_20) (a1 a2 a4 a6 : Word)
    (hz : ∀ i, 16 ≤ i → i < 20 → s.localRes a1 a2 a4 a6 i = 0#32)
    (i : Nat) (hi : i < 20) :
    ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [ReferenceSchedule.word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [ReferenceSchedule.word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact ((sub_eq_zero_iff _ _).mp (hz i (by omega) hi)).symm

private theorem all_localRes_zero_iff (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    (∀ i, 16 ≤ i → i < 20 → s.localRes a1 a2 a4 a6 i = 0#32) ↔
      (∀ i, i < 20 → ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i) ∧
        ReferenceRoundState.state (ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6))
          s.coeff s.initial 20 = s.target := by
  constructor
  · intro hz
    have hw := s.expanded_word_eq a1 a2 a4 a6 hz
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 20 hw).trans ?_⟩
    exact (s.state_eq_history a1 a2 a4 a6 20).trans (stateOf_historyOf s.target)
  · intro ⟨hw, _⟩ i h16 hi
    have hs := ReferenceSchedule.word_step (s.seedBlock a1 a2 a4 a6) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

end LinearA6_20

theorem e9_eq_allOnes (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.e a1 a2 a4 a6 9 = 0xffffffff#32 :=
  e9_free_cancel s.c a6

theorem e11_eq_allOnes (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.e a1 a2 a4 a6 11 = 0xffffffff#32 :=
  e11_free_cancel s.c s.a10

theorem e12_eq_zero (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.e a1 a2 a4 a6 12 = 0#32 :=
  e12_linear_cancel s.c s.a10

theorem trajectory20_hits_target (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial 20 = s.target :=
  (s.state_eq_history a1 a2 a4 a6 20).trans (stateOf_historyOf s.target)

theorem e16_indep_a4_a6 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 16 = s.localRes a1 a2 0 0 16 := by
  have hw9 : s.w a1 a2 a4 a6 9 = s.w a1 a2 0 0 9 :=
    (w9_affine_a2_freeA10 (s.coeff 9) s.c s.a10 a2 a4 a6).trans
      (w9_affine_a2_freeA10 (s.coeff 9) s.c s.a10 a2 0 0).symm
  change s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 a4 a6 9 +
      smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0) =
    s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 0 0 9 +
      smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0)
  rw [hw9]

theorem e16_iff_q0_a2 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 16 = 0#32 ↔ sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 := by
  rw [e16_indep_a4_a6 s a1 a2 a4 a6]
  have hw1 : s.w a1 a2 0 0 1 = a2 + s.b1 a1 := by
    change impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) a2 =
      a2 + impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw9 : s.w a1 a2 0 0 9 = s.w a1 0 0 0 9 - a2 :=
    w9_affine_a2_freeA10 (s.coeff 9) s.c s.a10 a2 0 0
  have hrew : s.localRes a1 a2 0 0 16 =
      (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0) -
        (smallSigma0 (a2 + s.b1 a1) - a2) := by
    change s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 0 0 9 +
        smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0) = _
    rw [hw1, hw9]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew]
  exact q0_sub_eq_zero_iff a2 (s.b1 a1) _

theorem e18_indep_a6 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 18 = s.localRes a1 a2 a4 0 18 := by
  have hw11 : s.w a1 a2 a4 a6 11 = s.w a1 a2 a4 0 11 :=
    (w11_affine_a4_freeA10 (s.coeff 11) s.c s.a10 a4 a6).trans
      (w11_affine_a4_freeA10 (s.coeff 11) s.c s.a10 a4 0).symm
  change s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 a6 11 +
      smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2) =
    s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 0 11 +
      smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2)
  rw [hw11]

theorem e18_iff_q0_a4 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 18 = 0#32 ↔ sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 := by
  rw [e18_indep_a6 s a1 a2 a4 a6]
  have hw3 : s.w a1 a2 a4 0 3 = a4 + s.b3 a1 a2 := by
    change impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4 =
      a4 + impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw11 : s.w a1 a2 a4 0 11 = s.w a1 a2 0 0 11 - a4 :=
    w11_affine_a4_freeA10 (s.coeff 11) s.c s.a10 a4 0
  have hrew : s.localRes a1 a2 a4 0 18 =
      (s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 0 0 11 - s.w a1 a2 0 0 2) -
        (smallSigma0 (a4 + s.b3 a1 a2) - a4) := by
    change s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 0 11 +
        smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2) = _
    rw [hw3, hw11]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew]
  exact q0_sub_eq_zero_iff a4 (s.b3 a1 a2) _

theorem e19_linear_a6 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 19 = s.localRes a1 a2 a4 0 19 + a6 := by
  have hw12 : s.w a1 a2 a4 a6 12 = s.w a1 a2 a4 0 12 - a6 :=
    w12_linear_a6_freeA10 (s.coeff 12) s.c s.a10 a6 (historyWord (historyOf s.target) 7)
  change s.w a1 a2 a4 0 19 - (smallSigma1 (s.w a1 a2 a4 0 17) + s.w a1 a2 a4 a6 12 +
      smallSigma0 (s.w a1 a2 a4 0 4) + s.w a1 a2 a4 0 3) =
    s.w a1 a2 a4 0 19 - (smallSigma1 (s.w a1 a2 a4 0 17) + s.w a1 a2 a4 0 12 +
      smallSigma0 (s.w a1 a2 a4 0 4) + s.w a1 a2 a4 0 3) + a6
  rw [hw12]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

theorem e19_iff_solveA6 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 19 = 0#32 ↔ a6 = s.solveA6 a1 a2 a4 := by
  rw [e19_linear_a6 s a1 a2 a4 a6, LinearA6_20.solveA6]
  exact add_eq_zero_iff (s.localRes a1 a2 a4 0 19) a6

/-- Full Round-20 `CompKill20-LinearA6` exact reduction with free `a10` and zero Stage-3 bit-peel:
    `E16` is `q0(a2)`, `E18` is `q0(a4)`, `E19` solves `a6` linearly in 1 subtraction, leaving
    only the direct check `localRes 17 = 0`. -/
theorem round20_linearA6_iff (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    ((∀ i, i < 20 → ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i) ∧
      ReferenceRoundState.state (ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6))
        s.coeff s.initial 20 = s.target) ↔
      sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 ∧
        sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 ∧
        a6 = s.solveA6 a1 a2 a4 ∧
        s.localRes a1 a2 a4 (s.solveA6 a1 a2 a4) 17 = 0#32 := by
  rw [← s.all_localRes_zero_iff a1 a2 a4 a6]
  constructor
  · intro hz
    have h16 : s.localRes a1 a2 a4 a6 16 = 0#32 := hz 16 (by omega) (by omega)
    have h17 : s.localRes a1 a2 a4 a6 17 = 0#32 := hz 17 (by omega) (by omega)
    have h18 : s.localRes a1 a2 a4 a6 18 = 0#32 := hz 18 (by omega) (by omega)
    have h19 : s.localRes a1 a2 a4 a6 19 = 0#32 := hz 19 (by omega) (by omega)
    have ha6 : a6 = s.solveA6 a1 a2 a4 := (e19_iff_solveA6 s a1 a2 a4 a6).mp h19
    refine ⟨(e16_iff_q0_a2 s a1 a2 a4 a6).mp h16, (e18_iff_q0_a4 s a1 a2 a4 a6).mp h18, ha6, ?_⟩
    simpa only [ha6] using h17
  · intro ⟨hq16, hq18, ha6, h17⟩ i h16i hi20
    have h16 : s.localRes a1 a2 a4 a6 16 = 0#32 := (e16_iff_q0_a2 s a1 a2 a4 a6).mpr hq16
    have h18 : s.localRes a1 a2 a4 a6 18 = 0#32 := (e18_iff_q0_a4 s a1 a2 a4 a6).mpr hq18
    have h19 : s.localRes a1 a2 a4 a6 19 = 0#32 := (e19_iff_solveA6 s a1 a2 a4 a6).mpr ha6
    have h17' : s.localRes a1 a2 a4 a6 17 = 0#32 := by simpa only [ha6] using h17
    have hcases : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact h16
    · exact h17'
    · exact h18
    · exact h19

end WordRecurrences.Step20CrossSigmaAndLinearA6
