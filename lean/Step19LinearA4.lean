import Step19FiberAlgebra
import Q0Fiber
import Q0Ordered
import ReferenceRoundState
import Trajectory

namespace WordRecurrences.Step19LinearA4

open Schedule21 (q0SolutionsOrdered q0SolutionsOrdered_eq)

structure LinearSliceA4 where
  coeff : Nat → Word
  initial : State
  low : BitVec 8
  w14 : Word
  w15 : Word
  a1 : Word
  a2 : Word
  a6 : Word
  a7 : Word
  a8 : Word
  a11 : Word
  a12 : Word
  a13 : Word
  hi : BitVec 24

namespace LinearSliceA4

def a3 (c : LinearSliceA4) : Word := c.a6
def a5 (c : LinearSliceA4) : Word := c.a6
def a9 (c : LinearSliceA4) : Word := temp2 c.a8 c.a7 c.a6 - c.a6
def a10 (c : LinearSliceA4) : Word := temp2 c.a9 c.a8 c.a7 - c.a6

def h13 (c : LinearSliceA4) : History :=
  ⟨c.a13, c.a12, c.a11, c.a10, c.a9, c.a8, c.a7, c.a6⟩

def state13 (c : LinearSliceA4) : State := stateOf c.h13

def state14 (c : LinearSliceA4) : State :=
  ReferenceRoundState.step (c.coeff 13) (c.hi ++ c.low) c.state13

def state15 (c : LinearSliceA4) : State :=
  ReferenceRoundState.step (c.coeff 14) c.w14 c.state14

def state16 (c : LinearSliceA4) : State :=
  ReferenceRoundState.step (c.coeff 15) c.w15 c.state15

def a14 (c : LinearSliceA4) : Word := c.state14.a
def a15 (c : LinearSliceA4) : Word := c.state15.a
def a16 (c : LinearSliceA4) : Word := c.state16.a

def observations (c : LinearSliceA4) (a4 : Word) : List (Word × Word) :=
  [(c.coeff 0, c.a1), (c.coeff 1, c.a2), (c.coeff 2, c.a3), (c.coeff 3, a4),
   (c.coeff 4, c.a5), (c.coeff 5, c.a6), (c.coeff 6, c.a7), (c.coeff 7, c.a8),
   (c.coeff 8, c.a9), (c.coeff 9, c.a10), (c.coeff 10, c.a11), (c.coeff 11, c.a12),
   (c.coeff 12, c.a13), (c.coeff 13, c.a14), (c.coeff 14, c.a15), (c.coeff 15, c.a16)]

def inputs (c : LinearSliceA4) (a4 : Word) : List (Word × Word) :=
  impliedInputs (historyOf c.initial) (c.observations a4)

def seed (c : LinearSliceA4) (a4 : Word) : Vector Word 16 :=
  ⟨((c.inputs a4).map Prod.snd).toArray, rfl⟩

abbrev after (c : LinearSliceA4) (seed : Vector Word 16) (n : Nat) : State :=
  ReferenceRoundState.state (ReferenceSchedule.word seed) c.coeff c.initial n

private theorem choose_zero (f g : Word) : choose 0#32 f g = g := by
  simp only [choose, BitVec.zero_and, BitVec.not_zero, BitVec.allOnes_and, BitVec.zero_xor]

private theorem choose_allOnes (f g : Word) : choose (BitVec.allOnes 32) f g = f := by
  simp only [choose, BitVec.not_allOnes, BitVec.zero_and, BitVec.allOnes_and, BitVec.xor_zero]

private theorem choose_ones_zero (e : Word) : choose e (BitVec.allOnes 32) 0#32 = e := by
  simp only [choose, BitVec.and_allOnes, BitVec.and_zero, BitVec.xor_zero]

private theorem sub_cancel_oldest (x y : Word) : x - (x - y) = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm y, BitVec.sub_add_cancel]

private theorem add_sub_cancel_left (x y : Word) : x + (y - x) = y := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

private theorem step_e (coeff : Nat → Word) (i : Nat) (s : State) (w : Word) :
    (ReferenceRoundState.step (coeff i) w s).e = w + Step19FiberAlgebra.eBase coeff i s := by
  simp only [ReferenceRoundState.step, Step19FiberAlgebra.eBase, temp1Base]
  ac_rfl

section F13

def h13Reg (c : LinearSliceA4) : Word :=
  c.a6 + (c.a10 - temp2 c.a9 c.a8 c.a7)

private def g13Pinned (c : LinearSliceA4) : Word :=
  BitVec.allOnes 32 - (c.a10 + c.h13Reg + bigSigma1 0#32 + c.coeff 13 + (c.hi ++ c.low))

private def a11For (c : LinearSliceA4) (g13 : Word) : Word :=
  g13 - c.a7 + temp2 c.a10 c.a9 c.a8

private abbrev a11Pinned (c : LinearSliceA4) : Word := c.a11For c.g13Pinned

private def withLateObservations (c : LinearSliceA4) (a11 a12 a13 : Word) : LinearSliceA4 :=
  { c with a11 := a11, a12 := a12, a13 := a13 }

private def withRegisters13 (c : LinearSliceA4) (g13 f13 : Word) : LinearSliceA4 :=
  let a11 := c.a11For g13
  let a12 := f13 - c.a8 + temp2 a11 c.a10 c.a9
  let a13 := 0#32 - c.a9 + temp2 a12 a11 c.a10
  c.withLateObservations a11 a12 a13

def withF13 (c : LinearSliceA4) (f13 : Word) : LinearSliceA4 :=
  c.withRegisters13 c.g13Pinned f13

private def e15Pinned (c : LinearSliceA4) : Word :=
  c.a11Pinned + (c.g13Pinned + bigSigma1 (BitVec.allOnes 32) + c.coeff 14 + c.w14)

def const16 (c : LinearSliceA4) : Word :=
  temp2 c.a11Pinned c.a10 c.a9 - c.a8 +
    (bigSigma1 c.e15Pinned + c.e15Pinned + c.coeff 15 + c.w15)

private theorem shaped_reg (want base t : Word) : base + (want - base + t - t) = want := by
  rw [BitVec.add_sub_cancel, add_sub_cancel_left]

private theorem h13_withLateObservations (c : LinearSliceA4) (a11 a12 a13 : Word) :
    (c.withLateObservations a11 a12 a13).h13 = ⟨a13, a12, a11, c.a10, c.a9, c.a8, c.a7, c.a6⟩ := rfl

private theorem state13_regs (c : LinearSliceA4) (g13 f13 : Word) :
    let s := (c.withRegisters13 g13 f13).state13
    s.e = 0#32 ∧ s.f = f13 ∧ s.g = g13 ∧ s.h = c.h13Reg := by
  simp only [state13, withRegisters13, h13_withLateObservations, stateOf, shaped_reg, a11For,
    h13Reg, and_self]

private theorem state13_pinned (c : LinearSliceA4) (f13 : Word) :
    let s := (c.withF13 f13).state13
    s.e = 0#32 ∧ s.f = f13 ∧ s.g = c.g13Pinned ∧ s.h = c.h13Reg :=
  c.state13_regs c.g13Pinned f13

private theorem pin_e (w d h sigma k want : Word) :
    w + (d + (h + (sigma + (want - (d + h + sigma + k + w)) + k))) = want := by
  have hr (g : Word) :
      w + (d + (h + (sigma + g + k))) = (d + h + sigma + k + w) + g := by ac_rfl
  rw [hr, add_sub_cancel_left]

private theorem state14_e_value (c : LinearSliceA4) (g13 f13 : Word) :
    (c.withRegisters13 g13 f13).state14.e =
      (c.hi ++ c.low) + (c.a10 + (c.h13Reg + (bigSigma1 0#32 + g13 + c.coeff 13))) := by
  have hp := c.state13_regs g13 f13
  rw [state14, step_e, Step19FiberAlgebra.eBase, temp1Base, hp.1, hp.2.2.1, hp.2.2.2, choose_zero]
  rfl

private theorem state14_e_pinned (c : LinearSliceA4) (f13 : Word) :
    (c.withF13 f13).state14.e = BitVec.allOnes 32 := by
  rw [withF13, state14_e_value, g13Pinned]
  exact pin_e (c.hi ++ c.low) c.a10 c.h13Reg (bigSigma1 0#32) (c.coeff 13) (BitVec.allOnes 32)

private theorem sum_e (w d h sigma k : Word) :
    w + (d + (h + (sigma + 0#32 + k))) = d + (h + sigma + k + w) := by
  rw [BitVec.add_zero]
  ac_rfl

private theorem state15_e_value (c : LinearSliceA4) (g13 f13 : Word)
    (he : (c.withRegisters13 g13 f13).state14.e = BitVec.allOnes 32) :
    (c.withRegisters13 g13 f13).state15.e =
      c.a11For g13 + (g13 + bigSigma1 (BitVec.allOnes 32) + c.coeff 14 + c.w14) := by
  let d := c.withRegisters13 g13 f13
  have hp := c.state13_regs g13 f13
  change d.state15.e = c.a11For g13 +
    (g13 + bigSigma1 (BitVec.allOnes 32) + c.coeff 14 + c.w14)
  rw [state15, step_e, Step19FiberAlgebra.eBase, temp1Base]
  rw [show d.state14.d = c.a11For g13 from rfl, show d.state14.h = d.state13.g from rfl,
    show d.state14.f = d.state13.e from rfl, he,
    hp.1, hp.2.2.1, choose_allOnes]
  exact sum_e c.w14 (c.a11For g13) g13 (bigSigma1 (BitVec.allOnes 32)) (c.coeff 14)

private theorem state15_e_pinned (c : LinearSliceA4) (f13 : Word) :
    (c.withF13 f13).state15.e = c.e15Pinned :=
  c.state15_e_value c.g13Pinned f13 (c.state14_e_pinned f13)

theorem state16_e_affine_f13 (c : LinearSliceA4) (f13 : Word) :
    (c.withF13 f13).state16.e = (f13 + f13) + c.const16 := by
  let d := c.withF13 f13
  have hp := c.state13_pinned f13
  change d.state13.e = 0#32 ∧ d.state13.f = f13 ∧ d.state13.g = c.g13Pinned ∧
    d.state13.h = c.h13Reg at hp
  change d.state16.e = f13 + f13 + c.const16
  rw [state16, step_e, Step19FiberAlgebra.eBase, temp1Base]
  rw [show d.state15.d = d.a12 from rfl, show d.state15.h = d.state13.f from rfl,
    show d.state15.f = d.state14.e from rfl, show d.state15.g = d.state13.e from rfl,
    hp.1, hp.2.1, c.state14_e_pinned f13, c.state15_e_pinned f13, choose_ones_zero]
  simp only [d, withF13, withRegisters13, withLateObservations, const16, BitVec.sub_eq_add_neg]
  ac_rfl

def solveF13 (c : LinearSliceA4) (t0 : Word) : Word :=
  (t0 - c.const16) >>> 1

private theorem double_half (x : Word) (he : x.getLsbD 0 = false) :
    (x >>> 1) + (x >>> 1) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  change x.toNat.testBit 0 = false at he
  have hmod : x.toNat % 2 ≠ 1 := by simpa [Nat.testBit_zero] using he
  have hlt := x.isLt
  omega

theorem state16_e_hit_of_even_diff (c : LinearSliceA4) (t0 : Word)
    (he : (t0 - c.const16).getLsbD 0 = false) :
    (c.withF13 (c.solveF13 t0)).state16.e = t0 := by
  rw [state16_e_affine_f13, solveF13, double_half _ he, BitVec.sub_add_cancel]

end F13

section Checkpoint

private def h14 (c : LinearSliceA4) : History := push c.h13 c.a14
private def h15 (c : LinearSliceA4) : History := push c.h14 c.a15
private def h16 (c : LinearSliceA4) : History := push c.h15 c.a16

private theorem step_stateOf (k w : Word) (h : History) :
    ReferenceRoundState.step k w (stateOf h) =
      stateOf (push h (ReferenceRoundState.step k w (stateOf h)).a) := by
  simp only [← ReferenceRoundState.round_eq_step, round_nextA, stateOf_push_a]

private theorem state14_as_history (c : LinearSliceA4) : c.state14 = stateOf c.h14 :=
  step_stateOf _ _ _

private theorem state15_as_history (c : LinearSliceA4) : c.state15 = stateOf c.h15 := by
  simpa only [state15, h15, a15, c.state14_as_history] using
    step_stateOf (c.coeff 14) c.w14 c.h14

private theorem state16_as_history (c : LinearSliceA4) : c.state16 = stateOf c.h16 := by
  simpa only [state16, h16, a16, c.state15_as_history] using
    step_stateOf (c.coeff 15) c.w15 c.h15

private theorem impliedWord_step (k w : Word) (h : History) :
    impliedWord k h (ReferenceRoundState.step k w (stateOf h)).a = w := by
  simp only [← ReferenceRoundState.round_eq_step, round_nextA, stateOf_push_a, impliedWord_nextA]

private theorem run_eq_foldl (s : State) (xs : List (Word × Word)) :
    run s xs = xs.foldl (fun t kw => round kw.1 kw.2 t) s := by
  induction xs generalizing s <;> simp_all only [run, List.foldl_nil, List.foldl_cons]

private theorem seed_toList (c : LinearSliceA4) (a4 : Word) :
    (c.seed a4).toList = (c.inputs a4).map Prod.snd :=
  List.toList_toArray

private theorem inputs_coeffs (c : LinearSliceA4) (a4 : Word) :
    (c.inputs a4).map Prod.fst = (List.range 16).map c.coeff := rfl

private theorem inputs_mapIdx (c : LinearSliceA4) (a4 : Word) :
    (c.seed a4).toList.mapIdx (fun i w => (c.coeff i, w)) = c.inputs a4 := by
  apply List.ext_getElem (by simp [seed_toList])
  intro i _ hi
  have hi' : i < ((c.inputs a4).map Prod.fst).length := by simpa using hi
  have hc : ((c.inputs a4).map Prod.fst)[i] = c.coeff i := by
    simp only [inputs_coeffs, List.getElem_map, List.getElem_range]
  simp only [List.getElem_mapIdx, seed_toList, List.getElem_map, ← hc]

theorem state16_eq (c : LinearSliceA4) (a4 : Word) :
    c.after (c.seed a4) 16 = c.state16 := by
  rw [after, ← ReferenceRoundState.scheduledState_eq_state_add 0, Schedule.scheduledState,
    show Schedule.rolling 0 (c.seed a4) = (c.seed a4).toList from rfl,
    c.inputs_mapIdx, ← run_eq_foldl]
  simpa only [stateOf_historyOf, inputs] using
    (run_impliedInputs (historyOf c.initial) (c.observations a4)).trans
      (show stateOf (runHistory (historyOf c.initial) (c.observations a4)) = c.state16 from
        c.state16_as_history.symm)

theorem seed_boundary (c : LinearSliceA4) (a4 : Word) :
    (c.seed a4)[13] = c.hi ++ c.low ∧ (c.seed a4)[14] = c.w14 ∧ (c.seed a4)[15] = c.w15 := by
  change impliedWord (c.coeff 13) c.h13 c.a14 = c.hi ++ c.low ∧
    impliedWord (c.coeff 14) c.h14 c.a15 = c.w14 ∧ impliedWord (c.coeff 15) c.h15 c.a16 = c.w15
  refine ⟨impliedWord_step (c.coeff 13) (c.hi ++ c.low) c.h13, ?_, ?_⟩
  · simpa only [a15, state15, c.state14_as_history] using impliedWord_step (c.coeff 14) c.w14 c.h14
  · simpa only [a16, state16, c.state15_as_history] using impliedWord_step (c.coeff 15) c.w15 c.h15

end Checkpoint

section Linearity

private theorem temp2_repeat_left (x y : Word) :
    temp2 x x y = bigSigma0 x + x := by
  simp [temp2, majority, BitVec.xor_assoc]

private theorem temp2_repeat_outer (x y : Word) :
    temp2 x y x = bigSigma0 x + x := by
  simp only [temp2, majority, BitVec.and_self, BitVec.and_comm y x]
  rw [BitVec.xor_comm (x &&& y) x, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem pinned_zero (base shift : Word) : base + (shift - base - shift) = 0#32 := by
  rw [BitVec.sub_eq_add_neg (shift - base) shift, ← BitVec.add_assoc, add_sub_cancel_left,
    BitVec.add_right_neg]

theorem seed_w9_indep_a4 (c : LinearSliceA4) (a4 : Word) :
    (c.seed a4)[9] = (c.seed 0)[9] := by
  change impliedWord (c.coeff 9) ⟨c.a9, c.a8, c.a7, c.a6, c.a6, a4, c.a6, c.a2⟩ c.a10 =
    impliedWord (c.coeff 9) ⟨c.a9, c.a8, c.a7, c.a6, c.a6, 0#32, c.a6, c.a2⟩ c.a10
  have he : c.a6 + (c.a9 - temp2 c.a8 c.a7 c.a6) = 0#32 := pinned_zero _ _
  simp only [impliedWord, temp1Base, stateOf, he, choose_zero, temp2_repeat_left, temp2_repeat_outer]

theorem seed_w10_linear_a4 (c : LinearSliceA4) (a4 : Word) :
    (c.seed a4)[10] = (c.seed 0)[10] - a4 := by
  change impliedWord (c.coeff 10) ⟨c.a10, c.a9, c.a8, c.a7, c.a6, c.a6, a4, c.a6⟩ c.a11 =
    impliedWord (c.coeff 10) ⟨c.a10, c.a9, c.a8, c.a7, c.a6, c.a6, 0#32, c.a6⟩ c.a11 - a4
  have he : c.a6 + (c.a10 - temp2 c.a9 c.a8 c.a7) = 0#32 := pinned_zero _ _
  simp only [impliedWord, temp1Base, stateOf, he, choose_zero, temp2_repeat_left, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem word16_schedule (seed : Vector Word 16) :
    ReferenceSchedule.word seed 16 = scheduleWord seed[14] seed[9] seed[1] seed[0] := by
  simp (disch := decide) only [ReferenceSchedule.word_step seed 16, Nat.reduceSub,
    ReferenceSchedule.word_seed, scheduleWord]
  exact BitVec.add_comm ..

private theorem word17_schedule (seed : Vector Word 16) :
    ReferenceSchedule.word seed 17 = scheduleWord seed[15] seed[10] seed[2] seed[1] := by
  simp (disch := decide) only [ReferenceSchedule.word_step seed 17, Nat.reduceSub,
    ReferenceSchedule.word_seed, scheduleWord]
  exact BitVec.add_comm ..

theorem word16_indep_a4 (c : LinearSliceA4) (a4 : Word) :
    ReferenceSchedule.word (c.seed a4) 16 = ReferenceSchedule.word (c.seed 0) 16 := by
  have h0 : (c.seed a4)[0] = (c.seed 0)[0] := rfl
  have h1 : (c.seed a4)[1] = (c.seed 0)[1] := rfl
  rw [word16_schedule, word16_schedule, (c.seed_boundary a4).2.1, (c.seed_boundary 0).2.1,
    c.seed_w9_indep_a4, h1, h0]

private theorem after_succ (c : LinearSliceA4) (seed : Vector Word 16) (i : Nat) :
    c.after seed (i + 1) = ReferenceRoundState.step (c.coeff i)
      (ReferenceSchedule.word seed i) (c.after seed i) := rfl

theorem state17_indep_a4 (c : LinearSliceA4) (a4 : Word) :
    c.after (c.seed a4) 17 = c.after (c.seed 0) 17 := by
  rw [c.after_succ _ 16, c.after_succ _ 16, c.state16_eq, c.state16_eq, c.word16_indep_a4]

theorem word17_linear_a4 (c : LinearSliceA4) (a4 : Word) :
    ReferenceSchedule.word (c.seed a4) 17 = ReferenceSchedule.word (c.seed 0) 17 - a4 := by
  have h1 : (c.seed a4)[1] = (c.seed 0)[1] := rfl
  have h2 : (c.seed a4)[2] = (c.seed 0)[2] := rfl
  rw [word17_schedule, word17_schedule, (c.seed_boundary a4).2.2, (c.seed_boundary 0).2.2,
    c.seed_w10_linear_a4, h2, h1]
  simp only [scheduleWord, BitVec.sub_eq_add_neg]
  ac_rfl

theorem state18_e_linear_a4 (c : LinearSliceA4) (a4 : Word) :
    (c.after (c.seed a4) 18).e = (c.after (c.seed 0) 18).e - a4 := by
  rw [c.after_succ _ 17, c.after_succ _ 17, step_e, step_e, c.state17_indep_a4, c.word17_linear_a4]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

def solveA4 (c : LinearSliceA4) (targetE18 : Word) : Word :=
  (c.after (c.seed 0) 18).e - targetE18

theorem solveA4_spec (c : LinearSliceA4) (targetE18 : Word) :
    let b := c.seed (c.solveA4 targetE18)
    (b[13] = c.hi ++ c.low ∧ b[14] = c.w14 ∧ b[15] = c.w15) ∧
      c.after b 16 = c.state16 ∧ c.after b 17 = c.after (c.seed 0) 17 ∧
      (c.after b 18).e = targetE18 :=
  ⟨c.seed_boundary _, c.state16_eq _, c.state17_indep_a4 _,
    (c.state18_e_linear_a4 _).trans (sub_cancel_oldest _ _)⟩

end Linearity

section PairSolver

def withA2 (c : LinearSliceA4) (a2 : Word) : LinearSliceA4 := { c with a2 := a2 }

def b1 (c : LinearSliceA4) : Word :=
  impliedWord (c.coeff 1) (push (historyOf c.initial) c.a1) 0#32

private def w9Base (c : LinearSliceA4) : Word :=
  impliedWord (c.coeff 9) ⟨c.a9, c.a8, c.a7, c.a6, c.a6, 0#32, c.a6, 0#32⟩ c.a10

private def w0 (c : LinearSliceA4) : Word :=
  impliedWord (c.coeff 0) (historyOf c.initial) c.a1

def base16 (c : LinearSliceA4) : Word :=
  c.w0 + smallSigma1 c.w14 + (c.w9Base + c.b1)

private theorem seed_w1 (c : LinearSliceA4) (a2 a4 : Word) :
    ((c.withA2 a2).seed a4)[1] = a2 + c.b1 := by
  change impliedWord (c.coeff 1) (push (historyOf c.initial) c.a1) a2 = a2 + c.b1
  simp only [b1, impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem seed_w9_zero (c : LinearSliceA4) (a2 : Word) :
    ((c.withA2 a2).seed 0)[9] = c.w9Base - a2 :=
  impliedWord_oldest (c.coeff 9) ⟨c.a9, c.a8, c.a7, c.a6, c.a6, 0#32, c.a6, 0#32⟩ c.a10 a2

theorem word16_eq_sigma0Difference (c : LinearSliceA4) (a2 a4 : Word) :
    ReferenceSchedule.word ((c.withA2 a2).seed a4) 16 =
      sigma0Difference (a2 + c.b1) + c.base16 := by
  rw [(c.withA2 a2).word16_indep_a4, word16_schedule,
    ((c.withA2 a2).seed_boundary 0).2.1, c.seed_w9_zero, c.seed_w1]
  exact (schedule16_isolate a2 c.b1 c.w9Base c.w0 c.w14 _).2 (BitVec.add_sub_cancel ..).symm

private def e17Base (c : LinearSliceA4) : Word :=
  c.base16 + Step19FiberAlgebra.eBase c.coeff 16 c.state16

def a2Roots19 (c : LinearSliceA4) (t1 : Word) : List Word :=
  (q0SolutionsOrdered (t1 - c.e17Base)).map (· - c.b1)

def pairSolutions19 (c : LinearSliceA4) (t1 t2 : Word) : List (Word × Word) :=
  (c.a2Roots19 t1).map fun a2 => (a2, (c.withA2 a2).solveA4 t2)

private theorem after17_e (c : LinearSliceA4) (a2 a4 : Word) :
    ((c.withA2 a2).after ((c.withA2 a2).seed a4) 17).e =
      sigma0Difference (a2 + c.b1) + c.e17Base := by
  rw [(c.withA2 a2).after_succ _ 16, step_e, (c.withA2 a2).state16_eq, c.word16_eq_sigma0Difference,
    e17Base, BitVec.add_assoc]
  rfl

private theorem mem_a2Roots19 (c : LinearSliceA4) (t1 a2 a4 : Word) :
    a2 ∈ c.a2Roots19 t1 ↔ ((c.withA2 a2).after ((c.withA2 a2).seed a4) 17).e = t1 := by
  simp only [a2Roots19, List.mem_map, q0SolutionsOrdered_eq, BitVec.sub_eq_iff_eq_add,
    exists_eq_right, mem_q0Solutions, after17_e, BitVec.eq_sub_iff_add_eq]

private theorem solveA4_eq_iff (c : LinearSliceA4) (t2 a4 : Word) :
    c.solveA4 t2 = a4 ↔ (c.after (c.seed a4) 18).e = t2 := by
  rw [c.state18_e_linear_a4, solveA4, BitVec.sub_eq_iff_eq_add, BitVec.sub_eq_iff_eq_add,
    BitVec.add_comm a4 t2]

theorem mem_pairSolutions19 (c : LinearSliceA4) (t1 t2 a2 a4 : Word) :
    (a2, a4) ∈ c.pairSolutions19 t1 t2 ↔
      ((c.withA2 a2).after ((c.withA2 a2).seed a4) 17).e = t1 ∧
      ((c.withA2 a2).after ((c.withA2 a2).seed a4) 18).e = t2 := by
  simp only [pairSolutions19, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, rfl, hs⟩ => ⟨(c.mem_a2Roots19 t1 a2 a4).mp h, (solveA4_eq_iff ..).mp hs⟩,
    fun ⟨h, hs⟩ => ⟨a2, (c.mem_a2Roots19 t1 a2 a4).mpr h, rfl, (solveA4_eq_iff ..).mpr hs⟩⟩

private theorem q0_ordered_length (s : Step19FiberAlgebra.Slice) (y : Word) :
    (q0SolutionsOrdered y).length ≤ 2048 := by
  let w := y - s.rhs16 0 s.selector s.selector 0#32
  have shift_back (b : Word) : y - (0#32 - b) - b = y := by
    rw [BitVec.zero_sub, BitVec.sub_neg, BitVec.add_sub_cancel]
  have hw : s.rhs16 0 s.selector s.selector w = y := by
    dsimp only [w, Step19FiberAlgebra.Slice.rhs16]
    exact shift_back _
  calc
    (q0SolutionsOrdered y).length = (q0SolutionsOrdered (s.rhs16 0 s.selector s.selector w)).length :=
      congrArg (fun t => (q0SolutionsOrdered t).length) hw.symm
    _ = (s.firstRoots w).length := (List.length_map ..).symm
    _ ≤ 2048 := s.firstRoots_length w

theorem pairSolutions19_length_le (c : LinearSliceA4) (t1 t2 : Word) :
    (c.pairSolutions19 t1 t2).length ≤ 2048 := by
  let s : Step19FiberAlgebra.Slice :=
    ⟨c.coeff, c.initial, c.state16, c.low, c.w14, c.w15, c.a1, c.hi⟩
  simpa only [pairSolutions19, a2Roots19, List.length_map] using q0_ordered_length s (t1 - c.e17Base)

end PairSolver

end LinearSliceA4

export LinearSliceA4 (seed_boundary state16_eq seed_w9_indep_a4 seed_w10_linear_a4
  word16_indep_a4 state17_indep_a4 word17_linear_a4 state18_e_linear_a4 solveA4_spec
  word16_eq_sigma0Difference mem_pairSolutions19 pairSolutions19_length_le
  state16_e_affine_f13 state16_e_hit_of_even_diff)

private def step21Slice (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 : Word) : LinearSliceA4 :=
  ⟨coeff, initial, low, w14, w15, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Fixed-size construction of a seed with the requested step-21 h register. -/
def step21Seed (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 targetH : Word) : Vector Word 16 :=
  let c := step21Slice coeff initial low w14 w15
  c.seed (c.solveA4 targetH)

theorem step21Seed_spec (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 targetH : Word) :
    let b := step21Seed coeff initial low w14 w15 targetH
    (b[13]).setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 ∧
      (ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 21).h = targetH := by
  have h := (step21Slice coeff initial low w14 w15).solveA4_spec targetH
  exact ⟨(congrArg (BitVec.setWidth 8) h.1.1).trans BitVec.setWidth_append_eq_right,
    h.1.2.1, h.1.2.2, h.2.2.2⟩

theorem step21_arbitrary_h_O1 (coeff : Nat → Word) (initial : State) (low : BitVec 8)
    (w14 w15 targetH : Word) :
    ∃ b : Vector Word 16, (b[13]).setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 ∧
      (ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 21).h = targetH :=
  ⟨step21Seed coeff initial low w14 w15 targetH, step21Seed_spec coeff initial low w14 w15 targetH⟩

end WordRecurrences.Step19LinearA4
