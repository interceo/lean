import Step19LinearA4
import Step18Decouple
import StepQ0Covering

namespace WordRecurrences.Step18LinearSolver

open Step19LinearA4 (LinearSliceA4)
open Step19FiberAlgebra (eBase)
open Schedule21 (q0SolutionsOrdered q0SolutionsOrdered_eq)
open ReferenceSchedule (word)

structure Linear18Config where
  coeff : Nat → Word
  initial : State
  target : State
  a1 : Word
  a9 : Word
  a10 : Word
  low : BitVec 8
  w14 : Word
  w15 : Word

namespace Linear18Config

def h18 (c : Linear18Config) : History := historyOf c.target

private def h15 (c : Linear18Config) (oldest : Word) : History :=
  let h := c.h18
  ⟨h.x3, h.x4, h.x5, h.x6, h.x7, c.a10, c.a9, oldest⟩

def a8 (c : Linear18Config) : Word :=
  impliedWord (c.coeff 15) (c.h15 0) c.h18.x2 - c.w15

private def h14 (c : Linear18Config) (oldest : Word) : History :=
  let h := c.h18
  ⟨h.x4, h.x5, h.x6, h.x7, c.a10, c.a9, c.a8, oldest⟩

def a7 (c : Linear18Config) : Word :=
  impliedWord (c.coeff 14) (c.h14 0) c.h18.x3 - c.w14

def a6 (c : Linear18Config) : Word :=
  temp2 c.a9 c.a8 c.a7 - c.a10

def h13 (c : Linear18Config) : History :=
  let h := c.h18
  ⟨h.x5, h.x6, h.x7, c.a10, c.a9, c.a8, c.a7, c.a6⟩

def w13Val (c : Linear18Config) : Word :=
  impliedWord (c.coeff 13) c.h13 c.h18.x4

private def h16 (c : Linear18Config) : History :=
  let h := c.h18
  ⟨h.x2, h.x3, h.x4, h.x5, h.x6, h.x7, c.a10, c.a9⟩

private def h17 (c : Linear18Config) : History :=
  let h := c.h18
  ⟨h.x1, h.x2, h.x3, h.x4, h.x5, h.x6, h.x7, c.a10⟩

def targetW16 (c : Linear18Config) : Word :=
  impliedWord (c.coeff 16) c.h16 c.h18.x1

def targetW17 (c : Linear18Config) : Word :=
  impliedWord (c.coeff 17) c.h17 c.h18.x0

/-- Compatibility of the first pinned selector with the specified a9. -/
def Compatible (c : Linear18Config) : Prop :=
  c.a6 + (c.a9 - temp2 c.a8 c.a7 c.a6) = 0

def toSlice (c : Linear18Config) (a2 : Word) : LinearSliceA4 :=
  { coeff := c.coeff
    initial := c.initial
    low := c.w13Val.setWidth 8
    w14 := c.w14
    w15 := c.w15
    a1 := c.a1
    a2 := a2
    a6 := c.a6
    a7 := c.a7
    a8 := c.a8
    a11 := c.h18.x7
    a12 := c.h18.x6
    a13 := c.h18.x5
    hi := c.w13Val.extractLsb' 8 24 }

end Linear18Config

private def early (c : Linear18Config) (a2 a4 : Word) : Vector Word 10 :=
  #v[c.a1, a2, c.a6, a4, c.a6, c.a6, c.a7, c.a8, c.a9, c.a10]

/-- The first sixteen inputs of the backward-shaped observation sequence. -/
def linear18Block (c : Linear18Config) (a2 a4 : Word) : Vector Word 16 :=
  Step18Decouple.block18 c.coeff (historyOf c.initial) c.h18 (early c a2 a4)

def w17Base (c : Linear18Config) (a2 : Word) : Word :=
  word (linear18Block c a2 0) 17

def solveA4 (c : Linear18Config) (a2 : Word) : Word :=
  w17Base c a2 - c.targetW17

def rhs16 (c : Linear18Config) : Word :=
  c.targetW16 - (c.toSlice 0).base16

def a2Roots18 (c : Linear18Config) : List Word :=
  (q0SolutionsOrdered (rhs16 c)).map (· - (c.toSlice 0).b1)

def solutions18Linear (c : Linear18Config) : List (Word × Word) :=
  (a2Roots18 c).map fun a2 => (a2, solveA4 c a2)

private theorem sub_cancel_oldest (x y : Word) : x - (x - y) = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm y, BitVec.sub_add_cancel]

private theorem selector_zero_iff (b x t : Word) : b + (x - t) = 0#32 ↔ x = t - b := by
  rw [BitVec.add_comm b, ← BitVec.eq_sub_iff_add_eq, BitVec.sub_eq_iff_eq_add,
    BitVec.zero_sub, BitVec.sub_eq_add_neg, BitVec.add_comm (-b) t]

theorem e10_eq_zero (c : Linear18Config) :
    c.a6 + (c.a10 - temp2 c.a9 c.a8 c.a7) = 0 :=
  (selector_zero_iff ..).mpr (sub_cancel_oldest ..).symm

private theorem slice_a9 (c : Linear18Config) (a2 : Word) (he9 : c.Compatible) :
    (c.toSlice a2).a9 = c.a9 :=
  ((selector_zero_iff ..).mp he9).symm

private theorem slice_a10 (c : Linear18Config) (a2 : Word) (he9 : c.Compatible) :
    (c.toSlice a2).a10 = c.a10 := by
  change temp2 (c.toSlice a2).a9 c.a8 c.a7 - c.a6 = c.a10
  rw [slice_a9 c a2 he9]
  exact sub_cancel_oldest ..

private theorem step_impliedWord (k : Word) (h : History) (a : Word) :
    ReferenceRoundState.step k (impliedWord k h a) (stateOf h) = stateOf (push h a) := by
  rw [← ReferenceRoundState.round_eq_step, round_impliedWord]

private theorem slice_word13 (c : Linear18Config) (a2 : Word) :
    (c.toSlice a2).hi ++ (c.toSlice a2).low = c.w13Val :=
  (BitVec.eq_extractLsb'_append_extractLsb' c.w13Val 24 (by decide)).symm

private theorem boundary14 (c : Linear18Config) :
    impliedWord (c.coeff 14) (c.h14 c.a7) c.h18.x3 = c.w14 :=
  (impliedWord_oldest (c.coeff 14) (c.h14 0) c.h18.x3 c.a7).trans (sub_cancel_oldest ..)

private theorem boundary15 (c : Linear18Config) :
    impliedWord (c.coeff 15) (c.h15 c.a8) c.h18.x2 = c.w15 :=
  (impliedWord_oldest (c.coeff 15) (c.h15 0) c.h18.x2 c.a8).trans (sub_cancel_oldest ..)

private theorem toSlice_checkpoints (c : Linear18Config) (a2 : Word) (he9 : c.Compatible) :
    (c.toSlice a2).state14 = stateOf (c.h14 c.a7) ∧
      (c.toSlice a2).state15 = stateOf (c.h15 c.a8) ∧
      (c.toSlice a2).state16 = stateOf c.h16 := by
  have h13 : (c.toSlice a2).state13 = stateOf c.h13 := by
    simp only [LinearSliceA4.state13, LinearSliceA4.h13, slice_a9 c a2 he9, slice_a10 c a2 he9]
    rfl
  have h14 : (c.toSlice a2).state14 = stateOf (c.h14 c.a7) := by
    change ReferenceRoundState.step (c.coeff 13) ((c.toSlice a2).hi ++ (c.toSlice a2).low)
      (c.toSlice a2).state13 = _
    rw [h13, slice_word13]
    exact step_impliedWord (c.coeff 13) c.h13 c.h18.x4
  have h15 : (c.toSlice a2).state15 = stateOf (c.h15 c.a8) := by
    change ReferenceRoundState.step (c.coeff 14) c.w14 (c.toSlice a2).state14 = _
    rw [h14]
    exact boundary14 c ▸ step_impliedWord (c.coeff 14) (c.h14 c.a7) c.h18.x3
  refine ⟨h14, h15, ?_⟩
  change ReferenceRoundState.step (c.coeff 15) c.w15 (c.toSlice a2).state15 = _
  rw [h15]
  exact boundary15 c ▸ step_impliedWord (c.coeff 15) (c.h15 c.a8) c.h18.x2

private theorem impliedInputs_append (h : History) (xs ys : List (Word × Word)) :
    impliedInputs h (xs ++ ys) = impliedInputs h xs ++ impliedInputs (runHistory h xs) ys := by
  induction xs generalizing h <;> simp only [List.nil_append, List.cons_append, impliedInputs,
    runHistory, *]

theorem linear18Block_eq_forward (c : Linear18Config) (a2 a4 : Word) (he9 : c.Compatible) :
    linear18Block c a2 a4 = (c.toSlice a2).seed a4 := by
  let d := c.toSlice a2
  have hc := toSlice_checkpoints c a2 he9
  have h14 : d.a14 = c.h18.x4 := congrArg State.a hc.1
  have h15 : d.a15 = c.h18.x3 := congrArg State.a hc.2.1
  have h16 : d.a16 = c.h18.x2 := congrArg State.a hc.2.2
  have hi : Step18Decouple.inputs18 c.coeff (historyOf c.initial) c.h18 (early c a2 a4) =
      impliedInputs (historyOf c.initial)
        (d.observations a4 ++ [(c.coeff 16, c.h18.x1), (c.coeff 17, c.h18.x0)]) := by
    change impliedInputs (historyOf c.initial)
      [(c.coeff 0, c.a1), (c.coeff 1, a2), (c.coeff 2, c.a6), (c.coeff 3, a4),
       (c.coeff 4, c.a6), (c.coeff 5, c.a6), (c.coeff 6, c.a7), (c.coeff 7, c.a8),
       (c.coeff 8, c.a9), (c.coeff 9, c.a10), (c.coeff 10, c.h18.x7), (c.coeff 11, c.h18.x6),
       (c.coeff 12, c.h18.x5), (c.coeff 13, c.h18.x4), (c.coeff 14, c.h18.x3),
       (c.coeff 15, c.h18.x2), (c.coeff 16, c.h18.x1), (c.coeff 17, c.h18.x0)] = _
    have h9 : d.a9 = c.a9 := slice_a9 c a2 he9
    have h10 : d.a10 = c.a10 := slice_a10 c a2 he9
    rw [LinearSliceA4.observations, h9, h10, h14, h15, h16]
    rfl
  apply Vector.ext
  intro i hindex
  simp only [linear18Block, Step18Decouple.block18, Vector.getElem_ofFn, Step18Decouple.word18,
    hi, impliedInputs_append, LinearSliceA4.seed, Vector.getElem_mk, List.getElem_toArray,
    LinearSliceA4.inputs]
  have hidx : i < (impliedInputs (historyOf c.initial) (d.observations a4)).length := hindex
  rw [List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx, Option.map_some,
    Option.getD_some, List.getElem_map]
  rfl

private theorem target_two_steps (c : Linear18Config) :
    ReferenceRoundState.step (c.coeff 17) c.targetW17
      (ReferenceRoundState.step (c.coeff 16) c.targetW16 (stateOf c.h16)) = c.target := by
  rw [show ReferenceRoundState.step (c.coeff 16) c.targetW16 (stateOf c.h16) = stateOf c.h17 from
    step_impliedWord (c.coeff 16) c.h16 c.h18.x1]
  exact (step_impliedWord (c.coeff 17) c.h17 c.h18.x0).trans (stateOf_historyOf c.target)

private theorem step_e (coeff : Nat → Word) (i : Nat) (s : State) (w : Word) :
    (ReferenceRoundState.step (coeff i) w s).e = w + eBase coeff i s := by
  simp only [ReferenceRoundState.step, eBase, temp1Base]
  ac_rfl

private theorem step_pair_eq_iff (coeff : Nat → Word) (s : State) (u v u' v' : Word) :
    ReferenceRoundState.step (coeff 17) v (ReferenceRoundState.step (coeff 16) u s) =
      ReferenceRoundState.step (coeff 17) v' (ReferenceRoundState.step (coeff 16) u' s) ↔
      u = u' ∧ v = v' := by
  constructor
  · intro h
    have hf (w x : Word) :
        (ReferenceRoundState.step (coeff 17) x (ReferenceRoundState.step (coeff 16) w s)).f =
          (ReferenceRoundState.step (coeff 16) w s).e := rfl
    have hu : u = u' := by
      simpa only [hf, step_e, BitVec.add_sub_cancel] using
        congrArg (fun t : State => t.f - eBase coeff 16 s) h
    subst u'
    refine ⟨rfl, ?_⟩
    simpa only [step_e, BitVec.add_sub_cancel] using
      congrArg (fun t : State => t.e - eBase coeff 17 (ReferenceRoundState.step (coeff 16) u s)) h
  · rintro ⟨rfl, rfl⟩
    rfl

theorem linear18Block_target_iff (c : Linear18Config) (a2 a4 : Word) (he9 : c.Compatible) :
    let b := linear18Block c a2 a4
    ReferenceRoundState.state (word b) c.coeff c.initial 18 = c.target ↔
      word b 16 = c.targetW16 ∧ word b 17 = c.targetW17 := by
  let b := linear18Block c a2 a4
  have hs : ReferenceRoundState.state (word b) c.coeff c.initial 16 = stateOf c.h16 := by
    change ReferenceRoundState.state (word (linear18Block c a2 a4)) c.coeff c.initial 16 = _
    rw [linear18Block_eq_forward c a2 a4 he9]
    exact ((c.toSlice a2).state16_eq a4).trans (toSlice_checkpoints c a2 he9).2.2
  change ReferenceRoundState.step (c.coeff 17) (word b 17)
    (ReferenceRoundState.step (c.coeff 16) (word b 16)
      (ReferenceRoundState.state (word b) c.coeff c.initial 16)) = c.target ↔ _
  rw [hs, ← target_two_steps c, step_pair_eq_iff]

theorem linear18Block_boundary (c : Linear18Config) (a2 a4 : Word) :
    let b := linear18Block c a2 a4
    b[13] = c.w13Val ∧ b[14] = c.w14 ∧ b[15] = c.w15 := by
  simp only [linear18Block, Step18Decouple.block18, Vector.getElem_ofFn]
  exact ⟨rfl, boundary14 c, boundary15 c⟩

theorem linear18Block_low_iff (c : Linear18Config) (a2 a4 : Word) :
    ((linear18Block c a2 a4)[13]).setWidth 8 = c.low ↔ c.w13Val.setWidth 8 = c.low := by
  rw [(linear18Block_boundary c a2 a4).1]

theorem word16_indep_a4 (c : Linear18Config) (a2 a4 : Word) (he9 : c.Compatible) :
    word (linear18Block c a2 a4) 16 = word (linear18Block c a2 0) 16 := by
  rw [linear18Block_eq_forward c a2 a4 he9, linear18Block_eq_forward c a2 0 he9]
  exact (c.toSlice a2).word16_indep_a4 a4

theorem word16_eq_sigma0Difference (c : Linear18Config) (a2 a4 : Word) (he9 : c.Compatible) :
    word (linear18Block c a2 a4) 16 =
      sigma0Difference (a2 + (c.toSlice 0).b1) + (c.toSlice 0).base16 := by
  rw [linear18Block_eq_forward c a2 a4 he9]
  exact (c.toSlice 0).word16_eq_sigma0Difference a2 a4

private theorem choose_zero (f g : Word) : choose 0 f g = g := by
  change choose 0#32 f g = _
  simp only [choose, BitVec.zero_and, BitVec.not_zero, BitVec.allOnes_and, BitVec.zero_xor]

private theorem temp2_repeat (x y : Word) : temp2 x x y = bigSigma0 x + x := by
  simp only [temp2, majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem seed_w10_linear_a4 (c : Linear18Config) (a2 a4 : Word) :
    (linear18Block c a2 a4)[10] = (linear18Block c a2 0)[10] - a4 := by
  simp only [linear18Block, Step18Decouple.block18, Vector.getElem_ofFn]
  change impliedWord (c.coeff 10) ⟨c.a10, c.a9, c.a8, c.a7, c.a6, c.a6, a4, c.a6⟩ c.h18.x7 =
    impliedWord (c.coeff 10) ⟨c.a10, c.a9, c.a8, c.a7, c.a6, c.a6, 0#32, c.a6⟩ c.h18.x7 - a4
  simp only [impliedWord, temp1Base, stateOf, e10_eq_zero, choose_zero, temp2_repeat, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem sub_from_schedule (a b c d δ : Word) :
    a + (b - δ) + c + d = a + b + c + d - δ := by
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

theorem word17_linear_a4 (c : Linear18Config) (a2 a4 : Word) :
    word (linear18Block c a2 a4) 17 = w17Base c a2 - a4 := by
  have h1 : (linear18Block c a2 a4)[1] = (linear18Block c a2 0)[1] := by
    simp only [linear18Block, Step18Decouple.block18, Vector.getElem_ofFn]
    rfl
  have h2 : (linear18Block c a2 a4)[2] = (linear18Block c a2 0)[2] := by
    simp only [linear18Block, Step18Decouple.block18, Vector.getElem_ofFn]
    rfl
  simp (disch := decide) only [w17Base, ReferenceSchedule.word_step _ 17, Nat.reduceSub,
    ReferenceSchedule.word_seed, (linear18Block_boundary ..).2.2, seed_w10_linear_a4 c a2 a4, h1, h2]
  exact sub_from_schedule ..

theorem solveA4_exact (c : Linear18Config) (a2 : Word) :
    word (linear18Block c a2 (solveA4 c a2)) 17 = c.targetW17 :=
  (word17_linear_a4 c a2 _).trans (sub_cancel_oldest ..)

theorem solveA4_iff (c : Linear18Config) (a2 a4 : Word) :
    word (linear18Block c a2 a4) 17 = c.targetW17 ↔ solveA4 c a2 = a4 := by
  rw [word17_linear_a4, solveA4, BitVec.sub_eq_iff_eq_add, BitVec.sub_eq_iff_eq_add,
    BitVec.add_comm a4 c.targetW17]

theorem linear18Block_hits_target (c : Linear18Config) (a2 : Word) (he9 : c.Compatible)
    (hw16 : word (linear18Block c a2 0) 16 = c.targetW16) :
    let b := linear18Block c a2 (solveA4 c a2)
    ReferenceRoundState.state (word b) c.coeff c.initial 18 = c.target ∧
      b[13] = c.w13Val ∧ b[14] = c.w14 ∧ b[15] = c.w15 :=
  ⟨(linear18Block_target_iff c a2 _ he9).mpr
      ⟨(word16_indep_a4 c a2 _ he9).trans hw16, solveA4_exact c a2⟩,
    linear18Block_boundary c a2 _⟩

private theorem ordered_root_sound (x y : Word) (hx : x ∈ q0SolutionsOrdered y) :
    sigma0Difference x = y := by
  unfold q0SolutionsOrdered at hx
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hx
  dsimp only at hi
  split at hi
  · split at hi
    · rename_i hroot
      exact (Option.some.inj hi) ▸ hroot
    · cases hi
  · cases hi

theorem a2Roots18_sound (c : Linear18Config) (a2 a4 : Word) (he9 : c.Compatible)
    (ha2 : a2 ∈ a2Roots18 c) :
    word (linear18Block c a2 a4) 16 = c.targetW16 := by
  have hx : a2 + (c.toSlice 0).b1 ∈ q0SolutionsOrdered (rhs16 c) := by
    simpa only [a2Roots18, List.mem_map, BitVec.sub_eq_iff_eq_add, exists_eq_right] using ha2
  exact (word16_eq_sigma0Difference c a2 a4 he9).trans
    (BitVec.eq_sub_iff_add_eq.mp (ordered_root_sound _ _ hx))

theorem mem_a2Roots18 (c : Linear18Config) (a2 a4 : Word) (he9 : c.Compatible) :
    a2 ∈ a2Roots18 c ↔ word (linear18Block c a2 a4) 16 = c.targetW16 := by
  simp only [a2Roots18, List.mem_map, q0SolutionsOrdered_eq, BitVec.sub_eq_iff_eq_add,
    exists_eq_right, mem_q0Solutions, word16_eq_sigma0Difference c a2 a4 he9, rhs16, BitVec.eq_sub_iff_add_eq]

theorem solutions18Linear_sound (c : Linear18Config) (p : Word × Word) (he9 : c.Compatible)
    (hp : p ∈ solutions18Linear c) :
    let b := linear18Block c p.1 p.2
    ReferenceRoundState.state (word b) c.coeff c.initial 18 = c.target ∧
      b[13] = c.w13Val ∧ b[14] = c.w14 ∧ b[15] = c.w15 := by
  obtain ⟨a2, ha2, rfl⟩ := List.mem_map.mp hp
  exact linear18Block_hits_target c a2 he9 (a2Roots18_sound c a2 0 he9 ha2)

theorem solutions18Linear_complete (c : Linear18Config) (a2 a4 : Word) (he9 : c.Compatible) :
    (a2, a4) ∈ solutions18Linear c ↔
      ReferenceRoundState.state (word (linear18Block c a2 a4)) c.coeff c.initial 18 = c.target := by
  refine ⟨fun hp => (solutions18Linear_sound c (a2, a4) he9 hp).1, ?_⟩
  intro ht
  have hw := (linear18Block_target_iff c a2 a4 he9).mp ht
  exact List.mem_map.mpr ⟨a2, (mem_a2Roots18 c a2 a4 he9).mpr hw.1,
    congrArg (Prod.mk a2) ((solveA4_iff c a2 a4).mp hw.2)⟩

theorem a2Roots18_length_le (c : Linear18Config) :
    (a2Roots18 c).length ≤ 2048 := by
  let d := c.toSlice 0
  let offset := eBase c.coeff 16 d.state16
  have hb := d.pairSolutions19_length_le (c.targetW16 + offset) 0
  simp only [LinearSliceA4.pairSolutions19, LinearSliceA4.a2Roots19, List.length_map] at hb
  change (q0SolutionsOrdered (c.targetW16 + offset - (d.base16 + offset))).length ≤ 2048 at hb
  rw [BitVec.add_comm d.base16 offset, ← BitVec.sub_sub, BitVec.add_sub_cancel] at hb
  simpa only [a2Roots18, List.length_map, rhs16, d] using hb

theorem solutions18Linear_length_le (c : Linear18Config) :
    (solutions18Linear c).length ≤ 2048 := by
  simpa only [solutions18Linear, List.length_map] using a2Roots18_length_le c

/-- The remaining obstruction is precisely membership of the required difference in the Q0 image. -/
theorem solutions18Linear_nonempty_iff (c : Linear18Config) :
    (solutions18Linear c).isEmpty = false ↔ StepQ0Covering.InImageQ0 (rhs16 c) := by
  simp only [solutions18Linear, a2Roots18, List.isEmpty_map, q0SolutionsOrdered_eq,
    StepQ0Covering.inImageQ0_iff_mem_q0Solutions, List.isEmpty_eq_false_iff]
  exact ⟨List.exists_mem_of_ne_nil _, fun ⟨_, hx⟩ => List.ne_nil_of_mem hx⟩

/-- Run the forward checkpoint with its W[16] and any requested W[17]. -/
def forwardTarget18 (s : LinearSliceA4) (want17 : Word) : State :=
  ReferenceRoundState.step (s.coeff 17) want17
    (ReferenceRoundState.step (s.coeff 16) (word (s.seed 0) 16) s.state16)

def ofForward (s : LinearSliceA4) (want17 : Word) : Linear18Config :=
  ⟨s.coeff, s.initial, forwardTarget18 s want17, s.a1, s.a9, s.a10, s.low, s.w14, s.w15⟩

private def advance (k w : Word) (h : History) : History :=
  push h (nextA k w h)

private theorem step_as_history (k w : Word) (h : History) :
    ReferenceRoundState.step k w (stateOf h) = stateOf (advance k w h) :=
  (ReferenceRoundState.round_eq_step k w (stateOf h)).symm.trans (round_nextA k w h)

private theorem recover_oldest (k w : Word) (h : History) :
    impliedWord k {h with x7 := 0} (nextA k w h) - w = h.x7 := by
  let a := nextA k w h
  have he : w = impliedWord k {h with x7 := 0} a - h.x7 :=
    (impliedWord_nextA k w h).symm.trans (impliedWord_oldest k h a h.x7)
  exact (congrArg (fun x => impliedWord k {h with x7 := 0} a - x) he).trans (sub_cancel_oldest ..)

theorem forward_to_backward (s : LinearSliceA4) (want17 : Word) :
    let c := ofForward s want17
    c.Compatible ∧ c.toSlice s.a2 = s ∧ c.w13Val = s.hi ++ s.low ∧
      c.targetW16 = word (s.seed 0) 16 ∧ c.targetW17 = want17 := by
  let c := ofForward s want17
  let h14 := advance (s.coeff 13) (s.hi ++ s.low) s.h13
  let h15 := advance (s.coeff 14) s.w14 h14
  let h16 := advance (s.coeff 15) s.w15 h15
  let h17 := advance (s.coeff 16) (word (s.seed 0) 16) h16
  have ht : c.h18 = advance (s.coeff 17) want17 h17 := by
    simp only [c, ofForward, Linear18Config.h18, forwardTarget18, LinearSliceA4.state16,
      LinearSliceA4.state15, LinearSliceA4.state14, LinearSliceA4.state13,
      step_as_history, historyOf_stateOf]
    rfl
  have ha8 : c.a8 = s.a8 := by
    simp only [Linear18Config.a8, Linear18Config.h15, ht]
    exact recover_oldest (s.coeff 15) s.w15 h15
  have ha7 : c.a7 = s.a7 := by
    simp only [Linear18Config.a7, Linear18Config.h14, ht, ha8]
    exact recover_oldest (s.coeff 14) s.w14 h14
  have ha6 : c.a6 = s.a6 := by
    simp only [Linear18Config.a6, ha7, ha8]
    exact sub_cancel_oldest ..
  have hw13 : c.w13Val = s.hi ++ s.low := by
    simp only [Linear18Config.w13Val, Linear18Config.h13, ht, ha6, ha7, ha8]
    exact impliedWord_nextA (s.coeff 13) (s.hi ++ s.low) s.h13
  have hs : c.toSlice s.a2 = s := by
    simp only [Linear18Config.toSlice, ha6, ha7, ha8, hw13, ht,
      BitVec.setWidth_append_eq_right, BitVec.extractLsb'_append_eq_left]
    rfl
  change c.Compatible ∧ c.toSlice s.a2 = s ∧ c.w13Val = s.hi ++ s.low ∧
    c.targetW16 = word (s.seed 0) 16 ∧ c.targetW17 = want17
  refine ⟨?_, hs, hw13, ?_, ?_⟩
  · simp only [Linear18Config.Compatible, ha6, ha7, ha8]
    exact (selector_zero_iff ..).mpr rfl
  · simp only [Linear18Config.targetW16, Linear18Config.h16, ht]
    exact impliedWord_nextA (s.coeff 16) (word (s.seed 0) 16) h16
  · simp only [Linear18Config.targetW17, Linear18Config.h17, ht]
    exact impliedWord_nextA (s.coeff 17) want17 h17

theorem forward_slice_hits_target18 (s : LinearSliceA4) (want17 : Word) :
    let c := ofForward s want17
    let b := s.seed (solveA4 c s.a2)
    s.after b 18 = forwardTarget18 s want17 ∧
      b[13] = s.hi ++ s.low ∧ b[14] = s.w14 ∧ b[15] = s.w15 := by
  let c := ofForward s want17
  have hc := forward_to_backward s want17
  have hb (a4 : Word) : linear18Block c s.a2 a4 = s.seed a4 :=
    (linear18Block_eq_forward c s.a2 a4 hc.1).trans
      (congrArg (fun d : LinearSliceA4 => d.seed a4) hc.2.1)
  have hw16 : word (linear18Block c s.a2 0) 16 = c.targetW16 :=
    (congrArg (fun b => word b 16) (hb 0)).trans hc.2.2.2.1.symm
  have h13 : c.w13Val = s.hi ++ s.low := hc.2.2.1
  have hh := linear18Block_hits_target c s.a2 hc.1 hw16
  simp only [hb] at hh
  exact ⟨hh.1, hh.2.1.trans h13, hh.2.2⟩

theorem solveA4_ofForward (s : LinearSliceA4) (want17 : Word) :
    solveA4 (ofForward s want17) s.a2 = s.solveA4 (forwardTarget18 s want17).e := by
  let a4 := solveA4 (ofForward s want17) s.a2
  have he := congrArg State.e (forward_slice_hits_target18 s want17).1
  have h : (s.after (s.seed 0) 18).e - a4 = (forwardTarget18 s want17).e :=
    (s.state18_e_linear_a4 a4).symm.trans he
  change a4 = (s.after (s.seed 0) 18).e - (forwardTarget18 s want17).e
  rw [BitVec.eq_sub_iff_add_eq, BitVec.add_comm a4]
  exact ((BitVec.sub_eq_iff_eq_add).mp h).symm

end WordRecurrences.Step18LinearSolver
