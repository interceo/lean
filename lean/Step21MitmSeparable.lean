import Step21SliceA4

namespace WordRecurrences.Step21MitmSeparable

open Step19FiberAlgebra (eBase)

structure BaseSlice where
  coeff : Nat → Word
  initial : State
  low : BitVec 8
  w14 : Word
  w15 : Word
  a6 : Word
  a7 : Word
  a8 : Word

structure LeftVars where
  a1 : Word
  a2 : Word

structure RightVars where
  a11 : Word
  a12 : Word
  a13 : Word
  hi : BitVec 24

def BaseSlice.toSliceA4 (b : BaseSlice) (L : LeftVars) (R : RightVars) : Step20LiftA4.SliceA4 :=
  { coeff := b.coeff
    initial := b.initial
    low := b.low
    w14 := b.w14
    w15 := b.w15
    a1 := L.a1
    a2 := L.a2
    a6 := b.a6
    a7 := b.a7
    a8 := b.a8
    a11 := R.a11
    a12 := R.a12
    a13 := R.a13
    hi := R.hi }

private def zeroRight : RightVars := ⟨0, 0, 0, 0⟩

private def leftSlice (b : BaseSlice) (L : LeftVars) : Step21SliceA4.SliceA4 :=
  b.toSliceA4 L zeroRight

def leftWord9 (b : BaseSlice) (L : LeftVars) : Word :=
  let c := leftSlice b L
  impliedWord (b.coeff 9) ⟨c.a9, b.a8, b.a7, b.a6, b.a6, 0, b.a6, L.a2⟩ c.a10

def leftWord16 (b : BaseSlice) (L : LeftVars) : Word :=
  let c := leftSlice b L
  sigma0Difference (L.a2 + c.b1) + c.base16

def baseWord10 (b : BaseSlice) : Word :=
  let c := leftSlice b ⟨0, 0⟩
  impliedWord (b.coeff 10) ⟨c.a10, c.a9, b.a8, b.a7, b.a6, b.a6, 0, b.a6⟩ 0

def leftTerm17 (b : BaseSlice) (L : LeftVars) : Word :=
  let h1 := push (historyOf b.initial) L.a1
  let w1 := impliedWord (b.coeff 1) h1 L.a2
  let w2 := impliedWord (b.coeff 2) (push h1 L.a2) b.a6
  smallSigma1 b.w15 + baseWord10 b + smallSigma0 w2 + w1

def rightTerm17 (_b : BaseSlice) (R : RightVars) : Word :=
  R.a11

def rightState17 (b : BaseSlice) (R : RightVars) (w16 : Word) : State :=
  ReferenceRoundState.step (b.coeff 16) w16 (b.toSliceA4 ⟨0, 0⟩ R).state16

def rightNeed17 (b : BaseSlice) (R : RightVars) (w16 tH : Word) : Word :=
  tH - (rightTerm17 b R + eBase b.coeff 17 (rightState17 b R w16))

theorem word9_indep_right_a4 (b : BaseSlice) (L : LeftVars) (R : RightVars) (a4 : Word) :
    ReferenceSchedule.word ((b.toSliceA4 L R).seed a4) 9 = leftWord9 b L := by
  rw [ReferenceSchedule.word_seed _ 9 (by decide), Step20LiftA4.seed_w9_indep_a4 (b.toSliceA4 L R) a4]
  rfl

theorem word16_indep_right_a4 (b : BaseSlice) (L : LeftVars) (R : RightVars) (a4 : Word) :
    ReferenceSchedule.word ((b.toSliceA4 L R).seed a4) 16 = leftWord16 b L :=
  Step21SliceA4.sliceA4_word16_eq_sigma0Difference (b.toSliceA4 L R) L.a2 a4

theorem word10_eq_add_a11 (b : BaseSlice) (L : LeftVars) (R : RightVars) (a4 : Word) :
    ReferenceSchedule.word ((b.toSliceA4 L R).seed a4) 10 = R.a11 + baseWord10 b := by
  rw [ReferenceSchedule.word_seed _ 10 (by decide), Step20LiftA4.seed_w10_indep_a4 (b.toSliceA4 L R) a4]
  let c := leftSlice b ⟨0, 0⟩
  let h : History := ⟨c.a10, c.a9, b.a8, b.a7, b.a6, b.a6, 0, b.a6⟩
  change impliedWord (b.coeff 10) h R.a11 = R.a11 + impliedWord (b.coeff 10) h 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

theorem word17_separable (b : BaseSlice) (L : LeftVars) (R : RightVars) (a4 : Word) :
    ReferenceSchedule.word ((b.toSliceA4 L R).seed a4) 17 =
      leftTerm17 b L + rightTerm17 b R := by
  simp only [ReferenceSchedule.word_step _ 17 (by decide), Nat.reduceSub, word10_eq_add_a11]
  simp (disch := decide) only [ReferenceSchedule.word_seed, (Step20LiftA4.seed_boundary ..).2.2,
    leftTerm17, rightTerm17]
  ac_rfl

private theorem after_succ (c : Step20LiftA4.SliceA4) (seed : Vector Word 16) (n : Nat) :
    c.after seed (n + 1) =
      ReferenceRoundState.step (c.coeff n) (ReferenceSchedule.word seed n) (c.after seed n) :=
  rfl

theorem state17_of_fixed_w16 (b : BaseSlice) (L : LeftVars) (R : RightVars) (a4 w16 : Word)
    (hw16 : leftWord16 b L = w16) :
    let c := b.toSliceA4 L R
    c.after (c.seed a4) 17 = rightState17 b R w16 := by
  simp only [after_succ (b.toSliceA4 L R) _ 16, Step20LiftA4.state16_eq, word16_indep_right_a4,
    hw16, rightState17]
  rfl

private theorem step_e (coeff : Nat → Word) (n : Nat) (s : State) (w : Word) :
    (ReferenceRoundState.step (coeff n) w s).e = w + eBase coeff n s := by
  simp only [ReferenceRoundState.step, eBase, temp1Base]
  ac_rfl

theorem step18_e_mitm_iff (b : BaseSlice) (L : LeftVars) (R : RightVars) (a4 w16 tH : Word)
    (hw16 : leftWord16 b L = w16) :
    let c := b.toSliceA4 L R
    (c.after (c.seed a4) 18).e = tH ↔ leftTerm17 b L = rightNeed17 b R w16 tH := by
  simp only [after_succ (b.toSliceA4 L R) _ 17, word17_separable,
    state17_of_fixed_w16 b L R a4 w16 hw16]
  simp only [step_e, rightNeed17, BitVec.eq_sub_iff_add_eq, BitVec.add_assoc]
  rfl

theorem step21_hg_mitm_a4_iff (b : BaseSlice) (L : LeftVars) (R : RightVars) (w16 tH : Word)
    (hw16 : leftWord16 b L = w16) (hmatch : leftTerm17 b L = rightNeed17 b R w16 tH)
    (tG a4 : Word) :
    let c := b.toSliceA4 L R
    (c.after (c.seed a4) 21).h = tH ∧ (c.after (c.seed a4) 21).g = tG ↔
      a4 ∈ c.a4Roots tG :=
  Step21SliceA4.step21_hg_iff_a4Roots (b.toSliceA4 L R) tH tG a4
    ((step18_e_mitm_iff b L R 0 w16 tH hw16).mpr hmatch)

/-- At fixed a1, translate the schedule word into the round-17 e target of a reference slice. -/
def leftA2Roots (b : BaseSlice) (a1 w16 : Word) : List Word :=
  Step21SliceA4.a2RootsA4 (leftSlice b ⟨a1, 0⟩) (rightState17 b zeroRight w16).e

theorem step21_mitm_a2_family (b : BaseSlice) (L : LeftVars) (w16 : Word) :
    leftWord16 b L = w16 ↔ L.a2 ∈ leftA2Roots b L.a1 w16 := by
  have hm := Step21SliceA4.mem_a2RootsA4 (leftSlice b ⟨L.a1, 0⟩)
    (rightState17 b zeroRight w16).e L.a2 0
  change L.a2 ∈ leftA2Roots b L.a1 w16 ↔
    ((leftSlice b L).after ((leftSlice b L).seed 0) 17).e = (rightState17 b zeroRight w16).e at hm
  have hs : (leftSlice b L).after ((leftSlice b L).seed 0) 17 =
      rightState17 b zeroRight (leftWord16 b L) :=
    state17_of_fixed_w16 b L zeroRight 0 _ rfl
  rw [hm, hs]
  simp only [rightState17, step_e, ← BitVec.eq_sub_iff_add_eq, BitVec.add_sub_cancel]

theorem leftA2Roots_length_le (b : BaseSlice) (a1 w16 : Word) :
    (leftA2Roots b a1 w16).length ≤ 2048 :=
  Step21SliceA4.a2RootsA4_length_le (leftSlice b ⟨a1, 0⟩) (rightState17 b zeroRight w16).e

end WordRecurrences.Step21MitmSeparable
