import StepSparseMitm
import StepSpliceCut

namespace WordRecurrences.StepDoubleSpliceCut

open ReferenceRoundState ReferenceSchedule Step64MeetSplit StepSparseMitm StepSpliceCut

def twoPassOuterWords (R1 : Nat) (coeff : Nat → Word) (initial : State)
    (innerSeed : Vector Word 16) (c8 c15 : Word) : Nat → Word :=
  let u := stateToVec8 (translateState (state (word innerSeed) coeff initial R1) initial)
  word (sparseSeed u c8 c15)

private theorem stateFrom_eq_splice (words coeff : Nat → Word) (checkpoint : State) (start n : Nat) :
    stateFrom words coeff checkpoint start n =
      Step64BackwardWindow.stateFrom words coeff checkpoint start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (step (coeff (start + n)) (words (start + n))) ih

private theorem rewind_zero_iff (words coeff : Nat → Word) (initial sMid : State) (m : Nat) :
    rewind words coeff 0 m sMid = initial ↔ state words coeff initial m = sMid := by
  simpa only [Nat.zero_add, state] using
    eq_comm.trans (state_add_eq_iff words coeff initial sMid 0 m).symm

theorem twoPass_fixedInitial_spliceCut_iff (R1 R2 m p : Nat) (hmp : m ≤ p) (hpR : p ≤ R2)
    (coeff : Nat → Word) (initial targetOut : State) (innerSeed : Vector Word 16) (c8 c15 : Word) :
    let outerWords := twoPassOuterWords R1 coeff initial innerSeed c8 c15
    translateState (twoPassState R1 R2 coeff initial innerSeed c8 c15) initial = targetOut ↔
      ∃ sMid : State, rewind outerWords coeff 0 m sMid = initial ∧
        stateFrom outerWords coeff sMid m (p - m) =
          rewind outerWords coeff p (R2 - p) (removeOffset targetOut initial) := by
  simpa only [twoPassState, RingClosed, forwardTo, stateFrom_eq_splice, twoPassOuterWords] using
    (fixedInitial_spliceCut_iff (twoPassOuterWords R1 coeff initial innerSeed c8 c15)
      coeff initial targetOut R2 m p hmp hpR)

/-- The gap endpoints skip three rounds. The recovered triple must match the fixed schedule. -/
theorem twoPass_indirect3_iff (R1 R2 m p : Nat) (hmp : m ≤ p) (hpR : p + 3 ≤ R2)
    (coeff : Nat → Word) (initial targetOut : State) (innerSeed : Vector Word 16) (c8 c15 : Word) :
    let outerWords := twoPassOuterWords R1 coeff initial innerSeed c8 c15
    translateState (twoPassState R1 R2 coeff initial innerSeed c8 c15) initial = targetOut ↔
      ∃ sMid : State, rewind outerWords coeff 0 m sMid = initial ∧
        let sP := stateFrom outerWords coeff sMid m (p - m)
        let sP3 := rewind outerWords coeff (p + 3) (R2 - (p + 3)) (removeOffset targetOut initial)
        IndirectMatch3 sP sP3 ∧
          impliedTriple3 (coeff p) (coeff (p + 1)) (coeff (p + 2)) sP sP3 =
            (outerWords p, outerWords (p + 1), outerWords (p + 2)) := by
  let words := twoPassOuterWords R1 coeff initial innerSeed c8 c15
  constructor
  · intro h
    let sMid := state words coeff initial m
    have h0 := (rewind_zero_iff words coeff initial sMid m).mpr rfl
    refine ⟨sMid, h0, ?_⟩
    simpa only [stateFrom_eq_splice, forwardTo, ringStepBack, wrapBackward, h0] using
      (spliceCut_indirect3_iff words coeff targetOut R2 m p sMid hmp hpR).mp ⟨initial, h, rfl⟩
  · rintro ⟨sMid, h0, h⟩
    obtain ⟨s0, hclosed, hMid⟩ :=
      (spliceCut_indirect3_iff words coeff targetOut R2 m p sMid hmp hpR).mpr (by
        simpa only [stateFrom_eq_splice, forwardTo, ringStepBack, wrapBackward,
          show rewind words coeff 0 m sMid = initial from h0] using h)
    exact (show RingClosed words coeff initial targetOut R2 from
      (((rewind_zero_iff words coeff s0 sMid m).mpr hMid).symm.trans h0) ▸ hclosed)

theorem twoPass_outer16_continuation_spliceCut (R1 R2 p : Nat) (hp : 16 ≤ p) (hpR : p ≤ R2)
    (coeff : Nat → Word) (initial targetOut : State) (innerSeed : Vector Word 16) (c8 c15 : Word) :
    let outerWords := twoPassOuterWords R1 coeff initial innerSeed c8 c15
    let sInner := state (word innerSeed) coeff initial R1
    translateState (twoPassState R1 R2 coeff initial innerSeed c8 c15) initial = targetOut ↔
      stateFrom outerWords coeff (outerBridge16 coeff initial c8 c15 sInner) 16 (p - 16) =
        rewind outerWords coeff p (R2 - p) (removeOffset targetOut initial) := by
  let words := twoPassOuterWords R1 coeff initial innerSeed c8 c15
  have hP : stateFrom words coeff (state words coeff initial 16) 16 (p - 16) =
      state words coeff initial p := by
    simpa only [stateFrom_eq_splice, show 16 + (p - 16) = p by omega] using
      Step64BackwardWindow.stateFrom_eq_state_add words coeff initial 16 (p - 16)
  have hcut : RingClosed words coeff initial targetOut R2 ↔
      state words coeff initial p = rewind words coeff p (R2 - p) (removeOffset targetOut initial) :=
    (ringClosed_iff words coeff initial targetOut R2).trans (by
      simpa only [show p + (R2 - p) = R2 by omega] using
        state_add_eq_iff words coeff initial (removeOffset targetOut initial) p (R2 - p))
  exact ⟨fun h => hP.trans (hcut.mp h), fun h => hcut.mpr (hP.symm.trans h)⟩

private def cancelBack (k : Nat) (c : Nat → Word) (v : Word) : Nat → Word
  | 0 => v
  | d + 1 => c (k - (d + 1)) - smallSigma0 (cancelBack k c v d)

/-- Set input `k` to `v` and solve backward for the adjacent sums below it. -/
def cancelPrefix (k : Fin 8) (c : Nat → Word) (u : Vector Word 8) (v : Word) : Vector Word 8 :=
  Vector.ofFn fun i => if i.val ≤ k.val then cancelBack k.val c v (k.val - i.val) else u[i.val]

private def adjacentSum (u : Vector Word 8) (i : Fin 7) : Word :=
  smallSigma0 u[i.val + 1] + u[i.val]

private def pairAfterCancel (k : Fin 8) (c : Nat → Word) (u : Vector Word 8) (v : Word)
    (i : Fin 7) : Word :=
  if i.val < k.val then c i.val
  else if i.val = k.val then smallSigma0 u[i.val + 1] + v
  else adjacentSum u i

private theorem adjacentSum_cancelPrefix (k : Fin 8) (c : Nat → Word) (u : Vector Word 8)
    (v : Word) (i : Fin 7) :
    adjacentSum (cancelPrefix k c u v) i = pairAfterCancel k c u v i := by
  by_cases h : i.val < k.val
  · have hd : k.val - i.val = k.val - (i.val + 1) + 1 := by omega
    have hc : k.val - (k.val - (i.val + 1) + 1) = i.val := by omega
    simp only [adjacentSum, cancelPrefix, Vector.getElem_ofFn, ite_eq_left (show i.val + 1 ≤ k.val by omega),
      ite_eq_left (Nat.le_of_lt h), pairAfterCancel, ite_eq_left h, hd, cancelBack, hc]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · by_cases hi : i.val = k.val
    · simp only [adjacentSum, cancelPrefix, Vector.getElem_ofFn,
        ite_eq_right (show ¬i.val + 1 ≤ k.val by omega), ite_eq_left (Nat.le_of_eq hi),
        pairAfterCancel, ite_eq_right h, ite_eq_left hi,
        show k.val - i.val = 0 by omega, cancelBack]
    · simp only [adjacentSum, cancelPrefix, Vector.getElem_ofFn,
        ite_eq_right (show ¬i.val + 1 ≤ k.val by omega),
        ite_eq_right (show ¬i.val ≤ k.val by omega), pairAfterCancel, ite_eq_right h, ite_eq_right hi]

private theorem cancelPrefix_last (k : Fin 8) (c : Nat → Word) (u : Vector Word 8) (v : Word) :
    (cancelPrefix k c u v)[7] = if k.val = 7 then v else u[7] := by
  by_cases hk : k.val = 7
  · simp only [cancelPrefix, Vector.getElem_ofFn, hk, Nat.le_refl, ite_true, Nat.sub_self, cancelBack]
  · simp only [cancelPrefix, Vector.getElem_ofFn, ite_eq_right (show ¬7 ≤ k.val by omega),
      ite_eq_right hk]

private theorem sparse_word_table (u : Vector Word 8) (c8 c15 : Word) :
    let w := word (sparseSeed u c8 c15)
    let a := adjacentSum u
    let a16 := a 0
    let a17 := smallSigma1 c15 + a 1
    let a18 := smallSigma1 a16 + a 2
    let a19 := smallSigma1 a17 + a 3
    let a20 := smallSigma1 a18 + a 4
    let a21 := smallSigma1 a19 + a 5
    let a22 := smallSigma1 a20 + c15 + a 6
    w 16 = a16 ∧ w 17 = a17 ∧ w 18 = a18 ∧ w 19 = a19 ∧
      w 20 = a20 ∧ w 21 = a21 ∧ w 22 = a22 ∧
      w 23 = smallSigma1 a21 + a16 + smallSigma0 c8 + u[7] := by
  simp only [sparseSeed_eq_sparseBlock, StepSparseOuter.sparse_word16, StepSparseOuter.sparse_word17,
    StepSparseOuter.sparse_word18, StepSparseOuter.sparse_word19, StepSparseOuter.sparse_word20,
    StepSparseOuter.sparse_word21, StepSparseOuter.sparse_word22, StepSparseOuter.sparse_word23,
    adjacentSum, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sparse_cancel_table (k : Fin 8) (c : Nat → Word) (u : Vector Word 8)
    (c8 c15 v : Word) :
    let w := word (sparseSeed (cancelPrefix k c u v) c8 c15)
    let a := pairAfterCancel k c u v
    let a16 := a 0
    let a17 := smallSigma1 c15 + a 1
    let a18 := smallSigma1 a16 + a 2
    let a19 := smallSigma1 a17 + a 3
    let a20 := smallSigma1 a18 + a 4
    let a21 := smallSigma1 a19 + a 5
    let a22 := smallSigma1 a20 + c15 + a 6
    w 16 = a16 ∧ w 17 = a17 ∧ w 18 = a18 ∧ w 19 = a19 ∧
      w 20 = a20 ∧ w 21 = a21 ∧ w 22 = a22 ∧
      w 23 = smallSigma1 a21 + a16 + smallSigma0 c8 + (if k.val = 7 then v else u[7]) := by
  simpa only [adjacentSum_cancelPrefix, cancelPrefix_last] using
    sparse_word_table (cancelPrefix k c u v) c8 c15

theorem sparse_cancel_w16_w18 (c : Nat → Word) (u : Vector Word 8) (c8 c15 v : Word) :
    let w := word (sparseSeed (cancelPrefix 1 c u v) c8 c15)
    let a18 := smallSigma1 (c 0) + (smallSigma0 u[3] + u[2])
    let a20 := smallSigma1 a18 + (smallSigma0 u[5] + u[4])
    let a22 := smallSigma1 a20 + c15 + (smallSigma0 u[7] + u[6])
    w 16 = c 0 ∧ w 17 = smallSigma1 c15 + smallSigma0 u[2] + v ∧
      w 18 = a18 ∧ w 20 = a20 ∧ w 22 = a22 := by
  have h := sparse_cancel_table 1 c u c8 c15 v
  exact ⟨h.1, h.2.1.trans (BitVec.add_assoc (smallSigma1 c15) (smallSigma0 u[2]) v).symm,
    h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private theorem sparse_word24 (u : Vector Word 8) (c8 c15 : Word) :
    let w := word (sparseSeed u c8 c15)
    w 24 = smallSigma1 (w 22) + w 17 + c8 := by
  simp (disch := decide) only [word_step _ 24 (by decide), Nat.reduceSub, word_seed]
  rw [show smallSigma0 (sparseSeed u c8 c15)[9] = 0#32 from
    (show smallSigma0 0#32 = 0#32 by decide), BitVec.add_zero,
    show (sparseSeed u c8 c15)[8] = c8 from rfl]

theorem sparse_cancel_w24_linear (c : Nat → Word) (u : Vector Word 8) (c8 c15 v delta : Word) :
    let w := word (sparseSeed (cancelPrefix 1 c u v) c8 c15)
    let w' := word (sparseSeed (cancelPrefix 1 c u (v + delta)) c8 c15)
    w' 24 = w 24 + delta := by
  have h := sparse_cancel_w16_w18 c u c8 c15 v
  have h' := sparse_cancel_w16_w18 c u c8 c15 (v + delta)
  simp only [sparse_word24, h.2.1, h'.2.1, h.2.2.2.2, h'.2.2.2.2]
  ac_rfl

theorem sparse_cancel_w17_w19_w21 (c : Nat → Word) (u : Vector Word 8) (c8 c15 v : Word) :
    let w := word (sparseSeed (cancelPrefix 2 c u v) c8 c15)
    let a17 := smallSigma1 c15 + c 1
    let a19 := smallSigma1 a17 + (smallSigma0 u[4] + u[3])
    let a21 := smallSigma1 a19 + (smallSigma0 u[6] + u[5])
    w 16 = c 0 ∧ w 17 = a17 ∧ w 18 = smallSigma1 (c 0) + smallSigma0 u[3] + v ∧
      w 19 = a19 ∧ w 21 = a21 ∧ w 23 = smallSigma1 a21 + c 0 + smallSigma0 c8 + u[7] := by
  have h := sparse_cancel_table 2 c u c8 c15 v
  exact ⟨h.1, h.2.1, h.2.2.1.trans (BitVec.add_assoc (smallSigma1 (c 0)) (smallSigma0 u[3]) v).symm,
    h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem sparse_cancel_chain_k (c : Nat → Word) (u : Vector Word 8) (c8 c15 v : Word) :
    let w := word (sparseSeed (cancelPrefix 3 c u v) c8 c15)
    let a17 := smallSigma1 c15 + c 1
    let a18 := smallSigma1 (c 0) + c 2
    let a20 := smallSigma1 a18 + (smallSigma0 u[5] + u[4])
    let a22 := smallSigma1 a20 + c15 + (smallSigma0 u[7] + u[6])
    w 16 = c 0 ∧ w 17 = a17 ∧ w 18 = a18 ∧
      w 19 = smallSigma1 a17 + smallSigma0 u[4] + v ∧ w 20 = a20 ∧ w 22 = a22 := by
  have h := sparse_cancel_table 3 c u c8 c15 v
  exact ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1.trans (BitVec.add_assoc (smallSigma1 (smallSigma1 c15 + c 1)) (smallSigma0 u[4]) v).symm,
    h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem sparse_cascade_w16_to_w22_const_w23_linear (c : Nat → Word) (u : Vector Word 8)
    (c8 c15 v : Word) :
    let w := word (sparseSeed (cancelPrefix 7 c u v) c8 c15)
    let a17 := smallSigma1 c15 + c 1
    let a18 := smallSigma1 (c 0) + c 2
    let a19 := smallSigma1 a17 + c 3
    let a20 := smallSigma1 a18 + c 4
    let a21 := smallSigma1 a19 + c 5
    let a22 := smallSigma1 a20 + c15 + c 6
    w 16 = c 0 ∧ w 17 = a17 ∧ w 18 = a18 ∧ w 19 = a19 ∧
      w 20 = a20 ∧ w 21 = a21 ∧ w 22 = a22 ∧
      w 23 = smallSigma1 a21 + c 0 + smallSigma0 c8 + v := by
  exact sparse_cancel_table 7 c u c8 c15 v

/-- The seven fixed expanded words agree for any change of the final free word. -/
theorem sparse_cancel_u7_linear_w23 (c : Nat → Word) (u : Vector Word 8) (c8 c15 v delta : Word) :
    let w := word (sparseSeed (cancelPrefix 7 c u v) c8 c15)
    let w' := word (sparseSeed (cancelPrefix 7 c u (v + delta)) c8 c15)
    (∀ i : Fin 7, w' (16 + i.val) = w (16 + i.val)) ∧ w' 23 = w 23 + delta := by
  have h := sparse_cascade_w16_to_w22_const_w23_linear c u c8 c15 v
  have h' := sparse_cascade_w16_to_w22_const_w23_linear c u c8 c15 (v + delta)
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h'.1.trans h.1.symm
    · exact h'.2.1.trans h.2.1.symm
    · exact h'.2.2.1.trans h.2.2.1.symm
    · exact h'.2.2.2.1.trans h.2.2.2.1.symm
    · exact h'.2.2.2.2.1.trans h.2.2.2.2.1.symm
    · exact h'.2.2.2.2.2.1.trans h.2.2.2.2.2.1.symm
    · exact h'.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.1.symm
  · exact h'.2.2.2.2.2.2.2.trans ((BitVec.add_assoc _ v delta).symm.trans
      (congrArg (· + delta) h.2.2.2.2.2.2.2.symm))

theorem sparse_cascade_reaches_w23 (c : Nat → Word) (u : Vector Word 8) (c8 c15 target : Word) :
    ∃ v : Word,
      let w := word (sparseSeed (cancelPrefix 7 c u v) c8 c15)
      let baseline := word (sparseSeed (cancelPrefix 7 c u 0) c8 c15)
      (∀ i : Fin 7, w (16 + i.val) = baseline (16 + i.val)) ∧ w 23 = target := by
  let base := word (sparseSeed (cancelPrefix 7 c u 0) c8 c15) 23
  have h := sparse_cancel_u7_linear_w23 c u c8 c15 0 (target - base)
  exact ⟨_, h.1, h.2.trans ((BitVec.add_comm base (target - base)).trans
    (BitVec.sub_add_cancel target base))⟩

end WordRecurrences.StepDoubleSpliceCut
