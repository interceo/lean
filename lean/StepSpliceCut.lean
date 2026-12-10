import Step64BackwardWindow
import ReferenceRoundState

namespace WordRecurrences.StepSpliceCut

open ReferenceRoundState (state step rewind)
open Step64BackwardWindow (stateFrom stateFrom_eq_state_add)

def RingClosed (words coeff : Nat → Word) (initial targetDiff : State) (R : Nat) : Prop :=
  translateState (state words coeff initial R) initial = targetDiff

instance (words coeff : Nat → Word) (initial targetDiff : State) (R : Nat) :
    Decidable (RingClosed words coeff initial targetDiff R) := by
  unfold RingClosed
  infer_instance

abbrev removeOffset (target offset : State) : State :=
  untranslateState target offset

def wrapBackward (words coeff : Nat → Word) (initial targetDiff : State) (R p : Nat) : State :=
  rewind words coeff p (R - p) (removeOffset targetDiff initial)

def ringStepBack (words coeff : Nat → Word) (targetDiff : State) (R m p : Nat) (sMid : State) : State :=
  wrapBackward words coeff (rewind words coeff 0 m sMid) targetDiff R p

def forwardTo (words coeff : Nat → Word) (m p : Nat) (sMid : State) : State :=
  stateFrom words coeff sMid m (p - m)

private theorem removeOffset_translate (s offset : State) :
    removeOffset (translateState s offset) offset = s := by
  simp only [translateState, removeOffset, untranslateState, BitVec.add_sub_cancel]

theorem ringClosed_iff (words coeff : Nat → Word) (initial targetDiff : State) (R : Nat) :
    RingClosed words coeff initial targetDiff R ↔
      state words coeff initial R = removeOffset targetDiff initial :=
  ⟨fun h => (removeOffset_translate _ initial).symm.trans (congrArg (removeOffset · initial) h),
    fun h => (congrArg (translateState · initial) h).trans (translateState_remove targetDiff initial)⟩

private theorem state_mid_iff (words coeff : Nat → Word) (s0 sMid : State) (m : Nat) :
    state words coeff s0 m = sMid ↔ rewind words coeff 0 m sMid = s0 := by
  simpa only [Nat.zero_add, state] using
    (ReferenceRoundState.state_add_eq_iff words coeff s0 sMid 0 m).trans eq_comm

private theorem forwardTo_state (words coeff : Nat → Word) (s0 : State) (m p : Nat) (hmp : m ≤ p) :
    forwardTo words coeff m p (state words coeff s0 m) = state words coeff s0 p := by
  simpa only [forwardTo, show m + (p - m) = p by omega] using
    stateFrom_eq_state_add words coeff s0 m (p - m)

private theorem cut_match_iff (words coeff : Nat → Word) (s0 sMid targetDiff : State)
    (R m p : Nat) (hmp : m ≤ p) (hpr : p ≤ R) (hm : state words coeff s0 m = sMid) :
    RingClosed words coeff s0 targetDiff R ↔
      forwardTo words coeff m p sMid = wrapBackward words coeff s0 targetDiff R p := by
  rw [ringClosed_iff, ← hm, forwardTo_state _ _ _ _ _ hmp, wrapBackward]
  simpa only [Nat.add_comm p, Nat.sub_add_cancel hpr] using
    ReferenceRoundState.state_add_eq_iff words coeff s0 (removeOffset targetDiff s0) p (R - p)

theorem spliceCut_ring_iff (words coeff : Nat → Word) (targetDiff : State)
    (R m p : Nat) (sMid : State) (hmp : m ≤ p) (hpr : p ≤ R) :
    (∃ s0 : State, RingClosed words coeff s0 targetDiff R ∧ state words coeff s0 m = sMid) ↔
      forwardTo words coeff m p sMid = ringStepBack words coeff targetDiff R m p sMid := by
  constructor
  · intro ⟨s0, h, hm⟩
    rw [ringStepBack, (state_mid_iff words coeff s0 sMid m).mp hm]
    exact (cut_match_iff words coeff s0 sMid targetDiff R m p hmp hpr hm).mp h
  · intro h
    let s0 := rewind words coeff 0 m sMid
    have hm := (state_mid_iff words coeff s0 sMid m).mpr rfl
    exact ⟨s0, (cut_match_iff words coeff s0 sMid targetDiff R m p hmp hpr hm).mpr h, hm⟩

theorem fixedInitial_spliceCut_iff (words coeff : Nat → Word) (initial targetDiff : State)
    (R m p : Nat) (hmp : m ≤ p) (hpr : p ≤ R) :
    RingClosed words coeff initial targetDiff R ↔
      ∃ sMid : State, rewind words coeff 0 m sMid = initial ∧
        forwardTo words coeff m p sMid = rewind words coeff p (R - p) (removeOffset targetDiff initial) := by
  constructor
  · intro h
    exact ⟨state words coeff initial m, (state_mid_iff words coeff initial _ m).mp rfl,
      (cut_match_iff words coeff initial _ targetDiff R m p hmp hpr rfl).mp h⟩
  · intro ⟨sMid, h0, h⟩
    have hm := (state_mid_iff words coeff initial sMid m).mpr h0
    exact (cut_match_iff words coeff initial sMid targetDiff R m p hmp hpr hm).mpr h

def step3 (k0 k1 k2 : Word) (ws : Word × Word × Word) (s : State) : State :=
  step k2 ws.2.2 (step k1 ws.2.1 (step k0 ws.1 s))

/-- The five register equations that survive a gap of three unknown words. -/
def IndirectMatch3 (s t : State) : Prop :=
  t.d = s.a ∧ t.h = s.e ∧
    t.c - temp2 s.a s.b s.c = t.g - s.d ∧
    t.b - temp2 t.c s.a s.b = t.f - s.c ∧
    t.a - temp2 t.b t.c s.a = t.e - s.b

instance (s t : State) : Decidable (IndirectMatch3 s t) := by
  unfold IndirectMatch3
  infer_instance

/-- Recover the words by prescribing the successive a-register values c, b and a of the endpoint. -/
def impliedTriple3 (k0 k1 k2 : Word) (s t : State) : Word × Word × Word :=
  let h0 := historyOf s
  let h1 := push h0 t.c
  let h2 := push h1 t.b
  (impliedWord k0 h0 t.c, impliedWord k1 h1 t.b, impliedWord k2 h2 t.a)

theorem indirectMatch1_word_free (k w : Word) (s0 : State) :
    let s1 := step k w s0
    s1.b = s0.a ∧ s1.c = s0.b ∧ s1.d = s0.c ∧
      s1.f = s0.e ∧ s1.g = s0.f ∧ s1.h = s0.g ∧
      s1.a - temp2 s0.a s0.b s0.c = s1.e - s0.d := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [step, temp2, BitVec.add_sub_cancel]
  rw [BitVec.add_comm s0.d, BitVec.add_sub_cancel]

theorem indirectMatch3_word_free (k0 k1 k2 w0 w1 w2 : Word) (s0 : State) :
    let s3 := step k2 w2 (step k1 w1 (step k0 w0 s0))
    IndirectMatch3 s0 s3 :=
  ⟨rfl, rfl, (indirectMatch1_word_free k0 w0 s0).2.2.2.2.2.2,
    (indirectMatch1_word_free k1 w1 (step k0 w0 s0)).2.2.2.2.2.2,
    (indirectMatch1_word_free k2 w2 (step k1 w1 (step k0 w0 s0))).2.2.2.2.2.2⟩

private theorem step_impliedWord (k : Word) (h : History) (a : Word) :
    step k (impliedWord k h a) (stateOf h) = stateOf (push h a) :=
  (ReferenceRoundState.round_eq_step ..).symm.trans (round_impliedWord k h a)

private theorem step_impliedWord_from_state (k : Word) (s : State) (a : Word) :
    step k (impliedWord k (historyOf s) a) s = stateOf (push (historyOf s) a) := by
  simpa only [stateOf_historyOf] using step_impliedWord k (historyOf s) a

private theorem add_diff_of_eq {x y b : Word} (h : x = y - b) : b + x = y := by
  rw [h, BitVec.add_comm b, BitVec.sub_add_cancel]

private theorem match3_stateOf (s t : State) (h : IndirectMatch3 s t) :
    stateOf (push (push (push (historyOf s) t.c) t.b) t.a) = t := by
  cases t
  simp only [stateOf, push, historyOf, BitVec.sub_add_cancel, State.mk.injEq, true_and]
  exact ⟨h.1.symm, add_diff_of_eq h.2.2.2.2, add_diff_of_eq h.2.2.2.1, add_diff_of_eq h.2.2.1, h.2.1.symm⟩

theorem impliedTriple3_hits (k0 k1 k2 : Word) (s t : State) (h : IndirectMatch3 s t) :
    step3 k0 k1 k2 (impliedTriple3 k0 k1 k2 s t) s = t := by
  simp only [step3, impliedTriple3, step_impliedWord_from_state, step_impliedWord]
  exact match3_stateOf s t h

private theorem step_nextA (k w : Word) (h : History) :
    step k w (stateOf h) = stateOf (push h (nextA k w h)) :=
  (ReferenceRoundState.round_eq_step ..).symm.trans (round_nextA k w h)

theorem impliedTriple3_step3 (k0 k1 k2 : Word) (ws : Word × Word × Word) (s : State) :
    impliedTriple3 k0 k1 k2 s (step3 k0 k1 k2 ws s) = ws := by
  rw [← stateOf_historyOf s]
  simp only [step3, step_nextA, impliedTriple3, historyOf_stateOf]
  simp only [stateOf, push, impliedWord_nextA, Prod.eta]

theorem indirectMatch3_complete (k0 k1 k2 : Word) (s0 s3 : State) (h : IndirectMatch3 s0 s3) :
    ∃ ws : Word × Word × Word, step3 k0 k1 k2 ws s0 = s3 ∧
      ∀ alt : Word × Word × Word, step3 k0 k1 k2 alt s0 = s3 → alt = ws := by
  refine ⟨impliedTriple3 k0 k1 k2 s0 s3, impliedTriple3_hits k0 k1 k2 s0 s3 h, ?_⟩
  exact fun alt ha => (impliedTriple3_step3 k0 k1 k2 alt s0).symm.trans
    (congrArg (impliedTriple3 k0 k1 k2 s0) ha)

theorem step3_eq_iff (k0 k1 k2 : Word) (ws : Word × Word × Word) (s t : State) :
    step3 k0 k1 k2 ws s = t ↔
      IndirectMatch3 s t ∧ impliedTriple3 k0 k1 k2 s t = ws :=
  ⟨fun h => ⟨h ▸ indirectMatch3_word_free k0 k1 k2 ws.1 ws.2.1 ws.2.2 s,
    (congrArg (impliedTriple3 k0 k1 k2 s) h).symm.trans (impliedTriple3_step3 k0 k1 k2 ws s)⟩,
    fun ⟨h, hwords⟩ => hwords ▸ impliedTriple3_hits k0 k1 k2 s t h⟩

private theorem forwardTo_three (words coeff : Nat → Word) (m p : Nat) (sMid : State) (hmp : m ≤ p) :
    forwardTo words coeff m (p + 3) sMid =
      step3 (coeff p) (coeff (p + 1)) (coeff (p + 2))
        (words p, words (p + 1), words (p + 2)) (forwardTo words coeff m p sMid) := by
  have hs : stateFrom words coeff sMid m (p - m + 3) =
      step3 (coeff (m + (p - m))) (coeff (m + (p - m) + 1)) (coeff (m + (p - m) + 2))
        (words (m + (p - m)), words (m + (p - m) + 1), words (m + (p - m) + 2))
        (stateFrom words coeff sMid m (p - m)) := rfl
  simpa only [forwardTo, show p + 3 - m = p - m + 3 by omega,
    show m + (p - m) = p by omega] using hs

/-- The gap test determines exactly one triple whenever the five equations hold. -/
theorem spliceCut_indirect3_word_free_iff (words coeff : Nat → Word) (targetDiff : State)
    (R m p : Nat) (sMid : State) :
    let sP := forwardTo words coeff m p sMid
    let sP3 := ringStepBack words coeff targetDiff R m (p + 3) sMid
    IndirectMatch3 sP sP3 ↔
      ∃ ws : Word × Word × Word, step3 (coeff p) (coeff (p + 1)) (coeff (p + 2)) ws sP = sP3 ∧
        ∀ alt : Word × Word × Word, step3 (coeff p) (coeff (p + 1)) (coeff (p + 2)) alt sP = sP3 → alt = ws :=
  ⟨indirectMatch3_complete (coeff p) (coeff (p + 1)) (coeff (p + 2)) _ _,
    fun ⟨ws, h, _⟩ => ((step3_eq_iff (coeff p) (coeff (p + 1)) (coeff (p + 2)) ws _ _).mp h).1⟩

/-- Closing the prescribed stream requires the unique gap triple to equal the scheduled words. -/
theorem spliceCut_indirect3_iff (words coeff : Nat → Word) (targetDiff : State)
    (R m p : Nat) (sMid : State) (hmp : m ≤ p) (hpr : p + 3 ≤ R) :
    let sP := forwardTo words coeff m p sMid
    let sP3 := ringStepBack words coeff targetDiff R m (p + 3) sMid
    (∃ s0 : State, RingClosed words coeff s0 targetDiff R ∧ state words coeff s0 m = sMid) ↔
      IndirectMatch3 sP sP3 ∧
        impliedTriple3 (coeff p) (coeff (p + 1)) (coeff (p + 2)) sP sP3 =
          (words p, words (p + 1), words (p + 2)) := by
  simp only [spliceCut_ring_iff words coeff targetDiff R m (p + 3) sMid (by omega) hpr,
    forwardTo_three words coeff m p sMid hmp, step3_eq_iff]

private theorem rewind_agree (words other coeff : Nat → Word) (start n : Nat) (s : State)
    (agree : ∀ i, i < n → words (start + i) = other (start + i)) :
    rewind words coeff start n s = rewind other coeff start n s := by
  induction n generalizing s with
  | succ n ih =>
    rw [rewind, rewind, agree n (Nat.lt_succ_self n)]
    exact ih _ (fun i hi => agree i (by omega))
  | zero => rfl

/-- Both sides of the cut ignore all three words in the gap. -/
theorem spliceCut_indirect3_endpoints (words other coeff : Nat → Word) (targetDiff : State)
    (R m p : Nat) (sMid : State) (hmp : m ≤ p)
    (agree : ∀ i, i < p ∨ p + 3 ≤ i → words i = other i) :
    forwardTo words coeff m p sMid = forwardTo other coeff m p sMid ∧
      ringStepBack words coeff targetDiff R m (p + 3) sMid =
        ringStepBack other coeff targetDiff R m (p + 3) sMid := by
  have hf := ReferenceRoundState.eq_state_of_initial_and_step
    (fun i => other (m + i)) (fun i => coeff (m + i)) sMid
    (state (fun i => words (m + i)) (fun i => coeff (m + i)) sMid) (p - m) rfl
    (fun i hi => by rw [state, agree (m + i) (Or.inl (by omega))]) (p - m) (Nat.le_refl _)
  have h0 := rewind_agree words other coeff 0 m sMid
    (fun i hi => agree (0 + i) (Or.inl (by omega)))
  refine ⟨hf, ?_⟩
  simp only [ringStepBack, h0, wrapBackward]
  exact rewind_agree words other coeff (p + 3) (R - (p + 3)) _
    (fun i _ => agree (p + 3 + i) (Or.inr (by omega)))

end WordRecurrences.StepSpliceCut
