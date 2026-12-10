import Schedule

namespace WordRecurrences.Schedule21

private theorem schedule_iff_isolate (w w2 w7 w15 w16 : Word) :
    w = scheduleWord w2 w7 w15 w16 ↔
      w16 = w - smallSigma1 w2 - w7 - smallSigma0 w15 := by
  rw [eq_comm (a := w), scheduleWord_eq_iff, ← BitVec.sub_sub, ← BitVec.sub_sub]

theorem last_two_schedule_iff (w3 w4 w5 w12 w13 w17 w18 w19 w20 : Word) :
    let t19 := w19 - smallSigma1 w17 - w12
    let t20 := w20 - smallSigma1 w18 - w13
    (w19 = scheduleWord w17 w12 w4 w3 ∧ w20 = scheduleWord w18 w13 w5 w4) ↔
      (w4 = t20 - smallSigma0 w5 ∧ w3 = t19 - smallSigma0 (t20 - smallSigma0 w5)) := by
  rw [schedule_iff_isolate, schedule_iff_isolate]
  exact ⟨fun ⟨h3, h4⟩ => ⟨h4, h4 ▸ h3⟩, fun ⟨h4, h3⟩ => ⟨h4.symm ▸ h3, h4⟩⟩

-- Before round 20, x.x0 through x.x6 are a20 through a14.
theorem round20_iff_word (k : Word) (x : History) (a13 a21 w20 : Word) :
    (round k w20 (stateOf { x with x7 := a13 })).a = a21 ↔
      w20 = impliedWord k { x with x7 := 0#32 } a21 - a13 := by
  rw [← impliedWord_oldest]
  constructor
  · intro h
    rw [← h, round_nextA, stateOf_push_a, impliedWord_nextA]
  · intro h
    rw [h, round_impliedWord, stateOf_push_a]

theorem translated_round20_iff_word (k : Word) (offset : State) (x : History) (a13 a21 w20 : Word) :
    translateState (round k w20 (stateOf { x with x7 := a13 })) offset =
        translateState (stateOf (push x a21)) offset ↔
      w20 = impliedWord k { x with x7 := 0#32 } a21 - a13 := by
  constructor
  · intro h
    exact (round20_iff_word k x a13 a21 w20).mp
      (by simpa only [translateState, stateOf_push_a, BitVec.add_sub_cancel]
        using congrArg (fun s : State => s.a - offset.a) h)
  · intro h
    simp only [h, ← impliedWord_oldest, round_impliedWord, push]

theorem lowByte_a13_of_round20 (c a13 w4 w5 w13 w18 : Word) (low : BitVec 8)
    (byte : w13.setWidth 8 = low)
    (step : c - a13 = scheduleWord w18 w13 w5 w4) :
    a13.setWidth 8 = c.setWidth 8 - (scheduleWord w18 (low.setWidth 32) w5 w4).setWidth 8 := by
  rw [BitVec.eq_sub_iff_add_eq]
  have h := congrArg (BitVec.setWidth 8) (BitVec.sub_eq_iff_eq_add.mp step).symm
  simpa [scheduleWord, BitVec.setWidth_add _ _ (by decide : 8 ≤ 32), byte,
    BitVec.add_comm (a13.setWidth 8)] using h

theorem target_history_iff (s target offset : State) :
    translateState s offset = target ↔
      historyOf s = historyOf (untranslateState target offset) := by
  constructor
  · rintro rfl
    cases s <;> simp only [translateState, untranslateState, BitVec.add_sub_cancel]
  · intro h
    simpa only [stateOf_historyOf, translateState_remove] using
      congrArg (fun x => translateState (stateOf x) offset) h

/-- With the 20-round history fixed, a free last word can change only the newest
coordinate of the target history after subtracting the offset. -/
theorem free_round20_target_iff (k : Word) (offset : State) (x : History) (target : State) :
    let y := historyOf (untranslateState target offset)
    (∃ w, translateState (round k w (stateOf x)) offset = target) ↔
      push x y.x0 = y := by
  simp only [target_history_iff, round_nextA, historyOf_stateOf]
  generalize historyOf (untranslateState target offset) = y
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro h
    refine ⟨impliedWord k x y.x0, ?_⟩
    simpa only [nextA, impliedWord, stateOf, BitVec.sub_add_cancel] using h

/-- At fixed history each choice of the last word gives a distinct translated state. -/
theorem free_round20_state_injective (k : Word) (offset : State) (x : History) (u v : Word)
    (h : translateState (round k u (stateOf x)) offset =
         translateState (round k v (stateOf x)) offset) : u = v := by
  simpa only [translateState, round, BitVec.add_left_inj] using congrArg State.a h

private def zeroState : State := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def referenceInputs : List (Word × Word) :=
  (Schedule.rolling 5 (Vector.replicate 16 (0 : Word))).map fun w => (0, w)

private def referenceSteps : List (Word × Word) :=
  observedSteps zeroState referenceInputs

private def changedSteps : List (Word × Word) :=
  referenceSteps.modify 12 (fun (k, a13) => (k, a13 + 1))

private def changedInputs : List (Word × Word) :=
  impliedInputs (historyOf zeroState) changedSteps

theorem a13_add_one_counterexample :
    let w := (referenceInputs.map Prod.snd).toArray
    let w' := (changedInputs.map Prod.snd).toArray
    observedSteps zeroState changedInputs = changedSteps ∧
    run zeroState changedInputs = run zeroState referenceInputs ∧
    (w'[3]!, w'[4]!, w'[5]!) = (w[3]!, w[4]!, w[5]!) ∧
    w[19]! = scheduleWord w[17]! w[12]! w[4]! w[3]! ∧
    w'[19]! ≠ scheduleWord w'[17]! w'[12]! w'[4]! w'[3]! ∧
    w[20]! = scheduleWord w[18]! w[13]! w[5]! w[4]! ∧
    w'[20]! ≠ scheduleWord w'[18]! w'[13]! w'[5]! w'[4]! := by
  decide

#print axioms last_two_schedule_iff
#print axioms round20_iff_word
#print axioms translated_round20_iff_word
#print axioms lowByte_a13_of_round20
#print axioms free_round20_target_iff
#print axioms free_round20_state_injective
#print axioms target_history_iff
#print axioms a13_add_one_counterexample

end WordRecurrences.Schedule21
