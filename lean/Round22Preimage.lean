import Trajectory21Complete
import SwanPaddingAgreement
import SHA256StateSerialization

namespace WordRecurrences.Round22Preimage

open ReferenceRoundState

/-- Extend the first thirteen words by the three words that contain the padding. -/
def seed (firstWords : Vector Word 13) (w13 w14 w15 : Word) : Vector Word 16 :=
  firstWords ++ (#v[w13, w14, w15] : Vector Word 3)

private theorem word21_fixed (firstWords : Vector Word 13) (w13 w14 w15 : Word) :
    ReferenceSchedule.word (seed firstWords w13 w14 w15) 21 =
      ReferenceSchedule.word (seed firstWords 0 w14 w15) 21 := by
  simp [ReferenceSchedule.word21_from_seed, seed, Vector.getElem_append (n := 13) (m := 3)]

/-- The unique predecessor of the target at round 21 for this seed prefix and final two words. -/
def predecessor (firstWords : Vector Word 13) (w14 w15 : Word)
    (coeff : Nat → Word) (target : State) : State :=
  unstep (coeff 21) (ReferenceSchedule.word (seed firstWords 0 w14 w15) 21) target

/-- The only possible fourteenth seed word for the target under these constraints. -/
def candidateWord (firstWords : Vector Word 13) (w14 w15 : Word)
    (coeff : Nat → Word) (initial target : State) : Word :=
  let first := state (ReferenceSchedule.word (seed firstWords 0 w14 w15)) coeff initial 13
  impliedWord (coeff 13) (historyOf first) (historyOf (predecessor firstWords w14 w15 coeff target)).x7

private theorem state22_eq_iff (firstWords : Vector Word 13) (w13 w14 w15 : Word)
    (coeff : Nat → Word) (initial target : State) :
    state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 22 = target ↔
      state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 21 =
        predecessor firstWords w14 w15 coeff target := by
  rw [state_succ_eq_iff, word21_fixed, predecessor]

theorem candidateWord_eq_of_preimage (firstWords : Vector Word 13) (w13 w14 w15 : Word)
    (coeff : Nat → Word) (initial target : State)
    (hit : state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 22 = target) :
    candidateWord firstWords w14 w15 coeff initial target = w13 := by
  have agrees (i : Nat) (hi : i < 13) :
      ReferenceSchedule.word (seed firstWords 0 w14 w15) i =
        ReferenceSchedule.word (seed firstWords w13 w14 w15) i := by
    rw [ReferenceSchedule.word_seed _ _ (by omega), ReferenceSchedule.word_seed _ _ (by omega)]
    simp only [seed, Vector.getElem_append_left hi]
  have first := eq_state_of_initial_and_step
    (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial
    (state (ReferenceSchedule.word (seed firstWords 0 w14 w15)) coeff initial) 13 rfl
    (fun i hi => by rw [state, agrees i hi]) 13 (by decide)
  have checkpoint := (state22_eq_iff firstWords w13 w14 w15 coeff initial target).mp hit
  rw [candidateWord, first, ← checkpoint,
    word_eq_implied_eight (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 13,
    ReferenceSchedule.word_seed _ _ (by decide)]
  simp [seed, Vector.getElem_append (n := 13) (m := 3)]

/-- The complete per-prefix test uses one candidate and a rolling 21-round replay. -/
theorem exists_preimage_iff (firstWords : Vector Word 13) (low : BitVec 8) (w14 w15 : Word)
    (coeff : Nat → Word) (initial target : State) :
    (∃ w13, w13.setWidth 8 = low ∧
      state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 22 = target) ↔
    let w13 := candidateWord firstWords w14 w15 coeff initial target
    w13.setWidth 8 = low ∧ Schedule.scheduledState 5 (seed firstWords w13 w14 w15) coeff initial =
      predecessor firstWords w14 w15 coeff target := by
  simp only [scheduledState_eq_state_add]
  constructor
  · rintro ⟨w13, padded, hit⟩
    rw [candidateWord_eq_of_preimage firstWords w13 w14 w15 coeff initial target hit]
    exact ⟨padded, (state22_eq_iff firstWords w13 w14 w15 coeff initial target).mp hit⟩
  · intro h
    exact ⟨_, h.1,
      (state22_eq_iff firstWords _ w14 w15 coeff initial target).mpr h.2⟩

/-- Feed-forward / translated-target wrapper for the 22-round reduction. -/
theorem exists_translated_preimage22_iff (firstWords : Vector Word 13) (low : BitVec 8)
    (w14 w15 : Word) (coeff : Nat → Word) (initial target offset : State) :
    (∃ w13, w13.setWidth 8 = low ∧
      translateState
        (state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 22)
        offset = target) ↔
    let rawTarget := untranslateState target offset
    let w13 := candidateWord firstWords w14 w15 coeff initial rawTarget
    w13.setWidth 8 = low ∧ Schedule.scheduledState 5 (seed firstWords w13 w14 w15) coeff initial =
      predecessor firstWords w14 w15 coeff rawTarget := by
  have hiff (s : State) : translateState s offset = target ↔ s = untranslateState target offset := by
    constructor
    · intro h
      rw [← h]
      cases s
      simp [translateState, untranslateState, BitVec.add_sub_cancel]
    · intro h
      rw [h, translateState_remove]
  simp only [hiff]
  exact exists_preimage_iff firstWords low w14 w15 coeff initial (untranslateState target offset)

/-- Bridge from a 22-round preimage candidate to the general 21-round solution set at the checkpoint. -/
theorem preimage22_implies_solutions21 (firstWords : Vector Word 13) (w13 w14 w15 : Word)
    (low : BitVec 8) (coeff : Nat → Word) (initial target : State)
    (hpad : w13.setWidth 8 = low)
    (hit : state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 22 = target) :
    let checkpoint := predecessor firstWords w14 w15 coeff target
    ∃ (free : Vector Word 10) (a6 : Word),
      a6 ∈ Schedule21.solutions21 coeff (historyOf initial) (historyOf checkpoint)
        (Schedule21.shapedEarly21 coeff (historyOf checkpoint) free w14 w15) low w14 w15 := by
  have h21 : Schedule.scheduledState 5 (seed firstWords w13 w14 w15) coeff initial =
      predecessor firstWords w14 w15 coeff target := by
    rw [scheduledState_eq_state_add]
    exact (state22_eq_iff firstWords w13 w14 w15 coeff initial target).mp hit
  have hrun : run initial (((List.range 21).map coeff).zip
      (Schedule.rolling 5 (seed firstWords w13 w14 w15))) =
      predecessor firstWords w14 w15 coeff target := by
    have hfold : ∀ (s : State) (xs : List (Word × Word)),
        run s xs = xs.foldl (fun st kw => round kw.1 kw.2 st) s := by
      intro s xs
      induction xs generalizing s with
      | nil => rfl
      | cons kw rest ih => exact ih _
    rw [hfold]
    have hzip : ((List.range 21).map coeff).zip (Schedule.rolling 5 (seed firstWords w13 w14 w15)) =
        (Schedule.rolling 5 (seed firstWords w13 w14 w15)).mapIdx fun i w => (coeff i, w) := by
      apply List.ext_getElem
      · simp [Schedule.rolling_length]
      · intro i hi hj
        simp
    rw [hzip]
    exact h21
  have hrecover := Schedule21.rolling21_recover coeff (historyOf initial)
    (historyOf (predecessor firstWords w14 w15 coeff target))
    (seed firstWords w13 w14 w15) low w14 w15
    ⟨by simpa [seed, Vector.getElem_append (n := 13) (m := 3)] using hpad,
     by simp [seed, Vector.getElem_append (n := 13) (m := 3)],
     by simp [seed, Vector.getElem_append (n := 13) (m := 3)]⟩
    (by simpa only [stateOf_historyOf] using hrun)
  exact ⟨_, _, hrecover.2.1⟩

/-- Specialization of the 22-round reduction to `SwanBlockModel.digest 6` (55-byte padded messages). -/
theorem exists_message55_digest22_iff (firstWords : Vector Word 13) (target : State) :
    (∃ w13, w13.setWidth 8 = 0x80 ∧
      SwanBlockModel.feedForward SwanBlockModel.initial
        (Schedule.scheduledState 6 (seed firstWords w13 0 440)
          SwanBlockModel.roundConstant SwanBlockModel.initial) =
        SHA256StateSerialization.serialize target) ↔
    let rawTarget := untranslateState target SwanBlockModel.initial
    let w13 := candidateWord firstWords 0 440 SwanBlockModel.roundConstant SwanBlockModel.initial rawTarget
    w13.setWidth 8 = 0x80 ∧
      Schedule.scheduledState 5 (seed firstWords w13 0 440)
        SwanBlockModel.roundConstant SwanBlockModel.initial =
      predecessor firstWords 0 440 SwanBlockModel.roundConstant rawTarget := by
  have hser (s : State) :
      SwanBlockModel.feedForward SwanBlockModel.initial s =
        SHA256StateSerialization.serialize target ↔
      translateState s SwanBlockModel.initial = target := by
    rw [← SHA256StateSerialization.serialize_translateState]
    constructor
    · intro h
      have hbytes (i : Fin 32) := congrArg (fun b : BitVec 256 => b.extractLsb' (8 * (31 - i.val)) 8) h
      have hword (k : Nat) (hk : k < 8) :
          (SHA256StateSerialization.words (translateState s SwanBlockModel.initial))[k] =
            (SHA256StateSerialization.words target)[k] := by
        apply BitVec.eq_of_getLsbD_eq
        intro bit hbit
        let r : Fin 4 := ⟨3 - bit / 8, by omega⟩
        let idx : Fin 32 := ⟨4 * k + r.val, by omega⟩
        have hb := congrArg (fun x : BitVec 8 => x.getLsbD (bit % 8)) (hbytes idx)
        have hg1 := SHA256StateSerialization.bytes_get (translateState s SwanBlockModel.initial) idx
        have hg2 := SHA256StateSerialization.bytes_get target idx
        simp only [SHA256StateSerialization.bytes, Vector.getElem_ofFn] at hg1 hg2
        rw [hg1, hg2] at hb
        simp only [idx, r, show (4 * k + (3 - bit / 8)) / 4 = k by omega,
          show (4 * k + (3 - bit / 8)) % 4 = 3 - bit / 8 by omega,
          show 3 - (3 - bit / 8) = bit / 8 by omega,
          BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true, Bool.true_and,
          show 8 * (bit / 8) + bit % 8 = bit by omega] at hb
        exact hb
      cases ts : translateState s SwanBlockModel.initial
      cases target
      have h0 := hword 0 (by decide)
      have h1 := hword 1 (by decide)
      have h2 := hword 2 (by decide)
      have h3 := hword 3 (by decide)
      have h4 := hword 4 (by decide)
      have h5 := hword 5 (by decide)
      have h6 := hword 6 (by decide)
      have h7 := hword 7 (by decide)
      simp only [ts, SHA256StateSerialization.words] at h0 h1 h2 h3 h4 h5 h6 h7
      simp only [State.mk.injEq]
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    · intro h
      exact congrArg SHA256StateSerialization.serialize h
  simp only [hser]
  simpa only [scheduledState_eq_state_add] using
    exists_translated_preimage22_iff firstWords 0x80 0 440
      SwanBlockModel.roundConstant SwanBlockModel.initial target SwanBlockModel.initial

end WordRecurrences.Round22Preimage
