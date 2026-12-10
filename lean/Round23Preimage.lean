import Round22Preimage
import SwanBlockModel

namespace WordRecurrences.Round23Preimage

open ReferenceRoundState Round22Preimage

theorem word22_depends_only_on_w13_shift (firstWords : Vector Word 13) (w14 w15 w13 : Word) :
    let c20 := ReferenceSchedule.word (seed firstWords 0 w14 w15) 20
    let c22 := w15 + smallSigma0 firstWords[7] + firstWords[6]
    ReferenceSchedule.word (seed firstWords w13 w14 w15) 22 = smallSigma1 (w13 + c20) + c22 := by
  have hw20 : ReferenceSchedule.word (seed firstWords w13 w14 w15) 20 =
      w13 + ReferenceSchedule.word (seed firstWords 0 w14 w15) 20 := by
    simp (disch := decide) only [ReferenceSchedule.word_step, ReferenceSchedule.word_seed,
      Nat.reduceSub, seed, Vector.getElem_append (n := 13) (m := 3), Nat.reduceLT,
      dite_true, dite_false]
    change smallSigma1 (smallSigma1 (smallSigma1 w14 + firstWords[9] + smallSigma0 firstWords[1] +
        firstWords[0]) + firstWords[11] + smallSigma0 firstWords[3] + firstWords[2]) + w13 +
        smallSigma0 firstWords[5] + firstWords[4] =
      w13 + (smallSigma1 (smallSigma1 (smallSigma1 w14 + firstWords[9] + smallSigma0 firstWords[1] +
        firstWords[0]) + firstWords[11] + smallSigma0 firstWords[3] + firstWords[2]) + 0#32 +
        smallSigma0 firstWords[5] + firstWords[4])
    rw [BitVec.add_zero]
    ac_rfl
  rw [ReferenceSchedule.word_step _ 22 (by decide)]
  simp only [Nat.reduceSub]
  rw [hw20, ReferenceSchedule.word_seed _ 15 (by decide),
    ReferenceSchedule.word_seed _ 7 (by decide), ReferenceSchedule.word_seed _ 6 (by decide)]
  simp only [seed, Vector.getElem_append (n := 13) (m := 3), Nat.reduceLT, dite_true, dite_false]
  change smallSigma1 (w13 + ReferenceSchedule.word (seed firstWords 0 w14 w15) 20) + w15 +
    smallSigma0 firstWords[7] + firstWords[6] = _
  ac_rfl

/-- The 21-round checkpoint obtained by rewinding rounds 23 and 22 for a given `w13`. -/
def checkpoint21_of_23 (firstWords : Vector Word 13) (w13 w14 w15 : Word)
    (coeff : Nat → Word) (target : State) : State :=
  unstep (coeff 21) (ReferenceSchedule.word (seed firstWords 0 w14 w15) 21)
    (unstep (coeff 22) (ReferenceSchedule.word (seed firstWords w13 w14 w15) 22) target)

/-- A 23-round preimage holds iff the rolling 21-round state meets `checkpoint21_of_23`. -/
theorem state23_eq_iff_checkpoint21 (firstWords : Vector Word 13) (w13 w14 w15 : Word)
    (coeff : Nat → Word) (initial target : State) :
    state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 23 = target ↔
      Schedule.scheduledState 5 (seed firstWords w13 w14 w15) coeff initial =
        checkpoint21_of_23 firstWords w13 w14 w15 coeff target := by
  have hw21 : ReferenceSchedule.word (seed firstWords w13 w14 w15) 21 =
      ReferenceSchedule.word (seed firstWords 0 w14 w15) 21 := by
    simp [ReferenceSchedule.word21_from_seed, seed, Vector.getElem_append (n := 13) (m := 3)]
  rw [scheduledState_eq_state_add, state_succ_eq_iff, state_succ_eq_iff, hw21, checkpoint21_of_23]

/-- Exact fixed-point equation satisfied by `w13` for any 23-round preimage with fixed prefix. -/
theorem w13_fixed_point_of_preimage23 (firstWords : Vector Word 13) (w13 w14 w15 : Word)
    (coeff : Nat → Word) (initial target : State)
    (hit : state (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 23 = target) :
    let first13 := state (ReferenceSchedule.word (seed firstWords 0 w14 w15)) coeff initial 13
    w13 = impliedWord (coeff 13) (historyOf first13)
      (historyOf (checkpoint21_of_23 firstWords w13 w14 w15 coeff target)).x7 := by
  have agrees (i : Nat) (hi : i < 13) :
      ReferenceSchedule.word (seed firstWords 0 w14 w15) i =
        ReferenceSchedule.word (seed firstWords w13 w14 w15) i := by
    rw [ReferenceSchedule.word_seed _ _ (by omega), ReferenceSchedule.word_seed _ _ (by omega)]
    simp only [seed, Vector.getElem_append_left hi]
  have h13 := eq_state_of_initial_and_step
    (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial
    (state (ReferenceSchedule.word (seed firstWords 0 w14 w15)) coeff initial) 13 rfl
    (fun i hi => by rw [state, agrees i hi]) 13 (by decide)
  have h21 := (state23_eq_iff_checkpoint21 firstWords w13 w14 w15 coeff initial target).mp hit
  rw [scheduledState_eq_state_add] at h21
  dsimp only
  rw [h13, ← h21,
    word_eq_implied_eight (ReferenceSchedule.word (seed firstWords w13 w14 w15)) coeff initial 13,
    ReferenceSchedule.word_seed _ _ (by decide)]
  simp [seed, Vector.getElem_append (n := 13) (m := 3)]

/-- General `n → R` checkpoint equivalence for any `n ≤ R`. -/
theorem state_ge_eq_iff_rewind (n R : Nat) (hn : n ≤ R)
    (b : Vector Word 16) (coeff : Nat → Word) (initial target : State) :
    state (ReferenceSchedule.word b) coeff initial R = target ↔
      state (ReferenceSchedule.word b) coeff initial n =
        rewind (ReferenceSchedule.word b) coeff n (R - n) target := by
  have hsplit : n + (R - n) = R := by omega
  conv => lhs; rw [← hsplit]
  exact state_add_eq_iff (ReferenceSchedule.word b) coeff initial target n (R - n)

/-- Specialization to the 21-round checkpoint (`Schedule.scheduledState 5`) for any `R ≥ 21`. -/
theorem state_ge21_eq_iff_rewind (R : Nat) (hR : 21 ≤ R)
    (b : Vector Word 16) (coeff : Nat → Word) (initial target : State) :
    state (ReferenceSchedule.word b) coeff initial R = target ↔
      Schedule.scheduledState 5 b coeff initial =
        rewind (ReferenceSchedule.word b) coeff 21 (R - 21) target := by
  rw [scheduledState_eq_state_add]
  exact state_ge_eq_iff_rewind 21 R hR b coeff initial target

/-- Full 64-round `SwanBlockModel.digest 48` specialization against the 21-round checkpoint. -/
theorem digest64_eq_iff_rewind21 (m : Vector (BitVec 8) 55) (target : State) :
    SwanBlockModel.digest 48 m = SHA256StateSerialization.serialize target ↔
      Schedule.scheduledState 5 (SwanBlockModel.pad55 m) SwanBlockModel.roundConstant
          SwanBlockModel.initial =
        rewind (ReferenceSchedule.word (SwanBlockModel.pad55 m)) SwanBlockModel.roundConstant 21 43
          (untranslateState target SwanBlockModel.initial) := by
  rw [SwanBlockModel.digest, ← SHA256StateSerialization.serialize_translateState]
  have hser (s : State) :
      SHA256StateSerialization.serialize (translateState s SwanBlockModel.initial) =
        SHA256StateSerialization.serialize target ↔
      s = untranslateState target SwanBlockModel.initial := by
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
      have hts : translateState s SwanBlockModel.initial = target := by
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
      rw [← hts]
      cases s
      simp [translateState, untranslateState, BitVec.add_sub_cancel]
    · intro h
      rw [h, translateState_remove]
  rw [hser, scheduledState_eq_state_add]
  exact state_ge21_eq_iff_rewind 64 (by decide) (SwanBlockModel.pad55 m)
    SwanBlockModel.roundConstant SwanBlockModel.initial
    (untranslateState target SwanBlockModel.initial)

end WordRecurrences.Round23Preimage
