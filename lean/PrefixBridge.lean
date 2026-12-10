import Preimage17
import Step18Decouple
import Step19FiberAlgebra
import Step19Surjectivity
import Step19ThreeEq
import Step19LinearA4
import Step20LiftA4
import Step21Measures
import Step21FourEqBounds
import Step21SliceA4
import Step21MitmSeparable
import Step22Measures
import StepQ0Covering
import Step64BackwardWindow
import Step64MeetSplit
import Step64DiffusionCone
import StepSparseOuter
import StepSpliceCut
import StepSparseMitm
import Prefix64General
import PrefixCorrelations
import Round23Preimage

namespace WordRecurrences.PrefixBridge

open WordRecurrences
open WordRecurrences.SwanBlockModel (initial pad55 powDigest roundConstant)
open WordRecurrences.Prefix64General (HasZeroPrefix)

/-- Every 8-word working state is reachable after 17 rounds by a 55-byte padded message. -/
theorem round17_full_state_reachable (target : State) :
    ∃ m : Vector (BitVec 8) 55,
      ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 17 = target := by
  let b := Preimage17.block17 roundConstant (historyOf initial) (historyOf target) 0 0 0x80 0 440
  have h := Preimage17.block17_correct roundConstant (historyOf initial) (historyOf target) 0 0 0x80 0 440
  have h13 : b[13].setWidth 8 = 0x80 := by
    rw [h.1.1, BitVec.setWidth_append]
    simp
  refine ⟨Preimage17.unpad55 b, ?_⟩
  rw [Preimage17.pad55_unpad55 b h13 h.1.2.1 h.1.2.2,
    ← ReferenceRoundState.scheduledState_eq_state_add 1 b roundConstant initial]
  simpa only [stateOf_historyOf] using h.2

/-- Propagating the 17-round full-state solver gives constructive 96-bit (round 18),
    64-bit (round 19), and 32-bit (round 20) zero-prefix witnesses with zero search. -/
theorem constructive_prefix_from_round17 :
    (∃ m, HasZeroPrefix 96 2 m) ∧
    (∃ m, HasZeroPrefix 64 3 m) ∧
    (∃ m, HasZeroPrefix 32 4 m) :=
  Prefix64General.propagate_full_state_solver 17 (by decide) (by decide) round17_full_state_reachable

/-- Constructive O(1) 96-bit zero-prefix preimage at round 18 (pure algebra, no `bv_decide`). -/
theorem constructive_prefix96_round18 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 96 2 m :=
  constructive_prefix_from_round17.1

/-- Constructive O(1) 80-bit zero-prefix preimage at round 18 (implied by 96-bit). -/
theorem constructive_prefix80_round18 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 80 2 m := by
  obtain ⟨m, hm⟩ := constructive_prefix96_round18
  exact ⟨m, Prefix64General.hasZeroPrefix_mono (by decide : 80 ≤ 96) (by decide) hm⟩

/-- Constructive O(1) 64-bit zero-prefix preimage at round 19. -/
theorem constructive_prefix64_round19 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 64 3 m :=
  constructive_prefix_from_round17.2.1

/-- Constructive O(1) 32-bit zero-prefix preimage at round 20. -/
theorem constructive_prefix32_round20 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 32 4 m :=
  constructive_prefix_from_round17.2.2

/-- Every round `r ∈ [16, 18]` constructively attains a 96-bit (hence ≥ 80-bit) zero prefix. -/
theorem constructive_prefix96_through_round18 (r : Nat) (h1 : 16 ≤ r) (h2 : r ≤ 18) :
    ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 96 ⟨r - 16, by omega⟩ m := by
  have cases : r = 16 ∨ r = 17 ∨ r = 18 := by omega
  rcases cases with rfl | rfl | rfl
  · obtain ⟨m, hm⟩ := PrefixCorrelations.prefix96_exists16or17 false 0
    exact ⟨m, hm⟩
  · obtain ⟨m, hm⟩ := PrefixCorrelations.prefix96_exists16or17 true 0
    exact ⟨m, hm⟩
  · exact constructive_prefix96_round18

/-- At 64 rounds, a 96-bit zero prefix is equivalent to matching the rolling 21-round state
    against a 42-round rewind from round 63 with three fixed `e`-registers and five free words. -/
theorem round64_prefix96_iff_checkpoint21 (m : Vector (BitVec 8) 55) :
    HasZeroPrefix 96 48 m ↔
      ∃ a b c d h : Word,
        Schedule.scheduledState 5 (pad55 m) roundConstant initial =
          ReferenceRoundState.rewind (ReferenceSchedule.word (pad55 m)) roundConstant 21 42
            ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩ := by
  rw [ReferenceRoundState.scheduledState_eq_state_add 5]
  exact Prefix64General.round64_prefix96_iff_rewind_checkpoint m 21 (by decide)

/-- At 64 rounds, an 80-bit zero prefix is equivalent to matching the rolling 21-round state
    against a 42-round rewind from round 63 with 80 fixed bits and 176 free bits. -/
theorem round64_prefix80_iff_checkpoint21 (m : Vector (BitVec 8) 55) :
    HasZeroPrefix 80 48 m ↔
      ∃ a b c d e h : Word, e.setWidth 16 = -(initial.f.setWidth 16) ∧
        Schedule.scheduledState 5 (pad55 m) roundConstant initial =
          ReferenceRoundState.rewind (ReferenceSchedule.word (pad55 m)) roundConstant 21 42
            ⟨a, b, c, d, e, -initial.g, -initial.h, h⟩ := by
  rw [ReferenceRoundState.scheduledState_eq_state_add 5]
  exact Prefix64General.round64_prefix80_iff_rewind_checkpoint m 21 (by decide)

/-! ### Round-18 decoupled solver bridge (`Step18Decouple`) -/

/-- Any `(a2, a3)` returned by `Step18Decouple.solutions18` yields an explicit 55-byte
    padded message reaching `target` after 18 rounds. -/
theorem round18_state_of_solutions18 (target : State) (a1 a2 a3 a9 a10 : Word)
    (hi : BitVec 24)
    (h : (a2, a3) ∈ Step18Decouple.solutions18 roundConstant (historyOf initial)
      (historyOf target) a1 a9 a10 hi 0x80 0 440) :
    let early := Step18Decouple.selectorEarly18 roundConstant (historyOf target)
      a1 a2 a3 a9 a10 hi 0x80 0 440
    let b := Step18Decouple.block18 roundConstant (historyOf initial) (historyOf target) early
    ReferenceRoundState.state (ReferenceSchedule.word (pad55 (Preimage17.unpad55 b)))
      roundConstant initial 18 = target := by
  have hs := Step18Decouple.exists_step18_of_two_fibers roundConstant (historyOf initial)
    (historyOf target) a1 a2 a3 a9 a10 hi 0x80 0 440 h
  dsimp only at hs ⊢
  let early := Step18Decouple.selectorEarly18 roundConstant (historyOf target)
    a1 a2 a3 a9 a10 hi 0x80 0 440
  let b := Step18Decouple.block18 roundConstant (historyOf initial) (historyOf target) early
  rw [Preimage17.pad55_unpad55 b hs.2.1 hs.2.2.1 hs.2.2.2,
    ← ReferenceRoundState.scheduledState_eq_state_add 2 b roundConstant initial]
  simpa only [stateOf_historyOf] using hs.1

/-- A `Step18Decouple.solutions18` hit targeting `(-initial.f, -initial.g, -initial.h)` in
    registers `(e, f, g)` gives an explicit 96-bit zero-prefix message at round 19. -/
theorem round18_solutions18_zero_prefix96 (a b c d h : Word) (a1 a2 a3 a9 a10 : Word)
    (hi : BitVec 24)
    (hsol : (a2, a3) ∈ Step18Decouple.solutions18 roundConstant (historyOf initial)
      (historyOf ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩) a1 a9 a10 hi 0x80 0 440) :
    let target : State := ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
    let early := Step18Decouple.selectorEarly18 roundConstant (historyOf target)
      a1 a2 a3 a9 a10 hi 0x80 0 440
    let blk := Step18Decouple.block18 roundConstant (historyOf initial) (historyOf target) early
    HasZeroPrefix 96 3 (Preimage17.unpad55 blk) := by
  dsimp only
  let target : State := ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
  let early := Step18Decouple.selectorEarly18 roundConstant (historyOf target)
    a1 a2 a3 a9 a10 hi 0x80 0 440
  let blk := Step18Decouple.block18 roundConstant (historyOf initial) (historyOf target) early
  have h18 := round18_state_of_solutions18 target a1 a2 a3 a9 a10 hi hsol
  exact (Prefix64General.prefix96_iff_rewind_checkpoint 3 (Preimage17.unpad55 blk) 18 (by decide)).mpr
    ⟨a, b, c, d, h, h18⟩

/-- Propagating any 18-round full-state solver gives 96-bit (round 19), 64-bit (round 20),
    and 32-bit (round 21) zero-prefix witnesses. -/
theorem round18_full_state_propagates
    (hsolve : ∀ target : State, ∃ m : Vector (BitVec 8) 55,
      ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 18 = target) :
    (∃ m, HasZeroPrefix 96 3 m) ∧
    (∃ m, HasZeroPrefix 64 4 m) ∧
    (∃ m, HasZeroPrefix 32 5 m) :=
  Prefix64General.propagate_full_state_solver 18 (by decide) (by decide) hsolve

/-! ### Round-19/20 fiber algebra bridge (`Step19FiberAlgebra`) -/

/-- Instantiate `Step19FiberAlgebra.Slice` on the standard SHA-256 55-byte padded block model. -/
def swanSlice (state16 : State) (a1 : Word) (hi : BitVec 24) : Step19FiberAlgebra.Slice where
  coeff := roundConstant
  initial := initial
  state16 := state16
  low := 0x80
  w14 := 0
  w15 := 440
  a1 := a1
  hi := hi

/-- The 55-byte message corresponding to `(a2, a3)` in a selected SHA-256 slice. -/
def swanSliceMessage (state16 : State) (a1 : Word) (hi : BitVec 24) (a2 a3 : Word) :
    Vector (BitVec 8) 55 :=
  Preimage17.unpad55 ((swanSlice state16 a1 hi).selectedSeed a2 a3)

theorem pad55_swanSliceMessage (state16 : State) (a1 : Word) (hi : BitVec 24) (a2 a3 : Word) :
    pad55 (swanSliceMessage state16 a1 hi a2 a3) = (swanSlice state16 a1 hi).selectedSeed a2 a3 := by
  let c := swanSlice state16 a1 hi
  have hb := c.seed_boundary a2 a3 c.selector c.selector
  have h13 : (c.selectedSeed a2 a3)[13].setWidth 8 = 0x80 := by
    change (c.seed a2 a3 c.selector c.selector)[13].setWidth 8 = 0x80
    rw [hb.1, BitVec.setWidth_append]
    simp [c, swanSlice]
  exact Preimage17.pad55_unpad55 (c.selectedSeed a2 a3) h13 hb.2.1 hb.2.2

private theorem swanSlice_workingState (state16 : State) (a1 : Word) (hi : BitVec 24)
    (a2 a3 : Word) (n : Nat) :
    PrefixCorrelations.workingState (swanSliceMessage state16 a1 hi a2 a3) n =
      (swanSlice state16 a1 hi).after ((swanSlice state16 a1 hi).selectedSeed a2 a3) n := by
  simp only [PrefixCorrelations.workingState, Step19FiberAlgebra.Slice.after,
    pad55_swanSliceMessage, swanSlice]

private theorem expanded16_eq_word16 (seed : Vector Word 16) :
    PrefixCorrelations.expanded16 seed = ReferenceSchedule.word seed 16 := by
  simp (disch := decide) only [PrefixCorrelations.expanded16, ReferenceSchedule.word_step seed 16,
    Nat.reduceSub, ReferenceSchedule.word_seed, scheduleWord]
  exact BitVec.add_comm ..

private theorem expanded17_eq_word17 (seed : Vector Word 16) :
    PrefixCorrelations.expanded17 seed = ReferenceSchedule.word seed 17 := by
  simp (disch := decide) only [PrefixCorrelations.expanded17, ReferenceSchedule.word_step seed 17,
    Nat.reduceSub, ReferenceSchedule.word_seed, scheduleWord]
  exact BitVec.add_comm ..

private theorem expanded18_eq_word18 (seed : Vector Word 16) :
    PrefixCorrelations.expanded18 seed (PrefixCorrelations.expanded16 seed) =
      ReferenceSchedule.word seed 18 := by
  rw [expanded16_eq_word16]
  simp (disch := decide) only [PrefixCorrelations.expanded18, ReferenceSchedule.word_step seed 18,
    Nat.reduceSub, ReferenceSchedule.word_seed, scheduleWord]
  exact BitVec.add_comm ..

/-- Constructive 19-round 80-bit prefix lift: for any 80-bit target `p`, any checkpoint `state16`
    with `state16.e = (target80 p).1`, and any first-level root `a2`, EVERY `q : BitVec 15 × Bool`
    constructively lifts via `step19_lift_encode` to a 55-byte message matching `digestPrefix 80 3 m = p`. -/
theorem swanSlice_round19_prefix80_lift (p : BitVec 80) (state16 : State)
    (a1 a2 : Word) (hi : BitVec 24)
    (he16 : state16.e = (PrefixCorrelations.target80 p).1)
    (ha2 : a2 ∈ (swanSlice state16 a1 hi).firstRoots
      ((swanSlice state16 a1 hi).wanted16 (PrefixCorrelations.target80 p).2.1))
    (q : BitVec 15 × Bool) :
    let c := swanSlice state16 a1 hi
    let t := PrefixCorrelations.target80 p
    let a3 := (Step19FiberAlgebra.step19_lift_encode c a2 t.2.1 t.2.2 ha2 q).val
    PrefixCorrelations.digestPrefix 80 3 (swanSliceMessage state16 a1 hi a2 a3) = p := by
  dsimp only
  let c := swanSlice state16 a1 hi
  let t := PrefixCorrelations.target80 p
  let a3 := (Step19FiberAlgebra.step19_lift_encode c a2 t.2.1 t.2.2 ha2 q).val
  let m := swanSliceMessage state16 a1 hi a2 a3
  have heq := PrefixCorrelations.prefix80_round19_equations m p
  dsimp only at heq
  rw [heq, expanded16_eq_word16, expanded17_eq_word17]
  change ((PrefixCorrelations.workingState m 16).e,
    (PrefixCorrelations.workingState m 17).e,
    (PrefixCorrelations.workingState m 18).e.setWidth 16) = t
  rw [swanSlice_workingState, swanSlice_workingState, swanSlice_workingState]
  have h16 : c.after (c.selectedSeed a2 a3) 16 = state16 := c.state16_eq ..
  have h17 : (c.after (c.selectedSeed a2 a3) 17).e = t.2.1 :=
    (Step19FiberAlgebra.step18_e17_eq_iff c a2 a3 c.selector c.selector t.2.1).2
      ((c.selected_word16_iff a2 a3 _).2 ha2)
  have h18 : (c.after (c.selectedSeed a2 a3) 18).e.setWidth 16 = t.2.2 :=
    (Step19FiberAlgebra.step19_lift_encode c a2 t.2.1 t.2.2 ha2 q).property
  rw [h16, he16, h17, h18]

/-- Round-19 96-bit prefix exact characterization in a selected slice (`≤ 2048 * 2048` pairs). -/
theorem swanSlice_round19_prefix96_iff (p : BitVec 96) (state16 : State)
    (a1 a2 a3 : Word) (hi : BitVec 24)
    (he16 : state16.e = (PrefixCorrelations.target96 p).1) :
    let c := swanSlice state16 a1 hi
    let t := PrefixCorrelations.target96 p
    PrefixCorrelations.digestPrefix 96 3 (swanSliceMessage state16 a1 hi a2 a3) = p ↔
      (a2, a3) ∈ Step19FiberAlgebra.step19FullSolutions c t.2.1 t.2.2 := by
  dsimp only
  let c := swanSlice state16 a1 hi
  let t := PrefixCorrelations.target96 p
  let m := swanSliceMessage state16 a1 hi a2 a3
  have heq := PrefixCorrelations.prefix96_round19_equations m p
  dsimp only at heq
  rw [heq, Step19FiberAlgebra.mem_step19FullSolutions, expanded16_eq_word16, expanded17_eq_word17]
  change ((PrefixCorrelations.workingState m 16).e,
    (PrefixCorrelations.workingState m 17).e,
    (PrefixCorrelations.workingState m 18).e) = (t.1, t.2.1, t.2.2) ↔ _
  rw [swanSlice_workingState, swanSlice_workingState, swanSlice_workingState,
    show c.after (c.selectedSeed a2 a3) 16 = state16 from c.state16_eq .., he16]
  simp only [Prod.mk.injEq, t, true_and]

/-- Round-20 80-bit prefix exact characterization in a selected slice (`≤ 2048 * 2048` pairs). -/
theorem swanSlice_round20_prefix80_iff (p : BitVec 80) (state16 : State)
    (a1 a2 a3 : Word) (hi : BitVec 24) :
    let c := swanSlice state16 a1 hi
    let t := PrefixCorrelations.target80 p
    PrefixCorrelations.digestPrefix 80 4 (swanSliceMessage state16 a1 hi a2 a3) = p ↔
      (a2, a3) ∈ Step19FiberAlgebra.step20Solutions c t.1 t.2.1 t.2.2 := by
  dsimp only
  let c := swanSlice state16 a1 hi
  let t := PrefixCorrelations.target80 p
  let m := swanSliceMessage state16 a1 hi a2 a3
  have heq := PrefixCorrelations.prefix80_round20_equations m p
  dsimp only at heq
  rw [heq, Step19FiberAlgebra.mem_step20Solutions,
    expanded18_eq_word18, expanded16_eq_word16, expanded17_eq_word17]
  change ((PrefixCorrelations.workingState m 17).e,
    (PrefixCorrelations.workingState m 18).e,
    (PrefixCorrelations.workingState m 19).e.setWidth 16) = (t.1, t.2.1, t.2.2) ↔ _
  rw [swanSlice_workingState, swanSlice_workingState, swanSlice_workingState]
  simp only [Prod.mk.injEq, t]

/-! ### Round-21 4-equation batch filter bridge (`Step21Measures`) -/

/-- The 16-word message block extracted from a 21-step trajectory. -/
def block21Of (target : State) (early : Vector Word 12) (a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i =>
    Schedule21.word21 roundConstant (historyOf initial) (historyOf target) early a6 i.val

private theorem run_append (s : State) (xs ys : List (Word × Word)) :
    run s (xs ++ ys) = run (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem run_ofFn_eq_state (words coeff : Nat → Word) (s : State) (n : Nat) :
    run s (List.ofFn fun i : Fin n => (coeff i.val, words i.val)) =
      ReferenceRoundState.state words coeff s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ_last, Fin.val_castSucc, run_append, ih, Fin.val_last, run,
      ReferenceRoundState.state, ReferenceRoundState.round_eq_step]

private theorem valid21FourEq_words_lt20 (target : State) (early : Vector Word 12) (a6 : Word)
    (h : Step21Measures.valid21FourEq roundConstant (historyOf initial) (historyOf target)
      early a6 0x80 0 440) (i : Nat) (hi : i < 20) :
    ReferenceSchedule.word (block21Of target early a6) i =
      Schedule21.word21 roundConstant (historyOf initial) (historyOf target) early a6 i := by
  by_cases h16 : i < 16
  · rw [ReferenceSchedule.word_seed (block21Of target early a6) i h16]
    simp only [block21Of, Vector.getElem_ofFn]
  · have hcases : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
    have hseed (j : Nat) (hj : j < 16) :
        ReferenceSchedule.word (block21Of target early a6) j =
          Schedule21.word21 roundConstant (historyOf initial) (historyOf target) early a6 j := by
      rw [ReferenceSchedule.word_seed (block21Of target early a6) j hj]
      simp only [block21Of, Vector.getElem_ofFn]
    have hw16 : ReferenceSchedule.word (block21Of target early a6) 16 =
        Schedule21.word21 roundConstant (historyOf initial) (historyOf target) early a6 16 := by
      rw [ReferenceSchedule.word_step (block21Of target early a6) 16 (by decide)]
      simp only [Nat.reduceSub, hseed 14 (by decide), hseed 9 (by decide),
        hseed 1 (by decide), hseed 0 (by decide)]
      exact (BitVec.add_comm ..).trans h.2.1
    have hw17 : ReferenceSchedule.word (block21Of target early a6) 17 =
        Schedule21.word21 roundConstant (historyOf initial) (historyOf target) early a6 17 := by
      rw [ReferenceSchedule.word_step (block21Of target early a6) 17 (by decide)]
      simp only [Nat.reduceSub, hseed 15 (by decide), hseed 10 (by decide),
        hseed 2 (by decide), hseed 1 (by decide)]
      exact (BitVec.add_comm ..).trans h.2.2
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hw16
    · exact hw17
    · rw [ReferenceSchedule.word_step (block21Of target early a6) 18 (by decide)]
      simp only [Nat.reduceSub, hw16, hseed 11 (by decide), hseed 3 (by decide), hseed 2 (by decide)]
      exact (BitVec.add_comm ..).trans h.1.2.2.2.1
    · rw [ReferenceSchedule.word_step (block21Of target early a6) 19 (by decide)]
      simp only [Nat.reduceSub, hw17, hseed 12 (by decide), hseed 4 (by decide), hseed 3 (by decide)]
      exact (BitVec.add_comm ..).trans h.1.2.2.2.2

/-- A 4-equation trajectory (`valid21FourEq`, dropping `W[20]`) reproduces the exact
    round-20 working state and therefore fixes registers `(f, g, h)` after round 21. -/
theorem valid21FourEq_round21_tail_registers (target : State) (early : Vector Word 12) (a6 : Word)
    (h : Step21Measures.valid21FourEq roundConstant (historyOf initial) (historyOf target)
      early a6 0x80 0 440) :
    let m := Preimage17.unpad55 (block21Of target early a6)
    let s20 := PrefixCorrelations.workingState m 20
    s20.e = target.f ∧ s20.f = target.g ∧ s20.g = target.h := by
  dsimp only
  let b := block21Of target early a6
  let m := Preimage17.unpad55 b
  have hb13 : b[13].setWidth 8 = 0x80 := by simpa only [b, block21Of, Vector.getElem_ofFn] using h.1.1
  have hb14 : b[14] = 0 := by simpa only [b, block21Of, Vector.getElem_ofFn] using h.1.2.1
  have hb15 : b[15] = 440 := by simpa only [b, block21Of, Vector.getElem_ofFn] using h.1.2.2.1
  have hpad : pad55 m = b := Preimage17.pad55_unpad55 b hb13 hb14 hb15
  let inputs := Schedule21.inputs21 roundConstant (historyOf initial) early a6 (historyOf target)
  have hlen : inputs.length = 21 := Schedule21.inputs21_length ..
  have hcoeff : inputs.map Prod.fst = (List.range 21).map roundConstant :=
    Schedule21.inputs21_coefficients ..
  have htake : inputs.take 20 =
      List.ofFn (fun i : Fin 20 => (roundConstant i.val, ReferenceSchedule.word (pad55 m) i.val)) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi20 : i < 20 := by simpa [hlen] using hi
    have hi21 : i < inputs.length := by omega
    have hc := congrArg (fun ws : List Word => ws[i]?) hcoeff
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi21,
      List.getElem?_range (show i < 21 by omega), Option.map_some, Option.some.injEq] at hc
    have hw : ReferenceSchedule.word (pad55 m) i =
        Schedule21.word21 roundConstant (historyOf initial) (historyOf target) early a6 i := by
      rw [hpad]
      exact valid21FourEq_words_lt20 target early a6 h i hi20
    have hsnd : inputs[i].2 =
        Schedule21.word21 roundConstant (historyOf initial) (historyOf target) early a6 i := by
      simp [Schedule21.word21, inputs, List.getElem?_eq_getElem hi21]
    simp only [List.getElem_take, List.getElem_ofFn, hw, ← hsnd, ← hc]
  have hs20 : PrefixCorrelations.workingState m 20 = run initial (inputs.take 20) := by
    rw [PrefixCorrelations.workingState, ← run_ofFn_eq_state, ← htake]
  have h21 : run initial inputs = target := by
    simpa only [stateOf_historyOf] using
      Schedule21.inputs21_hits_target roundConstant (historyOf initial) (historyOf target) early a6
  have hdrop_len : (inputs.drop 20).length = 1 := by simp [hlen]
  obtain ⟨kw, hdrop⟩ : ∃ kw, inputs.drop 20 = [kw] := by
    cases hd : inputs.drop 20 with
    | nil => simp [hd] at hdrop_len
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons y ys => simp [hd] at hdrop_len
  have hsplit : inputs = inputs.take 20 ++ [kw] := by
    rw [← hdrop, List.take_append_drop]
  rw [hsplit, run_append, ← hs20] at h21
  have hstep : round kw.1 kw.2 (PrefixCorrelations.workingState m 20) = target := by
    simpa only [run] using h21
  exact ⟨congrArg State.f hstep, congrArg State.g hstep, congrArg State.h hstep⟩

/-- Any 4-equation witness (`Step21Measures.valid21FourEq`, dropping `W[20]`) targeting
    `(-initial.f, -initial.g, -initial.h)` in `(f, g, h)` gives a genuine 96-bit
    (and hence 80-bit) zero-prefix message at round 21. -/
theorem valid21FourEq_round21_zero_prefix96 (a b c d e : Word) (early : Vector Word 12) (a6 : Word)
    (h : Step21Measures.valid21FourEq roundConstant (historyOf initial)
      (historyOf ⟨a, b, c, d, e, -initial.f, -initial.g, -initial.h⟩) early a6 0x80 0 440) :
    let target : State := ⟨a, b, c, d, e, -initial.f, -initial.g, -initial.h⟩
    HasZeroPrefix 96 5 (Preimage17.unpad55 (block21Of target early a6)) := by
  dsimp only
  let target : State := ⟨a, b, c, d, e, -initial.f, -initial.g, -initial.h⟩
  let m := Preimage17.unpad55 (block21Of target early a6)
  have ht := valid21FourEq_round21_tail_registers target early a6 h
  have hchk := Prefix64General.prefix96_iff_rewind_checkpoint 5 m 20 (by decide)
  dsimp only at hchk
  rw [hchk]
  cases hs : PrefixCorrelations.workingState m 20 with
  | mk sa sb sc sd se sf sg sh =>
    dsimp only at ht
    rw [hs] at ht
    rcases ht with ⟨rfl, rfl, rfl⟩
    exact ⟨sa, sb, sc, sd, sh, hs⟩

/-- Every match produced by `Step21Measures.meetFourEq21` (and hence by `meetFourEqBatch21`)
    against a zero-prefix target yields a valid round-21 96-bit zero-prefix 55-byte message
    without solving the 5th schedule equation `W[20]`. -/
theorem meetFourEq21_round21_zero_prefix96 (a b c d e : Word)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11)
    (h : left ∈ Step21Measures.meetFourEq21 roundConstant (historyOf initial)
      (historyOf ⟨a, b, c, d, e, -initial.f, -initial.g, -initial.h⟩) lefts right 0x80 0 440) :
    let target : State := ⟨a, b, c, d, e, -initial.f, -initial.g, -initial.h⟩
    HasZeroPrefix 96 5
      (Preimage17.unpad55 (block21Of target (Schedule21.meetEarly21 left right) right[3])) := by
  have hv := ((Step21Measures.mem_meetFourEq21 roundConstant (historyOf initial)
    (historyOf ⟨a, b, c, d, e, -initial.f, -initial.g, -initial.h⟩) lefts left right 0x80 0 440).mp h).2
  exact valid21FourEq_round21_zero_prefix96 a b c d e
    (Schedule21.meetEarly21 left right) right[3] hv

/-! ### Milestone 3 bridges: O(1) arbitrary ladder, constructive 19/20 witnesses & W[19..21] drops -/

/-- Unconditional O(1) arbitrary 3-word register tail `(f, g, h)` at round 18 (zero `bv_decide`). -/
theorem arbitrary_fgh_round18 (t17 t16 t15 : Word) :
    ∃ m : Vector (BitVec 8) 55,
      let s := PrefixCorrelations.workingState m 18
      s.f = t17 ∧ s.g = t16 ∧ s.h = t15 := by
  obtain ⟨b, hb13, hb14, hb15, hf, hg, hh⟩ :=
    Step19Surjectivity.step18_arbitrary_fgh_reachable roundConstant initial 0x80 0 440 t17 t16 t15
  refine ⟨Preimage17.unpad55 b, ?_⟩
  simpa only [PrefixCorrelations.workingState, Preimage17.pad55_unpad55 b hb13 hb14 hb15] using
    (show _ from ⟨hf, hg, hh⟩)

/-- Unconditional O(1) arbitrary 2-word register tail `(g, h)` at round 19 (zero `bv_decide`). -/
theorem arbitrary_gh_round19 (t17 t16 : Word) :
    ∃ m : Vector (BitVec 8) 55,
      let s := PrefixCorrelations.workingState m 19
      s.g = t17 ∧ s.h = t16 := by
  obtain ⟨b, hb13, hb14, hb15, hg, hh⟩ :=
    Step19Surjectivity.step19_arbitrary_gh_reachable roundConstant initial 0x80 0 440 t17 t16
  refine ⟨Preimage17.unpad55 b, ?_⟩
  simpa only [PrefixCorrelations.workingState, Preimage17.pad55_unpad55 b hb13 hb14 hb15] using
    (show _ from ⟨hg, hh⟩)

/-- Unconditional O(1) arbitrary 32-bit `h` register at round 21 via `Step19LinearA4`
    (one subtraction in `a4`, zero search, zero `bv_decide`). -/
theorem arbitrary_h_round21_O1 (targetH : Word) :
    ∃ m : Vector (BitVec 8) 55, (PrefixCorrelations.workingState m 21).h = targetH := by
  obtain ⟨b, hb13, hb14, hb15, hh⟩ :=
    Step19LinearA4.step21_arbitrary_h_O1 roundConstant initial 0x80 0 440 targetH
  refine ⟨Preimage17.unpad55 b, ?_⟩
  simpa only [PrefixCorrelations.workingState, Preimage17.pad55_unpad55 b hb13 hb14 hb15] using hh

/-- Unconditional O(1) constructive 32-bit zero-prefix preimage at round 21 (zero `bv_decide`). -/
theorem constructive_prefix32_round21 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 32 5 m := by
  obtain ⟨m, hm⟩ := arbitrary_h_round21_O1 (-initial.h)
  have h32 := Prefix64General.powDigest_prefix32_iff 5 m
  dsimp only at h32
  refine ⟨m, h32.mpr ?_⟩
  change (PrefixCorrelations.workingState m 21).h + initial.h = 0
  rw [hm, BitVec.add_left_neg]; rfl

private def witnessSlice19_80 : Step19FiberAlgebra.Slice :=
  swanSlice ⟨0, 0, 0, 0, -initial.h, 0, 0, 0⟩ 0 0

private def witnessA2_19_80 : Word := 0x0a6eff00

private theorem witnessA2_19_80_mem :
    witnessA2_19_80 ∈ witnessSlice19_80.firstRoots (witnessSlice19_80.wanted16 (-initial.g)) := by
  rw [Step19FiberAlgebra.Slice.firstRoots, List.mem_map, Schedule21.q0SolutionsOrdered_eq]
  refine ⟨witnessA2_19_80 + witnessSlice19_80.b1, (mem_q0Solutions _ _).mpr ?_,
    BitVec.add_sub_cancel ..⟩
  decide

/-- Constructive injective family of `2^16 = 65,536` distinct 55-byte messages achieving an
    80-bit zero prefix at round 19. -/
theorem constructive_prefix80_round19_family :
    ∃ family : Fin (2 ^ 16) → Vector (BitVec 8) 55, Function.Injective family ∧
      ∀ i, HasZeroPrefix 80 3 (family i) := by
  let fam := Step19Surjectivity.step19Family witnessSlice19_80 witnessA2_19_80 (-initial.g)
    (-(initial.f.setWidth 16)) witnessA2_19_80_mem
  refine ⟨fun i => Preimage17.unpad55 (fam i), ?_, ?_⟩
  · intro i j hij
    have hi := Step19Surjectivity.step19Family_spec witnessSlice19_80 witnessA2_19_80
      (-initial.h) (-initial.g) (-(initial.f.setWidth 16)) rfl witnessA2_19_80_mem i
    have hj := Step19Surjectivity.step19Family_spec witnessSlice19_80 witnessA2_19_80
      (-initial.h) (-initial.g) (-(initial.f.setWidth 16)) rfl witnessA2_19_80_mem j
    have hbi : (fam i)[13].setWidth 8 = 0x80 := by
      rw [hi.1]; exact BitVec.setWidth_append_eq_right
    have hbj : (fam j)[13].setWidth 8 = 0x80 := by
      rw [hj.1]; exact BitVec.setWidth_append_eq_right
    have heq : fam i = fam j := by
      have hp := congrArg pad55 hij
      rwa [Preimage17.pad55_unpad55 _ hbi hi.2.1 hi.2.2.1,
        Preimage17.pad55_unpad55 _ hbj hj.2.1 hj.2.2.1] at hp
    exact Step19Surjectivity.step19Family_injective witnessSlice19_80 witnessA2_19_80
      (-initial.g) (-(initial.f.setWidth 16)) witnessA2_19_80_mem heq
  · intro i
    have hi := Step19Surjectivity.step19Family_spec witnessSlice19_80 witnessA2_19_80
      (-initial.h) (-initial.g) (-(initial.f.setWidth 16)) rfl witnessA2_19_80_mem i
    have hbi : (fam i)[13].setWidth 8 = 0x80 := by
      rw [hi.1]; exact BitVec.setWidth_append_eq_right
    have hpad : pad55 (Preimage17.unpad55 (fam i)) = fam i :=
      Preimage17.pad55_unpad55 _ hbi hi.2.1 hi.2.2.1
    have h80 := Prefix64General.powDigest_prefix80_iff 3 (Preimage17.unpad55 (fam i))
    dsimp only at h80
    rw [h80, hpad]
    refine ⟨?_, ?_, ?_⟩
    · change (witnessSlice19_80.after (fam i) 16).e + initial.h = 0
      rw [hi.2.2.2.1, BitVec.add_left_neg]; rfl
    · change (witnessSlice19_80.after (fam i) 17).e + initial.g = 0
      rw [hi.2.2.2.2.1, BitVec.add_left_neg]; rfl
    · change ((witnessSlice19_80.after (fam i) 18).e + initial.f).setWidth 16 = 0
      rw [BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), hi.2.2.2.2.2, BitVec.add_left_neg]; rfl

/-- Constructive 80-bit zero-prefix preimage at round 19. -/
theorem constructive_prefix80_round19 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 80 3 m := by
  obtain ⟨family, _, hfam⟩ := constructive_prefix80_round19_family
  exact ⟨family ⟨0, by decide⟩, hfam ⟨0, by decide⟩⟩

/-- Concrete 16-word block from `Step19LinearA4.LinearSliceA4` achieving 96 zero bits at round 19. -/
private def witnessBlock19_96 : Vector Word 16 :=
  #v[0x03f777b6, 0xdca2ba64, 0xdf0528fe, 0xa5ccb8df, 0x33b8bc99, 0x8ac249b6, 0x8dbb20b7, 0xd8fcb021,
     0xb7be674c, 0x0c2a60b0, 0x2b8c985f, 0xd2bc31e8, 0x18435c7f, 0x00000080, 0x00000000, 0x000001b8]

/-- Constructive 96-bit zero-prefix preimage at round 19 via `Step19LinearA4` (zero `bv_decide`). -/
theorem constructive_prefix96_round19 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 96 3 m := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlock19_96) = witnessBlock19_96 :=
    Preimage17.pad55_unpad55 witnessBlock19_96 (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlock19_96, ?_⟩
  have h96 := Prefix64General.powDigest_prefix96_iff 3 (Preimage17.unpad55 witnessBlock19_96)
  dsimp only at h96
  rw [h96, hpad]
  have hs0 := (ReferenceRoundState.scheduledState_eq_state_add 0 witnessBlock19_96 roundConstant initial).symm
  have hs1 := (ReferenceRoundState.scheduledState_eq_state_add 1 witnessBlock19_96 roundConstant initial).symm
  have hs2 := (ReferenceRoundState.scheduledState_eq_state_add 2 witnessBlock19_96 roundConstant initial).symm
  refine ⟨?_, ?_, ?_⟩
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock19_96) roundConstant initial 16).e + initial.h = 0
    rw [hs0]; decide
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock19_96) roundConstant initial 17).e + initial.g = 0
    rw [hs1]; decide
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock19_96) roundConstant initial 18).e + initial.f = 0
    rw [hs2]; decide

/-- Concrete 16-word block from `Step19LinearA4.LinearSliceA4` achieving 64 zero bits at round 20. -/
private def witnessBlock20_64 : Vector Word 16 :=
  #v[0x03f777b3, 0x2a30a4e6, 0xf43d6ea8, 0x1e96432a, 0xf0a5760b, 0xbeb1ddde, 0x0868165a, 0xf40562bc,
     0x20c1e271, 0xb21488af, 0x8ab9f862, 0x59df005d, 0x8d41a28c, 0x00000080, 0x00000000, 0x000001b8]

/-- Constructive 64-bit zero-prefix preimage at round 20 via `Step19LinearA4` (zero `bv_decide`). -/
theorem constructive_prefix64_round20 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 64 4 m := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlock20_64) = witnessBlock20_64 :=
    Preimage17.pad55_unpad55 witnessBlock20_64 (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlock20_64, ?_⟩
  have h64 := Prefix64General.powDigest_prefix64_iff 4 (Preimage17.unpad55 witnessBlock20_64)
  dsimp only at h64
  rw [h64, hpad]
  have hs1 := (ReferenceRoundState.scheduledState_eq_state_add 1 witnessBlock20_64 roundConstant initial).symm
  have hs2 := (ReferenceRoundState.scheduledState_eq_state_add 2 witnessBlock20_64 roundConstant initial).symm
  refine ⟨?_, ?_⟩
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock20_64) roundConstant initial 17).e + initial.h = 0
    rw [hs1]; decide
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock20_64) roundConstant initial 18).e + initial.g = 0
    rw [hs2]; decide

/-- Concrete 16-word block from `Step19LinearA4.LinearSliceA4` achieving 82 leading zero bits at round 20. -/
private def witnessBlock20_80 : Vector Word 16 :=
  #v[0x03f7a481, 0xeeb90f11, 0x59eac9a1, 0x70ba9b8d, 0xbc54c983, 0x7b145c21, 0xf2297a25, 0x35773640,
     0x292e5b73, 0x147232e8, 0xdf109d61, 0xae35a55c, 0x8d41a28c, 0x00000080, 0x00000000, 0x000001b8]

/-- Constructive 80-bit (in fact 82-bit) zero-prefix preimage at round 20 via `Step19LinearA4`
    (zero `bv_decide`). -/
theorem constructive_prefix80_round20 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 80 4 m := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlock20_80) = witnessBlock20_80 :=
    Preimage17.pad55_unpad55 witnessBlock20_80 (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlock20_80, ?_⟩
  have h80 := Prefix64General.powDigest_prefix80_iff 4 (Preimage17.unpad55 witnessBlock20_80)
  dsimp only at h80
  rw [h80, hpad]
  have hs1 := (ReferenceRoundState.scheduledState_eq_state_add 1 witnessBlock20_80 roundConstant initial).symm
  have hs2 := (ReferenceRoundState.scheduledState_eq_state_add 2 witnessBlock20_80 roundConstant initial).symm
  have hs3 := (ReferenceRoundState.scheduledState_eq_state_add 3 witnessBlock20_80 roundConstant initial).symm
  refine ⟨?_, ?_, ?_⟩
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock20_80) roundConstant initial 17).e + initial.h = 0
    rw [hs1]; decide
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock20_80) roundConstant initial 18).e + initial.g = 0
    rw [hs2]; decide
  · change ((ReferenceRoundState.state (ReferenceSchedule.word witnessBlock20_80) roundConstant initial 19).e + initial.f).setWidth 16 = 0
    rw [hs3]; decide

/-- Round-20 O(1) `2^16`-element lifting family via `Step20LiftA4`: any standard-model `SliceA4`
    matching `(e17, e18) = (-initial.h, -initial.g)` constructively lifts to 65,536 distinct
    55-byte messages achieving an 80-bit zero prefix at round 20. -/
theorem swanSliceA4_round20_prefix80_family (c : Step20LiftA4.SliceA4)
    (hcoeff : c.coeff = roundConstant) (hinit : c.initial = initial)
    (hlow : c.low = 0x80) (hw14 : c.w14 = 0) (hw15 : c.w15 = 440)
    (he17 : (c.after (c.seed 0) 17).e = -initial.h)
    (he18 : (c.after (c.seed 0) 18).e = -initial.g) :
    ∃ family : Fin (2 ^ 16) → Vector (BitVec 8) 55, Function.Injective family ∧
      ∀ i, HasZeroPrefix 80 4 (family i) := by
  let fam := Step20LiftA4.step20Family c (-(initial.f.setWidth 16))
  refine ⟨fun i => Preimage17.unpad55 (fam i), ?_, ?_⟩
  · intro i j hij
    have hi := Step20LiftA4.step20Family_spec c (-(initial.f.setWidth 16)) i
    have hj := Step20LiftA4.step20Family_spec c (-(initial.f.setWidth 16)) j
    have hbi : (fam i)[13].setWidth 8 = 0x80 := by
      rw [hi.1, hlow]; exact BitVec.setWidth_append_eq_right
    have hbj : (fam j)[13].setWidth 8 = 0x80 := by
      rw [hj.1, hlow]; exact BitVec.setWidth_append_eq_right
    have heq : fam i = fam j := by
      have hp := congrArg pad55 hij
      rwa [Preimage17.pad55_unpad55 _ hbi (hi.2.1.trans hw14) (hi.2.2.1.trans hw15),
        Preimage17.pad55_unpad55 _ hbj (hj.2.1.trans hw14) (hj.2.2.1.trans hw15)] at hp
    exact Step20LiftA4.step20Family_injective c (-(initial.f.setWidth 16)) heq
  · intro i
    have hi := Step20LiftA4.step20Family_spec c (-(initial.f.setWidth 16)) i
    have hbi : (fam i)[13].setWidth 8 = 0x80 := by
      rw [hi.1, hlow]; exact BitVec.setWidth_append_eq_right
    have hpad : pad55 (Preimage17.unpad55 (fam i)) = fam i :=
      Preimage17.pad55_unpad55 _ hbi (hi.2.1.trans hw14) (hi.2.2.1.trans hw15)
    have h80 := Prefix64General.powDigest_prefix80_iff 4 (Preimage17.unpad55 (fam i))
    dsimp only at h80
    rw [h80, hpad]
    refine ⟨?_, ?_, ?_⟩
    · have h17 := hi.2.2.2.1.trans he17
      rw [Step20LiftA4.SliceA4.after, hcoeff, hinit] at h17
      change (ReferenceRoundState.state (ReferenceSchedule.word (fam i)) roundConstant initial 17).e + initial.h = 0
      rw [h17, BitVec.add_left_neg]; rfl
    · have h18 := hi.2.2.2.2.1.trans he18
      rw [Step20LiftA4.SliceA4.after, hcoeff, hinit] at h18
      change (ReferenceRoundState.state (ReferenceSchedule.word (fam i)) roundConstant initial 18).e + initial.g = 0
      rw [h18, BitVec.add_left_neg]; rfl
    · have h19 := hi.2.2.2.2.2
      rw [Step20LiftA4.SliceA4.after, hcoeff, hinit] at h19
      change ((ReferenceRoundState.state (ReferenceSchedule.word (fam i)) roundConstant initial 19).e + initial.f).setWidth 16 = 0
      rw [BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), h19, BitVec.add_left_neg]; rfl

/-- Any 19-step 3-equation witness (`Step19ThreeEq.valid19`, dropping `W[19]`) targeting
    `(-initial.f, -initial.g, -initial.h)` in `(e, f, g)` gives a 96-bit zero-prefix
    message at round 20 (zero `bv_decide`). -/
theorem valid19_round20_zero_prefix96 (a b c d h : Word) (early : Vector Word 11)
    (hv : Step19ThreeEq.valid19 roundConstant (historyOf initial)
      (historyOf ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩) early 0x80 0 440) :
    let target : State := ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
    HasZeroPrefix 96 4
      (Preimage17.unpad55 (Step19ThreeEq.block19 roundConstant (historyOf initial) (historyOf target) early)) := by
  dsimp only
  let target : State := ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
  let blk := Step19ThreeEq.block19 roundConstant (historyOf initial) (historyOf target) early
  have hs := Step19ThreeEq.valid19_scheduledState3 roundConstant (historyOf initial)
    (historyOf target) early 0x80 0 440 hv
  have hpad : pad55 (Preimage17.unpad55 blk) = blk :=
    Preimage17.pad55_unpad55 blk hs.2.1 hs.2.2.1 hs.2.2.2
  have h19 : ReferenceRoundState.state (ReferenceSchedule.word (pad55 (Preimage17.unpad55 blk)))
      roundConstant initial 19 = target := by
    rw [hpad, ← ReferenceRoundState.scheduledState_eq_state_add 3 blk roundConstant initial]
    simpa only [stateOf_historyOf] using hs.1
  exact (Prefix64General.prefix96_iff_rewind_checkpoint 4 (Preimage17.unpad55 blk) 19 (by decide)).mpr
    ⟨a, b, c, d, h, h19⟩

/-- Any 21-step 5-equation witness (`Schedule21.valid21`, dropping `W[21]`) targeting
    `(-initial.f, -initial.g, -initial.h)` in `(e, f, g)` gives a 96-bit zero-prefix
    message at round 22 (zero `bv_decide`). -/
theorem valid21_round22_zero_prefix96 (a b c d h : Word) (early : Vector Word 12) (a6 : Word)
    (hv : Schedule21.valid21 roundConstant (historyOf initial)
      (historyOf ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩) early a6 0x80 0 440) :
    let target : State := ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
    HasZeroPrefix 96 6
      (Preimage17.unpad55 (Step22Measures.block21Seed roundConstant initial target early a6)) := by
  dsimp only
  let target : State := ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
  let blk := Step22Measures.block21Seed roundConstant initial target early a6
  have ht := Step22Measures.valid21_step22_tail_registers roundConstant initial target early a6
    0x80 0 440 hv
  have hpad : pad55 (Preimage17.unpad55 blk) = blk :=
    Preimage17.pad55_unpad55 blk ht.1 ht.2.1 ht.2.2.1
  have h96 := Prefix64General.powDigest_prefix96_iff 6 (Preimage17.unpad55 blk)
  dsimp only at h96
  rw [h96, hpad]
  refine ⟨?_, ?_, ?_⟩
  · change (ReferenceRoundState.state (ReferenceSchedule.word blk) roundConstant initial 22).h + initial.h = 0
    rw [ht.2.2.2.2.2, BitVec.add_left_neg]; rfl
  · change (ReferenceRoundState.state (ReferenceSchedule.word blk) roundConstant initial 22).g + initial.g = 0
    rw [ht.2.2.2.2.1, BitVec.add_left_neg]; rfl
  · change (ReferenceRoundState.state (ReferenceSchedule.word blk) roundConstant initial 22).f + initial.f = 0
    rw [ht.2.2.2.1, BitVec.add_left_neg]; rfl

/-- Every match from `Meet21.meetValidated21` targeting `(-initial.f, -initial.g, -initial.h)` in
    `(e, f, g)` yields a 55-byte message achieving a 96-bit zero prefix at round 22 without `W[21]`. -/
theorem meetValidated21_round22_zero_prefix96 (a b c d h : Word)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11)
    (hm : left ∈ Schedule21.meetValidated21 roundConstant (historyOf initial)
      (historyOf ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩) lefts right 0x80 0 440) :
    let target : State := ⟨a, b, c, d, -initial.f, -initial.g, -initial.h, h⟩
    HasZeroPrefix 96 6
      (Preimage17.unpad55 (Step22Measures.block21Seed roundConstant initial target
        (Schedule21.meetEarly21 left right) right[3])) := by
  exact valid21_round22_zero_prefix96 a b c d h (Schedule21.meetEarly21 left right) right[3]
    (Schedule21.meetValidated21_sound roundConstant (historyOf initial) _ lefts left right
      0x80 0 440 hm)

/-! ### Milestone 4: Round-21 85-bit witness, MITM separability, 64-round window/split & Double-SHA-256 -/

/-- Explicit 55-byte padded block discovered via `Step21MitmSeparable` (`LEFT(a1, a2) × RIGHT(a11, a12, a13)`
    meet-in-the-middle + `a4Roots` `q0` lift inside `Step20LiftA4.SliceA4`) achieving 85 leading zero bits
    at round 21 (`h_ff = 0, g_ff = 0, f_ff = 0x3c060000`). -/
def witnessBlock21_85 : Vector Word 16 :=
  #v[0x040e293b, 0x692a8d16, 0x7dcce342, 0xf4dfa3e1, 0xb86abf8e, 0xf85ea2f3, 0xc5f2f6ab, 0x05668194,
     0xbed398ae, 0x793f37d3, 0xdbce7a49, 0x5f9e07ef, 0xd30a5a5f, 0x00000080, 0x00000000, 0x000001b8]

/-- Constructive 80-bit zero-prefix preimage at round 21 (valid 55-byte padded message; zero `bv_decide`).
    Surpasses Swan's round-20 80-bit record by one full extra round (actually 85 leading zero bits:
    `f_ff = 0x3c060000`, so byte 10 = `0x06` contributes 5 additional leading zero bits). -/
theorem constructive_prefix80_round21 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 80 5 m := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlock21_85) = witnessBlock21_85 :=
    Preimage17.pad55_unpad55 witnessBlock21_85 (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlock21_85, ?_⟩
  have h80 := Prefix64General.powDigest_prefix80_iff 5 (Preimage17.unpad55 witnessBlock21_85)
  dsimp only at h80
  rw [h80, hpad]
  have hs2 := (ReferenceRoundState.scheduledState_eq_state_add 2 witnessBlock21_85 roundConstant initial).symm
  have hs3 := (ReferenceRoundState.scheduledState_eq_state_add 3 witnessBlock21_85 roundConstant initial).symm
  have hs4 := (ReferenceRoundState.scheduledState_eq_state_add 4 witnessBlock21_85 roundConstant initial).symm
  refine ⟨?_, ?_, ?_⟩
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock21_85) roundConstant initial 18).e + initial.h = 0
    rw [hs2]; decide
  · change (ReferenceRoundState.state (ReferenceSchedule.word witnessBlock21_85) roundConstant initial 19).e + initial.g = 0
    rw [hs3]; decide
  · change ((ReferenceRoundState.state (ReferenceSchedule.word witnessBlock21_85) roundConstant initial 20).e + initial.f).setWidth 16 = 0
    rw [hs4]; decide

/-- Exact 85-bit zero-prefix verification for `witnessBlock21_85` at round 21 (zero `bv_decide`). -/
theorem constructive_prefix85_round21 : ∃ m : Vector (BitVec 8) 55, HasZeroPrefix 85 5 m := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlock21_85) = witnessBlock21_85 :=
    Preimage17.pad55_unpad55 witnessBlock21_85 (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlock21_85, ?_⟩
  unfold HasZeroPrefix powDigest SwanBlockModel.digest
  rw [hpad]
  have hst : Schedule.scheduledState (5 : Fin 49).val witnessBlock21_85 roundConstant initial =
      ⟨0x40c8e8c7, 0x25479326, 0x3b5a6ebd, 0x445a2291,
       0x81d04bd4, 0xa1009774, 0xe07c2655, 0xa41f32e7⟩ := by
    decide
  rw [hst]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', show (0 : BitVec 85) = 0#85 from rfl, BitVec.getLsbD_zero]
  simp only [hi, decide_true, Bool.true_and,
    SwanBlockModel.powOrder_getLsbD _ (256 - 85 + i) (by omega)]
  exact (by decide : ∀ j : Fin 85, (SwanBlockModel.feedForward initial
      ⟨0x40c8e8c7, 0x25479326, 0x3b5a6ebd, 0x445a2291,
       0x81d04bd4, 0xa1009774, 0xe07c2655, 0xa41f32e7⟩).getLsbD
      (8 * (31 - (256 - 85 + j.val) / 8) + (256 - 85 + j.val) % 8) = false) ⟨i, hi⟩

/-- Round-21 `Step21SliceA4` 80-bit computable `≤ 2048`-candidate solver bridge to `HasZeroPrefix 80 5`. -/
theorem swanSliceA4_round21_solutions80_sound (c : Step20LiftA4.SliceA4) (a4 : Word)
    (hcoeff : c.coeff = roundConstant) (hinit : c.initial = initial)
    (hlow : c.low = 0x80) (hw14 : c.w14 = 0) (hw15 : c.w15 = 440)
    (h18 : (c.after (c.seed 0) 18).e = -initial.h)
    (hmem : a4 ∈ Step21SliceA4.step21Solutions80 c (-initial.g) (-(initial.f.setWidth 16))) :
    HasZeroPrefix 80 5 (Preimage17.unpad55 (c.seed a4)) := by
  have hs := Step21SliceA4.step21Solutions80_sound c (-initial.h) (-initial.g)
    (-(initial.f.setWidth 16)) a4 h18 hmem
  have hb13 : (c.seed a4)[13].setWidth 8 = 0x80 := by
    rw [hs.1, hlow]; exact BitVec.setWidth_append_eq_right
  have hpad : pad55 (Preimage17.unpad55 (c.seed a4)) = c.seed a4 :=
    Preimage17.pad55_unpad55 (c.seed a4) hb13 (hs.2.1.trans hw14) (hs.2.2.1.trans hw15)
  have h80 := Prefix64General.powDigest_prefix80_iff 5 (Preimage17.unpad55 (c.seed a4))
  dsimp only at h80
  rw [h80, hpad]
  have hst := hs.2.2.2
  rw [Step20LiftA4.SliceA4.after, hcoeff, hinit] at hst
  refine ⟨?_, ?_, ?_⟩
  · change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 21).h + initial.h = 0
    rw [hst.1, BitVec.add_left_neg]; rfl
  · change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 21).g + initial.g = 0
    rw [hst.2.1, BitVec.add_left_neg]; rfl
  · change ((ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 21).f + initial.f).setWidth 16 = 0
    rw [BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), hst.2.2, BitVec.add_left_neg]; rfl

/-- Exact `LEFT × RIGHT` MITM + `a4Roots` 64-bit characterization at round 21 inside `Step21MitmSeparable`. -/
theorem swanMitm_round21_prefix64_iff (b : Step21MitmSeparable.BaseSlice)
    (L : Step21MitmSeparable.LeftVars) (R : Step21MitmSeparable.RightVars) (w16 a4 : Word)
    (hcoeff : b.coeff = roundConstant) (hinit : b.initial = initial)
    (hlow : b.low = 0x80) (hw14 : b.w14 = 0) (hw15 : b.w15 = 440)
    (hw16 : Step21MitmSeparable.leftWord16 b L = w16)
    (hmitm : Step21MitmSeparable.leftTerm17 b L = Step21MitmSeparable.rightNeed17 b R w16 (-initial.h)) :
    HasZeroPrefix 64 5 (Preimage17.unpad55 ((b.toSliceA4 L R).seed a4)) ↔
      a4 ∈ (b.toSliceA4 L R).a4Roots (-initial.g) := by
  let c := b.toSliceA4 L R
  have hb := Step20LiftA4.seed_boundary c a4
  have hb13 : (c.seed a4)[13].setWidth 8 = 0x80 := by
    rw [hb.1, show c.low = 0x80 from hlow]; exact BitVec.setWidth_append_eq_right
  have hpad : pad55 (Preimage17.unpad55 (c.seed a4)) = c.seed a4 :=
    Preimage17.pad55_unpad55 (c.seed a4) hb13 (hb.2.1.trans hw14) (hb.2.2.trans hw15)
  have h64 := Prefix64General.powDigest_prefix64_iff 5 (Preimage17.unpad55 (c.seed a4))
  dsimp only at h64
  have hmitmIff := Step21MitmSeparable.step21_hg_mitm_a4_iff b L R w16 (-initial.h) hw16 hmitm (-initial.g) a4
  dsimp only at hmitmIff
  rw [Step20LiftA4.SliceA4.after, show c.coeff = roundConstant from hcoeff,
    show c.initial = initial from hinit] at hmitmIff
  rw [h64, hpad, ← hmitmIff]
  constructor
  · rintro ⟨hh, hg⟩
    refine ⟨?_, ?_⟩
    · change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 18).e + initial.h = 0 at hh
      change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 18).e = -initial.h
      have := congrArg (· - initial.h) hh
      simpa [BitVec.add_sub_cancel, BitVec.zero_sub] using this
    · change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 19).e + initial.g = 0 at hg
      change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 19).e = -initial.g
      have := congrArg (· - initial.g) hg
      simpa [BitVec.add_sub_cancel, BitVec.zero_sub] using this
  · rintro ⟨hh, hg⟩
    refine ⟨?_, ?_⟩
    · change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 21).h + initial.h = 0
      rw [hh, BitVec.add_left_neg]; rfl
    · change (ReferenceRoundState.state (ReferenceSchedule.word (c.seed a4)) roundConstant initial 21).g + initial.g = 0
      rw [hg, BitVec.add_left_neg]; rfl

/-- At round 64, an 80-bit zero prefix depends only on the terminal window `W[47..62]`
    (dropping `W[63]`) and bijectively determines `pad55 m` via `Step64BackwardWindow.rewindWin 47`. -/
theorem round64_prefix80_iff_terminal_window (m : Vector (BitVec 8) 55) :
    HasZeroPrefix 80 48 m ↔
      (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 63).g = -initial.h ∧
      (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 63).f = -initial.g ∧
      (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 63).e.setWidth 16 =
        -(initial.f.setWidth 16) ∧
      Step64BackwardWindow.rewindWin 47 (Step64BackwardWindow.scheduleSlice (pad55 m) 47) = pad55 m := by
  have h80 := Prefix64General.powDigest_prefix80_iff 48 m
  have htw := Step64BackwardWindow.round64_tail80_iff_terminal_window (pad55 m) roundConstant initial
    (-initial.h) (-initial.g) (-(initial.f.setWidth 16))
  dsimp only [Step64BackwardWindow.scheduleSlice] at h80 htw ⊢
  rw [h80, ← htw]
  constructor
  · rintro ⟨hh, hg, hf⟩
    refine ⟨?_, ?_, ?_⟩
    · change (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 61).e + initial.h = 0 at hh
      change (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 61).e = -initial.h
      have := congrArg (· - initial.h) hh
      simpa [BitVec.add_sub_cancel, BitVec.zero_sub] using this
    · change (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 62).e + initial.g = 0 at hg
      change (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 62).e = -initial.g
      have := congrArg (· - initial.g) hg
      simpa [BitVec.add_sub_cancel, BitVec.zero_sub] using this
    · change ((ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 63).e + initial.f).setWidth 16 = 0 at hf
      change (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 63).e.setWidth 16 =
        -(initial.f.setWidth 16)
      rw [BitVec.setWidth_add _ _ (by decide : 16 ≤ 32)] at hf
      have := congrArg (· - initial.f.setWidth 16) hf
      simpa [BitVec.add_sub_cancel, BitVec.zero_sub] using this
  · rintro ⟨hh, hg, hf⟩
    refine ⟨?_, ?_, ?_⟩
    · change (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 64).h + initial.h = 0
      rw [hh, BitVec.add_left_neg]; rfl
    · change (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 64).g + initial.g = 0
      rw [hg, BitVec.add_left_neg]; rfl
    · change ((ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 64).f + initial.f).setWidth 16 = 0
      rw [BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), hf, BitVec.add_left_neg]; rfl

/-- Exact 64-round full-diffusion threshold: every message word `W[0..15]` enters every schedule
    word `W[i]` for `26 ≤ i < 64`, while `W[25]` is still independent of `W[13]`. -/
theorem round64_full_diffusion_threshold :
    (∀ j : Fin 16, ∀ i : Fin 64, 26 ≤ i.val → Step64DiffusionCone.dependsOn j.val i.val = true) ∧
    (∃ j : Fin 16, Step64DiffusionCone.dependsOn j.val 25 = false) :=
  ⟨Step64DiffusionCone.full_diffusion_holds, Step64DiffusionCone.full_diffusion_minimal⟩

/-! ### Two-pass Double-SHA-256 (`SHA256_R2(SHA256_R1(m))`) bridge & constructive witnesses -/

/-- Two-pass (`SHA256_R2(SHA256_R1(m))`) digest in Swan's PoW display order:
    inner `R1`-round compression of 55-byte padded `m` (with feed-forward) fed into
    the 32-byte outer sparse block (`W[8] = 0x80000000, W[9..14] = 0, W[15] = 256`) for `R2` rounds. -/
def doublePowDigest (R1 R2 : Nat) (m : Vector (BitVec 8) 55) : BitVec 256 :=
  SwanBlockModel.powOrder (SwanBlockModel.feedForward initial
    (Step64MeetSplit.twoPassState R1 R2 roundConstant initial (pad55 m) 0x80000000 256))

/-- The first `bits` bits of the two-pass digest `doublePowDigest R1 R2 m` are zero. -/
def HasDoubleZeroPrefix (bits R1 R2 : Nat) (m : Vector (BitVec 8) 55) : Prop :=
  (doublePowDigest R1 R2 m).extractLsb' (256 - bits) bits = 0

private theorem append_eq_zero_iff' {u v : Nat} (x : BitVec u) (y : BitVec v) :
    x ++ y = 0 ↔ x = 0 ∧ y = 0 := by
  simp [BitVec.toNat_eq]

private theorem extractLow_append_word' {v : Nat} (x : BitVec v) (y : Word) (k : Nat) :
    (x ++ y).extractLsb' 0 (k + 32) = x.extractLsb' 0 k ++ y := by
  rw [← BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := x ++ y)
    (start₂ := 32) (start₁ := 0) (len₂ := k) (len₁ := 32) (by decide)]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 32 ≤ 32), BitVec.extractLsb'_append_eq_right]

private theorem double_prefix_bytes_iff (R1 R2 bytes : Nat) (hbytes : bytes ≤ 32)
    (m : Vector (BitVec 8) 55) :
    HasDoubleZeroPrefix (8 * bytes) R1 R2 m ↔
      (SwanBlockModel.feedForward initial
        (Step64MeetSplit.twoPassState R1 R2 roundConstant initial (pad55 m) 0x80000000 256)).extractLsb' 0 (8 * bytes) = 0 :=
  SwanBlockModel.powOrder_prefix_bytes_zero_iff _ bytes hbytes

theorem doublePowDigest_prefix64_iff (R1 R2 : Nat) (m : Vector (BitVec 8) 55) :
    let s := Step64MeetSplit.twoPassState R1 R2 roundConstant initial (pad55 m) 0x80000000 256
    HasDoubleZeroPrefix 64 R1 R2 m ↔
      s.h + initial.h = 0 ∧ s.g + initial.g = 0 := by
  rw [double_prefix_bytes_iff R1 R2 8 (by decide)]
  dsimp only [SwanBlockModel.feedForward]
  rw [extractLow_append_word' _ _ 32, BitVec.extractLsb'_append_eq_right,
    append_eq_zero_iff', and_comm]

theorem doublePowDigest_prefix80_iff (R1 R2 : Nat) (m : Vector (BitVec 8) 55) :
    let s := Step64MeetSplit.twoPassState R1 R2 roundConstant initial (pad55 m) 0x80000000 256
    HasDoubleZeroPrefix 80 R1 R2 m ↔
      s.h + initial.h = 0 ∧ s.g + initial.g = 0 ∧ (s.f + initial.f).setWidth 16 = 0 := by
  rw [double_prefix_bytes_iff R1 R2 10 (by decide)]
  dsimp only [SwanBlockModel.feedForward]
  rw [extractLow_append_word' _ _ 48, extractLow_append_word' _ _ 16,
    show ∀ (x : BitVec 160) (y : Word), (x ++ y).extractLsb' 0 16 = y.setWidth 16 from
      fun x y => by
        rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 16 ≤ 32)]
        rfl]
  rw [append_eq_zero_iff', append_eq_zero_iff']
  simp only [and_comm, and_assoc]

theorem doublePowDigest_prefix96_iff (R1 R2 : Nat) (m : Vector (BitVec 8) 55) :
    let s := Step64MeetSplit.twoPassState R1 R2 roundConstant initial (pad55 m) 0x80000000 256
    HasDoubleZeroPrefix 96 R1 R2 m ↔
      s.h + initial.h = 0 ∧ s.g + initial.g = 0 ∧ s.f + initial.f = 0 := by
  rw [double_prefix_bytes_iff R1 R2 12 (by decide)]
  dsimp only [SwanBlockModel.feedForward]
  rw [extractLow_append_word' _ _ 64, extractLow_append_word' _ _ 32,
    BitVec.extractLsb'_append_eq_right, append_eq_zero_iff', append_eq_zero_iff']
  simp only [and_comm, and_assoc]

/-- Any 8-word outer input `u` is achieved as the exact 17-round inner digest of some 55-byte
    message `m` (in O(1), zero `bv_decide`). -/
theorem inner17_reaches_outer_input (u : Vector Word 8) :
    ∃ m : Vector (BitVec 8) 55,
      Step64MeetSplit.stateToVec8
        (translateState (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 17) initial) = u := by
  let target : State :=
    ⟨u[0] - initial.a, u[1] - initial.b, u[2] - initial.c, u[3] - initial.d,
     u[4] - initial.e, u[5] - initial.f, u[6] - initial.g, u[7] - initial.h⟩
  obtain ⟨m, hm⟩ := round17_full_state_reachable target
  refine ⟨m, ?_⟩
  rw [hm]
  simp only [Step64MeetSplit.stateToVec8, translateState, target, BitVec.sub_add_cancel]
  exact Vector.ext fun i hi => by
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

/-- Exact two-pass bijection at outer round 16: for ANY inner round count `R1` (including `R1 = 64`),
    hitting `target16` at outer round 16 is equivalent to the inner digest equaling `sparseDecode16`. -/
theorem double_sha256_outer16_iff (R1 : Nat) (m : Vector (BitVec 8) 55) (target16 : State) :
    Step64MeetSplit.twoPassState R1 16 roundConstant initial (pad55 m) 0x80000000 256 = target16 ↔
      Step64MeetSplit.stateToVec8
        (translateState (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial R1) initial) =
        Step64MeetSplit.sparseDecode16 roundConstant initial 0x80000000 256 target16 :=
  Step64MeetSplit.twoPass_step16_eq_iff_decode16 R1 roundConstant initial target16 (pad55 m) 0x80000000 256

/-- Constructive O(1) 96-bit (hence ≥ 80-bit) zero prefix for two-pass Double-SHA-256 at
    `(inner = 17, outer = 17)` rounds (pure algebra, zero search, zero `bv_decide`). -/
theorem constructive_double_prefix96_17_17 :
    ∃ m : Vector (BitVec 8) 55, HasDoubleZeroPrefix 96 17 17 m := by
  let target16 : State := ⟨0, 0, 0, 0, -initial.f, -initial.g, -initial.h, 0⟩
  let u := Step64MeetSplit.sparseDecode16 roundConstant initial 0x80000000 256 target16
  obtain ⟨m, hm⟩ := inner17_reaches_outer_input u
  refine ⟨m, ?_⟩
  have h16 : ReferenceRoundState.state (ReferenceSchedule.word (Step64MeetSplit.sparseSeed u 0x80000000 256))
      roundConstant initial 16 = target16 :=
    Step64MeetSplit.sparseEncode16_decode16 roundConstant initial 0x80000000 256 target16
  have h96 := doublePowDigest_prefix96_iff 17 17 m
  dsimp only at h96
  rw [h96]
  unfold Step64MeetSplit.twoPassState
  dsimp only
  rw [hm, ReferenceRoundState.state, h16]
  simp only [ReferenceRoundState.step, target16, BitVec.add_left_neg]
  exact ⟨rfl, rfl, rfl⟩

/-- Verified 8-word outer sparse-block input achieving a 96-bit zero prefix (`h = g = f = 0`)
    at outer round 18 (`W[8] = 0x80000000, W[9..14] = 0, W[15] = 256`). -/
def outerWitness18_96 : Vector Word 8 :=
  #v[0xe07e0905, 0xb7800c24, 0xad7b2974, 0x10216b1d, 0x15307591, 0x1076636c, 0xa902da00, 0x99bbac05]

/-- Constructive 96-bit (hence ≥ 80-bit) zero prefix for two-pass Double-SHA-256 at
    `(inner = 17, outer = 18)` rounds (zero `bv_decide`). -/
theorem constructive_double_prefix96_17_18 :
    ∃ m : Vector (BitVec 8) 55, HasDoubleZeroPrefix 96 17 18 m := by
  obtain ⟨m, hm⟩ := inner17_reaches_outer_input outerWitness18_96
  refine ⟨m, ?_⟩
  have h96 := doublePowDigest_prefix96_iff 17 18 m
  dsimp only at h96
  rw [h96]
  unfold Step64MeetSplit.twoPassState
  dsimp only
  rw [hm, ← ReferenceRoundState.scheduledState_eq_state_add 2]
  decide

/-- Constructive 80-bit zero prefix for two-pass Double-SHA-256 at `(inner = 17, outer = 18)` rounds. -/
theorem constructive_double_prefix80_17_18 :
    ∃ m : Vector (BitVec 8) 55, HasDoubleZeroPrefix 80 17 18 m := by
  obtain ⟨m, hm⟩ := inner17_reaches_outer_input outerWitness18_96
  refine ⟨m, ?_⟩
  have h80 := doublePowDigest_prefix80_iff 17 18 m
  dsimp only at h80
  rw [h80]
  unfold Step64MeetSplit.twoPassState
  dsimp only
  rw [hm, ← ReferenceRoundState.scheduledState_eq_state_add 2]
  decide

/-- Verified 8-word outer sparse-block input achieving a 64-bit zero prefix (`h = g = 0`)
    at outer round 19 (`W[8] = 0x80000000, W[9..14] = 0, W[15] = 256`). -/
def outerWitness19_64 : Vector Word 8 :=
  #v[0xbaf97e0c, 0x078b305f, 0xaaab9d65, 0xe4c24d15, 0xb144957f, 0x3971275a, 0x9050b7ff, 0xcc7c5c47]

/-- Constructive 64-bit zero prefix for two-pass Double-SHA-256 at `(inner = 17, outer = 19)` rounds
    (zero `bv_decide`). -/
theorem constructive_double_prefix64_17_19 :
    ∃ m : Vector (BitVec 8) 55, HasDoubleZeroPrefix 64 17 19 m := by
  obtain ⟨m, hm⟩ := inner17_reaches_outer_input outerWitness19_64
  refine ⟨m, ?_⟩
  have h64 := doublePowDigest_prefix64_iff 17 19 m
  dsimp only at h64
  rw [h64]
  unfold Step64MeetSplit.twoPassState
  dsimp only
  rw [hm, ← ReferenceRoundState.scheduledState_eq_state_add 3]
  decide

/-- Exact outer sparse-block full-diffusion threshold: all 8 outer digest words `W[0..7]`
    enter every outer schedule word `W[i]` for `22 ≤ i < 64`, while `W[21]` is still
    independent of `W[7]` (4 rounds earlier than the 16-word full-block threshold `26`). -/
theorem double_sha256_outer_full_diffusion_threshold :
    (∀ j : Fin 8, ∀ i : Fin 64, 22 ≤ i.val → Step64DiffusionCone.dependsOn j.val i.val = true) ∧
    (∃ j : Fin 8, Step64DiffusionCone.dependsOn j.val 21 = false) :=
  ⟨StepSparseOuter.sparse_full_diffusion_holds, StepSparseOuter.sparse_full_diffusion_minimal⟩

/-! ### Milestone 5 (streamed): Full 256-bit Round-18 preimage, Double (18,18)/(18,19), Splice-and-Cut & Two-Pass Chain -/

/-- Explicit 55-byte padded block whose full 256-bit 18-round SHA-256 digest is identically zero
    (`0x00000000...00000000`, all 256 bits zero!). -/
def witnessBlock18_fullZero : Vector Word 16 :=
  #v[0x03f777b3, 0x791a7c26, 0x226497f1, 0xc4ae8d81, 0xe9fc5af0, 0x85f74411, 0x46a57119, 0xc327b078,
     0x00d56e20, 0x605e58fe, 0xa945792b, 0x3e84cef0, 0xabf447e7, 0x00000080, 0x00000000, 0x000001b8]

/-- Constructive full 256-bit all-zero preimage at round 18 (valid 55-byte padded message; zero `bv_decide`). -/
theorem constructive_full_zero_preimage_round18 :
    ∃ m : Vector (BitVec 8) 55, SwanBlockModel.digest 2 m = 0 := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlock18_fullZero) = witnessBlock18_fullZero :=
    Preimage17.pad55_unpad55 witnessBlock18_fullZero (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlock18_fullZero, ?_⟩
  unfold SwanBlockModel.digest
  rw [hpad]
  decide

/-- Explicit 55-byte padded block achieving a 96-bit (hence ≥ 80-bit) zero prefix on
    two-pass Double-SHA-256 at `(inner = 18, outer = 18)` rounds. -/
def witnessBlockDouble_18_18_96 : Vector Word 16 :=
  #v[0x03f777b4, 0x7449a4f1, 0x6c1da1bb, 0xb8e1be90, 0x37695adf, 0xdebb1aef, 0x469195b2, 0xb49cbfe2,
     0x9506e18f, 0x3bed07aa, 0xcac60f86, 0xbb4c2ba1, 0x922d87ed, 0x00000080, 0x00000000, 0x000001b8]

/-- Constructive 96-bit (hence ≥ 80-bit) zero prefix for two-pass Double-SHA-256 at
    `(inner = 18, outer = 18)` rounds (both passes at 18 rounds; zero `bv_decide`). -/
theorem constructive_double_prefix96_18_18 :
    ∃ m : Vector (BitVec 8) 55, HasDoubleZeroPrefix 96 18 18 m := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlockDouble_18_18_96) = witnessBlockDouble_18_18_96 :=
    Preimage17.pad55_unpad55 witnessBlockDouble_18_18_96 (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlockDouble_18_18_96, ?_⟩
  have h96 := doublePowDigest_prefix96_iff 18 18 (Preimage17.unpad55 witnessBlockDouble_18_18_96)
  dsimp only at h96
  rw [h96]
  unfold Step64MeetSplit.twoPassState
  dsimp only
  rw [hpad, ← ReferenceRoundState.scheduledState_eq_state_add 2 witnessBlockDouble_18_18_96]
  have hinner : Step64MeetSplit.stateToVec8
      (translateState (Schedule.scheduledState 2 witnessBlockDouble_18_18_96 roundConstant initial) initial) =
      outerWitness18_96 := by
    decide
  rw [hinner, ← ReferenceRoundState.scheduledState_eq_state_add 2]
  decide

/-- Explicit 55-byte padded block achieving a 64-bit zero prefix on
    two-pass Double-SHA-256 at `(inner = 18, outer = 19)` rounds. -/
def witnessBlockDouble_18_19_64 : Vector Word 16 :=
  #v[0x03f777b5, 0x00000b32, 0xae575d8c, 0xbc1f13a0, 0x132844ef, 0x5b7bbcd1, 0xb28df7fe, 0x749b9a15,
     0xa15bf295, 0x6439e3d3, 0xdce995ae, 0xafbf76f3, 0xcec03683, 0x00000080, 0x00000000, 0x000001b8]

/-- Constructive 64-bit zero prefix for two-pass Double-SHA-256 at `(inner = 18, outer = 19)` rounds
    (zero `bv_decide`). -/
theorem constructive_double_prefix64_18_19 :
    ∃ m : Vector (BitVec 8) 55, HasDoubleZeroPrefix 64 18 19 m := by
  have hpad : pad55 (Preimage17.unpad55 witnessBlockDouble_18_19_64) = witnessBlockDouble_18_19_64 :=
    Preimage17.pad55_unpad55 witnessBlockDouble_18_19_64 (by decide) (by decide) (by decide)
  refine ⟨Preimage17.unpad55 witnessBlockDouble_18_19_64, ?_⟩
  have h64 := doublePowDigest_prefix64_iff 18 19 (Preimage17.unpad55 witnessBlockDouble_18_19_64)
  dsimp only at h64
  rw [h64]
  unfold Step64MeetSplit.twoPassState
  dsimp only
  rw [hpad, ← ReferenceRoundState.scheduledState_eq_state_add 2 witnessBlockDouble_18_19_64]
  have hinner : Step64MeetSplit.stateToVec8
      (translateState (Schedule.scheduledState 2 witnessBlockDouble_18_19_64 roundConstant initial) initial) =
      outerWitness19_64 := by
    decide
  rw [hinner, ← ReferenceRoundState.scheduledState_eq_state_add 3]
  decide

/-- Full 64-round fixed-IV Splice-and-Cut characterization at arbitrary middle start `m` and
    match point `p` (`m ≤ p ≤ 64`) via `StepSpliceCut` (zero `bv_decide`). -/
theorem round64_fixedIV_spliceCut_iff (m : Vector (BitVec 8) 55) (targetDiff : State)
    (mid p : Nat) (hmp : mid ≤ p) (hp : p ≤ 64) :
    translateState (ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial 64) initial =
      targetDiff ↔
      ∃ sMid : State,
        ReferenceRoundState.rewind (ReferenceSchedule.word (pad55 m)) roundConstant 0 mid sMid = initial ∧
        StepSpliceCut.forwardTo (ReferenceSchedule.word (pad55 m)) roundConstant mid p sMid =
          ReferenceRoundState.rewind (ReferenceSchedule.word (pad55 m)) roundConstant p (64 - p)
            (StepSpliceCut.removeOffset targetDiff initial) :=
  StepSpliceCut.fixedInitial_spliceCut_iff (ReferenceSchedule.word (pad55 m)) roundConstant initial targetDiff
    64 mid p hmp hp

/-- Continuous two-pass Double-SHA-256 `(R1 + 16)` bijection: `outerBridge16` maps the `R1`-round
    inner state bijectively to the 16-round outer state with zero entropy loss (zero `bv_decide`). -/
theorem double_sha256_continuous_bridge16_bijective :
    (∀ s : State,
      StepSparseMitm.outerBridge16Inv roundConstant initial 0x80000000 256
        (StepSparseMitm.outerBridge16 roundConstant initial 0x80000000 256 s) = s) ∧
    (∀ s : State,
      StepSparseMitm.outerBridge16 roundConstant initial 0x80000000 256
        (StepSparseMitm.outerBridge16Inv roundConstant initial 0x80000000 256 s) = s) :=
  ⟨StepSparseMitm.outerBridge16Inv_bridge roundConstant initial 0x80000000 256,
   StepSparseMitm.outerBridge16_inv roundConstant initial 0x80000000 256⟩

/-! ### Milestone 8: Certified Round-19 Full 256-Bit All-Zero Compression Preimage -/

/-- Explicit 16-word compression block discovered via `Step21FullSeparable` + `Step21LinearElim`
    whose full 256-bit 19-round SHA-256 compression output (`state + initial`) is identically zero
    (`0x00000000...00000000`, all 256 bits zero!). -/
def witnessBlock19_fullZero : Vector Word 16 :=
  #v[0x06688e5e, 0x067fe4ce, 0x0f225db5, 0xfa6fc880, 0x0981bc3c, 0x96e0216b, 0x332b0450, 0xaa1d7683,
     0xa11a2aec, 0xaee40112, 0xef5ccaa9, 0x4de8aa6f, 0x1355ba53, 0xc8deb118, 0xd18d0fc2, 0x6988ac1c]

/-- Constructive full 256-bit all-zero compression preimage at round 19 (all eight feed-forward
    words identically zero; pure `BitVec` kernel evaluation, zero `bv_decide`). -/
theorem constructive_full_zero_compression_round19 :
    ∃ b : Vector Word 16,
      translateState (ReferenceRoundState.state (ReferenceSchedule.word b) roundConstant initial 19) initial =
        ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨witnessBlock19_fullZero, ?_⟩
  rw [← ReferenceRoundState.scheduledState_eq_state_add 3 witnessBlock19_fullZero roundConstant initial]
  decide

/-- Genuine 119-byte 2-block FIPS-180-4 MD-padded 19-round SHA-256 full 256-bit all-zero preimage
    (discovered in 45 ms with zero RAM via the 3-stage complement-kill triangular fold in
    `solvers/round19_triangular/r19_2block_md_solver.c`). -/
def witnessTwoBlock19_block1 : Vector Word 16 :=
  #v[0xef97a428, 0xa0e187c0, 0x74c9e3b7, 0x06c8aaf8, 0x5529c54e, 0x93d0836c, 0x9f5dfc88, 0x5c7c2a15,
     0x6df84e16, 0x5012c33e, 0xe99887a7, 0xe192371f, 0x34203a60, 0x93a20a2a, 0xe7edaf07, 0x6e689807]

def witnessTwoBlock19_block2 : Vector Word 16 :=
  #v[0x06e63d09, 0x04ccb5d3, 0x6f45d84f, 0xf136831f, 0x24234492, 0xc48ea390, 0x493334c1, 0x6338e11c,
     0xaee60cfc, 0x55a3d189, 0xcc4ff2a0, 0x73dc0584, 0x5a343f5d, 0xea82a180, 0x00000000, 0x000003b8]

/-- Constructive 2-block Fixed-IV FIPS-180-4 MD-padded (119-byte, `0x80 || 0 || 952`) full 256-bit
    all-zero SHA-256 preimage at round 19 (standard `initial`, exact Davies–Meyer feed-forward across
    both blocks; pure `BitVec` kernel evaluation, zero `bv_decide`). -/
theorem constructive_twoBlock_md119_full_zero_round19 :
    ∃ b1 b2 : Vector Word 16,
      b2[13].setWidth 8 = 0x80#8 ∧ b2[14] = 0#32 ∧ b2[15] = 952#32 ∧
      let iv1 := translateState (ReferenceRoundState.state (ReferenceSchedule.word b1) roundConstant initial 19) initial
      translateState (ReferenceRoundState.state (ReferenceSchedule.word b2) roundConstant iv1 19) iv1 =
        ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨witnessTwoBlock19_block1, witnessTwoBlock19_block2, by decide, by decide, by decide, ?_⟩
  dsimp only
  rw [← ReferenceRoundState.scheduledState_eq_state_add 3 witnessTwoBlock19_block1 roundConstant initial,
      ← ReferenceRoundState.scheduledState_eq_state_add 3 witnessTwoBlock19_block2 roundConstant]
  decide

/-! ### Milestone 9: Certified Round-20 Full 256-Bit All-Zero Compression Preimage -/

/-- Explicit 16-word compression block discovered in 175.22 s on 20 cores (1 GB RAM) via our
    Round-20 3/4 Complement-Kill Fold (`solvers/round20_21_compkill/find_r20_full_zero.c`) whose
    full 256-bit 20-round SHA-256 compression output (`state + initial`) is identically zero
    (`0x00000000...00000000`, all 256 bits zero!). -/
def witnessBlock20_fullZero : Vector Word 16 :=
  #v[0xd3109af8, 0x33b55857, 0x0e7303d9, 0x32ae0cef, 0x2044be03, 0x185ee3cb, 0xe6cf698d, 0x3aacd8a5,
     0xf546d5c3, 0xf0eb6952, 0xd3da0702, 0x16687850, 0x0e517f7f, 0x33a6afb5, 0x7af24660, 0x846eb42c]

/-- Constructive full 256-bit all-zero compression preimage at round 20 (standard `initial`, all
    eight feed-forward words identically zero; pure `BitVec` kernel evaluation, zero `bv_decide`). -/
theorem constructive_full_zero_compression_round20 :
    ∃ b : Vector Word 16,
      translateState (ReferenceRoundState.state (ReferenceSchedule.word b) roundConstant initial 20) initial =
        ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨witnessBlock20_fullZero, ?_⟩
  rw [← ReferenceRoundState.scheduledState_eq_state_add 4 witnessBlock20_fullZero roundConstant initial]
  decide

end WordRecurrences.PrefixBridge
