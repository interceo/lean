import SwanPaddingAgreement
import Q0Parity
import Meet21
import Trajectory21Complete

namespace WordRecurrences.PrefixCorrelations

open SwanBlockModel

abbrev Message := Vector (BitVec 8) 55

def Padded55 (seed : Vector Word 16) : Prop :=
  seed[13].setWidth 8 = 0x80 ∧ seed[14] = 0 ∧ seed[15] = 440

def unpad55 (seed : Vector Word 16) : Message :=
  Vector.ofFn fun i => blockByte seed ⟨i.val, by omega⟩

private def q0Lo (lo : BitVec 15) (y : BitVec 16) : Word :=
  let l := lo.setWidth 32
  l ||| Schedule21.lowParity15 l (y.setWidth 32)

private def q0Residual (l : Word) (y : BitVec 16) : Word :=
  ((l + y.setWidth 32) ^^^ smallSigma0 l) &&& 0xffff

private def q0HighBit (x : Word) : Bool :=
  let u := x &&& 0xffff0000
  (smallSigma0 u ^^^ u).getLsbD 16

private def q0Low16Word (y : BitVec 16) (p : BitVec 15 × Bool) : Word :=
  let l := q0Lo p.1 y
  let r := q0Residual l y
  l ||| q0High (r ||| ((BitVec.ofBool p.2).setWidth 32 <<< 16))

private theorem q0Low16Word_spec (y : BitVec 16) (p : BitVec 15 × Bool) :
    (sigma0Difference (q0Low16Word y p)).setWidth 16 = y := by
  simp only [q0Low16Word, q0Residual, q0Lo, Schedule21.lowParity15, q0High,
    sigma0Difference, smallSigma0]
  bv_decide

def q0Low16_encode (y : BitVec 16) (p : BitVec 15 × Bool) :
    {x : Word // (sigma0Difference x).setWidth 16 = y} :=
  ⟨q0Low16Word y p, q0Low16Word_spec y p⟩

def q0Low16_decode (y : BitVec 16)
    (x : {x : Word // (sigma0Difference x).setWidth 16 = y}) : BitVec 15 × Bool :=
  (x.val.setWidth 15, q0HighBit x.val)

theorem q0Low16_encode_decode (y : BitVec 16)
    (x : {x : Word // (sigma0Difference x).setWidth 16 = y}) :
    q0Low16_encode y (q0Low16_decode y x) = x := by
  apply Subtype.ext
  have h := x.property
  simp only [q0Low16_encode, q0Low16_decode, q0Low16Word, q0Lo, q0Residual,
    q0HighBit, Schedule21.lowParity15, q0High, sigma0Difference, smallSigma0] at *
  bv_decide

theorem q0Low16_decode_encode (y : BitVec 16) (p : BitVec 15 × Bool) :
    q0Low16_decode y (q0Low16_encode y p) = p := by
  apply Prod.ext
  all_goals simp only [q0Low16_decode, q0Low16_encode, q0Low16Word, q0Lo,
    q0Residual, q0HighBit, Schedule21.lowParity15, q0High, smallSigma0]
  all_goals bv_decide

theorem sigma0Difference_low16_surjective (y : BitVec 16) :
    ∃ x : Word, (sigma0Difference x).setWidth 16 = y :=
  ⟨(q0Low16_encode y (0, false)).val, (q0Low16_encode y (0, false)).property⟩

private def seedInputs (seed : Vector Word 16) : List (Word × Word) :=
  List.ofFn fun i : Fin 16 => (roundConstant i.val, seed[i.val])

private def earlyOfSteps (steps : List (Word × Word)) : Vector Word 5 :=
  Vector.ofFn fun i => (steps.getD i.val (0, 0)).2

private def earlySteps (early : Vector Word 5) : List (Word × Word) :=
  List.ofFn fun i : Fin 5 => (roundConstant i.val, early[i.val])

private def decodeSteps16 (s : State) (early : Vector Word 5) (hi : BitVec 24) :
    List (Word × Word) :=
  earlySteps early ++
    (observedSteps initial (make16Inputs roundConstant initial s (hi ++ 0x80#8) 0 440)).drop 5

private def decodeInputs16 (s : State) (early : Vector Word 5) (hi : BitVec 24) :
    List (Word × Word) :=
  impliedInputs (historyOf initial) (decodeSteps16 s early hi)

private def inputsSeed (inputs : List (Word × Word)) : Vector Word 16 :=
  Vector.ofFn fun i => (inputs.getD i.val (0, 0)).2

abbrev Param16 := State × Vector Word 5 × BitVec 24

def param16_encode (m : Message) : Param16 :=
  let seed := pad55 m
  let inputs := seedInputs seed
  (run initial inputs, earlyOfSteps (observedSteps initial inputs), seed[13].extractLsb' 8 24)

def param16_decode (x : Param16) : Message :=
  unpad55 (inputsSeed (decodeInputs16 x.1 x.2.1 x.2.2))

theorem unpad55_pad55 (m : Message) : unpad55 (pad55 m) = m := by
  apply Vector.ext
  exact fun i hi => by simp [unpad55, pad55_byte_eq_nist]

private theorem pack_extract (w : Word) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  bv_decide

private theorem blockByte_at (seed : Vector Word 16) (i j : Nat) (hi : i < 16) (hj : j < 4) :
    blockByte seed ⟨4*i+j, by omega⟩ = seed[i].extractLsb' (8*(3-j)) 8 := by
  simp only [blockByte, show (4*i+j)/4 = i by omega, show (4*i+j)%4 = j by omega]

theorem pad55_unpad55 (seed : Vector Word 16) (h : Padded55 seed) :
    pad55 (unpad55 seed) = seed := by
  apply Vector.ext
  intro i hi
  by_cases hlt : i < 13
  · simpa (disch := omega) only [pad55, Vector.getElem_ofFn, Vector.getElem_append_left,
      unpad55, show blockByte seed ⟨4*i, by omega⟩ = seed[i].extractLsb' 24 8 by
        simpa only [Nat.add_zero] using blockByte_at seed i 0 hi (by omega),
      blockByte_at] using pack_extract seed[i]
  · have cases : i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases cases with rfl | rfl | rfl
    · simp (disch := decide) only [pad55, Vector.getElem_ofFn, unpad55,
        Vector.getElem_append_left, Vector.getElem_append_right]
      change seed[13].extractLsb' 24 8 ++ seed[13].extractLsb' 16 8 ++
        seed[13].extractLsb' 8 8 ++ 0x80#8 = seed[13]
      simpa only [show seed[13].extractLsb' 0 8 = 0x80#8 from h.1] using pack_extract seed[13]
    · simp (disch := decide) only [pad55, Vector.getElem_ofFn, Vector.getElem_append_right]
      rw [h.2.1]
      simp
    · simp (disch := decide) only [pad55, Vector.getElem_ofFn, Vector.getElem_append_right]
      rw [h.2.2]
      simp

private theorem observeImplied (steps : List (Word × Word)) :
    observedSteps initial (impliedInputs (historyOf initial) steps) = steps := by
  simpa only [stateOf_historyOf] using observedSteps_impliedInputs (historyOf initial) steps

private theorem implyObserved (inputs : List (Word × Word)) :
    impliedInputs (historyOf initial) (observedSteps initial inputs) = inputs := by
  simpa only [stateOf_historyOf] using impliedInputs_observedSteps (historyOf initial) inputs

private def tail16 (s : State) (a6 a7 a8 : Word) : List (Word × Word) :=
  [(roundConstant 5, a6), (roundConstant 6, a7), (roundConstant 7, a8)] ++
    suffix ⟨roundConstant 15, roundConstant 14, roundConstant 13, roundConstant 12,
      roundConstant 11, roundConstant 10, roundConstant 9, roundConstant 8⟩ (historyOf s)

private theorem basis16_shape (s : State) (hi : BitVec 24) :
    ∃ a6 a7 a8 : Word,
      observedSteps initial (make16Inputs roundConstant initial s (hi ++ 0x80#8) 0 440) =
        earlySteps (Vector.replicate 5 0) ++ tail16 s a6 a7 a8 := by
  simp only [make16Inputs, observeImplied]
  exact ⟨_, _, _, rfl⟩

private theorem run_tail16 (s : State) (early : Vector Word 5) (a6 a7 a8 : Word) :
    run initial (impliedInputs (historyOf initial) (earlySteps early ++ tail16 s a6 a7 a8)) = s := by
  simpa only [tail16, ← List.append_assoc] using
    run_to_target initial s (earlySteps early ++
      [(roundConstant 5, a6), (roundConstant 6, a7), (roundConstant 7, a8)])
      ⟨roundConstant 15, roundConstant 14, roundConstant 13, roundConstant 12,
        roundConstant 11, roundConstant 10, roundConstant 9, roundConstant 8⟩

set_option maxRecDepth 8192 in
private theorem keepLast16 (s : State) (e f : Vector Word 5) (a6 a7 a8 : Word) :
    (impliedInputs (historyOf initial) (earlySteps e ++ tail16 s a6 a7 a8)).drop 13 =
    (impliedInputs (historyOf initial) (earlySteps f ++ tail16 s a6 a7 a8)).drop 13 := by
  simp only [earlySteps, tail16, List.ofFn_succ, List.ofFn_zero, List.cons_append,
    List.nil_append, suffix, impliedInputs, List.drop_succ_cons, List.drop_zero, push]

private theorem implies_coefficients (h : History) (steps : List (Word × Word)) :
    (impliedInputs h steps).map Prod.fst = steps.map Prod.fst := by
  induction steps generalizing h with
  | nil => rfl
  | cons step steps ih => simp only [impliedInputs, List.map_cons, ih]

private theorem seedInputs_roundtrip (inputs : List (Word × Word))
    (hcoeff : inputs.map Prod.fst = (List.range 16).map roundConstant) :
    seedInputs (inputsSeed inputs) = inputs := by
  have hlen : inputs.length = 16 := by simpa using congrArg List.length hcoeff
  refine List.ext_getElem (by simp [seedInputs, hlen]) ?_
  intro i hi hj
  have hc := congrArg (fun ws : List Word => ws[i]?) hcoeff
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_range (show i < 16 by omega), Option.map_some, Option.some.injEq] at hc
  simp only [seedInputs, List.getElem_ofFn, inputsSeed, Vector.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← hc]

private theorem earlyOfSteps_append (early : Vector Word 5) (tail : List (Word × Word)) :
    earlyOfSteps (earlySteps early ++ tail) = early := by
  apply Vector.ext
  intro i hi
  simp only [earlyOfSteps, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (show i < (earlySteps early).length by
    simpa only [earlySteps, List.length_ofFn] using hi)]
  simp only [earlySteps, List.getElem?_ofFn, hi, dite_eq_left, Option.getD_some]

private theorem pad55_padded (m : Message) : Padded55 (pad55 m) := by
  simp (disch := decide) only [Padded55, pad55, Vector.getElem_ofFn,
    Vector.getElem_append_right, BitVec.setWidth_eq_extractLsb', BitVec.extractLsb'_append_eq_right]
  simp

private theorem decodeSteps16_shape (s : State) (early : Vector Word 5) (hi : BitVec 24) :
    ∃ a6 a7 a8, decodeSteps16 s early hi = earlySteps early ++ tail16 s a6 a7 a8 := by
  obtain ⟨a6, a7, a8, h⟩ := basis16_shape s hi
  exact ⟨a6, a7, a8, by
    simp only [decodeSteps16, h, List.drop_left'
      (l₁ := earlySteps (Vector.replicate 5 0)) (show (earlySteps (Vector.replicate 5 0)).length = 5
        from List.length_ofFn)]⟩

private theorem decodeInputs16_lastWords (s : State) (early : Vector Word 5) (hi : BitVec 24) :
    let inputs := decodeInputs16 s early hi
    inputs[13]?.map Prod.snd = some (hi ++ 0x80#8) ∧
    inputs[14]?.map Prod.snd = some 0 ∧ inputs[15]?.map Prod.snd = some 440 := by
  obtain ⟨a6, a7, a8, h⟩ := basis16_shape s hi
  have hd : (decodeInputs16 s early hi).drop 13 =
      (make16Inputs roundConstant initial s (hi ++ 0x80#8) 0 440).drop 13 := by
    have old := congrArg (fun steps => (impliedInputs (historyOf initial) steps).drop 13) h
    simp only [implyObserved] at old
    rw [decodeInputs16, decodeSteps16, h, List.drop_left'
      (l₁ := earlySteps (Vector.replicate 5 0)) (show (earlySteps (Vector.replicate 5 0)).length = 5
        from List.length_ofFn), old]
    exact keepLast16 s early (Vector.replicate 5 0) a6 a7 a8
  have hh := congrArg (fun xs : List (Word × Word) =>
    (xs[0]?.map Prod.snd, xs[1]?.map Prod.snd, xs[2]?.map Prod.snd)) hd
  simp only [List.getElem?_drop, Nat.reduceAdd, Prod.mk.injEq] at hh
  simpa only [hh.1, hh.2.1, hh.2.2] using
    make16Inputs_lastWords roundConstant initial s (hi ++ 0x80#8) 0 440

private theorem get_inputsSeed (xs : List (Word × Word)) (i : Nat) (hi : i < 16) :
    (inputsSeed xs)[i] = (xs[i]?.map Prod.snd).getD 0 := by
  simp only [inputsSeed, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    ← Option.getD_map Prod.snd ((0, 0) : Word × Word)]

private theorem decodedSeed_words (s : State) (early : Vector Word 5) (hi : BitVec 24) :
    let seed := inputsSeed (decodeInputs16 s early hi)
    seed[13] = hi ++ 0x80#8 ∧ seed[14] = 0 ∧ seed[15] = 440 := by
  have h := decodeInputs16_lastWords s early hi
  simp only [get_inputsSeed, h.1, h.2.1, h.2.2, Option.getD_some, and_self]

private theorem decodedSeed_padded (s : State) (early : Vector Word 5) (hi : BitVec 24) :
    Padded55 (inputsSeed (decodeInputs16 s early hi)) := by
  have h := decodedSeed_words s early hi
  simp only [Padded55, h.1, h.2.1, h.2.2, BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32),
    BitVec.extractLsb'_append_eq_right, and_self]
  decide

theorem param16_encode_decode (x : Param16) : param16_encode (param16_decode x) = x := by
  obtain ⟨s, early, hi⟩ := x
  rw [param16_decode, param16_encode, pad55_unpad55 _ (decodedSeed_padded s early hi)]
  obtain ⟨a6, a7, a8, h⟩ := decodeSteps16_shape s early hi
  have hc : (decodeInputs16 s early hi).map Prod.fst = (List.range 16).map roundConstant := by
    simp only [decodeInputs16, h, implies_coefficients]
    rfl
  rw [seedInputs_roundtrip _ hc, (decodedSeed_words s early hi).1,
    BitVec.extractLsb'_append_eq_left]
  simp only [decodeInputs16, h, run_tail16, observeImplied, earlyOfSteps_append]

private theorem observedCoefficients (s : State) (xs : List (Word × Word)) :
    (observedSteps s xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [observedSteps, List.map_cons, ih]

private theorem seedCoefficients (seed : Vector Word 16) :
    (seedInputs seed).map Prod.fst = (List.range 16).map roundConstant := rfl

private theorem inputsSeed_seedInputs (seed : Vector Word 16) : inputsSeed (seedInputs seed) = seed := by
  apply Vector.ext
  exact fun i hi => by
    simp only [get_inputsSeed, seedInputs, List.getElem?_ofFn, hi, dite_eq_left, Option.map_some,
      Option.getD_some]

private theorem observedHistory (xs : List (Word × Word)) :
    runHistory (historyOf initial) (observedSteps initial xs) = historyOf (run initial xs) := by
  simpa only [implyObserved, historyOf_stateOf, stateOf_historyOf] using
    (congrArg historyOf (run_impliedInputs (historyOf initial) (observedSteps initial xs))).symm

set_option maxRecDepth 8192 in
private theorem shapedSeedSteps (a : Vector Word 16) :
    let obs := seedInputs a
    obs = earlySteps (earlyOfSteps obs) ++
      tail16 (stateOf (runHistory (historyOf initial) obs)) a[5] a[6] a[7] := by
  simp only [seedInputs, earlySteps, earlyOfSteps, tail16, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append, suffix, runHistory, push, historyOf_stateOf,
    Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, Fin.val_succ, Fin.val_zero]

private theorem oldest_inj (k x0 x1 x2 x3 x4 x5 x6 next a b : Word) :
    impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, a⟩ next =
      impliedWord k ⟨x0, x1, x2, x3, x4, x5, x6, b⟩ next ↔ a = b := by
  rw [impliedWord_oldest k ⟨x0, x1, x2, x3, x4, x5, x6, 0⟩ next a,
    impliedWord_oldest k ⟨x0, x1, x2, x3, x4, x5, x6, 0⟩ next b, BitVec.sub_right_inj]

private theorem tail16_inj (s : State) (e : Vector Word 5) (a6 a7 a8 b6 b7 b8 : Word)
    (h : let xs := impliedInputs (historyOf initial) (earlySteps e ++ tail16 s a6 a7 a8)
         let ys := impliedInputs (historyOf initial) (earlySteps e ++ tail16 s b6 b7 b8)
         xs[13]?.map Prod.snd = ys[13]?.map Prod.snd ∧
         xs[14]?.map Prod.snd = ys[14]?.map Prod.snd ∧
         xs[15]?.map Prod.snd = ys[15]?.map Prod.snd) :
    (a6, a7, a8) = (b6, b7, b8) := by
  simp only [earlySteps, tail16, List.ofFn_succ, List.ofFn_zero, List.cons_append,
    List.nil_append, suffix, impliedInputs, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, push] at h
  grind [oldest_inj]

private theorem splitWord13 (w : Word) (h : w.setWidth 8 = 0x80) :
    w.extractLsb' 8 24 ++ 0x80#8 = w := by
  bv_decide

theorem param16_decode_encode (m : Message) : param16_decode (param16_encode m) = m := by
  let seed := pad55 m
  let inputs := seedInputs seed
  let obs := observedSteps initial inputs
  let s := run initial inputs
  let e := earlyOfSteps obs
  let hi := seed[13].extractLsb' 8 24
  let dec := decodeInputs16 s e hi
  change unpad55 (inputsSeed dec) = m
  suffices hd : dec = inputs by
    rw [hd]
    simp only [inputs, inputsSeed_seedInputs, seed, unpad55_pad55]
  let a := inputsSeed obs
  have ha : seedInputs a = obs :=
    seedInputs_roundtrip _ ((observedCoefficients initial inputs).trans (seedCoefficients seed))
  have hobs : obs = earlySteps e ++ tail16 s a[5] a[6] a[7] := by
    simpa only [ha, obs, observedHistory, stateOf_historyOf] using shapedSeedSteps a
  have hinputs : impliedInputs (historyOf initial) (earlySteps e ++ tail16 s a[5] a[6] a[7]) = inputs :=
    (congrArg (impliedInputs (historyOf initial)) hobs).symm.trans (implyObserved inputs)
  obtain ⟨b6, b7, b8, hb⟩ := decodeSteps16_shape s e hi
  have hdec : impliedInputs (historyOf initial) (earlySteps e ++ tail16 s b6 b7 b8) = dec :=
    congrArg (impliedInputs (historyOf initial)) hb.symm
  have hpad := pad55_padded m
  have hr := decodeInputs16_lastWords s e hi
  have hh : (b6, b7, b8) = (a[5], a[6], a[7]) := tail16_inj s e _ _ _ _ _ _ (by
    simp only [hdec, hinputs, dec, hr.1, hr.2.1, hr.2.2, inputs, seedInputs, List.getElem?_ofFn,
      dite_eq_left (by decide : 13 < 16), dite_eq_left (by decide : 14 < 16),
      dite_eq_left (by decide : 15 < 16), Option.map_some, Option.some.injEq]
    exact ⟨splitWord13 seed[13] hpad.1, hpad.2.1.symm, hpad.2.2.symm⟩)
  simp only [Prod.mk.injEq] at hh
  rw [← hdec, hh.1, hh.2.1, hh.2.2, hinputs]


def digestPrefix (b : Nat) (extra : Fin 49) (m : Message) : BitVec b :=
  (powDigest extra m).extractLsb' (256 - b) b

private def reverse32 (x : Word) : Word :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8

private def reverse16 (x : BitVec 16) : BitVec 16 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8

private def display80 (h g f : Word) : BitVec 80 :=
  reverse32 (h + initial.h) ++ reverse32 (g + initial.g) ++ reverse16 ((f + initial.f).setWidth 16)

private def display96 (h g f : Word) : BitVec 96 :=
  reverse32 (h + initial.h) ++ reverse32 (g + initial.g) ++ reverse32 (f + initial.f)

set_option maxRecDepth 8192 in
private theorem display96_bits (a b c d e f g h : Word) :
    (powOrder (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h)).extractLsb' 160 96 =
      reverse32 h ++ reverse32 g ++ reverse32 f := by
  simp only [powOrder, show List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] from rfl,
    List.foldl_cons, List.foldl_nil, reverse32]
  bv_decide

private theorem display80_of96 (h g f : Word) :
    (display96 h g f).extractLsb' 16 80 = display80 h g f := by
  simp only [display96, display80, reverse32, reverse16]
  bv_decide

private theorem prefix80_of96 (d : BitVec 256) :
    (d.extractLsb' 160 96).extractLsb' 16 80 = d.extractLsb' 176 80 := by
  bv_decide

def workingState (m : Message) : Nat → State :=
  ReferenceRoundState.state (ReferenceSchedule.word (pad55 m)) roundConstant initial

private theorem prefix96_state (extra : Fin 49) (m : Message) :
    let s := workingState m (extra.val + 16)
    digestPrefix 96 extra m = display96 s.h s.g s.f := by
  simpa only [digestPrefix, powDigest, digest, ReferenceRoundState.scheduledState_eq_state_add,
    workingState, feedForward, display96] using
    display96_bits
      ((workingState m (extra.val + 16)).a + initial.a)
      ((workingState m (extra.val + 16)).b + initial.b)
      ((workingState m (extra.val + 16)).c + initial.c)
      ((workingState m (extra.val + 16)).d + initial.d)
      ((workingState m (extra.val + 16)).e + initial.e)
      ((workingState m (extra.val + 16)).f + initial.f)
      ((workingState m (extra.val + 16)).g + initial.g)
      ((workingState m (extra.val + 16)).h + initial.h)

private theorem prefix80_state (extra : Fin 49) (m : Message) :
    let s := workingState m (extra.val + 16)
    digestPrefix 80 extra m = display80 s.h s.g s.f := by
  simpa only [digestPrefix, Nat.reduceSub, prefix80_of96, display80_of96] using
    congrArg (fun p : BitVec 96 => p.extractLsb' 16 80) (prefix96_state extra m)

private theorem run_append16 (s : State) (xs ys : List (Word × Word)) :
    run s (xs ++ ys) = run (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem run_indexed (words coeff : Nat → Word) (s : State) (n : Nat) :
    run s (List.ofFn (fun i : Fin n => (coeff i.val, words i.val))) =
      ReferenceRoundState.state words coeff s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ_last, Fin.val_castSucc, run_append16, ih, Fin.val_last, run,
      ReferenceRoundState.state, ReferenceRoundState.round_eq_step]

theorem state16_encode (m : Message) : (param16_encode m).1 = workingState m 16 := by
  unfold param16_encode workingState seedInputs
  exact (congrArg (run initial ∘ List.ofFn) (funext fun i : Fin 16 =>
    congrArg (Prod.mk (roundConstant i.val))
      (ReferenceSchedule.word_seed (pad55 m) i.val i.isLt).symm)).trans
    (run_indexed (ReferenceSchedule.word (pad55 m)) roundConstant initial 16)

def target80 (p : BitVec 80) : Word × Word × BitVec 16 :=
  (reverse32 (p.extractLsb' 48 32) - initial.h, reverse32 (p.extractLsb' 16 32) - initial.g,
    reverse16 (p.setWidth 16) - initial.f.setWidth 16)

def target96 (p : BitVec 96) : Word × Word × Word :=
  (reverse32 (p.extractLsb' 64 32) - initial.h, reverse32 (p.extractLsb' 32 32) - initial.g,
    reverse32 (p.setWidth 32) - initial.f)

private theorem display80_iff (h g f : Word) (p : BitVec 80) :
    display80 h g f = p ↔ (h, g, f.setWidth 16) = target80 p := by
  simp only [display80, target80, reverse32, reverse16, Prod.mk.injEq]
  bv_decide

private theorem display96_iff (h g f : Word) (p : BitVec 96) :
    display96 h g f = p ↔ (h, g, f) = target96 p := by
  simp only [display96, target96, reverse32, Prod.mk.injEq]
  bv_decide

theorem sigma0Difference_misses_three (x : Word) : sigma0Difference x ≠ 3 := by
  unfold sigma0Difference smallSigma0
  bv_decide (config := { timeout := 45 })

theorem sigma0Difference_nonuniform :
    (∀ x : Word, sigma0Difference x ≠ 3) ∧
    (∀ x : Word, (sigma0Difference x = 0xfb6d84e2 ∧ x.setWidth 8 = 0) ↔
      x = 0x99e21d00 ∨ x = 0xb48ae000 ∨ x = 0xe6e3fd00) :=
  ⟨sigma0Difference_misses_three, Schedule21.q0ZeroByteTriple⟩

structure ExactFiber (Fiber Free : Type) where
  encode : Free → Fiber
  decode : Fiber → Free
  encode_decode : ∀ x, encode (decode x) = x
  decode_encode : ∀ x, decode (encode x) = x

private def liftParamFiber {Free : Type} {test : Message → Prop} {P : Param16 → Prop}
    (transfer : ∀ m, test m ↔ P (param16_encode m))
    (build : Free → Param16) (project : Param16 → Free)
    (build_ok : ∀ x, P (build x))
    (build_project : ∀ x, P x → build (project x) = x)
    (project_build : ∀ x, project (build x) = x) : ExactFiber (Subtype test) Free where
  encode x := ⟨param16_decode (build x), (transfer _).mpr (by
    rw [param16_encode_decode]
    exact build_ok x)⟩
  decode x := project (param16_encode x.val)
  encode_decode x := Subtype.ext
    ((congrArg param16_decode (build_project _ ((transfer _).mp x.property))).trans
      (param16_decode_encode x.val))
  decode_encode x :=
    (congrArg project (param16_encode_decode (build x))).trans (project_build x)

private def displayState (next : Bool) (s : State) : State :=
  if next then ⟨s.a, s.b, s.c, s.d, s.h, s.e, s.f, s.g⟩ else s

private def fromDisplayState (next : Bool) (s : State) : State :=
  if next then ⟨s.a, s.b, s.c, s.d, s.f, s.g, s.h, s.e⟩ else s

private theorem displayState_from (next : Bool) (s : State) :
    displayState next (fromDisplayState next s) = s := by
  cases next <;> cases s <;> rfl

private theorem from_displayState (next : Bool) (s : State) :
    fromDisplayState next (displayState next s) = s := by
  cases next <;> cases s <;> rfl

private theorem prefix80_first (next : Bool) (m : Message) :
    let s := displayState next (param16_encode m).1
    digestPrefix 80 (if next then 1 else 0) m = display80 s.h s.g s.f := by
  rw [state16_encode]
  cases next
  · exact prefix80_state 0 m
  · exact prefix80_state 1 m

private theorem prefix96_first (next : Bool) (m : Message) :
    let s := displayState next (param16_encode m).1
    digestPrefix 96 (if next then 1 else 0) m = display96 s.h s.g s.f := by
  rw [state16_encode]
  cases next
  · exact prefix96_state 0 m
  · exact prefix96_state 1 m

/-- Five free state words, 16 free state bits, five observations, and 24 payload bits. -/
abbrev Prefix80Free := (Word × Word × Word × Word × Word × BitVec 16) × Vector Word 5 × BitVec 24

/-- Five free state words, five observations, and 24 payload bits. -/
abbrev Prefix96Free := (Word × Word × Word × Word × Word) × Vector Word 5 × BitVec 24

private def build80 (next : Bool) (p : BitVec 80) : Prefix80Free → Param16
  | ((a, b, c, d, e, high), early, hi) =>
    let t := target80 p
    (fromDisplayState next ⟨a, b, c, d, e, high ++ t.2.2, t.2.1, t.1⟩, early, hi)

private def project80 (next : Bool) (x : Param16) : Prefix80Free :=
  let s := displayState next x.1
  ((s.a, s.b, s.c, s.d, s.e, s.f.extractLsb' 16 16), x.2)

private def build96 (next : Bool) (p : BitVec 96) : Prefix96Free → Param16
  | ((a, b, c, d, e), early, hi) =>
    let t := target96 p
    (fromDisplayState next ⟨a, b, c, d, e, t.2.2, t.2.1, t.1⟩, early, hi)

private def project96 (next : Bool) (x : Param16) : Prefix96Free :=
  let s := displayState next x.1
  ((s.a, s.b, s.c, s.d, s.e), x.2)

private theorem low16_concat (hi lo : BitVec 16) : (hi ++ lo).setWidth 16 = lo := by
  bv_decide

private theorem splitWord16 (w : Word) : w.extractLsb' 16 16 ++ w.setWidth 16 = w := by
  bv_decide

/-- Every 80-bit prefix at round 16 or 17 has a fiber of size `2^360`. -/
def prefix80Fiber16or17 (next : Bool) (p : BitVec 80) :
    ExactFiber {m : Message // digestPrefix 80 (if next then 1 else 0) m = p} Prefix80Free :=
  liftParamFiber (P := fun x => let s := displayState next x.1
    (s.h, s.g, s.f.setWidth 16) = target80 p)
    (fun m => (congrArg (· = p) (prefix80_first next m)).to_iff.trans (display80_iff ..))
    (build80 next p) (project80 next) (by
      rintro ⟨⟨a, b, c, d, e, high⟩, early, hi⟩
      simp only [build80, displayState_from, low16_concat]) (by
      rintro ⟨s, early, hi⟩ h
      simp only [build80, project80]
      rw [← h]
      simp only [splitWord16]
      exact congrArg (fun s => (s, early, hi)) (from_displayState next s)) (by
      rintro ⟨⟨a, b, c, d, e, high⟩, early, hi⟩
      simp only [project80, build80, displayState_from, BitVec.extractLsb'_append_eq_left])

/-- Every 96-bit prefix at round 16 or 17 has a fiber of size `2^344`. -/
def prefix96Fiber16or17 (next : Bool) (p : BitVec 96) :
    ExactFiber {m : Message // digestPrefix 96 (if next then 1 else 0) m = p} Prefix96Free :=
  liftParamFiber (P := fun x => let s := displayState next x.1
    (s.h, s.g, s.f) = target96 p)
    (fun m => (congrArg (· = p) (prefix96_first next m)).to_iff.trans (display96_iff ..))
    (build96 next p) (project96 next) (by
      rintro ⟨⟨a, b, c, d, e⟩, early, hi⟩
      simp only [build96, displayState_from]) (by
      rintro ⟨s, early, hi⟩ h
      simp only [build96, project96]
      rw [← h]
      exact congrArg (fun s => (s, early, hi)) (from_displayState next s)) (by
      rintro ⟨⟨a, b, c, d, e⟩, early, hi⟩
      simp only [project96, build96, displayState_from])

theorem prefix80_exists16or17 (next : Bool) (p : BitVec 80) :
    ∃ m : Message, digestPrefix 80 (if next then 1 else 0) m = p :=
  let hit := (prefix80Fiber16or17 next p).encode ((0, 0, 0, 0, 0, 0), Vector.replicate 5 0, 0)
  ⟨hit.val, hit.property⟩

theorem prefix96_exists16or17 (next : Bool) (p : BitVec 96) :
    ∃ m : Message, digestPrefix 96 (if next then 1 else 0) m = p :=
  let hit := (prefix96Fiber16or17 next p).encode ((0, 0, 0, 0, 0), Vector.replicate 5 0, 0)
  ⟨hit.val, hit.property⟩

def ScheduleEquation (w : Nat → Word) (i : Nat) : Prop :=
  scheduleWord (w (i - 2)) (w (i - 7)) (w (i - 15)) (w (i - 16)) = w i

private theorem scheduleEquation_reference (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i) :
    ScheduleEquation (ReferenceSchedule.word seed) i := by
  rw [ScheduleEquation, ReferenceSchedule.word_step seed i hi]
  unfold scheduleWord
  ac_rfl

def expanded16 (seed : Vector Word 16) : Word :=
  scheduleWord seed[14] seed[9] seed[1] seed[0]

def expanded17 (seed : Vector Word 16) : Word :=
  scheduleWord seed[15] seed[10] seed[2] seed[1]

def expanded18 (seed : Vector Word 16) (w16 : Word) : Word :=
  scheduleWord w16 seed[11] seed[3] seed[2]

def expanded19 (seed : Vector Word 16) (w17 : Word) : Word :=
  scheduleWord w17 seed[12] seed[4] seed[3]

private theorem schedule16 (seed : Vector Word 16) :
    ReferenceSchedule.word seed 16 = expanded16 seed := by
  have h := scheduleEquation_reference seed 16 (by decide)
  symm
  simpa (disch := decide) only [ScheduleEquation, Nat.reduceSub,
    ReferenceSchedule.word_seed, expanded16] using h

private theorem workingState17 (m : Message) :
    workingState m 17 =
      ReferenceRoundState.step (roundConstant 16) (expanded16 (pad55 m))
        (workingState m 16) :=
  congrArg (fun w => ReferenceRoundState.step (roundConstant 16) w (workingState m 16))
    (schedule16 (pad55 m))

private theorem schedule17 (seed : Vector Word 16) :
    ReferenceSchedule.word seed 17 = expanded17 seed := by
  have h := scheduleEquation_reference seed 17 (by decide)
  symm
  simpa (disch := decide) only [ScheduleEquation, Nat.reduceSub,
    ReferenceSchedule.word_seed, expanded17] using h

private theorem workingState18 (m : Message) :
    workingState m 18 =
      ReferenceRoundState.step (roundConstant 17) (expanded17 (pad55 m))
        (workingState m 17) :=
  congrArg (fun w => ReferenceRoundState.step (roundConstant 17) w (workingState m 17))
    (schedule17 (pad55 m))

private theorem schedule18 (seed : Vector Word 16) :
    ReferenceSchedule.word seed 18 = expanded18 seed (expanded16 seed) := by
  have h := scheduleEquation_reference seed 18 (by decide)
  symm
  simpa (disch := decide) only [ScheduleEquation, Nat.reduceSub,
    ReferenceSchedule.word_seed, expanded18, schedule16] using h

private theorem workingState19 (m : Message) :
    workingState m 19 =
      ReferenceRoundState.step (roundConstant 18) (expanded18 (pad55 m) (expanded16 (pad55 m)))
        (workingState m 18) :=
  congrArg (fun w => ReferenceRoundState.step (roundConstant 18) w (workingState m 18))
    (schedule18 (pad55 m))

private theorem schedule19 (seed : Vector Word 16) :
    ReferenceSchedule.word seed 19 = expanded19 seed (expanded17 seed) := by
  have h := scheduleEquation_reference seed 19 (by decide)
  symm
  simpa (disch := decide) only [ScheduleEquation, Nat.reduceSub,
    ReferenceSchedule.word_seed, expanded19, schedule17] using h

private theorem workingState20 (m : Message) :
    workingState m 20 =
      ReferenceRoundState.step (roundConstant 19) (expanded19 (pad55 m) (expanded17 (pad55 m)))
        (workingState m 19) :=
  congrArg (fun w => ReferenceRoundState.step (roundConstant 19) w (workingState m 19))
    (schedule19 (pad55 m))

/-- Round 19 uses the schedule through word 17 for its 80-bit prefix. -/
theorem prefix80_round19_equations (m : Message) (p : BitVec 80) :
    let seed := pad55 m
    let s16 := workingState m 16
    let s17 := ReferenceRoundState.step (roundConstant 16) (expanded16 seed) s16
    let s18 := ReferenceRoundState.step (roundConstant 17) (expanded17 seed) s17
    digestPrefix 80 3 m = p ↔
      (s16.e, s17.e, s18.e.setWidth 16) = target80 p := by
  rw [prefix80_state]
  change display80 (workingState m 16).e (workingState m 17).e (workingState m 18).e = p ↔ _
  simp only [display80_iff, workingState17, workingState18]

/-- Round 19 uses the schedule through word 17 for its 96-bit prefix. -/
theorem prefix96_round19_equations (m : Message) (p : BitVec 96) :
    let seed := pad55 m
    let s16 := workingState m 16
    let s17 := ReferenceRoundState.step (roundConstant 16) (expanded16 seed) s16
    let s18 := ReferenceRoundState.step (roundConstant 17) (expanded17 seed) s17
    digestPrefix 96 3 m = p ↔
      (s16.e, s17.e, s18.e) = target96 p := by
  rw [prefix96_state]
  change display96 (workingState m 16).e (workingState m 17).e (workingState m 18).e = p ↔ _
  simp only [display96_iff, workingState17, workingState18]

/-- Round 20 uses the schedule through word 18 for its 80-bit prefix. -/
theorem prefix80_round20_equations (m : Message) (p : BitVec 80) :
    let seed := pad55 m
    let s16 := workingState m 16
    let s17 := ReferenceRoundState.step (roundConstant 16) (expanded16 seed) s16
    let s18 := ReferenceRoundState.step (roundConstant 17) (expanded17 seed) s17
    let s19 := ReferenceRoundState.step (roundConstant 18) (expanded18 seed (expanded16 seed)) s18
    digestPrefix 80 4 m = p ↔
      (s17.e, s18.e, s19.e.setWidth 16) = target80 p := by
  rw [prefix80_state]
  change display80 (workingState m 17).e (workingState m 18).e (workingState m 19).e = p ↔ _
  simp only [display80_iff, workingState17, workingState18, workingState19]

/-- Round 20 uses the schedule through word 18 for its 96-bit prefix. -/
theorem prefix96_round20_equations (m : Message) (p : BitVec 96) :
    let seed := pad55 m
    let s16 := workingState m 16
    let s17 := ReferenceRoundState.step (roundConstant 16) (expanded16 seed) s16
    let s18 := ReferenceRoundState.step (roundConstant 17) (expanded17 seed) s17
    let s19 := ReferenceRoundState.step (roundConstant 18) (expanded18 seed (expanded16 seed)) s18
    digestPrefix 96 4 m = p ↔
      (s17.e, s18.e, s19.e) = target96 p := by
  rw [prefix96_state]
  change display96 (workingState m 17).e (workingState m 18).e (workingState m 19).e = p ↔ _
  simp only [display96_iff, workingState17, workingState18, workingState19]

/-- Round 21 uses the schedule through word 19 for its 80-bit prefix. -/
theorem prefix80_round21_equations (m : Message) (p : BitVec 80) :
    let seed := pad55 m
    let s16 := workingState m 16
    let s17 := ReferenceRoundState.step (roundConstant 16) (expanded16 seed) s16
    let s18 := ReferenceRoundState.step (roundConstant 17) (expanded17 seed) s17
    let s19 := ReferenceRoundState.step (roundConstant 18) (expanded18 seed (expanded16 seed)) s18
    let s20 := ReferenceRoundState.step (roundConstant 19) (expanded19 seed (expanded17 seed)) s19
    digestPrefix 80 5 m = p ↔
      (s18.e, s19.e, s20.e.setWidth 16) = target80 p := by
  rw [prefix80_state]
  change display80 (workingState m 18).e (workingState m 19).e (workingState m 20).e = p ↔ _
  simp only [display80_iff, workingState17, workingState18, workingState19, workingState20]

/-- Round 21 uses the schedule through word 19 for its 96-bit prefix. -/
theorem prefix96_round21_equations (m : Message) (p : BitVec 96) :
    let seed := pad55 m
    let s16 := workingState m 16
    let s17 := ReferenceRoundState.step (roundConstant 16) (expanded16 seed) s16
    let s18 := ReferenceRoundState.step (roundConstant 17) (expanded17 seed) s17
    let s19 := ReferenceRoundState.step (roundConstant 18) (expanded18 seed (expanded16 seed)) s18
    let s20 := ReferenceRoundState.step (roundConstant 19) (expanded19 seed (expanded17 seed)) s19
    digestPrefix 96 5 m = p ↔
      (s18.e, s19.e, s20.e) = target96 p := by
  rw [prefix96_state]
  change display96 (workingState m 18).e (workingState m 19).e (workingState m 20).e = p ↔ _
  simp only [display96_iff, workingState17, workingState18, workingState19, workingState20]

theorem prefix_round21_firstTwo_meet (coeff : Nat → Word) (start target : History)
    (early : Vector Word 12) (a6 : Word) :
    let w := Schedule21.word21 coeff start target early a6
    (ScheduleEquation w 16 ∧ ScheduleEquation w 17) ↔
      Schedule21.meetLeftKey21 coeff start early =
        Schedule21.meetRightKey21 coeff start target early a6 :=
  Schedule21.inputs21_firstTwo_meet coeff start target early a6

theorem prefix_round20_firstThree_q0 (w : Nat → Word) (a2 a3 a4 b1 b2 b3 c9 c10 c11 : Word)
    (h1 : w 1 = a2 + b1) (h2 : w 2 = a3 + b2) (h3 : w 3 = a4 + b3)
    (h9 : w 9 = c9 - a2) (h10 : w 10 = c10 - a3) (h11 : w 11 = c11 - a4) :
    (ScheduleEquation w 16 ∧ ScheduleEquation w 17 ∧ ScheduleEquation w 18) ↔
      ((a2 + b1) ∈ q0Solutions (w 16 - (w 0 + smallSigma1 (w 14) + (c9 + b1))) ∧
       (a3 + b2) ∈ q0Solutions (w 17 - ((a2 + b1) + smallSigma1 (w 15) + (c10 + b2))) ∧
       (a4 + b3) ∈ q0Solutions (w 18 - ((a3 + b2) + smallSigma1 (w 16) + (c11 + b3)))) := by
  simpa only [ScheduleEquation, Nat.reduceSub, h1, h2, h3, h9, h10, h11] using
    Schedule21.firstThreeSchedule_iff a2 a3 a4 b1 b2 b3 c9 c10 c11
      (w 0) (w 14) (w 15) (w 16) (w 17) (w 18)


private def withA2 (e : Vector Word 4) (a2 : Word) : Vector Word 5 :=
  #v[e[0], a2, e[1], e[2], e[3]]

private def withoutA2 (e : Vector Word 5) : Vector Word 4 :=
  #v[e[0], e[2], e[3], e[4]]

private theorem with_withoutA2 (e : Vector Word 5) : withA2 (withoutA2 e) e[1] = e := by
  apply Vector.ext
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  all_goals simp [withA2, withoutA2]

private theorem without_withA2 (e : Vector Word 4) (a2 : Word) : withoutA2 (withA2 e a2) = e := by
  apply Vector.ext
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals simp [withA2, withoutA2]

private def decodedWord (s : State) (e : Vector Word 5) (hi : BitVec 24) (i : Nat) : Word :=
  ((decodeInputs16 s e hi)[i]?.map Prod.snd).getD 0

private theorem impliedWord_affine_next (k : Word) (h : History) (a : Word) :
    impliedWord k h a = a + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_zero]

private theorem decodedWords_affine (s : State) (e : Vector Word 4) (hi : BitVec 24) (a2 : Word) :
    let w := decodedWord s (withA2 e a2) hi
    let base := decodedWord s (withA2 e 0) hi
    w 0 = base 0 ∧ w 1 = a2 + base 1 ∧ w 9 = base 9 - a2 := by
  obtain ⟨a6, a7, a8, h⟩ := basis16_shape s hi
  simp only [decodedWord, decodeInputs16, decodeSteps16, h, List.drop_left'
    (l₁ := earlySteps (Vector.replicate 5 0)) (show (earlySteps (Vector.replicate 5 0)).length = 5
      from List.length_ofFn)]
  simp only [earlySteps, tail16, List.ofFn_succ, List.ofFn_zero, List.cons_append,
    List.nil_append, suffix, impliedInputs, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.getD_some, push, Fin.val_succ, Fin.val_zero]
  exact ⟨rfl, impliedWord_affine_next (roundConstant 1) (push (historyOf initial) e[0]) a2,
    impliedWord_oldest (roundConstant 9)
      ⟨(historyOf s).x7, a8, a7, a6, e[3], e[2], e[1], 0⟩ (historyOf s).x6 a2⟩

private def round18Base (s : State) (e : Vector Word 4) (hi : BitVec 24) : Word :=
  let base := decodedWord s (withA2 e 0) hi
  base 0 + smallSigma1 0 + (base 9 + base 1) + (s.d + temp1Base (roundConstant 16) s)

private theorem round18_e (s : State) (w : Word) :
    (ReferenceRoundState.step (roundConstant 16) w s).e =
      w + (s.d + temp1Base (roundConstant 16) s) := by
  rw [← ReferenceRoundState.round_eq_step]
  change s.d + (w + temp1Base (roundConstant 16) s) =
    w + (s.d + temp1Base (roundConstant 16) s)
  rw [← BitVec.add_assoc s.d w, BitVec.add_comm s.d w, BitVec.add_assoc]

private theorem low16_add_eq (x y : Word) (t : BitVec 16) :
    (x + y).setWidth 16 = t ↔ x.setWidth 16 = t - y.setWidth 16 := by
  bv_decide

private theorem expanded16_affine (s : State) (e : Vector Word 4) (hi : BitVec 24) (a2 : Word) :
    let w := decodedWord s (withA2 e 0) hi
    expanded16 (inputsSeed (decodeInputs16 s (withA2 e a2) hi)) =
      sigma0Difference (a2 + w 1) + (w 0 + smallSigma1 0 + (w 9 + w 1)) := by
  have h := decodedWords_affine s e hi a2
  dsimp only
  rw [expanded16, (decodedSeed_words s (withA2 e a2) hi).2.1]
  simp only [get_inputsSeed]
  change scheduleWord 0 (decodedWord s (withA2 e a2) hi 9)
    (decodedWord s (withA2 e a2) hi 1) (decodedWord s (withA2 e a2) hi 0) = _
  rw [h.1, h.2.1, h.2.2]
  exact (BitVec.eq_sub_iff_add_eq.mp ((schedule16_isolate a2 _ _ _ 0 _).mp rfl)).symm

private theorem prefix18_withA2 (s : State) (e : Vector Word 4) (hi : BitVec 24) (a2 : Word)
    (p : BitVec 80) :
    let m := param16_decode (s, withA2 e a2, hi)
    let t := target80 p
    digestPrefix 80 2 m = p ↔ s.f = t.1 ∧ s.e = t.2.1 ∧
      (sigma0Difference (a2 + decodedWord s (withA2 e 0) hi 1)).setWidth 16 =
        t.2.2 - (round18Base s e hi).setWidth 16 := by
  dsimp only
  rw [prefix80_state]
  let m := param16_decode (s, withA2 e a2, hi)
  change display80 (workingState m 16).f (workingState m 16).e (workingState m 17).e = p ↔ _
  have hs : workingState m 16 = s :=
    (state16_encode m).symm.trans (congrArg Prod.fst (param16_encode_decode (s, withA2 e a2, hi)))
  have hb : pad55 m = inputsSeed (decodeInputs16 s (withA2 e a2) hi) :=
    pad55_unpad55 _ (decodedSeed_padded s (withA2 e a2) hi)
  rw [display80_iff, workingState17, hs, hb, round18_e, expanded16_affine, BitVec.add_assoc]
  change (s.f, s.e, (sigma0Difference (a2 + decodedWord s (withA2 e 0) hi 1) +
    round18Base s e hi).setWidth 16) = ((target80 p).1, (target80 p).2.1, (target80 p).2.2) ↔ _
  simp only [Prod.mk.injEq, low16_add_eq]

private def round18Shape (p : BitVec 80) (x : Param16) : Prop :=
  let (s, early, hi) := x
  let e := withoutA2 early
  let t := target80 p
  s.f = t.1 ∧ s.e = t.2.1 ∧
    (sigma0Difference (early[1] + decodedWord s (withA2 e 0) hi 1)).setWidth 16 =
      t.2.2 - (round18Base s e hi).setWidth 16

private theorem prefix18_shape (m : Message) (p : BitVec 80) :
    digestPrefix 80 2 m = p ↔ round18Shape p (param16_encode m) := by
  let x := param16_encode m
  have h := prefix18_withA2 x.1 (withoutA2 x.2.1) x.2.2 x.2.1[1] p
  simpa only [with_withoutA2, Prod.eta, x, param16_decode_encode, round18Shape] using h

/-- Six free state words, four observations, 24 payload bits and a low-half inverse. -/
abbrev Prefix18Free := (Word × Word × Word × Word × Word × Word) ×
  Vector Word 4 × BitVec 24 × BitVec 15 × Bool

private def build18 (p : BitVec 80) : Prefix18Free → Param16
  | ((a, b, c, d, g, h), early, hi, free) =>
    let t := target80 p
    let s : State := ⟨a, b, c, d, t.2.1, t.1, g, h⟩
    let y := t.2.2 - (round18Base s early hi).setWidth 16
    let x := (q0Low16_encode y free).val
    (s, withA2 early (x - decodedWord s (withA2 early 0) hi 1), hi)

private def project18 (x : Param16) : Prefix18Free :=
  let (s, early, hi) := x
  let e := withoutA2 early
  let w := early[1] + decodedWord s (withA2 e 0) hi 1
  ((s.a, s.b, s.c, s.d, s.g, s.h), e, hi, w.setWidth 15, q0HighBit w)

private theorem withA2_at1 (e : Vector Word 4) (a : Word) : (withA2 e a)[1] = a := by
  simp [withA2]

private theorem q0Low16_encode_own (x : Word) (y : BitVec 16) (h : (sigma0Difference x).setWidth 16 = y) :
    (q0Low16_encode y (x.setWidth 15, q0HighBit x)).val = x :=
  congrArg Subtype.val (q0Low16_encode_decode y ⟨x, h⟩)

private theorem q0Low16_word_decode (y : BitVec 16) (free : BitVec 15 × Bool) :
    let x := (q0Low16_encode y free).val
    (x.setWidth 15, q0HighBit x) = free :=
  q0Low16_decode_encode y free

/-- Every 80-bit prefix at round 18 has a fiber of size `2^360`. -/
def prefix80Fiber18 (p : BitVec 80) :
    ExactFiber {m : Message // digestPrefix 80 2 m = p} Prefix18Free :=
  liftParamFiber (fun m => prefix18_shape m p) (build18 p) project18 (by
    rintro ⟨⟨a, b, c, d, g, h⟩, early, hi, free⟩
    simp only [round18Shape, build18, without_withA2, withA2_at1, BitVec.sub_add_cancel, true_and]
    exact (q0Low16_encode _ free).property) (by
    rintro ⟨⟨a, b, c, d, e, f, g, h⟩, early, hi⟩ hp
    rcases hp with ⟨hf, he, hq⟩
    change f = (target80 p).1 at hf
    change e = (target80 p).2.1 at he
    subst f
    subst e
    simp only [build18, project18, q0Low16_encode_own _ _ hq,
      BitVec.add_sub_cancel, with_withoutA2]) (by
    rintro ⟨⟨a, b, c, d, g, h⟩, early, hi, free⟩
    simp only [project18, build18, without_withA2, withA2_at1, BitVec.sub_add_cancel,
      q0Low16_word_decode])

theorem prefix80_exists18 (p : BitVec 80) : ∃ m : Message, digestPrefix 80 2 m = p :=
  let hit := (prefix80Fiber18 p).encode
    ((0, 0, 0, 0, 0, 0), Vector.replicate 4 0, 0, 0, false)
  ⟨hit.val, hit.property⟩

theorem prefix80_zero_exists18 : ∃ m : Message, (powDigest 2 m).extractLsb' 176 80 = 0 :=
  prefix80_exists18 0

/-- Count all paths by pairing each history reaching an intermediate state with its continuations. -/
theorem count_partition_by_intermediate {S A B : Type} (states : List S)
    (earlier : S → List A) (later : S → List B) (hit : S → B → Bool) :
    (states.flatMap (fun s => (earlier s).flatMap (fun _ => (later s).map (s, ·)))).countP
        (fun sb => hit sb.1 sb.2) =
      (states.map fun s => (earlier s).length * (later s).countP (hit s)).sum := by
  simp only [List.countP_flatMap, List.countP_map, Function.comp_def,
    List.map_const', List.sum_replicate_nat]

def collisionSum (counts : List Int) : Int :=
  (counts.map fun x => x * x).sum

def sumProducts (weights : List (Int × Int)) : Int :=
  (weights.map fun xy => xy.1 * xy.2).sum

private theorem cross_bound (weights : List (Int × Int)) (a b : Int) :
    2 * a * b * sumProducts weights ≤
      a * a * collisionSum (weights.map Prod.snd) + b * b * collisionSum (weights.map Prod.fst) := by
  induction weights with
  | nil => simp [sumProducts, collisionSum]
  | cons xy rest ih =>
    have h := Int.sq_nonneg (a * xy.2 - b * xy.1)
    simp only [sumProducts, collisionSum, List.map_cons, List.sum_cons] at *
    grind

/-- Cauchy–Schwarz bounds the contribution of the intermediate weights. -/
theorem count_concentration (weights : List (Int × Int)) :
    sumProducts weights * sumProducts weights ≤
      collisionSum (weights.map Prod.fst) * collisionSum (weights.map Prod.snd) := by
  induction weights with
  | nil => simp [sumProducts, collisionSum]
  | cons xy rest ih =>
    have h := cross_bound rest xy.1 xy.2
    simp only [sumProducts, collisionSum, List.map_cons, List.sum_cons] at *
    grind

private theorem square_lower (x q : Int) : (2*q+1)*x ≤ x*x+q*(q+1) := by
  by_cases h : x ≤ q
  · have := Int.mul_nonneg (show 0 ≤ q-x by omega) (show 0 ≤ q+1-x by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ x-q by omega) (show 0 ≤ x-q-1 by omega)
    grind

private theorem squares_lower (xs : List Int) (q : Int) :
    (2*q+1)*xs.sum ≤ collisionSum xs + (xs.length : Int)*q*(q+1) := by
  induction xs with
  | nil => simp [collisionSum]
  | cons x xs ih =>
    have := square_lower x q
    simp only [collisionSum, List.sum_cons, List.map_cons, List.length_cons, Int.natCast_succ] at *
    grind

private theorem no_empty_bucket (xs : List Int) (q r : Int)
    (mass : xs.sum = ((xs.length : Int)-1)*q+r)
    (bound : collisionSum xs < ((xs.length : Int)-1)*q*q+r*(2*q+1)) :
    0 ∉ xs := by
  intro empty
  obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp empty
  have len : ((left ++ 0 :: right).length : Int) - 1 = ((left ++ right).length : Int) := by
    simp
    omega
  rw [len] at mass bound
  have reduced : (left ++ right).sum = ((left ++ right).length : Int)*q+r := by
    simpa using mass
  have lb := squares_lower (left ++ right) q
  rw [reduced] at lb
  have ub : collisionSum (left ++ right) <
      ((left ++ right).length : Int)*q*q+r*(2*q+1) := by
    simpa [collisionSum] using bound
  grind

def bucketCounts {K : Nat} (C : Fin K → Nat) : List Int :=
  List.ofFn fun i => C i

def collisionThreshold (N K : Nat) : Nat :=
  let q := N / (K - 1)
  let r := N % (K - 1)
  (K - 1) * q * q + r * (2 * q + 1)

/-- A collision sum below the balanced bound forces every bucket to be occupied. -/
theorem exists_prefix_of_collision_bound (N K : Nat) (C : Fin K → Nat) (hK : 1 < K)
    (mass : (bucketCounts C).sum = (N : Int))
    (bound : collisionSum (bucketCounts C) < (collisionThreshold N K : Int)) :
    ∀ u, 0 < C u := by
  have hlen : (bucketCounts C).length = K := List.length_ofFn
  have hk : ((K - 1 : Nat) : Int) = (K : Int) - 1 := Int.natCast_sub (by omega)
  have hm : (bucketCounts C).sum =
      (((bucketCounts C).length : Int) - 1) * (N / (K - 1) : Nat) + (N % (K - 1) : Nat) := by
    rw [hlen, mass, ← hk, ← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
  have hb : collisionSum (bucketCounts C) <
      (((bucketCounts C).length : Int) - 1) * (N / (K - 1) : Nat) * (N / (K - 1) : Nat) +
        (N % (K - 1) : Nat) * (2 * (N / (K - 1) : Nat) + 1) := by
    simpa [collisionThreshold, hlen, hk] using bound
  have hnone := no_empty_bucket _ _ _ hm hb
  intro u
  have hu : (C u : Int) ∈ bucketCounts C := List.mem_ofFn.mpr ⟨u, rfl⟩
  have hne : (C u : Int) ≠ 0 := fun h => hnone (h ▸ hu)
  omega

def prefixCounts {b : Nat} (C : BitVec b → Nat) : List Int :=
  bucketCounts fun i => C (BitVec.ofFin i)

def CountSupport {b : Nat} (extra : Fin 49) (C : BitVec b → Nat) : Prop :=
  ∀ p, 0 < C p ↔ ∃ m : Message, digestPrefix b extra m = p

theorem exists_digest_prefix_of_collision_bound {b : Nat} (extra : Fin 49)
    (C : BitVec b → Nat) (hK : 1 < 2 ^ b) (support : CountSupport extra C)
    (mass : (prefixCounts C).sum = ((2 ^ 440 : Nat) : Int))
    (bound : collisionSum (prefixCounts C) < (collisionThreshold (2 ^ 440) (2 ^ b) : Int)) :
    ∀ p, ∃ m : Message, digestPrefix b extra m = p :=
  fun p => (support p).mp
    (exists_prefix_of_collision_bound (2 ^ 440) (2 ^ b) (C ∘ BitVec.ofFin) hK mass bound p.toFin)

theorem exists_prefix80_of_collision_bound (extra : Fin 49) (C : BitVec 80 → Nat)
    (support : CountSupport extra C) (mass : (prefixCounts C).sum = ((2 ^ 440 : Nat) : Int))
    (bound : collisionSum (prefixCounts C) < (collisionThreshold (2 ^ 440) (2 ^ 80) : Int)) :
    ∀ p, ∃ m : Message, digestPrefix 80 extra m = p :=
  exists_digest_prefix_of_collision_bound extra C (by decide) support mass bound

theorem exists_prefix96_of_collision_bound (extra : Fin 49) (C : BitVec 96 → Nat)
    (support : CountSupport extra C) (mass : (prefixCounts C).sum = ((2 ^ 440 : Nat) : Int))
    (bound : collisionSum (prefixCounts C) < (collisionThreshold (2 ^ 440) (2 ^ 96) : Int)) :
    ∀ p, ∃ m : Message, digestPrefix 96 extra m = p :=
  exists_digest_prefix_of_collision_bound extra C (by decide) support mass bound

private theorem counts_even_path (counts : Nat → Nat) (pairs : Nat)
    (edges : ∀ i < pairs, counts (2*i) + counts (2*i+1) =
      counts (2*i+1) + counts (2*i+2)) : counts 0 = counts (2*pairs) := by
  induction pairs with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i hi => edges i (by omega))
    have step := edges n (by omega)
    rw [Nat.mul_succ]
    omega

def alternateTotal (counts : Nat → Nat) (offset pairs : Nat) : Nat :=
  ((List.range pairs).map fun i => counts (2*i+offset) + counts (2*i+offset+1)).sum

theorem alternateTotal_balance (c : Nat → Nat) (n : Nat) :
    alternateTotal c 0 n + c (2*n) = alternateTotal c 1 n + c 0 := by
  induction n with
  | zero => simp [alternateTotal]
  | succ n ih =>
    simp only [alternateTotal, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, Nat.add_zero, Nat.mul_succ] at *
    have he : c (2*n+1+1) = c (2*n+2) := rfl
    omega

theorem exists_prefix_of_paired_counts {b : Nat} (extra : Fin 49) (C : BitVec b → Nat)
    (path : Nat → BitVec b) (pairs : Nat) (p : BitVec b)
    (support : CountSupport extra C) (start : 0 < C (path 0)) (finish : path (2*pairs) = p)
    (edges : ∀ i < pairs, C (path (2*i)) + C (path (2*i+1)) =
      C (path (2*i+1)) + C (path (2*i+2))) :
    ∃ m : Message, digestPrefix b extra m = p := by
  have h := counts_even_path (C ∘ path) pairs edges
  apply (support p).mp
  change C (path 0) = C (path (2*pairs)) at h
  rw [finish] at h
  omega

theorem exists_prefix_of_total_bound {b : Nat} (extra : Fin 49) (C : BitVec b → Nat)
    (path : Nat → BitVec b) (pairs : Nat) (p : BitVec b)
    (support : CountSupport extra C) (start : 0 < C (path 0)) (finish : path (2*pairs) = p)
    (bound : alternateTotal (C ∘ path) 0 pairs ≤ alternateTotal (C ∘ path) 1 pairs) :
    ∃ m : Message, digestPrefix b extra m = p := by
  have h := alternateTotal_balance (C ∘ path) pairs
  apply (support p).mp
  change _ + C (path (2*pairs)) = _ + C (path 0) at h
  rw [finish] at h
  omega

private theorem countP_cons_add {A : Type} (p : A → Bool) (x : A) (xs : List A) :
    (x :: xs).countP p = (p x).toNat + xs.countP p := by
  cases h : p x <;> simp [h, Nat.add_comm]

private theorem sum_test {A : Type} (p : A → Bool) (xs : List A) :
    (xs.map fun x => (p x).toNat).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, countP_cons_add, ih]

private theorem sum_pointwise_add {A : Type} (xs : List A) (f g : A → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_assoc,
      Nat.add_left_comm]

/-- Partition an arbitrary finite domain by an intermediate feature. -/
theorem count_partition_by_feature {A S : Type} [DecidableEq S]
    (domain : List A) (states : List S) (feature : A → S) (hit : A → Bool)
    (once : ∀ a ∈ domain, states.countP (fun s => decide (feature a = s)) = 1) :
    domain.countP hit = (states.map fun s =>
      domain.countP (fun a => decide (feature a = s) && hit a)).sum := by
  induction domain with
  | nil => simp only [List.countP_nil, List.map_const', List.sum_replicate_nat, Nat.mul_zero]
  | cons a xs ih =>
    have hhead := once a (List.mem_cons_self ..)
    have htail := ih (fun x hx => once x (List.mem_cons_of_mem a hx))
    have hsum : (states.map fun s => (decide (feature a = s) && hit a).toNat).sum = (hit a).toNat := by
      cases he : hit a
      · simp [List.map_const', Bool.toNat]
      · simpa only [Bool.and_true, Bool.toNat_true, sum_test] using hhead
    simp only [countP_cons_add, sum_pointwise_add, hsum, ← htail]

def countPrefix {b : Nat} (domain : List Message) (extra : Fin 49) (p : BitVec b) : Nat :=
  domain.countP fun m => decide (digestPrefix b extra m = p)

theorem countPrefix_support {b : Nat} (domain : List Message) (extra : Fin 49)
    (covers : ∀ m : Message, m ∈ domain) : CountSupport extra (countPrefix (b := b) domain extra) := by
  intro p
  simp [countPrefix, List.countP_pos_iff, covers]

theorem countPrefix_partition {S : Type} [DecidableEq S] {b : Nat} (extra : Fin 49) (p : BitVec b)
    (domain : List Message) (states : List S) (feature : Message → S)
    (once : ∀ m ∈ domain, states.countP (fun s => decide (feature m = s)) = 1) :
    countPrefix domain extra p =
      (states.map fun s =>
        domain.countP (fun m => decide (feature m = s) && decide (digestPrefix b extra m = p))).sum :=
  count_partition_by_feature domain states feature (fun m => decide (digestPrefix b extra m = p)) once

def q0HighLow16 (hi : BitVec 16) : BitVec 16 :=
  (smallSigma0 (hi ++ 0#16)).setWidth 16

/-- The high-half linear contribution has rank 15: its image is one parity hyperplane. -/
theorem q0HighLow16_image_iff (y : BitVec 16) :
    (∃ hi, q0HighLow16 hi = y) ↔
      (Bool.xor (Bool.xor (y.getLsbD 0) (y.getLsbD 4)) (y.getLsbD 15)) = false := by
  constructor
  · rintro ⟨hi, rfl⟩
    simp only [q0HighLow16, smallSigma0]
    bv_decide
  · intro h
    refine ⟨(q0High (y.setWidth 32)).extractLsb' 16 16, ?_⟩
    simp only [q0HighLow16, q0High, smallSigma0]
    bv_decide

end WordRecurrences.PrefixCorrelations
