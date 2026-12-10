import Step21Measures
import Meet21
import Trajectory21Complete
import Schedule
import ReferenceRoundState

namespace WordRecurrences.Step21FourEqBounds

open Schedule21

/-- Ten free seed words and the upper 24 bits of word 13, for 344 bits in total. -/
abbrev SeedTail20 := Vector Word 10 × BitVec 24

/-- A 256-bit history and 216 bits for a4, a5, a9–a12 and the upper bits of a6. -/
abbrev TargetTail20 := History × (Vector Word 6 × BitVec 24)

private def readWords (n : Nat) (words : List Word) : Vector Word n :=
  Vector.ofFn fun i => words.getD i.val 0

private def constants20 (coeff : Nat → Word) : History :=
  ⟨coeff 19, coeff 18, coeff 17, coeff 16, coeff 15, coeff 14, coeff 13, coeff 12⟩

private def observations20 (coeff : Nat → Word) (target : History)
    (early : Vector Word 12) : List (Word × Word) :=
  [(coeff 0, early[0]), (coeff 1, early[1]), (coeff 2, early[2]), (coeff 3, early[3]),
   (coeff 4, early[4]), (coeff 5, early[5]), (coeff 6, early[6]), (coeff 7, early[7]),
   (coeff 8, early[8]), (coeff 9, early[9]), (coeff 10, early[10]), (coeff 11, early[11])] ++
    suffix (constants20 coeff) target

/-- Twelve early observations followed by the eight coordinates of the target. -/
def inputs20 (coeff : Nat → Word) (initial target : History) (early : Vector Word 12) :
    List (Word × Word) :=
  impliedInputs initial (observations20 coeff target early)

def word20 (coeff : Nat → Word) (initial target : History) (early : Vector Word 12)
    (i : Nat) : Word :=
  ((inputs20 coeff initial target early).map Prod.snd).getD i 0

def block20 (coeff : Nat → Word) (initial target : History) (early : Vector Word 12) :
    Vector Word 16 :=
  readWords 16 ((inputs20 coeff initial target early).map Prod.snd)

private def fourEquations (w : Nat → Word) : Prop :=
  scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
  scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
  scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
  scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19

def valid20 (coeff : Nat → Word) (initial target : History) (early : Vector Word 12)
    (low : BitVec 8) (w14 w15 : Word) : Prop :=
  let w := word20 coeff initial target early
  (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧ fourEquations w

instance (coeff : Nat → Word) (initial target : History) (early : Vector Word 12)
    (low : BitVec 8) (w14 w15 : Word) :
    Decidable (valid20 coeff initial target early low w14 w15) := by
  unfold valid20 fourEquations
  infer_instance

theorem inputs20_hits_target (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) :
    run (stateOf initial) (inputs20 coeff initial target early) = stateOf target := by
  simp only [inputs20, observations20, run_impliedInputs, runHistory_suffix]

private def prefixWords (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word) : List Word :=
  (impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)]).map Prod.snd

/-- Assemble the 16-word block from the fixed observations and the free seed coordinates. -/
def seedBlock20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail20) : Vector Word 16 :=
  readWords 16 (prefixWords coeff initial a1 a2 a3 ++ seed.1.toList ++ [seed.2 ++ low, w14, w15])

private def residualInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    List (Word × Word) :=
  let seed := (seedBlock20 coeff initial a1 a2 a3 low w14 w15 source.1).toList
  ((List.range 20).map coeff).zip (seed ++ Schedule.fromResiduals seed source.2.toList)

/-- Extract the first twelve observations of a trajectory. -/
def trajectoryEarly20 (steps : List (Word × Word)) : Vector Word 12 :=
  readWords 12 (steps.map Prod.snd)

/-- Keep the six free observations and the upper 24 bits of a6. -/
def byteTailParams20 (early : Vector Word 12) : Vector Word 6 × BitVec 24 :=
  (#v[early[3], early[4], early[8], early[9], early[10], early[11]], early[5].extractLsb' 8 24)

private def offset15 (coeff : Nat → Word) (t : History) (free : Vector Word 6) : Word :=
  impliedWord (coeff 15) ⟨t.x5, t.x6, t.x7, free[5], free[4], free[3], free[2], 0⟩ t.x4

private def offset14 (coeff : Nat → Word) (t : History) (free : Vector Word 6) (a8 : Word) : Word :=
  impliedWord (coeff 14) ⟨t.x6, t.x7, free[5], free[4], free[3], free[2], a8, 0⟩ t.x5

private def offset13 (coeff : Nat → Word) (t : History) (free : Vector Word 6) (a8 a7 : Word) : Word :=
  impliedWord (coeff 13) ⟨t.x7, free[5], free[4], free[3], free[2], a8, a7, 0⟩ t.x6

/-- Solve for a8, a7, then the low byte of a6 using words 15, 14 and 13. -/
def byteTail20 (coeff : Nat → Word) (target : History) (a1 a2 a3 : Word)
    (free : Vector Word 6) (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    Vector Word 12 :=
  let a8 := offset15 coeff target free - w15
  let a7 := offset14 coeff target free a8 - w14
  let a6 := high ++ ((offset13 coeff target free a8 a7).setWidth 8 - low)
  #v[a1, a2, a3, free[0], free[1], a6, a7, a8, free[2], free[3], free[4], free[5]]

private def targetInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail20) : List (Word × Word) :=
  inputs20 coeff initial dest.1 (byteTail20 coeff dest.1 a1 a2 a3 dest.2.1 dest.2.2 low w14 w15)

private def decodeWords (words : List Word) : SeedTail20 × Vector Word 4 :=
  ((readWords 10 ((words.drop 3).take 10), (words.getD 13 0).extractLsb' 8 24),
    readWords 4 (Schedule.residuals (words.take 16) (words.drop 16)))

/-- Extend the seed by four additive residuals and read off the 472 target bits. -/
def forwardResidual20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) : TargetTail20 :=
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  (historyOf (run (stateOf initial) inputs),
    byteTailParams20 (trajectoryEarly20 (observedSteps (stateOf initial) inputs)))

def inverseResidual20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail20) : SeedTail20 × Vector Word 4 :=
  decodeWords ((targetInputs coeff initial a1 a2 a3 low w14 w15 dest).map Prod.snd)

private theorem observedSteps_fst (s : State) (inputs : List (Word × Word)) :
    (observedSteps s inputs).map Prod.fst = inputs.map Prod.fst := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih => simp only [observedSteps, List.map_cons, ih]

private theorem runHistory_chronological (initial : History) (steps : List (Word × Word)) :
    (runHistory initial steps).coordinates.reverse =
      (initial.coordinates.reverse ++ steps.map Prod.snd).drop steps.length := by
  induction steps generalizing initial with
  | nil => rfl
  | cons step steps ih =>
    rw [runHistory, ih]
    rfl

private theorem inputs20_observed_complete (coeff : Nat → Word) (initial target : History)
    (inputs : List (Word × Word))
    (hcoeff : inputs.map Prod.fst = (List.range 20).map coeff)
    (htarget : run (stateOf initial) inputs = stateOf target) :
    let steps := observedSteps (stateOf initial) inputs
    inputs20 coeff initial target (trajectoryEarly20 steps) = inputs := by
  let steps := observedSteps (stateOf initial) inputs
  have hc : steps.map Prod.fst = (List.range 20).map coeff :=
    (observedSteps_fst ..).trans hcoeff
  have hlen : steps.length = 20 := by simpa using congrArg List.length hc
  have ht : runHistory initial steps = target := by
    simpa only [steps, impliedInputs_observedSteps, htarget, historyOf_stateOf] using
      (congrArg historyOf (run_impliedInputs initial steps)).symm
  have hp : steps.take 12 = List.ofFn (fun i : Fin 12 => (coeff i, (trajectoryEarly20 steps)[i.val])) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi20 : i < steps.length := Nat.lt_of_lt_of_le hi (List.length_take_le' ..)
    have hf := congrArg (fun ws : List Word => ws[i]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi20,
      List.getElem?_range (by simpa only [hlen] using hi20), Option.map_some, Option.some.injEq] at hf
    simp only [List.getElem_take, List.getElem_ofFn, trajectoryEarly20, readWords, Vector.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi20, Option.map_some,
      Option.getD_some, ← hf]
  have hs : steps.drop 12 = suffix (constants20 coeff) target := by
    have hf : (steps.drop 12).map Prod.fst = (suffix (constants20 coeff) target).map Prod.fst := by
      rw [List.map_drop, hc]
      rfl
    have hw := runHistory_chronological initial steps
    have hb : (steps.drop 12).map Prod.snd = (suffix (constants20 coeff) target).map Prod.snd := by
      rw [ht, hlen, List.drop_append] at hw
      exact (List.map_drop ..).trans hw.symm
    exact ((by simpa only [List.unzip_fst, List.unzip_snd, hf, hb] using
      (List.zip_unzip (steps.drop 12)).symm) : steps.drop 12 = _).trans
      (by simpa only [List.unzip_fst, List.unzip_snd] using List.zip_unzip (suffix (constants20 coeff) target))
  change impliedInputs initial (observations20 coeff target (trajectoryEarly20 steps)) = inputs
  refine (congrArg (impliedInputs initial) ?_).trans (impliedInputs_observedSteps initial inputs)
  change (List.ofFn (fun i : Fin 12 => (coeff i, (trajectoryEarly20 steps)[i.val]))) ++
    suffix (constants20 coeff) target = steps
  rw [← hp, ← hs, List.take_append_drop]

private theorem word20_offsets (coeff : Nat → Word) (initial t : History) (early : Vector Word 12) :
    let free := (byteTailParams20 early).1
    let w := word20 coeff initial t early
    w 15 = offset15 coeff t free - early[7] ∧
    w 14 = offset14 coeff t free early[7] - early[6] ∧
    w 13 = offset13 coeff t free early[7] early[6] - early[5] := by
  let f := (byteTailParams20 early).1
  exact ⟨impliedWord_oldest (coeff 15) ⟨t.x5, t.x6, t.x7, f[5], f[4], f[3], f[2], 0⟩ t.x4 early[7],
    impliedWord_oldest (coeff 14) ⟨t.x6, t.x7, f[5], f[4], f[3], f[2], early[7], 0⟩ t.x5 early[6],
    impliedWord_oldest (coeff 13) ⟨t.x7, f[5], f[4], f[3], f[2], early[7], early[6], 0⟩ t.x6 early[5]⟩

private theorem low_sub (x y : Word) : (x - y).setWidth 8 = x.setWidth 8 - y.setWidth 8 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide : 8 ≤ 32),
    BitVec.setWidth_neg_of_le (by decide : 8 ≤ 32)]

private theorem sub_swap {n : Nat} {x y z : BitVec n} (h : x - y = z) : x - z = y := by
  exact BitVec.sub_eq_iff_eq_add.mpr
    ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm _ _))

private theorem byteTail_roundTrip (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (low : BitVec 8) (w14 w15 : Word)
    (hp : let w := word20 coeff initial target early
          (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15) :
    byteTail20 coeff target early[0] early[1] early[2]
      (byteTailParams20 early).1 (byteTailParams20 early).2 low w14 w15 = early := by
  let free := (byteTailParams20 early).1
  let d15 := offset15 coeff target free
  let d14 := offset14 coeff target free early[7]
  let d13 := offset13 coeff target free early[7] early[6]
  have hw := word20_offsets coeff initial target early
  have h8 : d15 - w15 = early[7] := sub_swap (hw.1.symm.trans hp.2.2)
  have h7 : d14 - w14 = early[6] := sub_swap (hw.2.1.symm.trans hp.2.1)
  have h6low : d13.setWidth 8 - low = early[5].setWidth 8 := sub_swap
    ((low_sub d13 early[5]).symm.trans ((congrArg (BitVec.setWidth 8) hw.2.2).symm.trans hp.1))
  have h6 : early[5].extractLsb' 8 24 ++ (d13.setWidth 8 - low) = early[5] :=
    (congrArg (fun b : BitVec 8 => early[5].extractLsb' 8 24 ++ b) h6low).trans
      (BitVec.eq_extractLsb'_append_extractLsb' early[5] 24 (by decide)).symm
  change #v[early[0], early[1], early[2], early[3], early[4],
    early[5].extractLsb' 8 24 ++ ((offset13 coeff target free (d15 - w15)
      (offset14 coeff target free (d15 - w15) - w14)).setWidth 8 - low),
    offset14 coeff target free (d15 - w15) - w14, d15 - w15,
    early[8], early[9], early[10], early[11]] = early
  rw [h8, h7, h6]
  exact Vector.ofFn_getElem

private theorem ofFn_getD (words : List Word) (n : Nat) (hlen : words.length = n) :
    List.ofFn (fun i : Fin n => words.getD i.val 0) = words := by
  subst n
  simp [List.getD_eq_getElem?_getD]

private theorem toList_readWords (words : List Word) (n : Nat) (hlen : words.length = n) :
    (readWords n words).toList = words := by
  simpa only [readWords, Vector.toList_ofFn] using ofFn_getD words n hlen

private theorem seedBlock_words (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail20) :
    (seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed).toList =
      prefixWords coeff initial a1 a2 a3 ++ seed.1.toList ++ [seed.2 ++ low, w14, w15] := by
  exact toList_readWords _ _ (by simp [prefixWords, impliedInputs])

private theorem length_fromResiduals (window ds : List Word) :
    (Schedule.fromResiduals window ds).length = ds.length := by
  induction ds generalizing window <;> simp [Schedule.fromResiduals, *]

private theorem length_residuals (window ws : List Word) :
    (Schedule.residuals window ws).length = ws.length := by
  induction ws generalizing window <;> simp [Schedule.residuals, *]

private theorem residualInputs_words (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    let seed := (seedBlock20 coeff initial a1 a2 a3 low w14 w15 source.1).toList
    (residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.snd =
      seed ++ Schedule.fromResiduals seed source.2.toList := by
  exact List.map_snd_zip (by simp [length_fromResiduals])

private theorem residualInputs_coeff (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    (residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.fst =
      (List.range 20).map coeff := by
  exact List.map_fst_zip (by simp [length_fromResiduals])

private theorem residualInputs_early (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    let early := trajectoryEarly20 (observedSteps (stateOf initial)
      (residualInputs coeff initial a1 a2 a3 low w14 w15 source))
    early[0] = a1 ∧ early[1] = a2 ∧ early[2] = a3 := by
  let ws := (seedBlock20 coeff initial a1 a2 a3 low w14 w15 source.1).toList
  let rest := ((List.range 20).drop 3 |>.map coeff).zip
    (source.1.1.toList ++ [source.1.2 ++ low, w14, w15] ++ Schedule.fromResiduals ws source.2.toList)
  have heq : residualInputs coeff initial a1 a2 a3 low w14 w15 source =
      impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)] ++ rest := by
    simp only [residualInputs, rest, ws, seedBlock_words, prefixWords, List.append_assoc]
    rfl
  rw [heq]
  simp only [impliedInputs, List.cons_append, List.nil_append, observedSteps,
    round_impliedWord, stateOf_push_a]
  exact ⟨rfl, rfl, rfl⟩

private theorem residualInputs_padding (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    let w := fun i => ((residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.snd).getD i 0
    (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 := by
  simp [residualInputs_words, seedBlock_words, prefixWords, impliedInputs, List.append_assoc,
    List.getD_eq_getElem?_getD, List.getElem?_append_right]
  exact (BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32)).trans BitVec.extractLsb'_append_eq_right

private theorem targetInputs_forward (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    targetInputs coeff initial a1 a2 a3 low w14 w15
      (forwardResidual20 coeff initial a1 a2 a3 low w14 w15 source) =
    residualInputs coeff initial a1 a2 a3 low w14 w15 source := by
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  let target := historyOf (run (stateOf initial) inputs)
  let early := trajectoryEarly20 (observedSteps (stateOf initial) inputs)
  have hrep : inputs20 coeff initial target early = inputs :=
    inputs20_observed_complete _ _ _ _ (residualInputs_coeff ..) (stateOf_historyOf _).symm
  have hp := residualInputs_padding coeff initial a1 a2 a3 low w14 w15 source
  have ha := residualInputs_early coeff initial a1 a2 a3 low w14 w15 source
  have ht := byteTail_roundTrip coeff initial target early low w14 w15
    (by simpa only [word20, hrep] using hp)
  change inputs20 coeff initial target
    (byteTail20 coeff target a1 a2 a3 (byteTailParams20 early).1 (byteTailParams20 early).2 low w14 w15) = inputs
  rw [ha.1, ha.2.1, ha.2.2] at ht
  exact (congrArg (inputs20 coeff initial target) ht).trans hrep

private theorem decode_residualInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    decodeWords ((residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.snd) =
      source := by
  rcases source with ⟨⟨free, high⟩, ds⟩
  simp only [residualInputs_words, decodeWords, List.take_left' Vector.length_toList,
    List.drop_left' Vector.length_toList, Schedule.residuals_fromResiduals, Prod.mk.injEq,
    ← Vector.toList_inj, toList_readWords _ _ Vector.length_toList, and_true]
  simp [seedBlock_words, prefixWords, impliedInputs, List.append_assoc,
    List.getD_eq_getElem?_getD, toList_readWords _ _ Vector.length_toList]
  exact BitVec.extractLsb'_append_eq_left

theorem inverse_forwardResidual20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail20 × Vector Word 4) :
    inverseResidual20 coeff initial a1 a2 a3 low w14 w15
      (forwardResidual20 coeff initial a1 a2 a3 low w14 w15 source) = source := by
  simp only [inverseResidual20, targetInputs_forward, decode_residualInputs]

private theorem inputs20_coefficients (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) :
    (inputs20 coeff initial target early).map Prod.fst = (List.range 20).map coeff := by
  rfl

private theorem byteTail_params (coeff : Nat → Word) (target : History) (a1 a2 a3 : Word)
    (free : Vector Word 6) (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    byteTailParams20 (byteTail20 coeff target a1 a2 a3 free high low w14 w15) =
      (free, high) := by
  exact Prod.ext Vector.ofFn_getElem BitVec.extractLsb'_append_eq_left

private theorem byteTail_words (coeff : Nat → Word) (initial target : History) (a1 a2 a3 : Word)
    (free : Vector Word 6) (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    let w := word20 coeff initial target (byteTail20 coeff target a1 a2 a3 free high low w14 w15)
    (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 := by
  let early := byteTail20 coeff target a1 a2 a3 free high low w14 w15
  have hf : (byteTailParams20 early).1 = free :=
    congrArg Prod.fst (byteTail_params coeff target a1 a2 a3 free high low w14 w15)
  have hw := word20_offsets coeff initial target early
  change (word20 coeff initial target early 13).setWidth 8 = low ∧
    word20 coeff initial target early 14 = w14 ∧ word20 coeff initial target early 15 = w15
  rw [hw.2.2, hw.2.1, hw.1, hf, low_sub]
  let a8 := offset15 coeff target free - w15
  let a7 := offset14 coeff target free a8 - w14
  let byte := (offset13 coeff target free a8 a7).setWidth 8 - low
  change (offset13 coeff target free a8 a7).setWidth 8 - (high ++ byte).setWidth 8 = low ∧
    offset14 coeff target free a8 - a7 = w14 ∧ offset15 coeff target free - a8 = w15
  have hb : (high ++ byte).setWidth 8 = byte :=
    (BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32)).trans BitVec.extractLsb'_append_eq_right
  exact ⟨(congrArg ((offset13 coeff target free a8 a7).setWidth 8 - ·) hb).trans (sub_swap rfl),
    sub_swap rfl, sub_swap rfl⟩

private theorem observedEarly_inputs20 (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) :
    trajectoryEarly20 (observedSteps (stateOf initial) (inputs20 coeff initial target early)) = early := by
  simp only [inputs20, observedSteps_impliedInputs]
  change readWords 12
    ((List.ofFn fun i : Fin 12 => (coeff i, early[i.val])) ++ suffix (constants20 coeff) target |>.map Prod.snd) = early
  apply Vector.ext
  intro i hi
  have hleft : i < (List.ofFn (fun j : Fin 12 => (coeff j, early[j.val]))).length := by
    simpa only [List.length_ofFn] using hi
  simp only [readWords, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_append_left hleft, List.getElem?_ofFn, dite_eq_left hi, Option.map_some, Option.getD_some]

private theorem seedBlock_decode (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (words : List Word) (hlen : words.length = 20)
    (hprefix : words.take 3 = prefixWords coeff initial a1 a2 a3)
    (hpad : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15) :
    (seedBlock20 coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1).toList =
      words.take 16 := by
  have h10 : ((words.drop 3).take 10).length = 10 := by simp [hlen]
  have h13 : (words.getD 13 0).extractLsb' 8 24 ++ low = words.getD 13 0 :=
    (congrArg (fun b : BitVec 8 => (words.getD 13 0).extractLsb' 8 24 ++ b)
      hpad.1).symm.trans (BitVec.eq_extractLsb'_append_extractLsb' (words.getD 13 0) 24 (by decide)).symm
  simp only [seedBlock_words, decodeWords, toList_readWords _ _ h10, h13, ← hpad.2.1, ← hpad.2.2, ← hprefix]
  rw [← ofFn_getD words 20 hlen]
  rfl

private theorem residualInputs_inverse (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail20) :
    residualInputs coeff initial a1 a2 a3 low w14 w15
      (inverseResidual20 coeff initial a1 a2 a3 low w14 w15 dest) =
    targetInputs coeff initial a1 a2 a3 low w14 w15 dest := by
  let inputs := targetInputs coeff initial a1 a2 a3 low w14 w15 dest
  let words := inputs.map Prod.snd
  have hc : inputs.map Prod.fst = (List.range 20).map coeff := inputs20_coefficients ..
  have hlen : words.length = 20 := rfl
  have hp : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15 :=
    byteTail_words coeff initial dest.1 a1 a2 a3 dest.2.1 dest.2.2 low w14 w15
  have hseed := seedBlock_decode coeff initial a1 a2 a3 low w14 w15 words hlen rfl hp
  have hres : (Schedule.residuals (words.take 16) (words.drop 16)).length = 4 := by
    simp [length_residuals, hlen]
  have hzip : ((List.range 20).map coeff).zip words = inputs := by
    simpa only [List.unzip_fst, List.unzip_snd, hc, words] using List.zip_unzip inputs
  change ((List.range 20).map coeff).zip
    ((seedBlock20 coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1).toList ++
      Schedule.fromResiduals (seedBlock20 coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1).toList
        (decodeWords words).2.toList) = inputs
  simp only [hseed, show (decodeWords words).2.toList = _ from toList_readWords _ _ hres,
    Schedule.fromResiduals_residuals, List.take_append_drop, hzip]

theorem forward_inverseResidual20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail20) :
    forwardResidual20 coeff initial a1 a2 a3 low w14 w15
      (inverseResidual20 coeff initial a1 a2 a3 low w14 w15 dest) = dest := by
  simp only [forwardResidual20, residualInputs_inverse, targetInputs, observedEarly_inputs20,
    byteTail_params, inputs20_hits_target, historyOf_stateOf, Prod.eta]

private theorem residuals_eq_zero_iff (words : List Word) (hlen : words.length = 20) :
    Schedule.residuals (words.take 16) (words.drop 16) = List.replicate 4 0 ↔
    fourEquations (fun i => words.getD i 0) := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin 20 → Word, List.ofFn w = words := ⟨_, ofFn_getD words 20 hlen⟩
  change [w 16 - scheduleWord (w 14) (w 9) (w 1) (w 0),
    w 17 - scheduleWord (w 15) (w 10) (w 2) (w 1),
    w 18 - scheduleWord (w 16) (w 11) (w 3) (w 2),
    w 19 - scheduleWord (w 17) (w 12) (w 4) (w 3)] = [0, 0, 0, 0] ↔
      scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
      scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
      scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19
  simp only [List.cons.injEq, BitVec.sub_eq_iff_eq_add, and_true]
  have hz (x : Word) : (0 : Word) + x = x := BitVec.zero_add x
  simp only [hz, eq_comm]

private theorem decodeWords_zero_iff (words : List Word) (hlen : words.length = 20) :
    (decodeWords words).2 = #v[0, 0, 0, 0] ↔ fourEquations (fun i => words.getD i 0) := by
  have hl : (Schedule.residuals (words.take 16) (words.drop 16)).length = 4 := by
    simp [length_residuals, hlen]
  rw [← Vector.toList_inj]
  exact ((congrArg (· = #v[0, 0, 0, 0].toList)
    (toList_readWords _ _ hl)).to_iff).trans (residuals_eq_zero_iff words hlen)

theorem inverseResidual20_zero_iff_valid20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail20) :
    let early := byteTail20 coeff dest.1 a1 a2 a3 dest.2.1 dest.2.2 low w14 w15
    (inverseResidual20 coeff initial a1 a2 a3 low w14 w15 dest).2 = #v[0, 0, 0, 0] ↔
      valid20 coeff initial dest.1 early low w14 w15 := by
  let early := byteTail20 coeff dest.1 a1 a2 a3 dest.2.1 dest.2.2 low w14 w15
  change (decodeWords ((inputs20 coeff initial dest.1 early).map Prod.snd)).2 = _ ↔
    valid20 coeff initial dest.1 early low w14 w15
  rw [decodeWords_zero_iff _ rfl]
  exact ⟨fun h => ⟨(byteTail_words ..).1, (byteTail_words ..).2.1, (byteTail_words ..).2.2, h⟩,
    fun h => h.2.2.2⟩

private theorem block20_words (coeff : Nat → Word) (initial target : History) (early : Vector Word 12) :
    (block20 coeff initial target early).toList = ((inputs20 coeff initial target early).map Prod.snd).take 16 := by
  change (readWords 16 (((inputs20 coeff initial target early).map Prod.snd).take 16)).toList = _
  exact toList_readWords _ _ rfl

private theorem inputs_eq_rolling_iff (coeff : Nat → Word) (initial target : History) (early : Vector Word 12) :
    inputs20 coeff initial target early =
      ((List.range 20).map coeff).zip (Schedule.rolling 4 (block20 coeff initial target early)) ↔
    fourEquations (word20 coeff initial target early) := by
  let inputs := inputs20 coeff initial target early
  let words := inputs.map Prod.snd
  let b := block20 coeff initial target early
  have hc : inputs.map Prod.fst = (List.range 20).map coeff := inputs20_coefficients ..
  have hzip : ((List.range 20).map coeff).zip words = inputs := by
    simpa only [List.unzip_fst, List.unzip_snd, hc, words] using List.zip_unzip inputs
  have hb : b.toList = words.take 16 := block20_words ..
  change inputs = _ ↔ fourEquations (fun i => words.getD i 0)
  rw [← residuals_eq_zero_iff words rfl, ← hb, Schedule.residuals_zero_iff_rolling,
    hb, List.take_append_drop]
  exact ⟨fun h => (congrArg (List.map Prod.snd) h).trans
    (List.map_snd_zip (by simp [Schedule.rolling_length])),
    fun h => hzip.symm.trans (congrArg (((List.range 20).map coeff).zip) h)⟩

private theorem run_eq_foldl (initial : State) (inputs : List (Word × Word)) :
    run initial inputs = inputs.foldl (fun s kw => round kw.1 kw.2 s) initial := by
  induction inputs generalizing initial with
  | nil => rfl
  | cons input rest ih => exact ih _

private theorem run_zip_coeff (coeff : Nat → Word) (initial : State) (words : List Word) :
    run initial (((List.range words.length).map coeff).zip words) =
      (words.mapIdx fun i w => (coeff i, w)).foldl (fun s kw => round kw.1 kw.2 s) initial := by
  have hzip : ((List.range words.length).map coeff).zip words =
      words.mapIdx (fun i w => (coeff i, w)) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [hzip, run_eq_foldl]

private theorem block20_getElem (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (i : Nat) (hi : i < 16) :
    (block20 coeff initial target early)[i] = word20 coeff initial target early i := by
  simp only [block20, readWords, Vector.getElem_ofFn, word20]

theorem valid20_scheduledState4 (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (low : BitVec 8) (w14 w15 : Word)
    (h : valid20 coeff initial target early low w14 w15) :
    let b := block20 coeff initial target early
    Schedule.scheduledState 4 b coeff (stateOf initial) = stateOf target ∧
      b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 := by
  let b := block20 coeff initial target early
  have hr := (inputs_eq_rolling_iff coeff initial target early).mpr h.2.2.2
  have hs := run_zip_coeff coeff (stateOf initial) (Schedule.rolling 4 b)
  rw [Schedule.rolling_length] at hs
  have hit := inputs20_hits_target coeff initial target early
  rw [hr] at hit
  change Schedule.scheduledState 4 b coeff (stateOf initial) =
    stateOf target ∧ b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15
  exact ⟨hs.symm.trans hit, by
    simpa only [b, block20_getElem] using And.intro h.1 (And.intro h.2.1 h.2.2.1)⟩

theorem rolling20_recover (coeff : Nat → Word) (initial target : History)
    (seed : Vector Word 16) (low : BitVec 8) (w14 w15 : Word)
    (hpadding : seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15)
    (htarget : Schedule.scheduledState 4 seed coeff (stateOf initial) = stateOf target) :
    let inputs := ((List.range 20).map coeff).zip (Schedule.rolling 4 seed)
    let early := trajectoryEarly20 (observedSteps (stateOf initial) inputs)
    valid20 coeff initial target early low w14 w15 ∧
      inputs20 coeff initial target early = inputs ∧ block20 coeff initial target early = seed := by
  let words := Schedule.rolling 4 seed
  let inputs := ((List.range 20).map coeff).zip words
  let early := trajectoryEarly20 (observedSteps (stateOf initial) inputs)
  have hc : inputs.map Prod.fst = (List.range 20).map coeff :=
    List.map_fst_zip (by simp [words, Schedule.rolling_length])
  have hw : inputs.map Prod.snd = words :=
    List.map_snd_zip (by simp [words, Schedule.rolling_length])
  have hr : run (stateOf initial) inputs = stateOf target := by
    simpa only [words, Schedule.rolling_length, Schedule.scheduledState] using
      (run_zip_coeff coeff (stateOf initial) words).trans htarget
  have hrep : inputs20 coeff initial target early = inputs :=
    inputs20_observed_complete _ _ _ _ hc hr
  have hb : block20 coeff initial target early = seed := by
    apply Vector.toList_inj.mp
    rw [block20_words, hrep, hw]
    exact List.take_left' Vector.length_toList
  have heq : fourEquations (word20 coeff initial target early) :=
    (inputs_eq_rolling_iff coeff initial target early).mp (by simpa only [hb] using hrep)
  have hp := hpadding
  rw [← hb] at hp
  simp only [block20_getElem] at hp
  exact ⟨⟨hp.1, hp.2.1, hp.2.2, heq⟩, hrep, hb⟩

theorem seed_unique_target_tail20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (s1 s2 : SeedTail20)
    (h : forwardResidual20 coeff initial a1 a2 a3 low w14 w15 (s1, #v[0, 0, 0, 0]) =
      forwardResidual20 coeff initial a1 a2 a3 low w14 w15 (s2, #v[0, 0, 0, 0])) : s1 = s2 := by
  simpa only [inverse_forwardResidual20] using
    congrArg (fun d => (inverseResidual20 coeff initial a1 a2 a3 low w14 w15 d).1) h

private theorem residualInputs_zero (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail20) :
    let b := seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed
    residualInputs coeff initial a1 a2 a3 low w14 w15 (seed, #v[0, 0, 0, 0]) =
      ((List.range 20).map coeff).zip (Schedule.rolling 4 b) := by
  let b := seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed
  have h := (Schedule.residuals_zero_iff_rolling b
    (Schedule.fromResiduals b.toList (List.replicate 4 0)) 4).mp
    (Schedule.residuals_fromResiduals b.toList _)
  exact congrArg (((List.range 20).map coeff).zip) h

private theorem forwardResidual20_zero_target (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail20) :
    (forwardResidual20 coeff initial a1 a2 a3 low w14 w15 (seed, #v[0, 0, 0, 0])).1 =
      historyOf (Schedule.scheduledState 4 (seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed)
        coeff (stateOf initial)) := by
  let b := seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed
  have hr : run (stateOf initial) (((List.range 20).map coeff).zip (Schedule.rolling 4 b)) =
      Schedule.scheduledState 4 b coeff (stateOf initial) := by
    simpa only [Schedule.rolling_length, Schedule.scheduledState] using
      run_zip_coeff coeff (stateOf initial) (Schedule.rolling 4 b)
  simp only [forwardResidual20, residualInputs_zero, hr, b]

/-- Count valid target tails in a complete enumeration of histories and free coordinates. -/
theorem count_valid_tails20_eq_seed_count (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seeds : List SeedTail20) (dests : List TargetTail20)
    (hseeds : seeds.Nodup) (hdests : dests.Nodup)
    (allSeeds : ∀ seed, seed ∈ seeds) (allDests : ∀ dest, dest ∈ dests) :
    (dests.countP fun dest => decide (valid20 coeff initial dest.1
      (byteTail20 coeff dest.1 a1 a2 a3 dest.2.1 dest.2.2 low w14 w15) low w14 w15)) =
      seeds.length := by
  let forward := forwardResidual20 coeff initial a1 a2 a3 low w14 w15
  let inverse := inverseResidual20 coeff initial a1 a2 a3 low w14 w15
  let encode := fun seed : SeedTail20 => forward (seed, #v[0, 0, 0, 0])
  have hleft (seed : SeedTail20) : inverse (encode seed) = (seed, #v[0, 0, 0, 0]) :=
    inverse_forwardResidual20 coeff initial a1 a2 a3 low w14 w15 _
  have hright (dest : TargetTail20) : forward (inverse dest) = dest :=
    forward_inverseResidual20 coeff initial a1 a2 a3 low w14 w15 dest
  have hn : (seeds.map encode).Nodup := List.pairwise_map.mpr (hseeds.imp (fun ne eq =>
    ne (seed_unique_target_tail20 coeff initial a1 a2 a3 low w14 w15 _ _ eq)))
  rw [List.countP_eq_length_filter, ← List.length_map (f := encode)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hdests) hn).2 ?_)
  intro dest
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, allDests dest, true_and,
    ← inverseResidual20_zero_iff_valid20 coeff initial a1 a2 a3 low w14 w15 dest]
  change (inverse dest).2 = _ ↔ _
  exact ⟨fun hz =>
    have hp : ((inverse dest).1, #v[0, 0, 0, 0]) = inverse dest := Prod.ext rfl hz.symm
    ⟨(inverse dest).1, allSeeds _, (congrArg forward hp).trans (hright dest)⟩,
    fun ⟨seed, _, h⟩ =>
      (congrArg (fun t => (inverse t).2) h).symm.trans (congrArg Prod.snd (hleft seed))⟩

/-- Distinct seeds in one scheduled fiber have distinct free target coordinates. -/
theorem fiber_card_le_tails20 (coeff : Nat → Word) (initial target : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seeds : List SeedTail20) (tails : List (Vector Word 6 × BitVec 24))
    (hseeds : seeds.Nodup)
    (hfiber : ∀ seed ∈ seeds, Schedule.scheduledState 4
      (seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed) coeff (stateOf initial) = stateOf target)
    (allTails : ∀ tail, tail ∈ tails) :
    seeds.length ≤ tails.length := by
  let encode := fun s : SeedTail20 => forwardResidual20 coeff initial a1 a2 a3 low w14 w15
    (s, #v[0, 0, 0, 0])
  have ht (s) (hs : s ∈ seeds) : (encode s).1 = target := by
    simp only [encode, forwardResidual20_zero_target, hfiber s hs, historyOf_stateOf]
  have hn : (seeds.map (fun s => (encode s).2)).Nodup :=
    List.pairwise_map.mpr (hseeds.imp_of_mem fun hs ht' hne eq =>
      hne (seed_unique_target_tail20 coeff initial a1 a2 a3 low w14 w15 _ _
        (Prod.ext ((ht _ hs).trans (ht _ ht').symm) eq)))
  simpa only [List.length_map] using hn.length_le_of_subset (fun _ _ => allTails _)

theorem support_card_ge_of_uniform_upper (counts : List Nat) (U : Nat) (hb : ∀ c ∈ counts, c ≤ U) :
    counts.sum ≤ U * counts.countP (fun c => decide (0 < c)) := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    have h := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    by_cases hc : 0 < c
    · simpa [List.countP_cons, hc, Nat.mul_add, Nat.add_comm] using Nat.add_le_add (hb c (by simp)) h
    · simpa [List.countP_cons, show c = 0 by omega] using h

theorem collision_sum_le_of_uniform_upper (counts : List Nat) (U : Nat) (hb : ∀ c ∈ counts, c ≤ U) :
    (counts.map fun c => c * c).sum ≤ U * counts.sum := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using
      Nat.add_le_add (Nat.mul_le_mul_right c (hb c (by simp)))
        (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))

private theorem square_gap (a b : Nat) : a * b + a * b ≤ a * a + b * b := by
  have ordered (x y : Nat) (h : x ≤ y) : x * y + x * y ≤ x * x + y * y := by
    obtain ⟨d, rfl⟩ := Nat.le.dest h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d x]
    omega
  exact (Nat.le_total a b).elim (ordered a b)
    (fun h => by simpa only [Nat.mul_comm b a, Nat.add_comm (b * b) (a * a)] using ordered b a h)

private theorem weighted_square (counts : List Nat) (x y : Nat) :
    (x * y + x * y) * counts.sum ≤
      counts.countP (fun c => decide (0 < c)) * (x * x) + (counts.map fun c => c * c).sum * (y * y) := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    by_cases hc : 0 < c
    · have h := square_gap x (y * c)
      have hmul : y * c * (y * c) = c * c * (y * y) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      rw [hmul, ← Nat.mul_assoc x y c] at h
      rw [Nat.add_mul] at ih
      simp only [List.countP_cons, hc, decide_true, ite_true, List.map_cons, List.sum_cons,
        Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    · simpa [List.countP_cons, show c = 0 by omega] using ih

theorem support_card_ge_cauchy_schwarz (counts : List Nat) :
    counts.sum * counts.sum ≤ counts.countP (fun c => decide (0 < c)) * (counts.map fun c => c * c).sum := by
  let n := counts.countP (fun c => decide (0 < c))
  let s := counts.sum
  let q := (counts.map fun c => c * c).sum
  change s * s ≤ n * q
  by_cases hn : n = 0
  · have hw (c : Nat) (hc : c ∈ counts) : c = 0 := by
      simpa using List.countP_eq_zero.mp hn c hc
    have hm : counts.map id = counts.map (fun _ => 0) := List.map_congr_left hw
    have hs : s = 0 := by
      simpa [s, List.map_const'] using congrArg List.sum hm
    simp [hs]
  · have h : n * (s * s) + n * (s * s) ≤ n * (s * s) + n * (n * q) := by
      have hw : (s * n + s * n) * s ≤ n * (s * s) + q * (n * n) := weighted_square counts s n
      simpa only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hw
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) (Nat.pos_of_ne_zero hn)

theorem nonempty_of_collision_lt (counts : List Nat) (N K : Nat) (hK : 1 < K)
    (hlen : counts.length = K) (hsum : counts.sum = N)
    (hlt : (counts.map fun c => c * c).sum * (K - 1) < N * N) :
    ∀ c ∈ counts, 0 < c := by
  intro c hc
  by_cases hp : 0 < c
  · exact hp
  · let m := counts.countP (fun c => decide (0 < c))
    have hm : m ≤ counts.length := List.countP_le_length
    have hne : m ≠ counts.length := fun h =>
      hp (by simpa using List.countP_eq_length.mp h c hc)
    have hbound : m ≤ K - 1 := by omega
    have hcs := support_card_ge_cauchy_schwarz counts
    rw [hsum] at hcs
    have hh := Nat.mul_le_mul_right (counts.map fun c => c * c).sum hbound
    exact False.elim (Nat.not_le_of_lt hlt
      (Nat.le_trans hcs (by simpa only [Nat.mul_comm (K - 1)] using hh)))

section
set_option exponentiation.threshold 472

theorem reachable_slice_20_lower_bound (counts : List Nat) (htotal : counts.sum = 2 ^ 344)
    (hb : ∀ c ∈ counts, c ≤ 2 ^ 216) :
    2 ^ 128 ≤ counts.countP (fun c => decide (0 < c)) := by
  have h := support_card_ge_of_uniform_upper counts (2 ^ 216) hb
  rw [htotal, show (2 : Nat) ^ 344 = 2 ^ 216 * 2 ^ 128 from Nat.pow_add 2 216 128] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

theorem mean_tail_counts20 :
    (2 : Nat) ^ 344 = 2 ^ 256 * 2 ^ 88 ∧
    (2 : Nat) ^ 88 * 2 ^ 128 = 2 ^ 216 ∧
    (2 : Nat) ^ 344 = 2 ^ 96 * 2 ^ 248 ∧
    (2 : Nat) ^ 440 = 2 ^ 96 * 2 ^ 344 ∧
    (2 : Nat) ^ 344 = 2 ^ 80 * 2 ^ 264 ∧
    (2 : Nat) ^ 440 = 2 ^ 80 * 2 ^ 360 := by
  exact ⟨Nat.pow_add 2 256 88, (Nat.pow_add 2 88 128).symm, Nat.pow_add 2 96 248,
    Nat.pow_add 2 96 344, Nat.pow_add 2 80 264, Nat.pow_add 2 80 360⟩

end

/-- Round 21 passes the preceding e, f and g into f, g and h. -/
theorem valid20_step21_tail_registers (coeff : Nat → Word) (initial target20 : State)
    (early : Vector Word 12) (low : BitVec 8) (w14 w15 : Word)
    (h : valid20 coeff (historyOf initial) (historyOf target20) early low w14 w15) :
    let b := block20 coeff (historyOf initial) (historyOf target20) early
    let s21 := ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 21
    s21.f = target20.e ∧ s21.g = target20.f ∧ s21.h = target20.g := by
  let b := block20 coeff (historyOf initial) (historyOf target20) early
  have hs : Schedule.scheduledState 4 b coeff initial = target20 := by
    simpa only [stateOf_historyOf] using
      (valid20_scheduledState4 coeff (historyOf initial) (historyOf target20) early low w14 w15 h).1
  rw [ReferenceRoundState.scheduledState_eq_state_add] at hs
  change ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 20 = target20 at hs
  dsimp only
  rw [ReferenceRoundState.state, hs]
  exact ⟨rfl, rfl, rfl⟩

private def predecessorHistory (target : History) (a13 : Word) : History :=
  ⟨target.x1, target.x2, target.x3, target.x4, target.x5, target.x6, target.x7, a13⟩

private def predecessorEarly (early : Vector Word 12) (a6 : Word) : Vector Word 12 :=
  #v[early[0], early[1], early[2], early[3], early[4], a6, early[5], early[6],
    early[7], early[8], early[9], early[10]]

private theorem inputs21_split (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    let prev := predecessorHistory target early[11]
    inputs21 coeff initial early a6 target =
      inputs20 coeff initial prev (predecessorEarly early a6) ++
        [(coeff 20, impliedWord (coeff 20) prev target.x0)] := by
  rfl

private theorem word21_prefix (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (i : Nat) (hi : i < 20) :
    word21 coeff initial target early a6 i =
      word20 coeff initial (predecessorHistory target early[11]) (predecessorEarly early a6) i := by
  simp only [word21, word20, inputs21_split, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i < (inputs20 coeff initial
      (predecessorHistory target early[11]) (predecessorEarly early a6)).length from hi), List.getElem?_map]

/-- A valid four-equation trajectory has the same inputs through round 20 as its scheduled predecessor. -/
theorem valid21FourEq_implies_exists_valid20 (coeff : Nat → Word) (initial target : State)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : Step21Measures.valid21FourEq coeff (historyOf initial) (historyOf target) early a6 low w14 w15) :
    ∃ (target20 : State) (early20 : Vector Word 12),
      valid20 coeff (historyOf initial) (historyOf target20) early20 low w14 w15 ∧
      (inputs21 coeff (historyOf initial) early a6 (historyOf target)).take 20 =
        inputs20 coeff (historyOf initial) (historyOf target20) early20 ∧
      target20.e = target.f ∧ target20.f = target.g ∧ target20.g = target.h := by
  let start := historyOf initial
  let finish := historyOf target
  let prev := predecessorHistory finish early[11]
  let early20 := predecessorEarly early a6
  let w := word21 coeff start finish early a6
  have hc : (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧ fourEquations w :=
    ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2.1, h.2.2, h.1.2.2.2.1, h.1.2.2.2.2⟩
  have hw (i : Nat) (hi : i < 20) : w i = word20 coeff start prev early20 i :=
    word21_prefix coeff start finish early a6 i hi
  have hv : valid20 coeff start prev early20 low w14 w15 := by
    simpa (disch := decide) only [valid20, fourEquations, hw] using hc
  have ht : (inputs21 coeff start early a6 finish).take 20 = inputs20 coeff start prev early20 := by
    rw [inputs21_split]
    exact List.take_left' rfl
  have hs : round (coeff 20) (impliedWord (coeff 20) prev finish.x0) (stateOf prev) = target :=
    (round_impliedWord (coeff 20) prev finish.x0).trans (stateOf_historyOf target)
  exact ⟨stateOf prev, early20, by simpa only [historyOf_stateOf] using hv,
    by simpa only [historyOf_stateOf] using ht,
    congrArg State.f hs, congrArg State.g hs, congrArg State.h hs⟩

private def tailWidth (n : Nat) : Nat := 32 * n + 24

private theorem tailWidth_succ (n : Nat) : 32 + tailWidth n = tailWidth (n + 1) := by
  simp only [tailWidth, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm]

private def unpackTail : (n : Nat) → BitVec (tailWidth n) → Vector Word n × BitVec 24
  | 0, x => (#v[], x)
  | n + 1, x =>
    let tail := unpackTail n (x.extractLsb' 0 (tailWidth n))
    (tail.1.push (x.extractLsb' (tailWidth n) 32), tail.2)

private def packTail : (n : Nat) → (Vector Word n × BitVec 24) → BitVec (tailWidth n)
  | 0, tail => tail.2
  | n + 1, tail => (tail.1.back ++ packTail n (tail.1.pop, tail.2)).cast (tailWidth_succ n)

private theorem append_extract_cast {hi lo n : Nat} (h : hi + lo = n) (x : BitVec n) :
    (x.extractLsb' lo hi ++ x.extractLsb' 0 lo).cast h = x := by
  subst n
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.add_sub_cancel_left] using
    congrArg BitVec.toNat (BitVec.eq_extractLsb'_append_extractLsb' x hi (by omega)).symm

private theorem pack_unpackTail (n : Nat) (x : BitVec (tailWidth n)) :
    packTail n (unpackTail n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unpackTail, packTail, Vector.pop_push, ih, Vector.back_eq_getElem,
      Nat.add_sub_cancel, Vector.getElem_push_last]
    exact append_extract_cast (tailWidth_succ n) x

private theorem unpack_packTail (n : Nat) (tail : Vector Word n × BitVec 24) :
    unpackTail n (packTail n tail) = tail := by
  induction n with
  | zero => exact Prod.ext Vector.eq_empty.symm rfl
  | succ n ih =>
    simp only [packTail, unpackTail, BitVec.extractLsb'_cast, BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_append_eq_left, ih, Vector.push_pop_back, Prod.eta]

private def allPackedTails (n : Nat) : List (Vector Word n × BitVec 24) :=
  (List.finRange (2 ^ tailWidth n)).map (fun i => unpackTail n (BitVec.ofFin i))

private theorem allPackedTails_length (n : Nat) :
    (allPackedTails n).length = 2 ^ tailWidth n := by
  simp only [allPackedTails, List.length_map, List.length_finRange]

private theorem mem_allPackedTails (n : Nat) (tail : Vector Word n × BitVec 24) :
    tail ∈ allPackedTails n :=
  List.mem_map.mpr ⟨(packTail n tail).toFin, List.mem_finRange _, unpack_packTail n tail⟩

private theorem allPackedTails_nodup (n : Nat) : (allPackedTails n).Nodup := by
  exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h eq =>
    h (by simpa only [pack_unpackTail] using
      congrArg (fun t => (packTail n t).toFin) eq)))

/-- The uniform bound on the size of every scheduled fiber in a slice. -/
theorem fiber_card_le_2pow216 (coeff : Nat → Word) (initial target : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seeds : List SeedTail20) (hseeds : seeds.Nodup)
    (hfiber : ∀ seed ∈ seeds, Schedule.scheduledState 4
      (seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed) coeff (stateOf initial) = stateOf target) :
    seeds.length ≤ 2 ^ 216 := by
  have h := fiber_card_le_tails20 coeff initial target a1 a2 a3 low w14 w15 seeds
    (allPackedTails 6) hseeds hfiber (mem_allPackedTails 6)
  simpa only [allPackedTails_length, tailWidth] using h

private theorem exists_nodup_members {α : Type} [DecidableEq α] (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, hn, hm⟩ := ih
    by_cases h : x ∈ ys
    · exact ⟨ys, hn, fun y => by
        rw [hm, List.mem_cons]
        exact ⟨Or.inr, fun h' => h'.elim (fun e => e.symm ▸ (hm x).mp h) id⟩⟩
    · exact ⟨x :: ys, List.nodup_cons.mpr ⟨h, hn⟩, fun y => by simp only [List.mem_cons, hm]⟩

set_option exponentiation.threshold 472 in
/-- Every slice contains at least 2^128 distinct scheduled target histories. -/
theorem reachable_histories20 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) :
    ∃ targets : List History, targets.Nodup ∧ 2 ^ 128 ≤ targets.length ∧ ∀ t,
      t ∈ targets ↔ ∃ seed : SeedTail20, Schedule.scheduledState 4
        (seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed) coeff (stateOf initial) = stateOf t := by
  let reached := fun seed : SeedTail20 => historyOf (Schedule.scheduledState 4
    (seedBlock20 coeff initial a1 a2 a3 low w14 w15 seed) coeff (stateOf initial))
  let seeds := allPackedTails 10
  obtain ⟨targets, htargets, hmem⟩ := exists_nodup_members (seeds.map reached)
  let fiber := fun t => seeds.filter (fun seed => reached seed == t)
  let counts := targets.map (fun t => (fiber t).length)
  have hc : ∀ seed ∈ seeds, reached seed ∈ targets :=
    fun s hs => (hmem _).mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have hsum : counts.sum = 2 ^ 344 := by
    simpa only [counts, fiber, ← List.countP_eq_length_filter, seeds, allPackedTails_length, tailWidth] using
      Step21Measures.sum_fiber_sizes_eq_card reached seeds targets htargets hc
  have hb : ∀ c ∈ counts, c ≤ 2 ^ 216 := by
    intro c hm
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
    apply fiber_card_le_2pow216 coeff initial t a1 a2 a3 low w14 w15 (fiber t)
      (List.Pairwise.filter _ (allPackedTails_nodup 10))
    intro seed hs
    have hh : reached seed = t := eq_of_beq (List.mem_filter.mp hs).2
    exact (stateOf_historyOf _).symm.trans (congrArg stateOf hh)
  have hcard := reachable_slice_20_lower_bound counts hsum hb
  have hlen : 2 ^ 128 ≤ targets.length := by
    simpa only [counts, List.length_map] using Nat.le_trans hcard List.countP_le_length
  refine ⟨targets, htargets, hlen, ?_⟩
  intro t
  rw [hmem, List.mem_map]
  exact ⟨fun ⟨s, _, hs⟩ => ⟨s, (stateOf_historyOf _).symm.trans (congrArg stateOf hs)⟩,
    fun ⟨s, hs⟩ => ⟨s, mem_allPackedTails 10 s,
      (congrArg historyOf hs).trans (historyOf_stateOf t)⟩⟩

end WordRecurrences.Step21FourEqBounds
