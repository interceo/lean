import Meet21
import Trajectory21Complete
import Schedule
import Q0Fiber

namespace WordRecurrences.Step21Measures

open Schedule21

/-- The ten free seed words and the upper 24 bits of word 13. -/
abbrev SeedTail21 := Vector Word 10 × BitVec 24

/-- A final history and the parameters of its byte-shaped tail. -/
abbrev TargetTail21 := History × (Vector Word 7 × BitVec 24)

private def prefixWords (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word) :
    List Word :=
  (impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)]).map Prod.snd

private def seedWords (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail21) : List Word :=
  prefixWords coeff initial a1 a2 a3 ++ seed.1.toList ++ [seed.2 ++ low, w14, w15]

private def residualInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) :
    List (Word × Word) :=
  let seed := seedWords coeff initial a1 a2 a3 low w14 w15 source.1
  ((List.range 21).map coeff).zip (seed ++ Schedule.fromResiduals seed source.2.toList)

private def observedTail (steps : List (Word × Word)) : Vector Word 10 :=
  let a := fun i => (steps.getD i (0, 0)).2
  #v[a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12]

private def tailInputs (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (tail : Vector Word 10) : List (Word × Word) :=
  let right := meetRightContext21 a3 tail
  inputs21 coeff initial (meetEarly21 (a1, a2) right) right[3] target

private def targetInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail21) : List (Word × Word) :=
  tailInputs coeff initial dest.1 a1 a2 a3
    (meetByteTail21 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)

private def readWords (n : Nat) (words : List Word) : Vector Word n :=
  Vector.ofFn fun i => words.getD i.val 0

private def decodeWords (words : List Word) : SeedTail21 × Vector Word 5 :=
  let residuals := Schedule.residuals (words.take 16) (words.drop 16)
  ((readWords 10 ((words.drop 3).take 10), (words.getD 13 0).extractLsb' 8 24),
    readWords 5 residuals)

/-- Extend the seed by the supplied additive residuals and read off the target coordinates.
The fixed observations `a1`, `a2`, and `a3` determine the first three seed words. -/
def forwardResidual21 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) : TargetTail21 :=
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  (historyOf (run (stateOf initial) inputs),
    meetByteTailParams21 (observedTail (observedSteps (stateOf initial) inputs)))

/-- Recover the seed and its additive residuals from the reconstructed input words. -/
def inverseResidual21 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail21) : SeedTail21 × Vector Word 5 :=
  decodeWords ((targetInputs coeff initial a1 a2 a3 low w14 w15 dest).map Prod.snd)

private theorem length_fromResiduals (window ds : List Word) :
    (Schedule.fromResiduals window ds).length = ds.length := by
  induction ds generalizing window <;> simp [Schedule.fromResiduals, *]

private theorem length_residuals (window ws : List Word) :
    (Schedule.residuals window ws).length = ws.length := by
  induction ws generalizing window <;> simp [Schedule.residuals, *]

private theorem length_seedWords (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail21) :
    (seedWords coeff initial a1 a2 a3 low w14 w15 seed).length = 16 := by
  simp [seedWords, prefixWords, impliedInputs]

private theorem residualInputs_words (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) :
    let seed := seedWords coeff initial a1 a2 a3 low w14 w15 source.1
    (residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.snd =
      seed ++ Schedule.fromResiduals seed source.2.toList := by
  exact List.map_snd_zip (by simp [length_seedWords, length_fromResiduals])

private theorem observedEarly_eq (steps : List (Word × Word)) (a1 a2 a3 : Word)
    (hp : let a := fun i => (steps.getD i (0, 0)).2
          a 0 = a1 ∧ a 1 = a2 ∧ a 2 = a3) :
    trajectoryEarly21 steps = meetEarly21 (a1, a2) (meetRightContext21 a3 (observedTail steps)) := by
  let a := fun i => (steps.getD i (0, 0)).2
  change #v[a 0, a 1, a 2, a 3, a 4, a 6, a 7, a 8, a 9, a 10, a 11, a 12] =
    #v[a1, a2, a3, a 3, a 4, a 6, a 7, a 8, a 9, a 10, a 11, a 12]
  rw [show a 0 = a1 from hp.1, show a 1 = a2 from hp.2.1, show a 2 = a3 from hp.2.2]

private theorem tailInputs_forward (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) :
    let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
    tailInputs coeff initial (historyOf (run (stateOf initial) inputs)) a1 a2 a3
      (observedTail (observedSteps (stateOf initial) inputs)) = inputs := by
  dsimp only
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  let steps := observedSteps (stateOf initial) inputs
  have hc : inputs.map Prod.fst = (List.range 21).map coeff :=
    List.map_fst_zip (by simp [length_seedWords, length_fromResiduals])
  have hrep := inputs21_observed_complete coeff initial (historyOf (run (stateOf initial) inputs))
    inputs hc (stateOf_historyOf _).symm
  let a := fun i => (steps.getD i (0, 0)).2
  have hp : a 0 = a1 ∧ a 1 = a2 ∧ a 2 = a3 := by
    change (steps.getD 0 (0, 0)).2 = a1 ∧ (steps.getD 1 (0, 0)).2 = a2 ∧
      (steps.getD 2 (0, 0)).2 = a3
    have hs : inputs =
        impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)] ++ inputs.drop 3 := rfl
    rw [show steps = _ from congrArg (observedSteps (stateOf initial)) hs]
    simp only [impliedInputs, List.cons_append, List.nil_append, observedSteps,
      round_impliedWord, stateOf_push_a, List.getD_cons_zero, List.getD_cons_succ, and_self]
  have hearly := observedEarly_eq steps a1 a2 a3 hp
  exact (congrArg (fun early => inputs21 coeff initial early (a 5)
    (historyOf (run (stateOf initial) inputs))) hearly).symm.trans hrep

private theorem word21_eq_getD (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (i : Nat) :
    word21 coeff initial target early a6 i =
      ((inputs21 coeff initial early a6 target).map Prod.snd).getD i 0 := by
  simp [word21, List.getD_eq_getElem?_getD]

private theorem meetByteTail_roundTrip (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (tail : Vector Word 10) (low : BitVec 8) (w14 w15 : Word)
    (h : let w := word21 coeff initial target (meetEarly21 (a1, a2) (meetRightContext21 a3 tail))
            (meetRightContext21 a3 tail)[3]
         (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15) :
    let params := meetByteTailParams21 tail
    meetByteTail21 coeff target params.1 params.2 low w14 w15 = tail := by
  let right := meetRightContext21 a3 tail
  let early := meetEarly21 (a1, a2) right
  have hs : meetShapedTail21 coeff target (meetFreeTail21 tail) w14 w15 = tail :=
    h.2.1 ▸ h.2.2 ▸ meetShapedTail21_complete coeff initial target (a1, a2) a3 tail
  let fill := fun (t : Vector Word 10) =>
    let e := meetEarly21 (0, 0) (meetRightContext21 0 t)
    let a6 := tail[2].extractLsb' 8 24 ++ ((offset13 coeff e target).setWidth 8 - low)
    #v[t[0], t[1], a6, t[3], t[4], t[5], t[6], t[7], t[8], t[9]]
  refine (congrArg fill hs).trans ?_
  have ha := (word13_low_iff_a6 coeff initial target early right[3] low).mp h.1
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h <;> subst i <;>
    first | rfl | exact ha.symm

private theorem seedWords_padding (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seed : SeedTail21) (suffix : List Word) :
    let words := seedWords coeff initial a1 a2 a3 low w14 w15 seed ++ suffix
    (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15 :=
  by
    simp [seedWords, prefixWords, impliedInputs, List.getD_eq_getElem?_getD,
      List.append_assoc, List.getElem?_append_right]
    exact BitVec.setWidth_append_eq_right

private theorem targetInputs_forward (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) :
    targetInputs coeff initial a1 a2 a3 low w14 w15
      (forwardResidual21 coeff initial a1 a2 a3 low w14 w15 source) =
    residualInputs coeff initial a1 a2 a3 low w14 w15 source := by
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  have hrep := tailInputs_forward coeff initial a1 a2 a3 low w14 w15 source
  have hpad := seedWords_padding coeff initial a1 a2 a3 low w14 w15 source.1
    (Schedule.fromResiduals (seedWords coeff initial a1 a2 a3 low w14 w15 source.1) source.2.toList)
  have hwords := residualInputs_words coeff initial a1 a2 a3 low w14 w15 source
  have htail := meetByteTail_roundTrip coeff initial (historyOf (run (stateOf initial) inputs))
    a1 a2 a3 (observedTail (observedSteps (stateOf initial) inputs)) low w14 w15
  have h := htail (by
    simpa only [word21_eq_getD, tailInputs] using
      (show _ from (by
        dsimp only at hrep hwords hpad
        rw [← hwords, ← hrep] at hpad
        exact hpad) : let words := (tailInputs coeff initial
          (historyOf (run (stateOf initial) inputs)) a1 a2 a3
          (observedTail (observedSteps (stateOf initial) inputs))).map Prod.snd
        (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15))
  change tailInputs coeff initial (historyOf (run (stateOf initial) inputs)) a1 a2 a3
    (meetByteTail21 coeff (historyOf (run (stateOf initial) inputs))
      (meetByteTailParams21 (observedTail (observedSteps (stateOf initial) inputs))).1
      (meetByteTailParams21 (observedTail (observedSteps (stateOf initial) inputs))).2
      low w14 w15) = inputs
  exact (congrArg (tailInputs coeff initial _ a1 a2 a3) h).trans hrep

private theorem ofFn_getD (words : List Word) (n : Nat) (hlen : words.length = n) :
    List.ofFn (fun i : Fin n => words.getD i.val 0) = words := by
  subst n
  simp [List.getD_eq_getElem?_getD]

private theorem toList_readWords (words : List Word) (n : Nat) (hlen : words.length = n) :
    (readWords n words).toList = words := by
  simpa only [readWords, Vector.toList_ofFn] using ofFn_getD words n hlen

private theorem decode_residualInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) :
    decodeWords ((residualInputs coeff initial a1 a2 a3 low w14 w15 source).map Prod.snd) =
      source := by
  rcases source with ⟨⟨free, high⟩, ds⟩
  simp only [residualInputs_words, decodeWords, List.take_left' (length_seedWords ..),
    List.drop_left' (length_seedWords ..), Schedule.residuals_fromResiduals, Prod.mk.injEq,
    ← Vector.toList_inj, toList_readWords _ _ Vector.length_toList, and_true]
  simp [seedWords, prefixWords, impliedInputs, List.append_assoc,
    List.getD_eq_getElem?_getD, toList_readWords _ _ Vector.length_toList]
  exact BitVec.extractLsb'_append_eq_left

theorem inverse_forwardResidual21 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) :
    inverseResidual21 coeff initial a1 a2 a3 low w14 w15
      (forwardResidual21 coeff initial a1 a2 a3 low w14 w15 source) = source := by
  simp only [inverseResidual21, targetInputs_forward, decode_residualInputs]

private theorem take16_split (words : List Word) (hlen : words.length = 21) :
    words.take 16 = words.take 3 ++ (words.drop 3).take 10 ++
      [words.getD 13 0, words.getD 14 0, words.getD 15 0] := by
  rw [← ofFn_getD words 21 hlen]
  rfl

private theorem seedWords_decode (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (words : List Word) (hlen : words.length = 21)
    (hprefix : words.take 3 = prefixWords coeff initial a1 a2 a3)
    (hpad : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15) :
    seedWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1 = words.take 16 := by
  have h10 : ((words.drop 3).take 10).length = 10 := by simp [hlen]
  have h13 : (words.getD 13 0).extractLsb' 8 24 ++ low = words.getD 13 0 := by
    exact (congrArg (fun b : BitVec 8 => (words.getD 13 0).extractLsb' 8 24 ++ b)
      hpad.1).symm.trans (BitVec.eq_extractLsb'_append_extractLsb' (words.getD 13 0) 24 (by decide)).symm
  simpa only [seedWords, decodeWords, toList_readWords _ _ h10, h13, hpad.2.1, hpad.2.2,
    ← hprefix] using (take16_split words hlen).symm

private theorem residualInputs_inverse (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail21) :
    residualInputs coeff initial a1 a2 a3 low w14 w15
      (inverseResidual21 coeff initial a1 a2 a3 low w14 w15 dest) =
    targetInputs coeff initial a1 a2 a3 low w14 w15 dest := by
  let inputs := targetInputs coeff initial a1 a2 a3 low w14 w15 dest
  let words := inputs.map Prod.snd
  have hc : inputs.map Prod.fst = (List.range 21).map coeff := inputs21_coefficients ..
  have hlen : words.length = 21 := by simp [words, inputs, targetInputs, tailInputs, inputs21_length]
  have hpad : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15 := by
    simpa only [word21_eq_getD, words, inputs, targetInputs, tailInputs] using
      meetByteTail21_words coeff initial dest.1 (a1, a2) a3 dest.2.1 dest.2.2 low w14 w15
  have hseed := seedWords_decode coeff initial a1 a2 a3 low w14 w15 words hlen rfl hpad
  have hres : (Schedule.residuals (words.take 16) (words.drop 16)).length = 5 := by
    simp [length_residuals, hlen]
  have hzip : ((List.range 21).map coeff).zip words = inputs := by
    simpa only [List.unzip_fst, List.unzip_snd, hc, words] using List.zip_unzip inputs
  change ((List.range 21).map coeff).zip
    (seedWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1 ++
      Schedule.fromResiduals (seedWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1)
        (decodeWords words).2.toList) = inputs
  simp only [hseed, show (decodeWords words).2.toList = _ from toList_readWords _ _ hres,
    Schedule.fromResiduals_residuals, List.take_append_drop, hzip]

private theorem observedTail_tailInputs (coeff : Nat → Word) (initial target : History)
    (a1 a2 a3 : Word) (tail : Vector Word 10) :
    observedTail (observedSteps (stateOf initial) (tailInputs coeff initial target a1 a2 a3 tail)) =
      tail := by
  simp only [tailInputs, inputs21, observedSteps_impliedInputs]
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl

theorem forward_inverseResidual21 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail21) :
    forwardResidual21 coeff initial a1 a2 a3 low w14 w15
      (inverseResidual21 coeff initial a1 a2 a3 low w14 w15 dest) = dest := by
  simp only [forwardResidual21, residualInputs_inverse, targetInputs]
  simp only [observedTail_tailInputs, meetByteTailParams21_build]
  simp only [tailInputs, inputs21_hits_target, historyOf_stateOf, Prod.eta]

private theorem decodeWords_zero_iff (words : List Word) (hlen : words.length = 21) :
    (decodeWords words).2 = #v[0, 0, 0, 0, 0] ↔
      let w := fun i => words.getD i 0
      scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
      scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
      scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19 ∧
      scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20 := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin 21 → Word, List.ofFn w = words :=
    ⟨_, ofFn_getD words 21 hlen⟩
  change (#v[w 16 - scheduleWord (w 14) (w 9) (w 1) (w 0),
    w 17 - scheduleWord (w 15) (w 10) (w 2) (w 1),
    w 18 - scheduleWord (w 16) (w 11) (w 3) (w 2),
    w 19 - scheduleWord (w 17) (w 12) (w 4) (w 3),
    w 20 - scheduleWord (w 18) (w 13) (w 5) (w 4)] : Vector Word 5) = #v[0, 0, 0, 0, 0] ↔
    scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
    scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
    scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
    scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19 ∧
    scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20
  simp [← Vector.toList_inj, BitVec.sub_eq_iff_eq_add]
  simp only [eq_comm]

theorem inverseResidual21_zero_iff_valid21 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail21) :
    let right := meetRightContext21 a3 (meetByteTail21 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)
    (inverseResidual21 coeff initial a1 a2 a3 low w14 w15 dest).2 = #v[0, 0, 0, 0, 0] ↔
      valid21 coeff initial dest.1 (meetEarly21 (a1, a2) right) right[3] low w14 w15 := by
  let right := meetRightContext21 a3 (meetByteTail21 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)
  let early := meetEarly21 (a1, a2) right
  let words := (inputs21 coeff initial early right[3] dest.1).map Prod.snd
  change (decodeWords words).2 = _ ↔ valid21 coeff initial dest.1 early right[3] low w14 w15
  rw [decodeWords_zero_iff words (by simp [words, inputs21_length])]
  let w := word21 coeff initial dest.1 early right[3]
  have hp : (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 :=
    meetByteTail21_words coeff initial dest.1 (a1, a2) a3 dest.2.1 dest.2.2 low w14 w15
  exact ⟨fun h => ⟨hp.1, hp.2.1, hp.2.2, h⟩, fun h => h.2.2.2⟩

theorem forwardResidual21_zero_iff_valid21 (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (source : SeedTail21 × Vector Word 5) :
    let dest := forwardResidual21 coeff initial a1 a2 a3 low w14 w15 source
    let right := meetRightContext21 a3 (meetByteTail21 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)
    source.2 = #v[0, 0, 0, 0, 0] ↔
      valid21 coeff initial dest.1 (meetEarly21 (a1, a2) right) right[3] low w14 w15 := by
  simpa only [inverse_forwardResidual21] using
    inverseResidual21_zero_iff_valid21 coeff initial a1 a2 a3 low w14 w15
      (forwardResidual21 coeff initial a1 a2 a3 low w14 w15 source)

/-- Complete enumerations count the valid target tails once for each seed. -/
theorem count_valid_tails_eq_seed_count (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (seeds : List SeedTail21) (dests : List TargetTail21)
    (hseeds : seeds.Nodup) (hdests : dests.Nodup)
    (allSeeds : ∀ seed, seed ∈ seeds) (allDests : ∀ dest, dest ∈ dests) :
    (dests.countP fun dest =>
      let right := meetRightContext21 a3 (meetByteTail21 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)
      decide (valid21 coeff initial dest.1 (meetEarly21 (a1, a2) right) right[3] low w14 w15)) =
      seeds.length := by
  let forward := forwardResidual21 coeff initial a1 a2 a3 low w14 w15
  let inverse := inverseResidual21 coeff initial a1 a2 a3 low w14 w15
  let encode := fun seed : SeedTail21 => forward (seed, #v[0, 0, 0, 0, 0])
  have hleft (seed : SeedTail21) : inverse (encode seed) = (seed, #v[0, 0, 0, 0, 0]) :=
    inverse_forwardResidual21 coeff initial a1 a2 a3 low w14 w15 _
  have hright (dest : TargetTail21) : forward (inverse dest) = dest :=
    forward_inverseResidual21 coeff initial a1 a2 a3 low w14 w15 dest
  have hn : (seeds.map encode).Nodup := List.pairwise_map.mpr (hseeds.imp (fun ne eq => ne (by
    simpa only [hleft] using congrArg (fun dest => (inverse dest).1) eq)))
  rw [List.countP_eq_length_filter, ← List.length_map (f := encode)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hdests) hn).2 ?_)
  intro dest
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, allDests dest, true_and,
    ← inverseResidual21_zero_iff_valid21 coeff initial a1 a2 a3 low w14 w15 dest]
  change (inverse dest).2 = _ ↔ _
  exact ⟨fun hz => ⟨(inverse dest).1, allSeeds _,
    (congrArg forward
      (show ((inverse dest).1, #v[0, 0, 0, 0, 0]) = inverse dest from Prod.ext rfl hz.symm)).trans
        (hright dest)⟩,
    fun ⟨seed, _, h⟩ =>
      (congrArg (fun t => (inverse t).2) h).symm.trans (congrArg Prod.snd (hleft seed))⟩

section
set_option exponentiation.threshold 504

/-- A partition of all valid tails has the seed count, factored by the number of histories. -/
theorem total_valid_tails_eq_seeds (counts : List Nat) (htotal : counts.sum = 2 ^ 344) :
    counts.sum = 2 ^ 256 * 2 ^ 88 := by
  exact htotal.trans (by decide)

theorem mean_valid_tails_eq (counts : List Nat) (htotal : counts.sum = 2 ^ 344)
    (htargets : counts.length = 2 ^ 256) :
    counts.sum / counts.length = 2 ^ 88 := by
  simp only [htotal, htargets]

theorem twoStage_counts21 :
    (2 : Nat) ^ 88 * 2 ^ 160 = 2 ^ 248 ∧
    (2 : Nat) ^ 344 * 2 ^ 160 = 2 ^ 256 * 2 ^ 248 := by
  decide

end

private theorem sum_counts_cons {α : Type _} [BEq α] [LawfulBEq α]
    (x : α) (xs keys : List α) :
    (keys.map (fun k => (x :: xs).count k)).sum =
      (keys.map (fun k => xs.count k)).sum + keys.count x := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simpa only [List.map_cons, List.sum_cons, List.count_cons,
      show (k == x) = (x == k) from BEq.comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using congrArg ((x :: xs).count k + ·) ih

private theorem sum_counts_eq_countP_contains {α : Type _} [BEq α] [LawfulBEq α]
    (xs keys : List α) (hkeys : keys.Nodup) :
    (keys.map (fun k => xs.count k)).sum = xs.countP keys.contains := by
  induction xs with
  | nil => simp [List.map_const']
  | cons x xs ih =>
    rw [sum_counts_cons, ih, List.countP_cons]
    by_cases hx : x ∈ keys
    · simp [hx, hkeys.count_of_mem hx]
    · simp [hx, List.count_eq_zero_of_not_mem hx]

/-- Each source entry contributes once when the bucket list covers the image of the map. -/
theorem sum_fiber_sizes_eq_card {α β : Type _} [BEq β] [LawfulBEq β]
    (f : α → β) (as : List α) (bs : List β) (hbs : bs.Nodup)
    (hcover : ∀ a ∈ as, f a ∈ bs) :
    (bs.map (fun b => as.countP (fun a => f a == b))).sum = as.length := by
  have hc : (as.map f).countP bs.contains = as.length := by
    simpa [List.countP_eq_length, Function.comp_def] using hcover
  exact (by simpa only [List.count, List.countP_map, Function.comp_def] using
    sum_counts_eq_countP_contains (as.map f) bs hbs : _ = _).trans hc

theorem meetSolveA6_21_total_le_of_bound (coeff : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (params : List (Vector Word 7))
    (low : BitVec 8) (w14 w15 : Word) (K : Nat)
    (bound : ∀ free ∈ params,
      (meetSolveA6_21 coeff initial target left pivot free low w14 w15).length ≤ K) :
    (params.map (fun free =>
      (meetSolveA6_21 coeff initial target left pivot free low w14 w15).length)).sum
      ≤ K * params.length := by
  induction params with
  | nil => simp
  | cons free rest ih =>
    simpa [Nat.mul_add, Nat.add_comm] using
      Nat.add_le_add (bound free (by simp))
        (ih (fun f hf => bound f (List.mem_cons_of_mem free hf)))

/-- A three-root bound for each queried byte fiber persists through validation. -/
theorem meetSolveA6_21_total_le_three (coeff : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (params : List (Vector Word 7))
    (low : BitVec 8) (w14 w15 : Word)
    (hroots : ∀ free ∈ params,
      let context := #v[left.1, left.2, pivot, free[0], free[1], free[2], free[3],
        free[4], free[5], free[6]]
      let early := shapedEarly21 coeff target context w14 w15
      (lastCandidates21 coeff initial target early low).length ≤ 3) :
    (params.map (fun free =>
      (meetSolveA6_21 coeff initial target left pivot free low w14 w15).length)).sum
      ≤ 3 * params.length := by
  exact meetSolveA6_21_total_le_of_bound coeff initial target left pivot params low w14 w15 3
    (fun free hf => Nat.le_trans (List.length_filter_le _ _) (hroots free hf))

/-- A residual `-d` contributes to the target whose newest coordinate is shifted by `d`. -/
theorem lastResidual21_histogram_sum (coeff : Nat → Word) (initial target : History)
    (low : BitVec 8) (w14 w15 : Word) (candidates : List (Vector Word 12 × Word))
    (ds : List Word) (hds : ds.Nodup) :
    let residuals := candidates.filterMap (lastResidual21 coeff initial target low w14 w15)
    residuals.countP (ds.map Neg.neg).contains =
      (ds.map (fun d => candidates.countP (fun (early, a6) => decide
        (valid21 coeff initial {target with x0 := target.x0 + d} early a6 low w14 w15)))).sum := by
  have hn : (ds.map (fun d => -d)).Nodup :=
    List.pairwise_map.mpr (hds.imp (fun h hn => h (by simpa using congrArg (fun w : Word => -w) hn)))
  simpa only [List.map_map, Function.comp_def, count_lastResidual21] using
    (sum_counts_eq_countP_contains
      (candidates.filterMap (lastResidual21 coeff initial target low w14 w15)) _ hn).symm

private def afterMeetFourEq21 (w : Nat → Word) (low : BitVec 8) (w14 w15 : Word) : Prop :=
  (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧
  scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
  scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19

private instance (w : Nat → Word) (low : BitVec 8) (w14 w15 : Word) :
    Decidable (afterMeetFourEq21 w low w14 w15) := by
  unfold afterMeetFourEq21
  infer_instance

/-- Check the prescribed seed words and the schedule equations through word 19. -/
def valid21FourEq (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word) : Prop :=
  let w := word21 coeff initial target early a6
  afterMeetFourEq21 w low w14 w15 ∧
  scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
  scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17

instance (coeff : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word) :
    Decidable (valid21FourEq coeff initial target early a6 low w14 w15) := by
  unfold valid21FourEq
  infer_instance

private def checkAfterMeetFourEq21 (coeff : Nat → Word) (initial target : History)
    (right : Vector Word 11) (low : BitVec 8) (w14 w15 : Word) (left : Word × Word) : Bool :=
  let inputs := inputs21 coeff initial (meetEarly21 left right) right[3] target
  let w := fun i => (inputs[i]?.map Prod.snd).getD 0
  decide (afterMeetFourEq21 w low w14 w15)

def meetFourEq21 (coeff : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word) : List (Word × Word) :=
  (meetJoin21 coeff initial target lefts right).filter
    (checkAfterMeetFourEq21 coeff initial target right low w14 w15)

def meetFourEqBatch21 (coeff : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (tails : List (Vector Word 10))
    (low : BitVec 8) (w14 w15 : Word) : List (List (Word × Word)) :=
  let joined := meetJoinBatch21 coeff initial target lefts pivot tails
  tails.zipWith (fun tail candidates =>
    candidates.filter (checkAfterMeetFourEq21 coeff initial target
      (meetRightContext21 pivot tail) low w14 w15)) joined

theorem mem_meetFourEq21 (coeff : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word) :
    left ∈ meetFourEq21 coeff initial target lefts right low w14 w15 ↔
      left ∈ lefts ∧ valid21FourEq coeff initial target
        (meetEarly21 left right) right[3] low w14 w15 := by
  simp only [meetFourEq21, List.mem_filter, mem_meetJoin21, checkAfterMeetFourEq21,
    decide_eq_true_eq, valid21FourEq, word21]
  exact ⟨fun ⟨⟨h, h16, h17⟩, hAfter⟩ => ⟨h, hAfter, h16, h17⟩,
    fun ⟨h, hAfter, h16, h17⟩ => ⟨⟨h, h16, h17⟩, hAfter⟩⟩

theorem meetFourEqBatch21_eq (coeff : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (tails : List (Vector Word 10))
    (low : BitVec 8) (w14 w15 : Word) :
    meetFourEqBatch21 coeff initial target lefts pivot tails low w14 w15 =
      tails.map (fun tail => meetFourEq21 coeff initial target lefts
        (meetRightContext21 pivot tail) low w14 w15) := by
  simp only [meetFourEqBatch21, meetJoinBatch21_eq, List.zipWith_map_right,
    List.zipWith_self, meetFourEq21]

end WordRecurrences.Step21Measures
