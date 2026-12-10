import Meet21
import Selector21
import GeneralSelector21
import SelectorMasked21
import Schedule

namespace WordRecurrences.Schedule21

def block21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i => word21 coefficients initial target early a6 i.val

private theorem take_impliedInputs (n : Nat) (x : History) (steps : List (Word × Word)) :
    (impliedInputs x steps).take n = impliedInputs x (steps.take n) := by
  induction n generalizing x steps with
  | zero => rfl
  | succ n ih =>
    cases steps with
    | nil => rfl
    | cons step rest => simp [impliedInputs, ih]

theorem block21_oldest_three (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    block21 coefficients initial ⟨0, 0, 0, 0, 0, target.x5, target.x6, target.x7⟩ early a6 =
      block21 coefficients initial target early a6 := by
  have hp : (inputs21 coefficients initial early a6
      ⟨0, 0, 0, 0, 0, target.x5, target.x6, target.x7⟩).take 16 =
      (inputs21 coefficients initial early a6 target).take 16 := by
    unfold inputs21
    simp only [take_impliedInputs]
    rfl
  apply Vector.ext
  intro i hi
  have h := congrArg (fun (l : List (Word × Word)) => (l[i]?.map Prod.snd).getD 0) hp
  simpa only [block21, Vector.getElem_ofFn, word21, List.getElem?_take_of_lt hi] using h

theorem inputs21_length (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    (inputs21 coefficients initial early a6 target).length = 21 := by
  have h := congrArg List.length (inputs21_coefficients coefficients initial target early a6)
  simpa only [List.length_map, List.length_range] using h

private theorem word21_getD (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (i : Nat) :
    ((inputs21 coefficients initial early a6 target).map Prod.snd).getD i 0 =
      word21 coefficients initial target early a6 i := by
  simp only [word21, List.getD_eq_getElem?_getD, List.getElem?_map]

private theorem step21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target early a6 low w14 w15) (i : Nat) (hi : i < 5) :
    let w := word21 coefficients initial target early a6
    w (i + 16) = scheduleWord (w (i + 14)) (w (i + 9)) (w (i + 1)) (w i) := by
  unfold valid21 at h
  dsimp only at h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact h.2.2.2.1.symm
  · exact h.2.2.2.2.1.symm
  · exact h.2.2.2.2.2.1.symm
  · exact h.2.2.2.2.2.2.1.symm
  · exact h.2.2.2.2.2.2.2.symm

private theorem rolling_initial (block : Vector Word 16) (i : Nat) (hi : i < 16) :
    (Schedule.rolling 5 block).getD i 0 = block[i] := by
  have ht : (Schedule.rolling 5 block).take 16 = block.toList := by
    simp [Schedule.rolling]
  have hg : (Schedule.rolling 5 block).getD i 0 =
      ((Schedule.rolling 5 block).take 16).getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi]
  rw [hg, ht]
  simp [List.getD_eq_getElem?_getD, Vector.getElem?_eq_getElem hi]

private theorem rolling_word_eq (w : Nat → Word)
    (hs : ∀ i, i < 5 → w (i + 16) = scheduleWord (w (i + 14)) (w (i + 9)) (w (i + 1)) (w i))
    (i : Nat) (hi : i < 21) :
    w i = (Schedule.rolling 5 (Vector.ofFn fun j => w j.val)).getD i 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < 16
    · rw [rolling_initial _ i small]
      simp only [Vector.getElem_ofFn]
    · have hr : i - 16 < 5 := by omega
      have hstep := hs (i - 16) hr
      have hrolling := Schedule.rolling_step 5 (Vector.ofFn fun j => w j.val) (i - 16) hr
      dsimp only at hrolling
      have hindex : i - 16 + 16 = i := by omega
      rw [hindex] at hstep hrolling
      rw [hstep, hrolling]
      rw [ih (i - 16 + 14) (by omega) (by omega),
        ih (i - 16 + 9) (by omega) (by omega),
        ih (i - 16 + 1) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]

theorem inputs21_words_eq_rolling (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target early a6 low w14 w15) :
    (inputs21 coefficients initial early a6 target).map Prod.snd =
      Schedule.rolling 5 (block21 coefficients initial target early a6) := by
  apply List.ext_getElem
  · simp only [List.length_map, inputs21_length, Schedule.rolling_length]
  · intro i hi hj
    have hg := rolling_word_eq (word21 coefficients initial target early a6)
      (step21 coefficients initial target early a6 low w14 w15 h) i
      (by simpa only [List.length_map, inputs21_length] using hi)
    change word21 coefficients initial target early a6 i =
      (Schedule.rolling 5 (block21 coefficients initial target early a6)).getD i 0 at hg
    rw [← word21_getD] at hg
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using hg

/-- The actual input list is the schedule generated from its first 16 words. -/
theorem inputs21_eq_rolling (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target early a6 low w14 w15) :
    inputs21 coefficients initial early a6 target =
      ((List.range 21).map coefficients).zip
        (Schedule.rolling 5 (block21 coefficients initial target early a6)) := by
  have hz := List.zip_unzip (inputs21 coefficients initial early a6 target)
  simp only [List.unzip_fst, List.unzip_snd, inputs21_coefficients,
    inputs21_words_eq_rolling coefficients initial target early a6 low w14 w15 h] at hz
  exact hz.symm

def scheduledTarget21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) : History :=
  let seed := block21 coefficients initial ⟨0, 0, 0, 0, 0, target.x5, target.x6, target.x7⟩ early a6
  historyOf (run (stateOf initial) (((List.range 21).map coefficients).zip (Schedule.rolling 5 seed)))

theorem scheduledTarget21_of_valid (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target early a6 low w14 w15) :
    scheduledTarget21 coefficients initial target early a6 = target := by
  dsimp only [scheduledTarget21]
  rw [block21_oldest_three, ← inputs21_eq_rolling coefficients initial target early a6 low w14 w15 h,
    inputs21_hits_target, historyOf_stateOf]

/-- A valid candidate reaches the target through the ordinary generated schedule,
    and the first block has the prescribed word constraints. -/
theorem valid21_generated_target (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target early a6 low w14 w15) :
    let block := block21 coefficients initial target early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
    run (stateOf initial) (((List.range 21).map coefficients).zip (Schedule.rolling 5 block)) =
      stateOf target := by
  have hv := h
  unfold valid21 at hv
  dsimp only at hv
  constructor
  · simpa only [block21, Vector.getElem_ofFn] using ⟨hv.1, hv.2.1, hv.2.2.1⟩
  · rw [← inputs21_eq_rolling coefficients initial target early a6 low w14 w15 h]
    exact inputs21_hits_target coefficients initial target early a6

/-- A returned pair is a complete witness for the generated 21-step recurrence. -/
theorem selectorPairs21_generated_target (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : (a2, a3) ∈ selectorPairs21 coefficients initial target context a6 low w14 w15) :
    let early := selectorContext21 coefficients target context a6 a2 a3 w14 w15
    let block := block21 coefficients initial target early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      run (stateOf initial) (((List.range 21).map coefficients).zip (Schedule.rolling 5 block)) =
        stateOf target :=
  valid21_generated_target coefficients initial target _ a6 low w14 w15
    (selectorPairs21_sound coefficients initial target context a6 a2 a3 low w14 w15 h).1

/-- The target may be specified after adding an arbitrary fixed offset. -/
theorem valid21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients (historyOf start) (historyOf (untranslateState target offset))
      early a6 low w14 w15) :
    let block := block21 coefficients (historyOf start) (historyOf (untranslateState target offset)) early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target := by
  have hg := valid21_generated_target coefficients (historyOf start)
    (historyOf (untranslateState target offset)) early a6 low w14 w15 h
  constructor
  · exact hg.1
  · have translated := congrArg (fun s => translateState s offset) hg.2
    simpa only [stateOf_historyOf, translateState_remove] using translated

/-- Every solution returned by the unrestricted last-coordinate search is a
    witness for the translated target and the ordinary generated schedule. -/
theorem solutions21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : a6 ∈ solutions21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) early low w14 w15) :
    let block := block21 coefficients (historyOf start) (historyOf (untranslateState target offset)) early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target :=
  valid21_translated_target coefficients start target offset early a6 low w14 w15
    (solutions21_sound coefficients _ _ early a6 low w14 w15 h).2

/-- The faster masked enumeration also certifies the complete translated target. -/
theorem fastMaskedSolutions21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8)
    (h : a6 ∈ fastMaskedSolutions21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) free w14 w15 low) :
    let early := selectorEarly21 coefficients (historyOf (untranslateState target offset)) free a6 w14 w15
    let block := block21 coefficients (historyOf start) (historyOf (untranslateState target offset)) early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target :=
  valid21_translated_target coefficients start target offset _ a6 low w14 w15
    (fastMaskedSolutions21_sound coefficients _ _ free w14 w15 a6 low h).2

/-- A finite meet-join result certifies the complete translated target. -/
theorem meetValidated21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word)
    (h : left ∈ meetValidated21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) lefts right low w14 w15) :
    let early := meetEarly21 left right
    let block := block21 coefficients (historyOf start) (historyOf (untranslateState target offset)) early right[3]
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target :=
  valid21_translated_target coefficients start target offset _ right[3] low w14 w15
    (meetValidated21_sound coefficients _ _ lefts left right low w14 w15 h)

/-- The selected-context search can target a translated state directly. -/
theorem selectorPairs21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (context : Vector Word 6) (a6 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : (a2, a3) ∈ selectorPairs21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) context a6 low w14 w15) :
    let early := selectorContext21 coefficients (historyOf (untranslateState target offset))
      context a6 a2 a3 w14 w15
    let block := block21 coefficients (historyOf start) (historyOf (untranslateState target offset)) early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target :=
  valid21_translated_target coefficients start target offset _ a6 low w14 w15
    (selectorPairs21_sound coefficients (historyOf start) (historyOf (untranslateState target offset))
      context a6 a2 a3 low w14 w15 h).1

/-- A returned triple reaches the translated target by the generated schedule. -/
theorem tripleSolutions21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : (a2, a3, a4) ∈ tripleSolutions21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) ctx ones low w14 w15) :
    let th := historyOf (untranslateState target offset)
    let early := tripleEarly21 coefficients th ctx ones a2 a3 a4 w14 w15
    let a6 := tripleA6 coefficients th ctx ones w14 w15
    let block := block21 coefficients (historyOf start) th early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target :=
  valid21_translated_target coefficients start target offset _ _ low w14 w15
    (tripleSolutions21_sound coefficients (historyOf start) (historyOf (untranslateState target offset))
      ctx ones a2 a3 a4 low w14 w15 h)

/-- The byte-filtered search has the same end-to-end guarantee. -/
theorem filteredTripleSolutions21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : (a2, a3, a4) ∈ filteredTripleSolutions21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) ctx ones low w14 w15) :
    let th := historyOf (untranslateState target offset)
    let early := tripleEarly21 coefficients th ctx ones a2 a3 a4 w14 w15
    let a6 := tripleA6 coefficients th ctx ones w14 w15
    let block := block21 coefficients (historyOf start) th early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target :=
  valid21_translated_target coefficients start target offset _ _ low w14 w15
    (filteredTripleSolutions21_sound coefficients (historyOf start) (historyOf (untranslateState target offset))
      ctx ones a2 a3 a4 low w14 w15 h)

/-- The mask-class search also yields a block for the translated target. -/
theorem maskedSolutions21_translated_target (coefficients : Nat → Word) (start target offset : State)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8)
    (h : a6 ∈ maskedSolutions21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) free w14 w15 low) :
    let th := historyOf (untranslateState target offset)
    let early := selectorEarly21 coefficients th free a6 w14 w15
    let block := block21 coefficients (historyOf start) th early a6
    (block[13].setWidth 8 = low ∧ block[14] = w14 ∧ block[15] = w15) ∧
      translateState (run start (((List.range 21).map coefficients).zip (Schedule.rolling 5 block))) offset =
        target :=
  valid21_translated_target coefficients start target offset _ a6 low w14 w15
    (maskedSolutions21_sound coefficients (historyOf start) (historyOf (untranslateState target offset))
      free w14 w15 a6 low h).2

#print axioms maskedSolutions21_translated_target
#print axioms filteredTripleSolutions21_translated_target
#print axioms tripleSolutions21_translated_target
#print axioms selectorPairs21_translated_target
#print axioms valid21_translated_target
#print axioms selectorPairs21_generated_target
#print axioms valid21_generated_target

end WordRecurrences.Schedule21
