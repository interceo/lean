import Consistency21

namespace WordRecurrences.Schedule21

def trajectoryEarly21 (steps : List (Word × Word)) : Vector Word 12 :=
  let a := fun i => (steps.getD i (0, 0)).2
  #v[a 0, a 1, a 2, a 3, a 4, a 6, a 7, a 8, a 9, a 10, a 11, a 12]

private theorem observedSteps_fst (s : State) (inputs : List (Word × Word)) :
    (observedSteps s inputs).map Prod.fst = inputs.map Prod.fst := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih =>
    simp only [observedSteps, List.map_cons, ih]

private theorem observedSteps_final (initial : History) (inputs : List (Word × Word)) :
    runHistory initial (observedSteps (stateOf initial) inputs) =
      historyOf (run (stateOf initial) inputs) := by
  simpa only [impliedInputs_observedSteps, historyOf_stateOf] using
    (congrArg historyOf (run_impliedInputs initial (observedSteps (stateOf initial) inputs))).symm

private theorem runHistory_append' (initial : History) (first last : List (Word × Word)) :
    runHistory initial (first ++ last) = runHistory (runHistory initial first) last := by
  induction first generalizing initial with
  | nil => rfl
  | cons step first ih =>
    exact ih _

private theorem pairList_eq (xs ys : List (Word × Word))
    (hf : xs.map Prod.fst = ys.map Prod.fst) (hs : xs.map Prod.snd = ys.map Prod.snd) :
    xs = ys := by
  calc
    xs = (xs.map Prod.fst).zip (xs.map Prod.snd) := by
      simpa only [List.unzip_fst, List.unzip_snd] using (List.zip_unzip xs).symm
    _ = (ys.map Prod.fst).zip (ys.map Prod.snd) := by rw [hf, hs]
    _ = ys := by
      simpa only [List.unzip_fst, List.unzip_snd] using List.zip_unzip ys

private def chronological' (h : History) : List Word :=
  [h.x7, h.x6, h.x5, h.x4, h.x3, h.x2, h.x1, h.x0]

private theorem runHistory_chronological (initial : History) (steps : List (Word × Word)) :
    chronological' (runHistory initial steps) =
      (chronological' initial ++ steps.map Prod.snd).drop steps.length := by
  induction steps generalizing initial with
  | nil => rfl
  | cons step steps ih =>
    rw [runHistory, ih]
    rfl

private theorem lastEight (initial constants : History) (steps : List (Word × Word))
    (hlen : steps.length = 8) :
    steps.map Prod.snd = (suffix constants (runHistory initial steps)).map Prod.snd := by
  change steps.map Prod.snd = chronological' (runHistory initial steps)
  rw [runHistory_chronological, hlen, List.drop_left' (by rfl)]

private theorem trajectoryPrefix21 (coefficients : Nat → Word) (steps : List (Word × Word))
    (hcoeff : steps.map Prod.fst = (List.range 21).map coefficients) :
    let early := trajectoryEarly21 steps
    let a6 := (steps.getD 5 (0, 0)).2
    steps.take 13 =
    [(coefficients 0, early[0]), (coefficients 1, early[1]),
     (coefficients 2, early[2]), (coefficients 3, early[3]),
     (coefficients 4, early[4]), (coefficients 5, a6),
     (coefficients 6, early[5]), (coefficients 7, early[6]),
     (coefficients 8, early[7]), (coefficients 9, early[8]),
     (coefficients 10, early[9]), (coefficients 11, early[10]),
     (coefficients 12, early[11])] := by
  change steps.take 13 =
    List.ofFn (fun i : Fin 13 => (coefficients i, (steps.getD i (0, 0)).2))
  have hlen : steps.length = 21 := by simpa using congrArg List.length hcoeff
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    have hindex : i < steps.length := Nat.lt_of_lt_of_le hi (List.length_take_le' 13 steps)
    have hf := congrArg (fun words : List Word => words[i]?) hcoeff
    simp only [List.getElem?_map, List.getElem?_eq_getElem hindex,
      List.getElem?_range (show i < 21 by omega), Option.map_some, Option.some.injEq] at hf
    simpa only [List.getElem_take, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hindex, Option.getD_some] using
      (Prod.ext hf rfl : steps[i]'hindex = (coefficients i, (steps[i]'hindex).2))

private theorem trajectorySuffix21 (coefficients : Nat → Word) (initial target : History)
    (steps : List (Word × Word))
    (hcoeff : steps.map Prod.fst = (List.range 21).map coefficients)
    (htarget : runHistory initial steps = target) :
    steps.drop 13 = suffix
      ⟨coefficients 20, coefficients 19, coefficients 18, coefficients 17,
        coefficients 16, coefficients 15, coefficients 14, coefficients 13⟩ target := by
  apply pairList_eq
  · rw [List.map_drop, hcoeff]
    rfl
  · have hlen : steps.length = 21 := by simpa using congrArg List.length hcoeff
    have hs : runHistory (runHistory initial (steps.take 13)) (steps.drop 13) = target := by
      simpa only [← runHistory_append', List.take_append_drop] using htarget
    simpa only [hs] using lastEight (runHistory initial (steps.take 13))
      ⟨coefficients 20, coefficients 19, coefficients 18, coefficients 17,
        coefficients 16, coefficients 15, coefficients 14, coefficients 13⟩
      (steps.drop 13) (by simp [hlen])

/-- The first thirteen observations recover the parameters of any 21-round input list. -/
theorem inputs21_observed_complete (coefficients : Nat → Word) (initial target : History)
    (inputs : List (Word × Word))
    (hcoeff : inputs.map Prod.fst = (List.range 21).map coefficients)
    (htarget : run (stateOf initial) inputs = stateOf target) :
    let steps := observedSteps (stateOf initial) inputs
    let early := trajectoryEarly21 steps
    let a6 := (steps.getD 5 (0, 0)).2
    inputs21 coefficients initial early a6 target = inputs := by
  dsimp only
  refine Eq.trans (congrArg (impliedInputs initial) ?_) (impliedInputs_observedSteps initial inputs)
  have hc := (observedSteps_fst (stateOf initial) inputs).trans hcoeff
  have ht := (observedSteps_final initial inputs).trans
    ((congrArg historyOf htarget).trans (historyOf_stateOf target))
  rw [← trajectoryPrefix21 coefficients _ hc, ← trajectorySuffix21 coefficients initial target _ hc ht,
    List.take_append_drop]

private theorem rolling_seed21 (seed : Vector Word 16) (i : Nat) (hi : i < 16) :
    (Schedule.rolling 5 seed).getD i 0 = seed[i] := by
  simp only [Schedule.rolling, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i < seed.toList.length by simpa using hi),
    Vector.getElem?_toList, Vector.getElem?_eq_getElem hi, Option.getD_some]

private theorem word21_eq_rolling_at (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (seed : Vector Word 16)
    (hrep : inputs21 coefficients initial early a6 target =
      ((List.range 21).map coefficients).zip (Schedule.rolling 5 seed)) (i : Nat) :
    word21 coefficients initial target early a6 i = (Schedule.rolling 5 seed).getD i 0 := by
  have hs : (inputs21 coefficients initial early a6 target).map Prod.snd =
      Schedule.rolling 5 seed := by
    rw [hrep]
    exact List.map_snd_zip (by simp [Schedule.rolling_length])
  rw [← hs]
  simp only [word21, List.getD_eq_getElem?_getD, List.getElem?_map]

private theorem valid21_of_rolling_representation
    (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (seed : Vector Word 16)
    (low : BitVec 8) (w14 w15 : Word)
    (hpadding : seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15)
    (hrep : inputs21 coefficients initial early a6 target =
      ((List.range 21).map coefficients).zip (Schedule.rolling 5 seed)) :
    valid21 coefficients initial target early a6 low w14 w15 := by
  unfold valid21
  simp only [word21_eq_rolling_at coefficients initial target early a6 seed hrep]
  rw [← rolling_seed21 seed 13 (by decide), ← rolling_seed21 seed 14 (by decide),
    ← rolling_seed21 seed 15 (by decide)] at hpadding
  exact ⟨hpadding.1, hpadding.2.1, hpadding.2.2, (Schedule.rolling_step 5 seed 0 (by decide)).symm,
    (Schedule.rolling_step 5 seed 1 (by decide)).symm, (Schedule.rolling_step 5 seed 2 (by decide)).symm,
    (Schedule.rolling_step 5 seed 3 (by decide)).symm, (Schedule.rolling_step 5 seed 4 (by decide)).symm⟩

private theorem take_observed21 (n : Nat) (s : State) (xs : List (Word × Word)) :
    (observedSteps s xs).take n = observedSteps s (xs.take n) := by
  induction n generalizing s xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [observedSteps, ih]

private theorem inputs_eq_of_prefix_target21 (coefficients : Nat → Word) (initial target : History)
    (xs ys : List (Word × Word))
    (hx : xs.map Prod.fst = (List.range 21).map coefficients)
    (hy : ys.map Prod.fst = (List.range 21).map coefficients)
    (tx : run (stateOf initial) xs = stateOf target)
    (ty : run (stateOf initial) ys = stateOf target)
    (hp : xs.take 13 = ys.take 13) : xs = ys := by
  let obs := observedSteps (stateOf initial)
  have last (l : List (Word × Word)) (hc : l.map Prod.fst = (List.range 21).map coefficients)
      (ht : run (stateOf initial) l = stateOf target) :=
    trajectorySuffix21 coefficients initial target (obs l) ((observedSteps_fst _ _).trans hc)
      ((observedSteps_final initial l).trans ((congrArg historyOf ht).trans (historyOf_stateOf target)))
  have first : (obs xs).take 13 = (obs ys).take 13 := by simp only [obs, take_observed21, hp]
  have same : (obs xs).take 13 ++ (obs xs).drop 13 = (obs ys).take 13 ++ (obs ys).drop 13 := by
    rw [first, last xs hx tx, last ys hy ty]
  simp only [List.take_append_drop] at same
  simpa only [obs, impliedInputs_observedSteps] using congrArg (impliedInputs initial) same

theorem valid21_of_scheduledTarget21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (ht : scheduledTarget21 coefficients initial target early a6 = target)
    (hp : let seed := block21 coefficients initial target early a6
          seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15) :
    valid21 coefficients initial target early a6 low w14 w15 := by
  let seed := block21 coefficients initial target early a6
  let xs := inputs21 coefficients initial early a6 target
  let ys := ((List.range 21).map coefficients).zip (Schedule.rolling 5 seed)
  apply valid21_of_rolling_representation coefficients initial target early a6 seed low w14 w15 hp
  apply inputs_eq_of_prefix_target21 coefficients initial target xs ys (inputs21_coefficients ..)
    (List.map_fst_zip (by simp [Schedule.rolling_length])) (inputs21_hits_target ..)
  · dsimp only [scheduledTarget21] at ht
    rw [block21_oldest_three] at ht
    exact (stateOf_historyOf _).symm.trans (congrArg stateOf ht)
  · apply pairList_eq
    · simp only [List.map_take, xs, inputs21_coefficients, ys,
        List.map_fst_zip (by simp [Schedule.rolling_length] : ((List.range 21).map coefficients).length ≤ (Schedule.rolling 5 seed).length)]
    · rw [List.map_take, List.map_take]
      have hys : ys.map Prod.snd = Schedule.rolling 5 seed := List.map_snd_zip (by simp [Schedule.rolling_length])
      rw [hys]
      have hlen : (xs.map Prod.snd).length = 21 := by simp [xs, inputs21_length]
      apply List.ext_getElem
      · simp [hlen, Schedule.rolling_length]
      · intro i hi hj
        have h13 : i < 13 := Nat.lt_of_lt_of_le hi (List.length_take_le ..)
        have h16 : i < 16 := by omega
        have hval := rolling_seed21 seed i h16
        have hr : i < (Schedule.rolling 5 seed).length := by rw [Schedule.rolling_length]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some] at hval
        have hx : i < xs.length := by dsimp [xs]; rw [inputs21_length]; omega
        simpa only [List.getElem_take, List.getElem_map, seed, block21, Vector.getElem_ofFn,
          word21, xs, List.getElem?_eq_getElem hx, Option.map_some, Option.getD_some] using hval.symm

/-- Every generated trajectory meeting the word constraints is recovered by the ten-coordinate search. -/
theorem rolling21_recover (coefficients : Nat → Word) (initial target : History)
    (seed : Vector Word 16) (low : BitVec 8) (w14 w15 : Word)
    (hpadding : seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15)
    (htarget : run (stateOf initial) (((List.range 21).map coefficients).zip
      (Schedule.rolling 5 seed)) = stateOf target) :
    let inputs := ((List.range 21).map coefficients).zip (Schedule.rolling 5 seed)
    let steps := observedSteps (stateOf initial) inputs
    let early := trajectoryEarly21 steps
    let a6 := (steps.getD 5 (0, 0)).2
    let shaped := shapedEarly21 coefficients target (freeEarly21 early) w14 w15
    shaped = early ∧
      a6 ∈ solutions21 coefficients initial target shaped low w14 w15 ∧
      inputs21 coefficients initial shaped a6 target = inputs ∧
      block21 coefficients initial target shaped a6 = seed := by
  let inputs := ((List.range 21).map coefficients).zip (Schedule.rolling 5 seed)
  let steps := observedSteps (stateOf initial) inputs
  let early := trajectoryEarly21 steps
  let a6 := (steps.getD 5 (0, 0)).2
  let shaped := shapedEarly21 coefficients target (freeEarly21 early) w14 w15
  have hc : inputs.map Prod.fst = (List.range 21).map coefficients :=
    List.map_fst_zip (by simp [Schedule.rolling_length])
  have hrep : inputs21 coefficients initial early a6 target = inputs :=
    inputs21_observed_complete coefficients initial target inputs hc htarget
  have hv := valid21_of_rolling_representation coefficients initial target early a6
    seed low w14 w15 hpadding hrep
  change shaped = early ∧
    a6 ∈ solutions21 coefficients initial target shaped low w14 w15 ∧
    inputs21 coefficients initial shaped a6 target = inputs ∧
    block21 coefficients initial target shaped a6 = seed
  have hshape : shaped = early := by
    simpa only [hv.2.1, hv.2.2.1] using shapedEarly21_complete coefficients initial target early a6
  refine ⟨hshape, shapedEarly21_solutions_complete coefficients initial target early a6 low w14 w15 hv,
    hshape ▸ hrep, ?_⟩
  rw [hshape]
  apply Vector.ext
  intro i hi
  simp only [block21, Vector.getElem_ofFn, word21_eq_rolling_at coefficients initial target early a6 seed hrep,
    rolling_seed21 seed i hi]

/-- The ten-coordinate search is complete and sound for translated targets. -/
theorem translatedTarget21_iff_solutions (coefficients : Nat → Word)
    (start target offset : State) (low : BitVec 8) (w14 w15 : Word) :
    let initial := historyOf start
    let final := historyOf (untranslateState target offset)
    (∃ seed : Vector Word 16,
      (seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15) ∧
        translateState (run start (((List.range 21).map coefficients).zip
          (Schedule.rolling 5 seed))) offset = target) ↔
    ∃ (free : Vector Word 10) (a6 : Word),
      a6 ∈ solutions21 coefficients initial final
        (shapedEarly21 coefficients final free w14 w15) low w14 w15 := by
  constructor
  · rintro ⟨seed, hpad, htarget⟩
    have ht := (target_history_iff _ target offset).mp htarget
    have hrun := congrArg stateOf ht
    have hrecover := rolling21_recover coefficients (historyOf start)
      (historyOf (untranslateState target offset)) seed low w14 w15 hpad
      (by simpa only [stateOf_historyOf] using hrun)
    exact ⟨_, _, hrecover.2.1⟩
  · rintro ⟨free, a6, hmem⟩
    have hv := (mem_solutions21 coefficients (historyOf start)
      (historyOf (untranslateState target offset)) _ a6 low w14 w15).mp hmem
    exact ⟨_, valid21_translated_target coefficients start target offset _ a6 low w14 w15 hv⟩

#print axioms inputs21_observed_complete
#print axioms rolling21_recover
#print axioms translatedTarget21_iff_solutions

end WordRecurrences.Schedule21
