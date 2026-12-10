import Schedule
import ReferenceRoundState
import Q0Fiber
import Q0Ordered
import Step18Decouple

namespace WordRecurrences.Step19ThreeEq

private def first11 (coeff : Nat → Word) (early : Vector Word 11) : List (Word × Word) :=
  [(coeff 0, early[0]), (coeff 1, early[1]), (coeff 2, early[2]), (coeff 3, early[3]),
   (coeff 4, early[4]), (coeff 5, early[5]), (coeff 6, early[6]), (coeff 7, early[7]),
   (coeff 8, early[8]), (coeff 9, early[9]), (coeff 10, early[10])]

private def last8 (coeff : Nat → Word) : History :=
  ⟨coeff 18, coeff 17, coeff 16, coeff 15, coeff 14, coeff 13, coeff 12, coeff 11⟩

def inputs19 (coeff : Nat → Word) (initial target : History) (early : Vector Word 11) :
    List (Word × Word) :=
  impliedInputs initial (first11 coeff early ++ suffix (last8 coeff) target)

def word19 (coeff : Nat → Word) (initial target : History) (early : Vector Word 11)
    (i : Nat) : Word :=
  ((inputs19 coeff initial target early).map Prod.snd).getD i 0

def block19 (coeff : Nat → Word) (initial target : History) (early : Vector Word 11) :
    Vector Word 16 :=
  Vector.ofFn fun i => word19 coeff initial target early i

def valid19 (coeff : Nat → Word) (initial target : History) (early : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word) : Prop :=
  let w := word19 coeff initial target early
  (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧
    scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
    scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
    scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18

instance (coeff : Nat → Word) (initial target : History) (early : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word) : Decidable (valid19 coeff initial target early low w14 w15) := by
  unfold valid19
  infer_instance

private def boundary15 (coeff : Nat → Word) (target : History) (a9 a10 a11 : Word) : Word :=
  impliedWord (coeff 15)
    ⟨target.x4, target.x5, target.x6, target.x7, a11, a10, a9, 0⟩ target.x3

private def boundary14 (coeff : Nat → Word) (target : History) (a8 a9 a10 a11 : Word) : Word :=
  impliedWord (coeff 14)
    ⟨target.x5, target.x6, target.x7, a11, a10, a9, a8, 0⟩ target.x4

private def boundary13 (coeff : Nat → Word) (target : History) (a7 a8 a9 a10 a11 : Word) : Word :=
  impliedWord (coeff 13)
    ⟨target.x6, target.x7, a11, a10, a9, a8, a7, 0⟩ target.x5

private theorem low_sub (x y : Word) :
    (x - y).setWidth 8 = x.setWidth 8 - y.setWidth 8 := by
  exact BitVec.eq_sub_iff_add_eq.mpr (by
    simpa only [BitVec.setWidth_add _ _ (by decide : 8 ≤ 32)] using
      congrArg (BitVec.setWidth 8) (BitVec.sub_add_cancel x y))

private theorem sub_cancel_oldest {n : Nat} (x y : BitVec n) : x - (x - y) = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm y, BitVec.sub_add_cancel]

private theorem low_byte_shape (off : Word) (hi : BitVec 24) (low : BitVec 8) :
    (off - (hi ++ (off.setWidth 8 - low))).setWidth 8 = low := by
  rw [low_sub, BitVec.setWidth_append_eq_right, sub_cancel_oldest]

private theorem join_word (x : Word) : x.extractLsb' 8 24 ++ x.setWidth 8 = x :=
  (BitVec.eq_extractLsb'_append_extractLsb' x 24 (by decide)).symm

/-- Fill observations a4 through a11 from a4, a5, a9, a10, a11 and the high bits of a6. -/
def byteTail19 (coeff : Nat → Word) (target : History) (free : Vector Word 5)
    (hi : BitVec 24) (low : BitVec 8) (w14 w15 : Word) : Vector Word 8 :=
  let a8 := boundary15 coeff target free[2] free[3] free[4] - w15
  let a7 := boundary14 coeff target a8 free[2] free[3] free[4] - w14
  let a6 := hi ++ ((boundary13 coeff target a7 a8 free[2] free[3] free[4]).setWidth 8 - low)
  #v[free[0], free[1], a6, a7, a8, free[2], free[3], free[4]]

def byteTailParams19 (tail : Vector Word 8) : Vector Word 5 × BitVec 24 :=
  (#v[tail[0], tail[1], tail[5], tail[6], tail[7]], tail[2].extractLsb' 8 24)

private def withPrefix (a1 a2 a3 : Word) (tail : Vector Word 8) : Vector Word 11 :=
  #v[a1, a2, a3, tail[0], tail[1], tail[2], tail[3], tail[4], tail[5], tail[6], tail[7]]

def selectorEarly19 (coeff : Nat → Word) (target : History) (a1 a2 a3 a9 a10 a11 : Word)
    (hi : BitVec 24) (low : BitVec 8) (w14 w15 : Word) : Vector Word 11 :=
  let tail := byteTail19 coeff target #v[0, 0, a9, a10, a11] hi low w14 w15
  let a5 := 0xffffffff - (a9 - temp2 tail[4] tail[3] tail[2])
  #v[a1, a2, a3, a5, a5, tail[2], tail[3], tail[4], a9, a10, a11]

private def beforeLast (target : History) (a11 : Word) : History :=
  ⟨target.x1, target.x2, target.x3, target.x4, target.x5, target.x6, target.x7, a11⟩

private def appendObs (early : Vector Word 10) (a11 : Word) : Vector Word 11 :=
  #v[early[0], early[1], early[2], early[3], early[4], early[5], early[6], early[7],
    early[8], early[9], a11]

private def selectorHigh13 (coeff : Nat → Word) (target : History) (a9 a10 a11 : Word)
    (hi : BitVec 24) (low : BitVec 8) (w14 w15 : Word) : BitVec 24 :=
  let tail := byteTail19 coeff target #v[0, 0, a9, a10, a11] hi low w14 w15
  (boundary13 coeff target tail[3] tail[4] a9 a10 a11 - tail[2]).extractLsb' 8 24

private def thirdEquation (w : Nat → Word) : Prop :=
  scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18

private instance (w : Nat → Word) : Decidable (thirdEquation w) :=
  inferInstanceAs (Decidable (_ = _))

/-- Enumerate the two sequential q0 fibers, then check the third recurrence. -/
def solutions19 (coeff : Nat → Word) (initial target : History) (a1 a9 a10 a11 : Word)
    (hi : BitVec 24) (low : BitVec 8) (w14 w15 : Word) : List (Word × Word) :=
  let hi13 := selectorHigh13 coeff target a9 a10 a11 hi low w14 w15
  (Step18Decouple.solutions18 coeff initial (beforeLast target a11) a1 a9 a10 hi13 low w14 w15).filter
    fun (a2, a3) => decide (thirdEquation (word19 coeff initial target
      (selectorEarly19 coeff target a1 a2 a3 a9 a10 a11 hi low w14 w15)))

section Solver

variable (coeff : Nat → Word) (initial target : History) (a1 a2 a3 a9 a10 a11 : Word)
  (hi : BitVec 24) (low : BitVec 8) (w14 w15 : Word)

private theorem selector_append :
    selectorEarly19 coeff target a1 a2 a3 a9 a10 a11 hi low w14 w15 =
      appendObs (Step18Decouple.selectorEarly18 coeff (beforeLast target a11) a1 a2 a3 a9 a10
        (selectorHigh13 coeff target a9 a10 a11 hi low w14 w15) low w14 w15) a11 := by
  let t := byteTail19 coeff target #v[0, 0, a9, a10, a11] hi low w14 w15
  let off := boundary13 coeff target t[3] t[4] a9 a10 a11
  let shape (a6 : Word) :=
    let a5 := 0xffffffff - (a9 - temp2 t[4] t[3] a6)
    #v[a1, a2, a3, a5, a5, a6, t[3], t[4], a9, a10, a11]
  have hlo : (off - t[2]).setWidth 8 = low := by
    exact low_byte_shape off hi low
  have h : (off - t[2]).extractLsb' 8 24 ++ low = off - t[2] :=
    hlo ▸ join_word (off - t[2])
  have hs : shape t[2] = shape (off - ((off - t[2]).extractLsb' 8 24 ++ low)) :=
    congrArg shape ((congrArg (off - ·) h).trans (sub_cancel_oldest _ _)).symm
  simpa only [selectorEarly19, appendObs, Step18Decouple.selectorEarly18, Step18Decouple.shapedEarly18,
    shape, off, t, selectorHigh13, byteTail19, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ] using! hs

private theorem valid19_iff_valid18 (early : Vector Word 10) :
    valid19 coeff initial target (appendObs early a11) low w14 w15 ↔
      Step18Decouple.valid18 coeff initial (beforeLast target a11) early low w14 w15 ∧
        thirdEquation (word19 coeff initial target (appendObs early a11)) :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩,
   fun ⟨h, h3⟩ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h3⟩⟩

theorem solutions19_complete
    (h : valid19 coeff initial target (selectorEarly19 coeff target a1 a2 a3 a9 a10 a11 hi low w14 w15)
      low w14 w15) :
    (a2, a3) ∈ solutions19 coeff initial target a1 a9 a10 a11 hi low w14 w15 := by
  simp only [solutions19, List.mem_filter, decide_eq_true_eq, selector_append]
  rw [selector_append, valid19_iff_valid18] at h
  exact ⟨Step18Decouple.solutions18_complete coeff initial _ a1 a2 a3 a9 a10 _ low w14 w15 h.1, h.2⟩

theorem solutions19_sound
    (h : (a2, a3) ∈ solutions19 coeff initial target a1 a9 a10 a11 hi low w14 w15) :
    valid19 coeff initial target (selectorEarly19 coeff target a1 a2 a3 a9 a10 a11 hi low w14 w15)
      low w14 w15 := by
  simp only [solutions19, List.mem_filter, decide_eq_true_eq, selector_append] at h
  rw [selector_append, valid19_iff_valid18]
  exact ⟨Step18Decouple.solutions18_sound coeff initial _ a1 a2 a3 a9 a10 _ low w14 w15 h.1, h.2⟩

theorem solutions19_length_le :
    (solutions19 coeff initial target a1 a9 a10 a11 hi low w14 w15).length ≤ 2048 * 2048 :=
  Nat.le_trans (List.length_filter_le _ _) (Step18Decouple.solutions18_length_le ..)

end Solver

section Trajectory

variable (coeff : Nat → Word) (initial target : History)

theorem inputs19_hits_target (early : Vector Word 11) :
    run (stateOf initial) (inputs19 coeff initial target early) = stateOf target := by
  simp only [inputs19, run_impliedInputs, runHistory_suffix]

private theorem run_eq_foldl (s : State) (inputs : List (Word × Word)) :
    run s inputs = inputs.foldl (fun s kw => round kw.1 kw.2 s) s := by
  induction inputs generalizing s with
  | nil => rfl
  | cons kw xs ih => exact ih (round kw.1 kw.2 s)

private theorem inputs19_length (early : Vector Word 11) :
    (inputs19 coeff initial target early).length = 19 := rfl

private theorem inputs19_mapIdx (early : Vector Word 11) :
    ((inputs19 coeff initial target early).map Prod.snd).mapIdx (fun i w => (coeff i, w)) =
      inputs19 coeff initial target early := by
  simp only [inputs19, first11, last8, suffix, List.cons_append, List.nil_append,
    impliedInputs, List.map_cons, List.map_nil, List.mapIdx_cons, List.mapIdx_nil, Nat.reduceAdd]

private theorem block19_toList (early : Vector Word 11) :
    (block19 coeff initial target early).toList =
      ((inputs19 coeff initial target early).map Prod.snd).take 16 := rfl

private theorem ofFn_getD (words : List Word) (n : Nat) (hlen : words.length = n) :
    List.ofFn (fun i : Fin n => words.getD i.val 0) = words := by
  subst n
  simp [List.getD_eq_getElem?_getD]

private theorem residuals19_zero_iff (words : List Word) (hlen : words.length = 19) :
    Schedule.residuals (words.take 16) (words.drop 16) = [0, 0, 0] ↔
      let w := fun i => words.getD i 0
      scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧ thirdEquation w := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin 19 → Word, List.ofFn w = words := ⟨_, ofFn_getD words 19 hlen⟩
  change [w 16 - scheduleWord (w 14) (w 9) (w 1) (w 0),
    w 17 - scheduleWord (w 15) (w 10) (w 2) (w 1),
    w 18 - scheduleWord (w 16) (w 11) (w 3) (w 2)] = [0, 0, 0] ↔
      scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
      scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18
  simp [BitVec.sub_eq_iff_eq_add]
  simp only [eq_comm]

private theorem rolling_block19 (early : Vector Word 11) :
    (let w := word19 coeff initial target early
     scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
     scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧ thirdEquation w) ↔
    (inputs19 coeff initial target early).map Prod.snd =
      Schedule.rolling 3 (block19 coeff initial target early) := by
  let words := (inputs19 coeff initial target early).map Prod.snd
  have hr := Schedule.residuals_zero_iff_rolling (block19 coeff initial target early) (words.drop 16) 3
  simpa only [block19_toList, words, List.take_append_drop, List.replicate_succ,
    List.replicate_zero, residuals19_zero_iff ((inputs19 coeff initial target early).map Prod.snd)
      (by simp [inputs19_length]), thirdEquation, word19] using hr

theorem valid19_scheduledState3 (early : Vector Word 11) (low : BitVec 8) (w14 w15 : Word)
    (h : valid19 coeff initial target early low w14 w15) :
    let b := block19 coeff initial target early
    Schedule.scheduledState 3 b coeff (stateOf initial) = stateOf target ∧
      b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 := by
  refine ⟨?_, by simpa only [block19, Vector.getElem_ofFn] using
    (show (word19 coeff initial target early 13).setWidth 8 = low ∧
      word19 coeff initial target early 14 = w14 ∧ word19 coeff initial target early 15 = w15
      from ⟨h.1, h.2.1, h.2.2.1⟩)⟩
  rw [Schedule.scheduledState, ← (rolling_block19 coeff initial target early).mp h.2.2.2,
    inputs19_mapIdx, ← run_eq_foldl, inputs19_hits_target]

theorem valid19_step20_tail_registers (initial target : State) (early : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word)
    (h : valid19 coeff (historyOf initial) (historyOf target) early low w14 w15) :
    let b := block19 coeff (historyOf initial) (historyOf target) early
    let s20 := ReferenceRoundState.state (ReferenceSchedule.word b) coeff initial 20
    s20.f = target.e ∧ s20.g = target.f ∧ s20.h = target.g := by
  have h19 := (valid19_scheduledState3 coeff (historyOf initial) (historyOf target)
    early low w14 w15 h).1
  rw [ReferenceRoundState.scheduledState_eq_state_add, stateOf_historyOf, stateOf_historyOf] at h19
  exact ⟨congrArg State.e h19, congrArg State.f h19, congrArg State.g h19⟩

private theorem observedSteps_coefficients (s : State) (xs : List (Word × Word)) :
    (observedSteps s xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing s with
  | nil => rfl
  | cons kw xs ih => exact congrArg (kw.1 :: ·) (ih (round kw.1 kw.2 s))

private theorem observedSteps_history (initial : History) (xs : List (Word × Word)) :
    runHistory initial (observedSteps (stateOf initial) xs) = historyOf (run (stateOf initial) xs) := by
  simpa only [run_impliedInputs, historyOf_stateOf] using
    congrArg (fun ys => historyOf (run (stateOf initial) ys)) (impliedInputs_observedSteps initial xs)

private def observedEarly (steps : List (Word × Word)) : Vector Word 11 :=
  let a := fun i => (steps.getD i (0, 0)).2
  #v[a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10]

private theorem inputs19_of_observed (xs : List (Word × Word))
    (hc : xs.map Prod.fst = (List.range 19).map coeff)
    (ht : historyOf (run (stateOf initial) xs) = target) :
    inputs19 coeff initial target (observedEarly (observedSteps (stateOf initial) xs)) = xs := by
  let steps := observedSteps (stateOf initial) xs
  let a := fun i => (steps.getD i (0, 0)).2
  have hs : steps = List.ofFn (fun i : Fin 19 => (coeff i, a i)) := by
    have hc' : steps.map Prod.fst = (List.range 19).map coeff :=
      (observedSteps_coefficients _ _).trans hc
    apply List.ext_getElem (by simpa using congrArg List.length hc')
    intro i hi hj
    have hf := congrArg (fun ws : List Word => ws[i]?) hc'
    simpa only [List.getElem_ofFn, a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using (Prod.ext (by
        simpa [List.getElem?_eq_getElem hi, show i < 19 by simpa using hj] using hf) rfl :
        steps[i] = (coeff i, steps[i].2))
  have hh : runHistory initial steps = target := (observedSteps_history initial xs).trans ht
  rw [hs] at hh
  change (⟨a 18, a 17, a 16, a 15, a 14, a 13, a 12, a 11⟩ : History) = target at hh
  refine (congrArg (impliedInputs initial) ?_).trans (impliedInputs_observedSteps initial xs)
  rw [← hh, show observedSteps (stateOf initial) xs = _ from hs]
  rfl

private def rollingInputs (coeff : Nat → Word) (seed : Vector Word 16) : List (Word × Word) :=
  (Schedule.rolling 3 seed).mapIdx fun i w => (coeff i, w)

private theorem pairWords_fst (coeff : Nat → Word) (words : List Word) :
    (words.mapIdx fun i w => (coeff i, w)).map Prod.fst = (List.range words.length).map coeff := by
  exact List.ext_getElem (by simp) (fun _ _ _ => by simp)

private theorem pairWords_snd (coeff : Nat → Word) (words : List Word) :
    (words.mapIdx fun i w => (coeff i, w)).map Prod.snd = words := by
  exact List.ext_getElem (by simp) (fun _ _ _ => by simp)

def recoverEarly19 (coeff : Nat → Word) (initial : History) (seed : Vector Word 16) :
    Vector Word 11 :=
  observedEarly (observedSteps (stateOf initial) (rollingInputs coeff seed))

theorem recoverEarly19_spec (seed : Vector Word 16) (low : BitVec 8) (w14 w15 : Word)
    (hp : seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15)
    (ht : Schedule.scheduledState 3 seed coeff (stateOf initial) = stateOf target) :
    let early := recoverEarly19 coeff initial seed
    block19 coeff initial target early = seed ∧ valid19 coeff initial target early low w14 w15 := by
  let early := recoverEarly19 coeff initial seed
  have hi : inputs19 coeff initial target early = rollingInputs coeff seed :=
    inputs19_of_observed coeff initial target _ (by
      simp [rollingInputs, pairWords_fst, Schedule.rolling_length]) (by
      simpa only [run_eq_foldl, rollingInputs, Schedule.scheduledState, historyOf_stateOf] using
        congrArg historyOf ht)
  have hw : (inputs19 coeff initial target early).map Prod.snd = Schedule.rolling 3 seed := by
    rw [hi, rollingInputs, pairWords_snd]
  have hb : block19 coeff initial target early = seed := by
    rw [← Vector.toList_inj, block19_toList, hw, Schedule.rolling,
      List.take_left' Vector.length_toList]
  have he := (rolling_block19 coeff initial target early).mpr (hb.symm ▸ hw)
  have hboundary : (word19 coeff initial target early 13).setWidth 8 = low ∧
      word19 coeff initial target early 14 = w14 ∧ word19 coeff initial target early 15 = w15 := by
    simpa only [block19, Vector.getElem_ofFn] using
      (show (block19 coeff initial target early)[13].setWidth 8 = low ∧
        (block19 coeff initial target early)[14] = w14 ∧
        (block19 coeff initial target early)[15] = w15 from hb.symm ▸ hp)
  exact ⟨hb, hboundary.1, hboundary.2.1, hboundary.2.2, he⟩

theorem rolling19_recover (seed : Vector Word 16) (low : BitVec 8) (w14 w15 : Word)
    (hp : seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15)
    (ht : Schedule.scheduledState 3 seed coeff (stateOf initial) = stateOf target) :
    ∃ early : Vector Word 11, block19 coeff initial target early = seed ∧
      valid19 coeff initial target early low w14 w15 :=
  ⟨recoverEarly19 coeff initial seed, recoverEarly19_spec coeff initial target seed low w14 w15 hp ht⟩

end Trajectory

section Residuals

/-- Free words W[3..12] and the high 24 bits of W[13]. -/
abbrev SeedTail19 := Vector Word 10 × BitVec 24

/-- Final history, five free observations, and the high 24 bits of a6. -/
abbrev TargetTail19 := History × (Vector Word 5 × BitVec 24)

variable (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word)
  (low : BitVec 8) (w14 w15 : Word)

private def prefixInputs (coeff : Nat → Word) (initial : History) (a1 a2 a3 : Word) :
    List (Word × Word) :=
  impliedInputs initial [(coeff 0, a1), (coeff 1, a2), (coeff 2, a3)]

private def seedWords (seed : SeedTail19) : List Word :=
  (prefixInputs coeff initial a1 a2 a3).map Prod.snd ++ seed.1.toList ++ [seed.2 ++ low, w14, w15]

private def residualWords (source : SeedTail19 × Vector Word 3) : List Word :=
  let seed := seedWords coeff initial a1 a2 a3 low w14 w15 source.1
  seed ++ Schedule.fromResiduals seed source.2.toList

private def residualInputs (source : SeedTail19 × Vector Word 3) : List (Word × Word) :=
  (residualWords coeff initial a1 a2 a3 low w14 w15 source).mapIdx fun i w => (coeff i, w)

private def tailOf (early : Vector Word 11) : Vector Word 8 :=
  #v[early[3], early[4], early[5], early[6], early[7], early[8], early[9], early[10]]

def targetEarly19 (coeff : Nat → Word) (a1 a2 a3 : Word)
    (low : BitVec 8) (w14 w15 : Word) (dest : TargetTail19) : Vector Word 11 :=
  withPrefix a1 a2 a3 (byteTail19 coeff dest.1 dest.2.1 dest.2.2 low w14 w15)

private def readWords (n : Nat) (words : List Word) : Vector Word n :=
  Vector.ofFn fun i => words.getD i.val 0

private def decodeWords (words : List Word) : SeedTail19 × Vector Word 3 :=
  ((readWords 10 ((words.drop 3).take 10), (words.getD 13 0).extractLsb' 8 24),
    readWords 3 (Schedule.residuals (words.take 16) (words.drop 16)))

def forwardResidual19 (source : SeedTail19 × Vector Word 3) : TargetTail19 :=
  let inputs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  (historyOf (run (stateOf initial) inputs),
    byteTailParams19 (tailOf (observedEarly (observedSteps (stateOf initial) inputs))))

def inverseResidual19 (dest : TargetTail19) : SeedTail19 × Vector Word 3 :=
  decodeWords ((inputs19 coeff initial dest.1 (targetEarly19 coeff a1 a2 a3 low w14 w15 dest)).map Prod.snd)

private theorem word19_boundary (target : History) (early : Vector Word 11) :
    let w := word19 coeff initial target early
    w 13 = boundary13 coeff target early[6] early[7] early[8] early[9] early[10] - early[5] ∧
    w 14 = boundary14 coeff target early[7] early[8] early[9] early[10] - early[6] ∧
    w 15 = boundary15 coeff target early[8] early[9] early[10] - early[7] := by
  exact ⟨impliedWord_oldest (coeff 13)
      ⟨target.x6, target.x7, early[10], early[9], early[8], early[7], early[6], 0⟩ _ _,
    impliedWord_oldest (coeff 14)
      ⟨target.x5, target.x6, target.x7, early[10], early[9], early[8], early[7], 0⟩ _ _,
    impliedWord_oldest (coeff 15)
      ⟨target.x4, target.x5, target.x6, target.x7, early[10], early[9], early[8], 0⟩ _ _⟩

private theorem byteTail19_boundary (target : History) (free : Vector Word 5) (hi : BitVec 24) :
    let w := word19 coeff initial target
      (withPrefix a1 a2 a3 (byteTail19 coeff target free hi low w14 w15))
    (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 := by
  have hw := word19_boundary coeff initial target
    (withPrefix a1 a2 a3 (byteTail19 coeff target free hi low w14 w15))
  simp only [hw.1, hw.2.1, hw.2.2]
  simp only [withPrefix, byteTail19, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, low_byte_shape,
    sub_cancel_oldest, and_self]

private theorem byteTail19_roundTrip (target : History) (tail : Vector Word 8)
    (h : let w := word19 coeff initial target (withPrefix a1 a2 a3 tail)
         (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15) :
    byteTail19 coeff target (byteTailParams19 tail).1 (byteTailParams19 tail).2 low w14 w15 =
      tail := by
  have hw := word19_boundary coeff initial target (withPrefix a1 a2 a3 tail)
  let o15 := boundary15 coeff target tail[5] tail[6] tail[7]
  let o14 := fun a8 => boundary14 coeff target a8 tail[5] tail[6] tail[7]
  let o13 := fun a7 a8 => boundary13 coeff target a7 a8 tail[5] tail[6] tail[7]
  have h8 : o15 - w15 = tail[4] :=
    (congrArg (o15 - ·) (hw.2.2.symm.trans h.2.2)).symm.trans (sub_cancel_oldest _ _)
  have h7 : o14 tail[4] - w14 = tail[3] :=
    (congrArg (o14 tail[4] - ·) (hw.2.1.symm.trans h.2.1)).symm.trans (sub_cancel_oldest _ _)
  have h6 : (o13 tail[3] tail[4]).setWidth 8 - low = tail[2].setWidth 8 := by
    have hlow : (o13 tail[3] tail[4] - tail[2]).setWidth 8 = low :=
      (congrArg (BitVec.setWidth 8) hw.1.symm).trans h.1
    rw [low_sub] at hlow
    rw [← hlow, sub_cancel_oldest]
  change #v[tail[0], tail[1], tail[2].extractLsb' 8 24 ++
      ((o13 (o14 (o15 - w15) - w14) (o15 - w15)).setWidth 8 - low),
      o14 (o15 - w15) - w14, o15 - w15, tail[5], tail[6], tail[7]] = tail
  rw [h8, h7, h6, join_word]
  exact Vector.ofFn_getElem (xs := tail)

private theorem length_fromResiduals (window ds : List Word) :
    (Schedule.fromResiduals window ds).length = ds.length := by
  induction ds generalizing window <;> simp [Schedule.fromResiduals, *]

private theorem length_residuals (window ws : List Word) :
    (Schedule.residuals window ws).length = ws.length := by
  induction ws generalizing window <;> simp [Schedule.residuals, *]

private theorem length_seedWords (seed : SeedTail19) :
    (seedWords coeff initial a1 a2 a3 low w14 w15 seed).length = 16 := by
  simp [seedWords, prefixInputs, impliedInputs]

private theorem length_residualWords (source : SeedTail19 × Vector Word 3) :
    (residualWords coeff initial a1 a2 a3 low w14 w15 source).length = 19 := by
  simp [residualWords, length_seedWords, length_fromResiduals]

private theorem seedWords_padding (seed : SeedTail19) (suffix : List Word) :
    let words := seedWords coeff initial a1 a2 a3 low w14 w15 seed ++ suffix
    (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15 := by
  simp [seedWords, prefixInputs, impliedInputs, List.getD_eq_getElem?_getD,
    List.append_assoc, List.getElem?_append_right]
  exact BitVec.setWidth_append_eq_right

private theorem targetInputs_forward (source : SeedTail19 × Vector Word 3) :
    let dest := forwardResidual19 coeff initial a1 a2 a3 low w14 w15 source
    inputs19 coeff initial dest.1 (targetEarly19 coeff a1 a2 a3 low w14 w15 dest) =
      residualInputs coeff initial a1 a2 a3 low w14 w15 source := by
  let xs := residualInputs coeff initial a1 a2 a3 low w14 w15 source
  let target := historyOf (run (stateOf initial) xs)
  let steps := observedSteps (stateOf initial) xs
  let tail := tailOf (observedEarly steps)
  have hr : inputs19 coeff initial target (observedEarly steps) = xs :=
    inputs19_of_observed coeff initial target xs (by
      simp [xs, residualInputs, pairWords_fst, length_residualWords]) rfl
  have hearly : withPrefix a1 a2 a3 tail = observedEarly steps := by
    let a := fun i => (steps.getD i (0, 0)).2
    have ha : a 0 = a1 ∧ a 1 = a2 ∧ a 2 = a3 := by
      simp only [a, steps, xs, residualInputs, residualWords, seedWords, prefixInputs, impliedInputs,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mapIdx_cons,
        Nat.reduceAdd, observedSteps, round_impliedWord, stateOf_push_a,
        List.getD_cons_zero, List.getD_cons_succ, and_self]
    change #v[a1, a2, a3, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10] =
      #v[a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10]
    rw [ha.1, ha.2.1, ha.2.2]
  have hb : let w := word19 coeff initial target (observedEarly steps)
      (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 := by
    simpa only [word19, hr, xs, residualInputs, pairWords_snd, residualWords] using
      seedWords_padding coeff initial a1 a2 a3 low w14 w15 source.1
        (Schedule.fromResiduals (seedWords coeff initial a1 a2 a3 low w14 w15 source.1) source.2.toList)
  have htail := byteTail19_roundTrip coeff initial a1 a2 a3 low w14 w15 target tail (hearly.symm ▸ hb)
  change inputs19 coeff initial target
    (withPrefix a1 a2 a3 (byteTail19 coeff target (byteTailParams19 tail).1
      (byteTailParams19 tail).2 low w14 w15)) = xs
  rw [htail, hearly, hr]

private theorem toList_readWords (words : List Word) (n : Nat) (hlen : words.length = n) :
    (readWords n words).toList = words := by
  simpa only [readWords, Vector.toList_ofFn] using ofFn_getD words n hlen

private theorem decode_residualWords (source : SeedTail19 × Vector Word 3) :
    decodeWords (residualWords coeff initial a1 a2 a3 low w14 w15 source) = source := by
  rcases source with ⟨⟨free, high⟩, ds⟩
  simp only [residualWords, decodeWords, List.take_left' (length_seedWords ..),
    List.drop_left' (length_seedWords ..), Schedule.residuals_fromResiduals, Prod.mk.injEq,
    ← Vector.toList_inj, toList_readWords _ _ Vector.length_toList, and_true]
  simp [seedWords, prefixInputs, impliedInputs, List.append_assoc,
    List.getD_eq_getElem?_getD, toList_readWords _ _ Vector.length_toList]
  exact BitVec.extractLsb'_append_eq_left

theorem inverse_forwardResidual19 (source : SeedTail19 × Vector Word 3) :
    inverseResidual19 coeff initial a1 a2 a3 low w14 w15
      (forwardResidual19 coeff initial a1 a2 a3 low w14 w15 source) = source := by
  simp only [inverseResidual19, targetInputs_forward, residualInputs, pairWords_snd, decode_residualWords]

private theorem take16_split (words : List Word) (hlen : words.length = 19) :
    words.take 16 = words.take 3 ++ (words.drop 3).take 10 ++
      [words.getD 13 0, words.getD 14 0, words.getD 15 0] := by
  rw [← ofFn_getD words 19 hlen]
  rfl

private theorem seedWords_decode (words : List Word) (hlen : words.length = 19)
    (hprefix : words.take 3 = (prefixInputs coeff initial a1 a2 a3).map Prod.snd)
    (hpad : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15) :
    seedWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words).1 = words.take 16 := by
  have h10 : ((words.drop 3).take 10).length = 10 := by simp [hlen]
  have h13 : (words.getD 13 0).extractLsb' 8 24 ++ low = words.getD 13 0 :=
    hpad.1 ▸ join_word (words.getD 13 0)
  simpa only [seedWords, decodeWords, toList_readWords _ _ h10, h13, hpad.2.1, hpad.2.2,
    ← hprefix] using (take16_split words hlen).symm

private theorem residualInputs_inverse (dest : TargetTail19) :
    residualInputs coeff initial a1 a2 a3 low w14 w15
      (inverseResidual19 coeff initial a1 a2 a3 low w14 w15 dest) =
    inputs19 coeff initial dest.1 (targetEarly19 coeff a1 a2 a3 low w14 w15 dest) := by
  let early := targetEarly19 coeff a1 a2 a3 low w14 w15 dest
  let words := (inputs19 coeff initial dest.1 early).map Prod.snd
  have hlen : words.length = 19 := by simp [words, inputs19_length]
  have hpad : (words.getD 13 0).setWidth 8 = low ∧ words.getD 14 0 = w14 ∧ words.getD 15 0 = w15 :=
    byteTail19_boundary coeff initial a1 a2 a3 low w14 w15 dest.1 dest.2.1 dest.2.2
  have hseed := seedWords_decode coeff initial a1 a2 a3 low w14 w15 words hlen rfl hpad
  have hres : (Schedule.residuals (words.take 16) (words.drop 16)).length = 3 := by
    simp [length_residuals, hlen]
  change ((residualWords coeff initial a1 a2 a3 low w14 w15 (decodeWords words)).mapIdx
    fun i w => (coeff i, w)) = inputs19 coeff initial dest.1 early
  simp only [residualWords, hseed,
    show (decodeWords words).2.toList = _ from toList_readWords _ _ hres,
    Schedule.fromResiduals_residuals, List.take_append_drop, words, inputs19_mapIdx]

private theorem observedEarly_inputs19 (target : History) (early : Vector Word 11) :
    observedEarly (observedSteps (stateOf initial) (inputs19 coeff initial target early)) = early := by
  simpa only [inputs19, observedSteps_impliedInputs] using!
    (Vector.ofFn_getElem (xs := early))

private theorem byteTailParams19_build (target : History) (free : Vector Word 5) (hi : BitVec 24) :
    byteTailParams19 (byteTail19 coeff target free hi low w14 w15) = (free, hi) :=
  Prod.ext (show (Vector.ofFn fun i : Fin 5 => free[i.val]) = free from Vector.ofFn_getElem)
    BitVec.extractLsb'_append_eq_left

private theorem tailOf_withPrefix (tail : Vector Word 8) :
    tailOf (withPrefix a1 a2 a3 tail) = tail :=
  show (Vector.ofFn fun i : Fin 8 => tail[i.val]) = tail from Vector.ofFn_getElem

theorem forward_inverseResidual19 (dest : TargetTail19) :
    forwardResidual19 coeff initial a1 a2 a3 low w14 w15
      (inverseResidual19 coeff initial a1 a2 a3 low w14 w15 dest) = dest := by
  simp only [forwardResidual19, residualInputs_inverse, inputs19_hits_target, historyOf_stateOf,
    observedEarly_inputs19, targetEarly19, tailOf_withPrefix, byteTailParams19_build, Prod.eta]

theorem inverseResidual19_zero_iff_valid19 (dest : TargetTail19) :
    (inverseResidual19 coeff initial a1 a2 a3 low w14 w15 dest).2 = #v[0, 0, 0] ↔
      valid19 coeff initial dest.1 (targetEarly19 coeff a1 a2 a3 low w14 w15 dest) low w14 w15 := by
  let early := targetEarly19 coeff a1 a2 a3 low w14 w15 dest
  let words := (inputs19 coeff initial dest.1 early).map Prod.snd
  have hlen : words.length = 19 := by simp [words, inputs19_length]
  have hres : (Schedule.residuals (words.take 16) (words.drop 16)).length = 3 := by
    simp [length_residuals, hlen]
  have hp := byteTail19_boundary coeff initial a1 a2 a3 low w14 w15 dest.1 dest.2.1 dest.2.2
  change readWords 3 (Schedule.residuals (words.take 16) (words.drop 16)) = _ ↔ _
  rw [← Vector.toList_inj, toList_readWords _ _ hres,
    show (#v[0, 0, 0] : Vector Word 3).toList = [0, 0, 0] from rfl,
    residuals19_zero_iff words hlen]
  exact ⟨fun h => ⟨hp.1, hp.2.1, hp.2.2, h⟩, fun h => h.2.2.2⟩

/-- Every seed tail contributes exactly one valid destination in complete enumerations. -/
theorem count_valid_tails19_eq_seed_count (seeds : List SeedTail19) (dests : List TargetTail19)
    (hseeds : seeds.Nodup) (hdests : dests.Nodup)
    (allSeeds : ∀ seed, seed ∈ seeds) (allDests : ∀ dest, dest ∈ dests) :
    (dests.countP fun dest => decide (valid19 coeff initial dest.1
      (targetEarly19 coeff a1 a2 a3 low w14 w15 dest) low w14 w15)) = seeds.length := by
  let forward := forwardResidual19 coeff initial a1 a2 a3 low w14 w15
  let inverse := inverseResidual19 coeff initial a1 a2 a3 low w14 w15
  let encode := fun seed : SeedTail19 => forward (seed, #v[0, 0, 0])
  have hleft (seed : SeedTail19) : inverse (encode seed) = (seed, #v[0, 0, 0]) :=
    inverse_forwardResidual19 coeff initial a1 a2 a3 low w14 w15 _
  have hright (dest : TargetTail19) : forward (inverse dest) = dest :=
    forward_inverseResidual19 coeff initial a1 a2 a3 low w14 w15 dest
  have hn : (seeds.map encode).Nodup := List.pairwise_map.mpr (hseeds.imp (fun ne eq => ne (by
    simpa only [hleft] using congrArg (fun dest => (inverse dest).1) eq)))
  rw [List.countP_eq_length_filter, ← List.length_map (f := encode)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hdests) hn).2 ?_)
  intro dest
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, allDests dest, true_and,
    ← inverseResidual19_zero_iff_valid19]
  exact ⟨fun hz => ⟨(inverse dest).1, allSeeds _,
    (congrArg forward
      (show ((inverse dest).1, #v[0, 0, 0]) = inverse dest from Prod.ext rfl hz.symm)).trans
        (hright dest)⟩,
    fun ⟨seed, _, h⟩ =>
      (congrArg (fun t => (inverse t).2) h).symm.trans (congrArg Prod.snd (hleft seed))⟩

end Residuals

section Counts

set_option exponentiation.threshold 440

theorem seed_count19 : (2 : Nat) ^ 344 = 2 ^ 256 * 2 ^ 88 := by decide

theorem twoStage_counts19 :
    (2 : Nat) ^ 88 * 2 ^ 96 = 2 ^ 184 ∧
    (2 : Nat) ^ 344 * 2 ^ 96 = 2 ^ 256 * 2 ^ 184 := by decide

theorem valid_tail_ratio19 : (2 : Rat) ^ 88 / 2 ^ 184 = 1 / 2 ^ 96 := by decide +kernel

theorem mean_valid_tails19_eq (counts : List Nat) (htotal : counts.sum = 2 ^ 344)
    (htargets : counts.length = 2 ^ 256) :
    counts.sum / counts.length = 2 ^ 88 := by
  simp only [htotal, htargets]

end Counts

end WordRecurrences.Step19ThreeEq
