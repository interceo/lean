import Schedule
import Trajectory21
import Q0Fiber

namespace WordRecurrences.Step18Decouple

open Schedule21 (q0Coordinates mem_q0Coordinates q0Coordinates_eq_original q0Fiber_length_le_2048)

private def first10 (coeff : Nat → Word) (early : Vector Word 10) : List (Word × Word) :=
  [(coeff 0, early[0]), (coeff 1, early[1]), (coeff 2, early[2]), (coeff 3, early[3]),
   (coeff 4, early[4]), (coeff 5, early[5]), (coeff 6, early[6]), (coeff 7, early[7]),
   (coeff 8, early[8]), (coeff 9, early[9])]

private def last8 (coeff : Nat → Word) : History :=
  ⟨coeff 17, coeff 16, coeff 15, coeff 14, coeff 13, coeff 12, coeff 11, coeff 10⟩

def inputs18 (coeff : Nat → Word) (initial target : History) (early : Vector Word 10) :
    List (Word × Word) :=
  impliedInputs initial (first10 coeff early ++ suffix (last8 coeff) target)

def word18 (coeff : Nat → Word) (initial target : History) (early : Vector Word 10)
    (i : Nat) : Word :=
  ((inputs18 coeff initial target early)[i]?.map Prod.snd).getD 0

def block18 (coeff : Nat → Word) (initial target : History) (early : Vector Word 10) :
    Vector Word 16 :=
  Vector.ofFn fun i => word18 coeff initial target early i

def valid18 (coeff : Nat → Word) (initial target : History) (early : Vector Word 10)
    (low : BitVec 8) (w14 w15 : Word) : Prop :=
  let w := word18 coeff initial target early
  (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧
    scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
    scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17

section Trajectory

variable (coeff : Nat → Word) (initial target : History)

theorem inputs18_hits_target (early : Vector Word 10) :
    run (stateOf initial) (inputs18 coeff initial target early) = stateOf target := by
  simp only [inputs18, run_impliedInputs, runHistory_suffix]

private theorem run_eq_foldl (s : State) (inputs : List (Word × Word)) :
    run s inputs = inputs.foldl (fun s kw => round kw.1 kw.2 s) s := by
  induction inputs generalizing s with
  | nil => rfl
  | cons kw xs ih => exact ih (round kw.1 kw.2 s)

private theorem rolling_seed (seed : Vector Word 16) (i : Nat) (hi : i < 16) :
    (Schedule.rolling 2 seed).getD i 0 = seed[i] := by
  simp only [Schedule.rolling, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hi : i < seed.toList.length),
    List.getElem?_eq_getElem (by simpa using hi : i < seed.toList.length),
    Option.getD_some, Vector.getElem_toList]

private theorem inputs18_length (early : Vector Word 10) :
    (inputs18 coeff initial target early).length = 18 := by
  rfl

private theorem rolling_block (early : Vector Word 10) (low : BitVec 8) (w14 w15 : Word)
    (h : valid18 coeff initial target early low w14 w15) :
    Schedule.rolling 2 (block18 coeff initial target early) =
      (inputs18 coeff initial target early).map Prod.snd := by
  apply List.ext_getElem (by simp [Schedule.rolling_length, inputs18_length])
  intro i hi hj
  suffices he : (Schedule.rolling 2 (block18 coeff initial target early)).getD i 0 =
      word18 coeff initial target early i by
    simpa only [word18, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (List.length_map Prod.snd ▸ hj), List.getElem_map,
      Option.map_some, Option.getD_some] using he
  by_cases hs : i < 16
  · simp only [rolling_seed _ i hs, block18, Vector.getElem_ofFn]
  · have hlen := Schedule.rolling_length 2 (block18 coeff initial target early)
    rcases (show i = 16 ∨ i = 17 by omega) with rfl | rfl
    · simpa only [Schedule.rolling_step 2 _ 0 (by decide), Nat.reduceAdd,
        rolling_seed _ 14 (by decide), rolling_seed _ 9 (by decide),
        rolling_seed _ 1 (by decide), rolling_seed _ 0 (by decide),
        block18, Vector.getElem_ofFn] using h.2.2.2.1
    · simpa only [Schedule.rolling_step 2 _ 1 (by decide), Nat.reduceAdd,
        rolling_seed _ 15 (by decide), rolling_seed _ 10 (by decide),
        rolling_seed _ 2 (by decide), rolling_seed _ 1 (by decide),
        block18, Vector.getElem_ofFn] using h.2.2.2.2

private theorem inputs18_mapIdx (early : Vector Word 10) :
    ((inputs18 coeff initial target early).map Prod.snd).mapIdx (fun i w => (coeff i, w)) =
      inputs18 coeff initial target early := by
  simp only [inputs18, first10, last8, suffix, List.cons_append, List.nil_append,
    impliedInputs, List.map_cons, List.map_nil, List.mapIdx_cons, List.mapIdx_nil, Nat.reduceAdd]

theorem valid18_scheduledState2 (early : Vector Word 10) (low : BitVec 8) (w14 w15 : Word)
    (h : valid18 coeff initial target early low w14 w15) :
    let b := block18 coeff initial target early
    Schedule.scheduledState 2 b coeff (stateOf initial) = stateOf target ∧
      b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 := by
  refine ⟨?_, by simpa only [block18, Vector.getElem_ofFn] using
    (show (word18 coeff initial target early 13).setWidth 8 = low ∧
      word18 coeff initial target early 14 = w14 ∧ word18 coeff initial target early 15 = w15
      from ⟨h.1, h.2.1, h.2.2.1⟩)⟩
  rw [Schedule.scheduledState, rolling_block coeff initial target early low w14 w15 h]
  rw [inputs18_mapIdx, ← run_eq_foldl, inputs18_hits_target]

private theorem observedSteps_coefficients (s : State) (xs : List (Word × Word)) :
    (observedSteps s xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing s with
  | nil => rfl
  | cons kw xs ih =>
    rcases kw with ⟨k, w⟩
    simp only [observedSteps, List.map_cons, ih]

private theorem observedSteps_history (initial : History) (xs : List (Word × Word)) :
    runHistory initial (observedSteps (stateOf initial) xs) = historyOf (run (stateOf initial) xs) := by
  simpa only [run_impliedInputs, historyOf_stateOf] using
    congrArg (fun ys => historyOf (run (stateOf initial) ys)) (impliedInputs_observedSteps initial xs)

private def rollingInputs (coeff : Nat → Word) (seed : Vector Word 16) : List (Word × Word) :=
  (Schedule.rolling 2 seed).mapIdx fun i w => (coeff i, w)

def recoverEarly18 (coeff : Nat → Word) (initial : History) (seed : Vector Word 16) :
    Vector Word 10 :=
  let steps := observedSteps (stateOf initial) (rollingInputs coeff seed)
  Vector.ofFn fun i => (steps.getD i (0, 0)).2

private theorem recover_inputs (seed : Vector Word 16)
    (ht : Schedule.scheduledState 2 seed coeff (stateOf initial) = stateOf target) :
    inputs18 coeff initial target (recoverEarly18 coeff initial seed) = rollingInputs coeff seed := by
  let xs := rollingInputs coeff seed
  let steps := observedSteps (stateOf initial) xs
  let a := fun i => (steps.getD i (0, 0)).2
  have hs : steps = List.ofFn (fun i : Fin 18 => (coeff i, a i)) := by
    have hc : steps.map Prod.fst = xs.map Prod.fst := observedSteps_coefficients _ _
    apply List.ext_getElem (by
      simpa [xs, rollingInputs, Schedule.rolling_length] using congrArg List.length hc)
    intro i hi _
    have hj : i < xs.length := (show steps.length = xs.length by
      simpa only [List.length_map] using congrArg List.length hc) ▸ hi
    have hf := congrArg (fun ws : List Word => ws[i]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at hf
    simpa only [List.getElem_ofFn, a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using (Prod.ext (by
        simpa only [xs, rollingInputs, List.getElem_mapIdx] using hf) rfl :
        steps[i] = (coeff i, steps[i].2))
  have hh : runHistory initial steps = target := by
    simpa only [steps, observedSteps_history, run_eq_foldl, xs, rollingInputs,
      Schedule.scheduledState, historyOf_stateOf] using congrArg historyOf ht
  rw [hs] at hh
  change (⟨a 17, a 16, a 15, a 14, a 13, a 12, a 11, a 10⟩ : History) = target at hh
  refine Eq.trans (congrArg (impliedInputs initial) ?_) (impliedInputs_observedSteps initial xs)
  change first10 coeff (recoverEarly18 coeff initial seed) ++ suffix (last8 coeff) target = steps
  rw [← hh, hs]
  simp only [first10, recoverEarly18, Vector.getElem_ofFn, last8, suffix, List.ofFn_succ,
    List.ofFn_zero, List.cons_append, List.nil_append, Fin.val_succ, Fin.val_zero, Nat.reduceAdd, a, steps, xs]

private theorem recover_word (seed : Vector Word 16)
    (ht : Schedule.scheduledState 2 seed coeff (stateOf initial) = stateOf target) (i : Nat) :
    word18 coeff initial target (recoverEarly18 coeff initial seed) i =
      (Schedule.rolling 2 seed).getD i 0 := by
  simp [word18, recover_inputs coeff initial target seed ht, rollingInputs,
    List.getD_eq_getElem?_getD, Option.map_map, Function.comp_def]

theorem rolling18_recover (seed : Vector Word 16) (low : BitVec 8) (w14 w15 : Word)
    (hp : seed[13].setWidth 8 = low ∧ seed[14] = w14 ∧ seed[15] = w15)
    (ht : Schedule.scheduledState 2 seed coeff (stateOf initial) = stateOf target) :
    ∃ early : Vector Word 10, block18 coeff initial target early = seed ∧
      valid18 coeff initial target early low w14 w15 := by
  refine ⟨recoverEarly18 coeff initial seed, Vector.ext (fun i hi => by
    simpa only [block18, Vector.getElem_ofFn] using
      (recover_word coeff initial target seed ht i).trans (rolling_seed seed i hi)), ?_⟩
  simp only [valid18, recover_word coeff initial target seed ht]
  exact ⟨(rolling_seed seed 13 (by decide)) ▸ hp.1,
    (rolling_seed seed 14 (by decide)) ▸ hp.2.1, (rolling_seed seed 15 (by decide)) ▸ hp.2.2,
    (Schedule.rolling_step 2 seed 0 (by decide)).symm,
    (Schedule.rolling_step 2 seed 1 (by decide)).symm⟩

end Trajectory

section Shaping

variable (coeff : Nat → Word) (initial target : History)

private def boundary15 (a9 a10 : Word) : Word :=
  impliedWord (coeff 15)
    ⟨target.x3, target.x4, target.x5, target.x6, target.x7, a10, a9, 0⟩ target.x2

private def boundary14 (a8 a9 a10 : Word) : Word :=
  impliedWord (coeff 14)
    ⟨target.x4, target.x5, target.x6, target.x7, a10, a9, a8, 0⟩ target.x3

private def boundary13 (a7 a8 a9 a10 : Word) : Word :=
  impliedWord (coeff 13)
    ⟨target.x5, target.x6, target.x7, a10, a9, a8, a7, 0⟩ target.x4

/-- Shape the three boundary words by solving for the oldest coordinate at each step. -/
def shapedEarly18 (a1 a2 a3 a4 a5 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word) : Vector Word 10 :=
  let a8 := boundary15 coeff target a9 a10 - w15
  let a7 := boundary14 coeff target a8 a9 a10 - w14
  let a6 := boundary13 coeff target a7 a8 a9 a10 - (hi ++ low)
  #v[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]

private theorem word18_boundary (early : Vector Word 10) :
    let w := word18 coeff initial target early
    w 13 = boundary13 coeff target early[6] early[7] early[8] early[9] - early[5] ∧
      w 14 = boundary14 coeff target early[7] early[8] early[9] - early[6] ∧
      w 15 = boundary15 coeff target early[8] early[9] - early[7] := by
  simp only [word18, inputs18, first10, suffix, last8, impliedInputs, List.cons_append,
    List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some, push, boundary13, boundary14, boundary15]
  exact ⟨impliedWord_oldest _ ⟨target.x5, target.x6, target.x7, early[9], early[8],
      early[7], early[6], 0⟩ _ _,
    impliedWord_oldest _ ⟨target.x4, target.x5, target.x6, target.x7, early[9], early[8],
      early[7], 0⟩ _ _,
    impliedWord_oldest _ ⟨target.x3, target.x4, target.x5, target.x6, target.x7, early[9],
      early[8], 0⟩ _ _⟩

private theorem sub_cancel_oldest (x y : Word) : x - (x - y) = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm y, BitVec.sub_add_cancel]

theorem shapedEarly18_words (a1 a2 a3 a4 a5 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word) :
    let w := word18 coeff initial target (shapedEarly18 coeff target a1 a2 a3 a4 a5 a9 a10
      hi low w14 w15)
    w 13 = hi ++ low ∧ w 14 = w14 ∧ w 15 = w15 := by
  simp only [(word18_boundary coeff initial target _).1,
    (word18_boundary coeff initial target _).2.1, (word18_boundary coeff initial target _).2.2]
  exact ⟨sub_cancel_oldest _ _, sub_cancel_oldest _ _, sub_cancel_oldest _ _⟩

theorem shapedEarly18_complete (early : Vector Word 10) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word)
    (h13 : word18 coeff initial target early 13 = hi ++ low)
    (h14 : word18 coeff initial target early 14 = w14)
    (h15 : word18 coeff initial target early 15 = w15) :
    shapedEarly18 coeff target early[0] early[1] early[2] early[3] early[4] early[8] early[9]
      hi low w14 w15 = early := by
  have hw := word18_boundary coeff initial target early
  simp only [shapedEarly18, ← h13, ← h14, ← h15, hw.1, hw.2.1, hw.2.2, sub_cancel_oldest]
  apply Vector.ext
  intro i hindex
  rcases (show i = 5 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact sub_cancel_oldest _ _ | rfl

end Shaping

section Fibers

variable (coeff : Nat → Word) (initial target : History)

def offset1 (early : Vector Word 10) : Word :=
  impliedWord (coeff 1) (push initial early[0]) 0#32

def offset2 (early : Vector Word 10) : Word :=
  impliedWord (coeff 2) (push (push initial early[0]) early[1]) 0#32

def offset9 (early : Vector Word 10) : Word :=
  impliedWord (coeff 9)
    ⟨early[8], early[7], early[6], early[5], early[4], early[3], early[2], 0⟩ early[9]

def offset10 (early : Vector Word 10) : Word :=
  impliedWord (coeff 10)
    ⟨early[9], early[8], early[7], early[6], early[5], early[4], early[3], 0⟩ target.x7

private theorem word18_affine12 (early : Vector Word 10) :
    word18 coeff initial target early 1 = early[1] + offset1 coeff initial early ∧
      word18 coeff initial target early 2 = early[2] + offset2 coeff initial early := by
  simp only [word18, inputs18, first10, impliedInputs, List.cons_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    offset1, offset2, impliedWord, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_zero,
    and_self]

private theorem word18_affine9 (early : Vector Word 10) :
    word18 coeff initial target early 9 = offset9 coeff early - early[1] := by
  exact impliedWord_oldest (coeff 9)
    ⟨early[8], early[7], early[6], early[5], early[4], early[3], early[2], 0⟩ early[9] early[1]

theorem word18_affine10 (early : Vector Word 10) :
    word18 coeff initial target early 10 = offset10 coeff target early - early[2] := by
  exact impliedWord_oldest (coeff 10)
    ⟨early[9], early[8], early[7], early[6], early[5], early[4], early[3], 0⟩ target.x7 early[2]

theorem word18_eq16_q0_iff (early : Vector Word 10) :
    let w := word18 coeff initial target early
    let b1 := offset1 coeff initial early
    let c9 := offset9 coeff early
    scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ↔
      (early[1] + b1) ∈ q0Solutions (w 16 - (w 0 + smallSigma1 (w 14) + (c9 + b1))) := by
  simp only [word18_affine9, (word18_affine12 coeff initial target early).1,
    mem_q0Solutions, schedule16_isolate]

def selectorOffset9 (early : Vector Word 10) : Word :=
  impliedWord (coeff 9)
    ⟨early[8], early[7], early[6], early[5], early[4], early[4], 0, 0⟩ early[9]

/-- Under the selector, the offset for word 9 is independent of the third coordinate. -/
theorem word18_selector9 (early : Vector Word 10) (h45 : early[3] = early[4])
    (h5 : early[4] = 0xffffffff - (early[8] - temp2 early[7] early[6] early[5])) :
    word18 coeff initial target early 9 = selectorOffset9 coeff early - early[1] := by
  simp only [word18, inputs18, first10, suffix, last8, impliedInputs, List.cons_append,
    List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some, push, selectorOffset9, h45, h5]
  exact w9_affine18 (coeff 9) early[8] early[7] early[6] early[5] early[9] early[1] early[2]

def selectorEarly18 (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word) : Vector Word 10 :=
  let pivot := shapedEarly18 coeff target 0 0 0 0 0 a9 a10 hi low w14 w15
  let a5 := 0xffffffff - (a9 - temp2 pivot[7] pivot[6] pivot[5])
  #v[a1, a2, a3, a5, a5, pivot[5], pivot[6], pivot[7], a9, a10]

theorem selectorEarly18_selector (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24)
    (low : BitVec 8) (w14 w15 : Word) :
    let e := selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15
    e[3] = e[4] ∧ e[4] = 0xffffffff - (e[8] - temp2 e[7] e[6] e[5]) := by
  dsimp [selectorEarly18]
  exact ⟨rfl, rfl⟩

private theorem selectorEarly18_words (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24)
    (low : BitVec 8) (w14 w15 : Word) :
    let w := word18 coeff initial target (selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15)
    w 13 = hi ++ low ∧ w 14 = w14 ∧ w 15 = w15 := by
  let e := selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15
  exact shapedEarly18_words coeff initial target a1 a2 a3 e[3] e[4] a9 a10 hi low w14 w15

private theorem word18_fixed01617 (early other : Vector Word 10)
    (h1 : early[0] = other[0]) (h9 : early[8] = other[8]) (h10 : early[9] = other[9]) :
    let w := word18 coeff initial target early
    let v := word18 coeff initial target other
    w 0 = v 0 ∧ w 16 = v 16 ∧ w 17 = v 17 := by
  simp only [word18, inputs18, first10, suffix, last8, impliedInputs, List.cons_append,
    List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some, push, h1, h9, h10, and_self]

def a2Candidates18 (a1 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    List Word :=
  let early := selectorEarly18 coeff target a1 0 0 a9 a10 hi low w14 w15
  let w := word18 coeff initial target early
  let b1 := offset1 coeff initial early
  q0Coordinates (w 16 - (w 0 + smallSigma1 w14 + (selectorOffset9 coeff early + b1))) b1

def a3Candidates18 (a1 a2 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word) : List Word :=
  let early := selectorEarly18 coeff target a1 a2 0 a9 a10 hi low w14 w15
  let w := word18 coeff initial target early
  let b2 := offset2 coeff initial early
  q0Coordinates (w 17 - (w 1 + smallSigma1 w15 + (offset10 coeff target early + b2))) b2

def solutions18 (a1 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    List (Word × Word) :=
  (a2Candidates18 coeff initial target a1 a9 a10 hi low w14 w15).flatMap fun a2 =>
    (a3Candidates18 coeff initial target a1 a2 a9 a10 hi low w14 w15).map fun a3 => (a2, a3)

theorem firstTwoSchedule18_iff (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word) :
    let early := selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15
    let w := word18 coeff initial target early
    (scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17) ↔
    (a2 ∈ a2Candidates18 coeff initial target a1 a9 a10 hi low w14 w15 ∧
      a3 ∈ a3Candidates18 coeff initial target a1 a2 a9 a10 hi low w14 w15) := by
  apply and_congr
  · have hs := selectorEarly18_selector coeff target a1 a2 a3 a9 a10 hi low w14 w15
    rw [(selectorEarly18_words coeff initial target a1 a2 a3 a9 a10 hi low w14 w15).2.1,
      word18_selector9 coeff initial target
        (selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15) hs.1 hs.2,
      (word18_affine12 coeff initial target _).1,
      schedule16_isolate, a2Candidates18, mem_q0Coordinates, mem_q0Solutions]
    have hf := word18_fixed01617 coeff initial target
      (selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15)
      (selectorEarly18 coeff target a1 0 0 a9 a10 hi low w14 w15) rfl rfl rfl
    rw [hf.1, hf.2.1]
    rfl
  · rw [(selectorEarly18_words coeff initial target a1 a2 a3 a9 a10 hi low w14 w15).2.2,
      word18_affine10, (word18_affine12 coeff initial target _).2,
      schedule16_isolate, a3Candidates18, mem_q0Coordinates, mem_q0Solutions,
      (word18_fixed01617 coeff initial target
      (selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15)
      (selectorEarly18 coeff target a1 a2 0 a9 a10 hi low w14 w15) rfl rfl rfl).2.2]
    simp only [(word18_affine12 coeff initial target _).1]
    rfl

private theorem mem_solutions18_fibers (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24)
    (low : BitVec 8) (w14 w15 : Word) :
    (a2, a3) ∈ solutions18 coeff initial target a1 a9 a10 hi low w14 w15 ↔
      a2 ∈ a2Candidates18 coeff initial target a1 a9 a10 hi low w14 w15 ∧
      a3 ∈ a3Candidates18 coeff initial target a1 a2 a9 a10 hi low w14 w15 := by
  simp [solutions18, List.mem_flatMap, List.mem_map, Prod.mk.injEq]

theorem solutions18_sound (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word)
    (h : (a2, a3) ∈ solutions18 coeff initial target a1 a9 a10 hi low w14 w15) :
    valid18 coeff initial target (selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15)
      low w14 w15 := by
  have hw := selectorEarly18_words coeff initial target a1 a2 a3 a9 a10 hi low w14 w15
  refine ⟨?_, hw.2.1, hw.2.2, (firstTwoSchedule18_iff coeff initial target a1 a2 a3 a9 a10
    hi low w14 w15).mpr ((mem_solutions18_fibers coeff initial target a1 a2 a3 a9 a10
    hi low w14 w15).mp h)⟩
  simp only [hw.1, BitVec.setWidth_append, Nat.le_refl, ↓reduceDIte, BitVec.setWidth_eq]

theorem solutions18_complete (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word)
    (h : valid18 coeff initial target (selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15)
      low w14 w15) :
    (a2, a3) ∈ solutions18 coeff initial target a1 a9 a10 hi low w14 w15 := by
  exact (mem_solutions18_fibers coeff initial target a1 a2 a3 a9 a10 hi low w14 w15).mpr
    ((firstTwoSchedule18_iff coeff initial target a1 a2 a3 a9 a10 hi low w14 w15).mp h.2.2.2)

/-- Every valid trajectory with the selector and prescribed word 13 is represented. -/
theorem solutions18_complete_of_selected (early : Vector Word 10) (hi : BitVec 24)
    (low : BitVec 8) (w14 w15 : Word)
    (h45 : early[3] = early[4])
    (h5 : early[4] = 0xffffffff - (early[8] - temp2 early[7] early[6] early[5]))
    (h13 : word18 coeff initial target early 13 = hi ++ low)
    (h : valid18 coeff initial target early low w14 w15) :
    (early[1], early[2]) ∈ solutions18 coeff initial target early[0] early[8] early[9]
      hi low w14 w15 := by
  apply solutions18_complete
  have hshape := shapedEarly18_complete coeff initial target early hi low w14 w15
    h13 h.2.1 h.2.2.1
  let pivot := shapedEarly18 coeff target 0 0 0 0 0 early[8] early[9] hi low w14 w15
  let a5 := 0xffffffff - (early[8] - temp2 pivot[7] pivot[6] pivot[5])
  have ha5 : a5 = early[4] :=
    (congrArg (fun e : Vector Word 10 => 0xffffffff - (early[8] - temp2 e[7] e[6] e[5]))
      hshape).trans h5.symm
  change valid18 coeff initial target
    (shapedEarly18 coeff target early[0] early[1] early[2] a5 a5 early[8] early[9] hi low w14 w15)
    low w14 w15
  rw [h45] at hshape
  rwa [ha5, hshape]

private theorem q0_index (n : Nat) (hn : n < 65536) (y : Word) :
    ((reconstructQ0 (BitVec.ofNat 32 n) y).setWidth 16).toNat = n := by
  have hlo (lo : Word) : (reconstructQ0 lo y).setWidth 16 = lo.setWidth 16 := by
    simp only [reconstructQ0, q0High, BitVec.setWidth_or, BitVec.setWidth_and,
      BitVec.setWidth_xor, BitVec.setWidth_shiftLeft_of_le (by decide : 16 ≤ 32),
      show (65535 : Word).setWidth 16 = BitVec.allOnes 16 by rfl,
      show (65536 : Word).setWidth 16 = 0#16 by rfl,
      show (393216 : Word).setWidth 16 = 0#16 by rfl,
      show (4294443008 : Word).setWidth 16 = 0#16 by rfl,
      BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, BitVec.xor_zero,
      BitVec.zero_shiftLeft]
  simp only [hlo, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.mod_eq_of_lt hn]

private theorem q0Solutions_distinct (y : Word) : (q0Solutions y).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply (List.nodup_range (n := 65536)).imp_of_mem
  intro n m hn hm hne x hx z hz heq
  have root {r v : Word} (h : (if sigma0Difference r = y then some r else none) = some v) :
      r = v := by grind
  have hidx := congrArg (fun w : Word => (w.setWidth 16).toNat)
    ((root hx).trans (heq.trans (root hz).symm))
  exact hne (by
    simpa only [q0_index n (List.mem_range.mp hn) y, q0_index m (List.mem_range.mp hm) y]
      using hidx)

private theorem q0Coordinates_length_le (y b : Word) : (q0Coordinates y b).length ≤ 2048 := by
  simpa only [q0Coordinates_eq_original, List.length_map] using
    q0Fiber_length_le_2048 _ y (q0Solutions_distinct y) (fun x => (mem_q0Solutions x y).mp)

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add (h a) ih

theorem solutions18_length_le (a1 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word) :
    (solutions18 coeff initial target a1 a9 a10 hi low w14 w15).length ≤ 2048 * 2048 := by
  refine Nat.le_trans (length_flatMap_le _ _ 2048 ?_) (Nat.mul_le_mul_right 2048
    (show (a2Candidates18 coeff initial target a1 a9 a10 hi low w14 w15).length ≤ 2048
      from q0Coordinates_length_le _ _))
  intro a2
  simpa only [List.length_map] using
    (show (a3Candidates18 coeff initial target a1 a2 a9 a10 hi low w14 w15).length ≤ 2048
      from q0Coordinates_length_le _ _)

theorem exists_step18_of_two_fibers (a1 a2 a3 a9 a10 : Word) (hi : BitVec 24) (low : BitVec 8)
    (w14 w15 : Word)
    (h : (a2, a3) ∈ solutions18 coeff initial target a1 a9 a10 hi low w14 w15) :
    let early := selectorEarly18 coeff target a1 a2 a3 a9 a10 hi low w14 w15
    let b := block18 coeff initial target early
    Schedule.scheduledState 2 b coeff (stateOf initial) = stateOf target ∧
      b[13].setWidth 8 = low ∧ b[14] = w14 ∧ b[15] = w15 := by
  exact valid18_scheduledState2 coeff initial target _ low w14 w15
    (solutions18_sound coeff initial target a1 a2 a3 a9 a10 hi low w14 w15 h)

end Fibers

end WordRecurrences.Step18Decouple
