import Trajectory21

namespace WordRecurrences.Schedule21

/-- Word 9 is affine in the oldest coordinate, with no selector assumptions. -/
theorem word21_affine9 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    word21 coefficients initial target early a6 9 =
      impliedWord (coefficients 9)
        ⟨early[7], early[6], early[5], a6, early[4], early[3], early[2], 0#32⟩ early[8] - early[1] := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  exact impliedWord_oldest (coefficients 9)
    ⟨early[7], early[6], early[5], a6, early[4], early[3], early[2], 0#32⟩ early[8] early[1]

/-- Two schedule equations are equivalent to equality of two 64-bit keys. -/
theorem firstTwoSchedule_key_iff (a2 c9 w0 w1 w2 w10 w14 w15 w16 w17 : Word) :
    (scheduleWord w14 (c9 - a2) w1 w0 = w16 ∧
      scheduleWord w15 w10 w2 w1 = w17) ↔
    (w0 + smallSigma0 w1 - a2, w1 + smallSigma0 w2) =
      (w16 - smallSigma1 w14 - c9, w17 - smallSigma1 w15 - w10) := by
  simp only [scheduleWord, Prod.mk.injEq]
  bv_decide

/-- Retain exactly the three coordinates needed by the left key. -/
def meetLeftEarly21 (early : Vector Word 12) : Vector Word 12 :=
  #v[early[0], early[1], early[2], 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Retain the pivot and right coordinates needed by the right key. -/
def meetRightEarly21 (early : Vector Word 12) : Vector Word 12 :=
  #v[0, 0, early[2], early[3], early[4], early[5], early[6],
    early[7], early[8], early[9], early[10], early[11]]

theorem meetLeft_words21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    word21 coefficients initial initial (meetLeftEarly21 early) 0 0 =
        word21 coefficients initial target early a6 0 ∧
    word21 coefficients initial initial (meetLeftEarly21 early) 0 1 =
        word21 coefficients initial target early a6 1 ∧
    word21 coefficients initial initial (meetLeftEarly21 early) 0 2 =
        word21 coefficients initial target early a6 2 := by
  exact ⟨rfl, rfl, rfl⟩

theorem meetRight_words21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    let right := word21 coefficients initial target (meetRightEarly21 early) a6
    let actual := word21 coefficients initial target early a6
    actual 9 = right 9 - early[1] ∧
    right 10 = actual 10 ∧ right 14 = actual 14 ∧ right 15 = actual 15 ∧
    right 16 = actual 16 ∧ right 17 = actual 17 := by
  dsimp only
  rw [word21_affine9]
  simp [word21, inputs21, suffix, impliedInputs, push, meetRightEarly21]


def meetLeftKey21 (coefficients : Nat → Word) (initial : History)
    (early : Vector Word 12) : Word × Word :=
  let w := word21 coefficients initial initial (meetLeftEarly21 early) 0
  (w 0 + smallSigma0 (w 1) - early[1], w 1 + smallSigma0 (w 2))

/-- Calculate the left key from the three coordinates in its support. -/
def meetLeftKeyPrefix21 (coefficients : Nat → Word) (initial : History)
    (early : Vector Word 12) : Word × Word :=
  let h1 := push initial early[0]
  let w0 := impliedWord (coefficients 0) initial early[0]
  let w1 := impliedWord (coefficients 1) h1 early[1]
  let w2 := impliedWord (coefficients 2) (push h1 early[1]) early[2]
  (w0 + smallSigma0 w1 - early[1], w1 + smallSigma0 w2)

@[csimp] theorem meetLeftKey21_eq_prefix : meetLeftKey21 = meetLeftKeyPrefix21 := by
  rfl

def meetRightKey21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) : Word × Word :=
  let w := word21 coefficients initial target (meetRightEarly21 early) a6
  (w 16 - smallSigma1 (w 14) - w 9, w 17 - smallSigma1 (w 15) - w 10)

def meetRightKeyShared21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) : Word × Word :=
  let inputs := inputs21 coefficients initial (meetRightEarly21 early) a6 target
  let w := fun (i : Nat) => (inputs[i]?.map Prod.snd).getD 0
  (w 16 - smallSigma1 (w 14) - w 9, w 17 - smallSigma1 (w 15) - w 10)

@[csimp] theorem meetRightKey21_eq_shared : meetRightKey21 = meetRightKeyShared21 := by
  rfl

/-- The two keys depend on disjoint coordinates apart from the shared pivot. -/
theorem inputs21_firstTwo_meet (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    let w := word21 coefficients initial target early a6
    (scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17) ↔
    meetLeftKey21 coefficients initial early =
      meetRightKey21 coefficients initial target early a6 := by
  have hl := meetLeft_words21 coefficients initial target early a6
  have hr := meetRight_words21 coefficients initial target early a6
  let w := word21 coefficients initial target early a6
  let r := word21 coefficients initial target (meetRightEarly21 early) a6
  have h := firstTwoSchedule_key_iff early[1] (r 9) (w 0) (w 1) (w 2)
    (w 10) (w 14) (w 15) (w 16) (w 17)
  simpa only [meetLeftKey21, meetRightKey21, hl.1, hl.2.1, hl.2.2,
    hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2] using h

/-- A right context stores a3, a4, a5, a6, a7, a8, a9, ..., a13. -/
def meetEarly21 (left : Word × Word) (right : Vector Word 11) : Vector Word 12 :=
  #v[left.1, left.2, right[0], right[1], right[2], right[4], right[5],
    right[6], right[7], right[8], right[9], right[10]]

theorem meetRightKey21_left_independent (coefficients : Nat → Word)
    (initial target : History) (left other : Word × Word) (right : Vector Word 11) :
    meetRightKey21 coefficients initial target (meetEarly21 left right) right[3] =
      meetRightKey21 coefficients initial target (meetEarly21 other right) right[3] := by
  rfl

/-- Reference join for a finite set of left coordinates and a fixed right context. -/
def meetJoin21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (right : Vector Word 11) : List (Word × Word) :=
  let key := meetRightKey21 coefficients initial target (meetEarly21 (0, 0) right) right[3]
  lefts.filter fun left => decide (meetLeftKey21 coefficients initial (meetEarly21 left right) = key)

def meetRightContext21 (pivot : Word) (tail : Vector Word 10) : Vector Word 11 :=
  #v[pivot, tail[0], tail[1], tail[2], tail[3], tail[4], tail[5],
    tail[6], tail[7], tail[8], tail[9]]

/-- Supply a4–a6 and a9–a13; recover a7 and a8 from the prescribed words. -/
def meetShapedTail21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 : Word) : Vector Word 10 :=
  let context : Vector Word 10 := #v[0, 0, 0, free[0], free[1], free[3], free[4], free[5], free[6], free[7]]
  let shaped := shapedEarly21 coefficients target context w14 w15
  #v[free[0], free[1], free[2], shaped[5], shaped[6], free[3], free[4], free[5], free[6], free[7]]

theorem meetShapedTail21_words (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (free : Vector Word 8) (w14 w15 : Word) :
    let right := meetRightContext21 pivot (meetShapedTail21 coefficients target free w14 w15)
    let w := word21 coefficients initial target (meetEarly21 left right) right[3]
    w 14 = w14 ∧ w 15 = w15 := by
  let context : Vector Word 10 := #v[left.1, left.2, pivot, free[0], free[1], free[3], free[4], free[5], free[6], free[7]]
  exact ⟨shapedEarly21_word14 coefficients initial target context free[2] w14 w15,
    shapedEarly21_word15 coefficients initial target context free[2] w14 w15⟩

def meetFreeTail21 (tail : Vector Word 10) : Vector Word 8 :=
  #v[tail[0], tail[1], tail[2], tail[5], tail[6], tail[7], tail[8], tail[9]]

theorem meetShapedTail21_complete (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (tail : Vector Word 10) :
    let right := meetRightContext21 pivot tail
    let early := meetEarly21 left right
    let w := word21 coefficients initial target early right[3]
    meetShapedTail21 coefficients target (meetFreeTail21 tail) (w 14) (w 15) = tail := by
  let right := meetRightContext21 pivot tail
  have h := shapedEarly21_complete coefficients initial target (meetEarly21 left right) right[3]
  apply Vector.ext
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases cases with h₀ | h₀ | h₀ | h₀ | h₀ | h₀ | h₀ | h₀ | h₀ | h₀ <;> subst i <;> first
    | rfl
    | exact congrArg (fun (v : Vector Word 12) => v[5]) h
    | exact congrArg (fun (v : Vector Word 12) => v[6]) h

/-- Once the early history is fixed, the byte constraint determines exactly
the low eight bits of a6; the remaining 24 bits are free. -/
theorem word13_low_iff_a6 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) :
    (word21 coefficients initial target early a6 13).setWidth 8 = low ↔
      a6 = a6.extractLsb' 8 24 ++ ((offset13 coefficients early target).setWidth 8 - low) := by
  have hw : word21 coefficients initial target early a6 13 = offset13 coefficients early target - a6 := by
    simpa [word21] using congrArg (fun x : Option Word => x.getD 0)
      (inputs21_word13 coefficients initial target early a6)
  rw [hw]
  generalize offset13 coefficients early target = d
  bv_decide

def meetByteTail21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 7) (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) : Vector Word 10 :=
  let base := meetShapedTail21 coefficients target
    #v[free[0], free[1], 0, free[2], free[3], free[4], free[5], free[6]] w14 w15
  let early := meetEarly21 (0, 0) (meetRightContext21 0 base)
  let a6 := high ++ ((offset13 coefficients early target).setWidth 8 - low)
  #v[base[0], base[1], a6, base[3], base[4], base[5], base[6], base[7], base[8], base[9]]

set_option maxHeartbeats 2000000 in
theorem meetByteTail21_words (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (free : Vector Word 7)
    (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    let right := meetRightContext21 pivot (meetByteTail21 coefficients target free high low w14 w15)
    let w := word21 coefficients initial target (meetEarly21 left right) right[3]
    (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 := by
  let base := meetShapedTail21 coefficients target
    #v[free[0], free[1], 0, free[2], free[3], free[4], free[5], free[6]] w14 w15
  let byte := (offset13 coefficients (meetEarly21 (0, 0) (meetRightContext21 0 base)) target).setWidth 8 - low
  constructor
  · let right := meetRightContext21 pivot (meetByteTail21 coefficients target free high low w14 w15)
    apply (word13_low_iff_a6 coefficients initial target (meetEarly21 left right) right[3] low).mpr
    change high ++ byte = (high ++ byte).extractLsb' 8 24 ++ byte
    have top (b : BitVec 8) : (high ++ b).extractLsb' 8 24 = high := by bv_decide
    rw [top]
  · exact meetShapedTail21_words coefficients initial target left pivot
      #v[free[0], free[1], high ++ byte, free[2], free[3], free[4], free[5], free[6]] w14 w15

def meetByteTailParams21 (tail : Vector Word 10) : Vector Word 7 × BitVec 24 :=
  (#v[tail[0], tail[1], tail[5], tail[6], tail[7], tail[8], tail[9]], tail[2].extractLsb' 8 24)

theorem meetByteTailParams21_build (coefficients : Nat → Word) (target : History)
    (free : Vector Word 7) (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    meetByteTailParams21 (meetByteTail21 coefficients target free high low w14 w15) =
      (free, high) := by
  apply Prod.ext
  · apply Vector.ext
    intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hc with h | h | h | h | h | h | h <;> subst i <;> rfl
  · have top (b : BitVec 8) : (high ++ b).extractLsb' 8 24 = high := by bv_decide
    exact top _

private def meetLeftTable21 (coefficients : Nat → Word) (initial : History)
    (lefts : List (Word × Word)) (pivot : Word) :=
  let right := meetRightContext21 pivot (Vector.replicate 10 0)
  lefts.map fun left => (meetLeftKey21 coefficients initial (meetEarly21 left right), left)

private def meetTableLookup21 (coefficients : Nat → Word) (initial target : History)
    (table : List ((Word × Word) × (Word × Word))) (right : Vector Word 11) :=
  let key := meetRightKey21 coefficients initial target (meetEarly21 (0, 0) right) right[3]
  table.filterMap fun (k, left) => if k = key then some left else none

/-- Cache the left keys shared by all right contexts with the same pivot. -/
def meetJoinBatch21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (tails : List (Vector Word 10)) :
    List (List (Word × Word)) :=
  let table := meetLeftTable21 coefficients initial lefts pivot
  tails.map fun tail => meetTableLookup21 coefficients initial target table (meetRightContext21 pivot tail)

theorem meetJoinBatch21_eq (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (tails : List (Vector Word 10)) :
    meetJoinBatch21 coefficients initial target lefts pivot tails =
      tails.map (fun tail => meetJoin21 coefficients initial target lefts (meetRightContext21 pivot tail)) := by
  unfold meetJoinBatch21 meetLeftTable21 meetTableLookup21 meetJoin21
  apply List.map_congr_left
  intro tail _
  let key := meetRightKey21 coefficients initial target
    (meetEarly21 (0, 0) (meetRightContext21 pivot tail)) (meetRightContext21 pivot tail)[3]
  induction lefts with
  | nil => rfl
  | cons left rest ih =>
    have heq : meetLeftKey21 coefficients initial (meetEarly21 left (meetRightContext21 pivot (Vector.replicate 10 0))) =
        meetLeftKey21 coefficients initial (meetEarly21 left (meetRightContext21 pivot tail)) := by rfl
    by_cases h : meetLeftKey21 coefficients initial (meetEarly21 left (meetRightContext21 pivot tail)) = key <;>
      dsimp only [key] at h <;>
      simp only [List.map_cons, List.filterMap_cons, List.filter_cons, heq, ih, h,
        ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true]

theorem mem_meetJoin21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11) :
    left ∈ meetJoin21 coefficients initial target lefts right ↔
      left ∈ lefts ∧
        let w := word21 coefficients initial target (meetEarly21 left right) right[3]
        scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
          scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 := by
  simp only [meetJoin21, List.mem_filter, decide_eq_true_eq]
  rw [← meetRightKey21_left_independent coefficients initial target left (0, 0) right]
  have h := inputs21_firstTwo_meet coefficients initial target (meetEarly21 left right) right[3]
  dsimp only at h
  rw [← h]

def meetValidated21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word) : List (Word × Word) :=
  (meetJoin21 coefficients initial target lefts right).filter fun left =>
    decide (valid21 coefficients initial target (meetEarly21 left right) right[3] low w14 w15)

def meetWordConstraints21 (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (right : Vector Word 11) : BitVec 8 × Word × Word :=
  let inputs := inputs21 coefficients initial (meetEarly21 left right) right[3] target
  let w := fun (i : Nat) => (inputs[i]?.map Prod.snd).getD 0
  ((w 13).setWidth 8, w 14, w 15)

theorem meetWordConstraints21_left_independent (coefficients : Nat → Word)
    (initial target : History) (left other : Word × Word) (right : Vector Word 11) :
    meetWordConstraints21 coefficients initial target left right =
      meetWordConstraints21 coefficients initial target other right := by
  rfl

private def checkAfterMeet21 (coefficients : Nat → Word) (initial target : History)
    (right : Vector Word 11) (low : BitVec 8) (w14 w15 : Word) (left : Word × Word) : Bool :=
  let inputs := inputs21 coefficients initial (meetEarly21 left right) right[3] target
  let w := fun (i : Nat) => (inputs[i]?.map Prod.snd).getD 0
  decide ((w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧
    scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
    scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19 ∧
    scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20)

private theorem filterAfterMeet21_eq (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (right : Vector Word 11) (low : BitVec 8) (w14 w15 : Word) :
    (meetJoin21 coefficients initial target lefts right).filter
        (checkAfterMeet21 coefficients initial target right low w14 w15) =
      meetValidated21 coefficients initial target lefts right low w14 w15 := by
  unfold meetValidated21
  apply List.filter_congr
  intro left h
  obtain ⟨_, h₁, h₂⟩ := (mem_meetJoin21 _ _ _ _ _ _).mp h
  simp only [checkAfterMeet21, valid21, h₁, h₂, true_and]
  rfl

/-- Validate each batch of matches with the right context that produced it. -/
def meetValidatedBatch21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (tails : List (Vector Word 10))
    (low : BitVec 8) (w14 w15 : Word) : List (List (Word × Word)) :=
  let joined := meetJoinBatch21 coefficients initial target lefts pivot tails
  tails.zipWith (fun tail candidates =>
    let right := meetRightContext21 pivot tail
    candidates.filter (checkAfterMeet21 coefficients initial target right low w14 w15))
    joined

theorem meetValidatedBatch21_eq (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (tails : List (Vector Word 10))
    (low : BitVec 8) (w14 w15 : Word) :
    meetValidatedBatch21 coefficients initial target lefts pivot tails low w14 w15 =
      tails.map (fun tail => meetValidated21 coefficients initial target lefts
        (meetRightContext21 pivot tail) low w14 w15) := by
  unfold meetValidatedBatch21
  rw [meetJoinBatch21_eq]
  induction tails with
  | nil => rfl
  | cons tail rest ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, filterAfterMeet21_eq, ih]

theorem mem_meetValidated21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word) :
    left ∈ meetValidated21 coefficients initial target lefts right low w14 w15 ↔
      left ∈ lefts ∧ valid21 coefficients initial target (meetEarly21 left right) right[3] low w14 w15 := by
  simp only [meetValidated21, List.mem_filter, decide_eq_true_eq, mem_meetJoin21]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2⟩

theorem meetValidated21_eq_nil_of_word_mismatch (coefficients : Nat → Word)
    (initial target : History) (lefts : List (Word × Word)) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word)
    (mismatch : meetWordConstraints21 coefficients initial target (0, 0) right ≠ (low, w14, w15)) :
    meetValidated21 coefficients initial target lefts right low w14 w15 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro left h
  have hv := ((mem_meetValidated21 coefficients initial target lefts left right low w14 w15).mp h).2
  apply mismatch
  rw [meetWordConstraints21_left_independent coefficients initial target (0, 0) left right]
  exact Prod.ext hv.1 (Prod.ext hv.2.1 hv.2.2.1)

def meetScreenedBatch21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (tails : List (Vector Word 10))
    (low : BitVec 8) (w14 w15 : Word) : List (List (Word × Word)) :=
  let table := meetLeftTable21 coefficients initial lefts pivot
  tails.map fun tail =>
    let right := meetRightContext21 pivot tail
    if meetWordConstraints21 coefficients initial target (0, 0) right = (low, w14, w15) then
      (meetTableLookup21 coefficients initial target table right).filter
        (checkAfterMeet21 coefficients initial target right low w14 w15)
    else []

@[csimp] theorem meetValidatedBatch21_eq_screened : meetValidatedBatch21 = meetScreenedBatch21 := by
  funext coefficients initial target lefts pivot tails low w14 w15
  rw [meetValidatedBatch21_eq]
  unfold meetScreenedBatch21
  apply List.map_congr_left
  intro tail _
  dsimp only
  split
  · have h := meetJoinBatch21_eq coefficients initial target lefts pivot [tail]
    simp only [meetJoinBatch21, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rw [h, filterAfterMeet21_eq]
  · apply meetValidated21_eq_nil_of_word_mismatch <;> assumption

/-- Search a finite list of compact right parameters, sharing one left table. -/
def meetByteBatch21 (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (params : List (Vector Word 7 × BitVec 24))
    (low : BitVec 8) (w14 w15 : Word) : List (List (Word × Word)) :=
  let table := meetLeftTable21 coefficients initial lefts pivot
  params.map fun (free, high) =>
    let tail := meetByteTail21 coefficients target free high low w14 w15
    let right := meetRightContext21 pivot tail
    (meetTableLookup21 coefficients initial target table right).filter
      (checkAfterMeet21 coefficients initial target right low w14 w15)

theorem meetByteBatch21_eq (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (pivot : Word) (params : List (Vector Word 7 × BitVec 24))
    (low : BitVec 8) (w14 w15 : Word) :
    meetByteBatch21 coefficients initial target lefts pivot params low w14 w15 =
      params.map (fun (free, high) =>
        let tail := meetByteTail21 coefficients target free high low w14 w15
        meetValidated21 coefficients initial target lefts (meetRightContext21 pivot tail) low w14 w15) := by
  unfold meetByteBatch21
  apply List.map_congr_left
  rintro ⟨free, high⟩ _
  let tail := meetByteTail21 coefficients target free high low w14 w15
  have h := meetJoinBatch21_eq coefficients initial target lefts pivot [tail]
  simp only [meetJoinBatch21, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact (congrArg (List.filter _) h).trans (filterAfterMeet21_eq ..)

/-- Solve for a6 with a fixed left pair, pivot and seven free right words. -/
def meetSolveA6_21 (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (free : Vector Word 7)
    (low : BitVec 8) (w14 w15 : Word) : List Word :=
  let context := #v[left.1, left.2, pivot, free[0], free[1], free[2], free[3], free[4], free[5], free[6]]
  solutions21 coefficients initial target (shapedEarly21 coefficients target context w14 w15) low w14 w15

theorem meetSolveA6_21_iff (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (free : Vector Word 7)
    (high : BitVec 24) (low : BitVec 8) (w14 w15 : Word) :
    let right := meetRightContext21 pivot (meetByteTail21 coefficients target free high low w14 w15)
    right[3] ∈ meetSolveA6_21 coefficients initial target left pivot free low w14 w15 ↔
      left ∈ meetValidated21 coefficients initial target [left] right low w14 w15 := by
  dsimp only
  rw [mem_meetValidated21, meetSolveA6_21, mem_solutions21]
  simp only [List.mem_singleton, true_and]
  rfl

theorem meetSolveA6_21_length_le (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (free : Vector Word 7)
    (low : BitVec 8) (w14 w15 : Word) :
    (meetSolveA6_21 coefficients initial target left pivot free low w14 w15).length ≤ 8 :=
  solutions21_length_le_eight ..

theorem meetSolveA6_21_total_le (coefficients : Nat → Word) (initial target : History)
    (left : Word × Word) (pivot : Word) (params : List (Vector Word 7))
    (low : BitVec 8) (w14 w15 : Word) :
    (params.map (fun free =>
      (meetSolveA6_21 coefficients initial target left pivot free low w14 w15).length)).sum
      ≤ 8 * params.length := by
  induction params with
  | nil => simp
  | cons free rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    have h := meetSolveA6_21_length_le coefficients initial target left pivot free low w14 w15
    omega

/-- A returned entry satisfies all constraints independently of the join proof. -/
theorem meetValidated21_sound (coefficients : Nat → Word) (initial target : History)
    (lefts : List (Word × Word)) (left : Word × Word) (right : Vector Word 11)
    (low : BitVec 8) (w14 w15 : Word)
    (h : left ∈ meetValidated21 coefficients initial target lefts right low w14 w15) :
    valid21 coefficients initial target (meetEarly21 left right) right[3] low w14 w15 := by
  simp only [meetValidated21, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

#print axioms meetValidated21_sound
#print axioms mem_meetJoin21
#print axioms mem_meetValidated21

#print axioms inputs21_firstTwo_meet

#print axioms word21_affine9
#print axioms firstTwoSchedule_key_iff
end WordRecurrences.Schedule21
