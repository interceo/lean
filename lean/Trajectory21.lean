import Q0Ordered

namespace WordRecurrences.Schedule21

/-- The first three schedule equations form an exact chain of inverse fibers.
    The offsets for the later words may depend on earlier choices. -/
theorem firstThreeSchedule_iff (a2 a3 a4 b1 b2 b3 c9 c10 c11
    w0 w14 w15 w16 w17 w18 : Word) :
    (scheduleWord w14 (c9 - a2) (a2 + b1) w0 = w16 ∧
     scheduleWord w15 (c10 - a3) (a3 + b2) (a2 + b1) = w17 ∧
     scheduleWord w16 (c11 - a4) (a4 + b3) (a3 + b2) = w18) ↔
    ((a2 + b1) ∈ q0Solutions (w16 - (w0 + smallSigma1 w14 + (c9 + b1))) ∧
     (a3 + b2) ∈ q0Solutions (w17 - ((a2 + b1) + smallSigma1 w15 + (c10 + b2))) ∧
     (a4 + b3) ∈ q0Solutions (w18 - ((a3 + b2) + smallSigma1 w16 + (c11 + b3)))) := by
  simp only [mem_q0Solutions, schedule16_isolate]

/-- Recover coordinate values from the inverse fiber of their affine word. -/
def q0Coordinates (y b : Word) : List Word :=
  (q0SolutionsOrdered y).map (fun x => x - b)

/-- The optimized implementation preserves the entire original list, including order. -/
theorem q0Coordinates_eq_original (y b : Word) :
    q0Coordinates y b = (q0Solutions y).map (fun x => x - b) := by
  simp only [q0Coordinates, q0SolutionsOrdered_eq]

theorem mem_q0Coordinates (a y b : Word) :
    a ∈ q0Coordinates y b ↔ (a + b) ∈ q0Solutions y := by
  simp only [q0Coordinates_eq_original, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [BitVec.sub_add_cancel] using hx
  · intro hx
    exact ⟨a + b, hx, BitVec.add_sub_cancel a b⟩

/-- At each level the preceding coordinates may be used to compute the offsets. -/
theorem firstThreeSchedule_coordinates (a2 a3 a4 b1 b2 b3 c9 c10 c11
    w0 w14 w15 w16 w17 w18 : Word) :
    (scheduleWord w14 (c9 - a2) (a2 + b1) w0 = w16 ∧
     scheduleWord w15 (c10 - a3) (a3 + b2) (a2 + b1) = w17 ∧
     scheduleWord w16 (c11 - a4) (a4 + b3) (a3 + b2) = w18) ↔
    (a2 ∈ q0Coordinates (w16 - (w0 + smallSigma1 w14 + (c9 + b1))) b1 ∧
     a3 ∈ q0Coordinates (w17 - ((a2 + b1) + smallSigma1 w15 + (c10 + b2))) b2 ∧
     a4 ∈ q0Coordinates (w18 - ((a3 + b2) + smallSigma1 w16 + (c11 + b3))) b3) := by
  rw [firstThreeSchedule_iff]
  simp only [mem_q0Coordinates]

/-- The twelve early coordinates omit the sixth one, which is chosen separately. -/
def inputs21 (coefficients : Nat → Word) (initial : History)
    (early : Vector Word 12) (a6 : Word) (target : History) : List (Word × Word) :=
  let first : List (Word × Word) :=
    [(coefficients 0, early[0]), (coefficients 1, early[1]),
     (coefficients 2, early[2]), (coefficients 3, early[3]),
     (coefficients 4, early[4]), (coefficients 5, a6),
     (coefficients 6, early[5]), (coefficients 7, early[6]),
     (coefficients 8, early[7]), (coefficients 9, early[8]),
     (coefficients 10, early[9]), (coefficients 11, early[10]),
     (coefficients 12, early[11])]
  let last : History :=
    ⟨coefficients 20, coefficients 19, coefficients 18, coefficients 17,
      coefficients 16, coefficients 15, coefficients 14, coefficients 13⟩
  impliedInputs initial (first ++ suffix last target)

def history5 (initial : History) (early : Vector Word 12) : History :=
  push (push (push (push (push initial early[0]) early[1]) early[2]) early[3]) early[4]

def offset5 (coefficients : Nat → Word) (initial : History) (early : Vector Word 12) : Word :=
  impliedWord (coefficients 5) (history5 initial early) 0#32

def offset13 (coefficients : Nat → Word) (early : Vector Word 12) (target : History) : Word :=
  impliedWord (coefficients 13)
    ⟨early[11], early[10], early[9], early[8], early[7], early[6], early[5], 0#32⟩ target.x7

theorem inputs21_hits_target (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    run (stateOf initial) (inputs21 coefficients initial early a6 target) = stateOf target := by
  simp only [inputs21, run_impliedInputs, runHistory_suffix]

theorem inputs21_coefficients (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    (inputs21 coefficients initial early a6 target).map Prod.fst =
      (List.range 21).map coefficients := by
  rfl

theorem inputs21_word5 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    ((inputs21 coefficients initial early a6 target)[5]?.map Prod.snd) =
      some (a6 + offset5 coefficients initial early) := by
  simp only [inputs21, impliedInputs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, history5, offset5]
  simp only [impliedWord, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_zero]

theorem inputs21_word13 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    ((inputs21 coefficients initial early a6 target)[13]?.map Prod.snd) =
      some (offset13 coefficients early target - a6) := by
  simp only [inputs21, suffix, impliedInputs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, push, offset13]
  exact congrArg some (impliedWord_oldest (coefficients 13)
    ⟨early[11], early[10], early[9], early[8], early[7], early[6], early[5], 0#32⟩
    target.x7 a6)

/-- These words do not depend on the sixth trajectory coordinate. -/
theorem inputs21_fixed_words (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 a6' : Word) :
    ((inputs21 coefficients initial early a6 target)[4]?.map Prod.snd =
      (inputs21 coefficients initial early a6' target)[4]?.map Prod.snd) ∧
    ((inputs21 coefficients initial early a6 target)[18]?.map Prod.snd =
      (inputs21 coefficients initial early a6' target)[18]?.map Prod.snd) ∧
    ((inputs21 coefficients initial early a6 target)[20]?.map Prod.snd =
      (inputs21 coefficients initial early a6' target)[20]?.map Prod.snd) := by
  simp only [inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, push, and_self]

def word21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (index : Nat) : Word :=
  ((inputs21 coefficients initial early a6 target)[index]?.map Prod.snd).getD 0

/-- The final schedule and low-byte constraints reduce to the 256-candidate search. -/
theorem inputs21_last_step_iff (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) :
    let w := word21 coefficients initial target early a6
    let fixed := word21 coefficients initial target early 0
    (scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20 ∧ (w 13).setWidth 8 = low) ↔
      (a6 + offset5 coefficients initial early) ∈ q0SolutionsLowByte
        (fixed 20 - (fixed 4 + smallSigma1 (fixed 18) +
          (offset13 coefficients early target + offset5 coefficients initial early)))
        ((offset13 coefficients early target).setWidth 8 - low +
          (offset5 coefficients initial early).setWidth 8) := by
  have h5 : word21 coefficients initial target early a6 5 = a6 + offset5 coefficients initial early := by
    simpa [word21] using congrArg (fun x : Option Word => x.getD 0)
      (inputs21_word5 coefficients initial target early a6)
  have h13 : word21 coefficients initial target early a6 13 = offset13 coefficients early target - a6 := by
    simpa [word21] using congrArg (fun x : Option Word => x.getD 0)
      (inputs21_word13 coefficients initial target early a6)
  have hfixed := inputs21_fixed_words coefficients initial target early a6 0
  have h4 : word21 coefficients initial target early a6 4 = word21 coefficients initial target early 0 4 := by
    simpa [word21] using congrArg (fun x : Option Word => x.getD 0) hfixed.1
  have h18 : word21 coefficients initial target early a6 18 = word21 coefficients initial target early 0 18 := by
    simpa [word21] using congrArg (fun x : Option Word => x.getD 0) hfixed.2.1
  have h20 : word21 coefficients initial target early a6 20 = word21 coefficients initial target early 0 20 := by
    simpa [word21] using congrArg (fun x : Option Word => x.getD 0) hfixed.2.2
  simp only [h5, h13, h4, h18, h20]
  exact round20_and_lowByte_iff_enumerated _ _ _ _ _ _ _

/-- Candidates for the sixth coordinate after the final schedule and byte constraints. -/
def lastCandidates21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (low : BitVec 8) : List Word :=
  let fixed := word21 coefficients initial target early 0
  let b := offset5 coefficients initial early
  let d := offset13 coefficients early target
  (q0SolutionsLowByte (fixed 20 - (fixed 4 + smallSigma1 (fixed 18) + (d + b)))
    (d.setWidth 8 - low + b.setWidth 8)).map (fun x => x - b)

theorem mem_lastCandidates21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) :
    a6 ∈ lastCandidates21 coefficients initial target early low ↔
      let w := word21 coefficients initial target early a6
      scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20 ∧ (w 13).setWidth 8 = low := by
  dsimp only
  have h := inputs21_last_step_iff coefficients initial target early a6 low
  dsimp only at h
  rw [h]
  simp only [lastCandidates21, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [BitVec.sub_add_cancel] using hx
  · intro hx
    refine ⟨a6 + offset5 coefficients initial early, hx, ?_⟩
    exact BitVec.add_sub_cancel _ _

private theorem impliedWord_next_affine (k : Word) (h : History) (next : Word) :
    impliedWord k h next = next + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_zero]

def offset1 (coefficients : Nat → Word) (initial : History) (early : Vector Word 12) : Word :=
  impliedWord (coefficients 1) (push initial early[0]) 0#32

def offset2 (coefficients : Nat → Word) (initial : History) (early : Vector Word 12) : Word :=
  impliedWord (coefficients 2) (push (push initial early[0]) early[1]) 0#32

def offset3 (coefficients : Nat → Word) (initial : History) (early : Vector Word 12) : Word :=
  impliedWord (coefficients 3) (push (push (push initial early[0]) early[1]) early[2]) 0#32

theorem word21_affine123 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    word21 coefficients initial target early a6 1 = early[1] + offset1 coefficients initial early ∧
    word21 coefficients initial target early a6 2 = early[2] + offset2 coefficients initial early ∧
    word21 coefficients initial target early a6 3 = early[3] + offset3 coefficients initial early := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    offset1, offset2, offset3]
  exact ⟨impliedWord_next_affine _ _ _, impliedWord_next_affine _ _ _,
    impliedWord_next_affine _ _ _⟩

/-- The selected context makes word 9 affine in a2, independently of a3. -/
theorem word21_selector9 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word)
    (h45 : early[3] = early[4])
    (h5 : early[4] = 0xffffffff - (early[7] - temp2 early[6] early[5] a6)) :
    word21 coefficients initial target early a6 9 =
      impliedWord (coefficients 9)
        ⟨early[7], early[6], early[5], a6, early[4], early[4], 0#32, 0#32⟩ early[8] - early[1] := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  rw [h45, h5]
  exact w9_affine18 (coefficients 9) early[7] early[6] early[5] a6 early[8] early[1] early[2]

/-- Words 10 and 11 are affine in their oldest trajectory coordinates. -/
theorem word21_affine10 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    word21 coefficients initial target early a6 10 =
      impliedWord (coefficients 10)
        ⟨early[8], early[7], early[6], early[5], a6, early[4], early[3], 0#32⟩ early[9] - early[2] := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  exact impliedWord_oldest (coefficients 10)
    ⟨early[8], early[7], early[6], early[5], a6, early[4], early[3], 0#32⟩ early[9] early[2]

theorem word21_affine11 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    word21 coefficients initial target early a6 11 =
      impliedWord (coefficients 11)
        ⟨early[9], early[8], early[7], early[6], early[5], a6, early[4], 0#32⟩ early[10] - early[3] := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  exact impliedWord_oldest (coefficients 11)
    ⟨early[9], early[8], early[7], early[6], early[5], a6, early[4], 0#32⟩ early[10] early[3]

/-- The selected context turns the first three schedule equations into a
    sequential chain of inverse-fiber conditions on the actual trajectory. -/
theorem inputs21_firstThree_iff (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word)
    (h45 : early[3] = early[4])
    (h5 : early[4] = 0xffffffff - (early[7] - temp2 early[6] early[5] a6)) :
    let w := word21 coefficients initial target early a6
    let b1 := offset1 coefficients initial early
    let b2 := offset2 coefficients initial early
    let b3 := offset3 coefficients initial early
    let c9 := impliedWord (coefficients 9)
      ⟨early[7], early[6], early[5], a6, early[4], early[4], 0#32, 0#32⟩ early[8]
    let c10 := impliedWord (coefficients 10)
      ⟨early[8], early[7], early[6], early[5], a6, early[4], early[3], 0#32⟩ early[9]
    let c11 := impliedWord (coefficients 11)
      ⟨early[9], early[8], early[7], early[6], early[5], a6, early[4], 0#32⟩ early[10]
    (scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
     scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
     scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18) ↔
    ((early[1] + b1) ∈ q0Solutions (w 16 - (w 0 + smallSigma1 (w 14) + (c9 + b1))) ∧
     (early[2] + b2) ∈ q0Solutions (w 17 - ((early[1] + b1) + smallSigma1 (w 15) + (c10 + b2))) ∧
     (early[3] + b3) ∈ q0Solutions (w 18 - ((early[2] + b2) + smallSigma1 (w 16) + (c11 + b3)))) := by
  dsimp only
  have ha := word21_affine123 coefficients initial target early a6
  rw [ha.1, ha.2.1, ha.2.2, word21_selector9 coefficients initial target early a6 h45 h5,
    word21_affine10, word21_affine11]
  exact firstThreeSchedule_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The remaining constraints are checked on the actual words implied by the trajectory. -/
def valid21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word) : Prop :=
  let w := word21 coefficients initial target early a6
  (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧
  scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
  scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
  scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
  scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19 ∧
  scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20

theorem valid21_shift_iff (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 d : Word) :
    let w := word21 coefficients initial target early a6
    valid21 coefficients initial {target with x0 := target.x0 + d} early a6 low w14 w15 ↔
      (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧
      scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
      scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
      scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19 ∧
      w 20 - scheduleWord (w 18) (w 13) (w 5) (w 4) = -d := by
  let w := word21 coefficients initial target early a6
  let predicted := scheduleWord (w 18) (w 13) (w 5) (w 4)
  let h : History := ⟨target.x1, target.x2, target.x3, target.x4, target.x5,
    target.x6, target.x7, early[11]⟩
  have last : predicted = impliedWord (coefficients 20) h (target.x0 + d) ↔
      impliedWord (coefficients 20) h target.x0 - predicted = -d := by
    have shift := impliedWord_residual_shift (coefficients 20) h target.x0 d predicted
    generalize impliedWord (coefficients 20) h (target.x0 + d) = updated at *
    generalize impliedWord (coefficients 20) h target.x0 = base at *
    bv_decide
  unfold valid21
  iterate 7 (apply and_congr_right; intro _)
  exact last

instance (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word) :
    Decidable (valid21 coefficients initial target early a6 low w14 w15) := by
  unfold valid21
  infer_instance

def lastResidual21 (coefficients : Nat → Word) (initial target : History)
    (low : BitVec 8) (w14 w15 : Word) (candidate : Vector Word 12 × Word) : Option Word :=
  let inputs := inputs21 coefficients initial candidate.1 candidate.2 target
  let w := fun (i : Nat) => (inputs[i]?.map Prod.snd).getD 0
  if (w 13).setWidth 8 = low ∧ w 14 = w14 ∧ w 15 = w15 ∧
      scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
      scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
      scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18 ∧
      scheduleWord (w 17) (w 12) (w 4) (w 3) = w 19 then
    some (w 20 - scheduleWord (w 18) (w 13) (w 5) (w 4))
  else none

theorem lastResidual21_eq_some_iff (coefficients : Nat → Word) (initial target : History)
    (low : BitVec 8) (w14 w15 d : Word) (early : Vector Word 12) (a6 : Word) :
    lastResidual21 coefficients initial target low w14 w15 (early, a6) = some (-d) ↔
      valid21 coefficients initial {target with x0 := target.x0 + d} early a6 low w14 w15 := by
  simp only [valid21_shift_iff]
  simp only [lastResidual21, word21]
  split <;> simp only [Option.some.injEq, reduceCtorEq] <;> grind only

/-- Recover the admissible newest target coordinate from the seven older ones. -/
def newestTarget21 (coefficients : Nat → Word) (initial target : History)
    (low : BitVec 8) (w14 w15 : Word) (candidate : Vector Word 12 × Word) : Option Word :=
  (lastResidual21 coefficients initial {target with x0 := 0} low w14 w15 candidate).map Neg.neg

theorem newestTarget21_eq_some_iff (coefficients : Nat → Word) (initial target : History)
    (low : BitVec 8) (w14 w15 x : Word) (early : Vector Word 12) (a6 : Word) :
    newestTarget21 coefficients initial target low w14 w15 (early, a6) = some x ↔
      valid21 coefficients initial {target with x0 := x} early a6 low w14 w15 := by
  have h := lastResidual21_eq_some_iff coefficients initial {target with x0 := 0}
    low w14 w15 x early a6
  simp at h
  rw [← h]
  unfold newestTarget21
  cases lastResidual21 coefficients initial {target with x0 := 0} low w14 w15 (early, a6) with
  | none => simp
  | some r =>
    simp only [Option.map_some, Option.some.injEq]
    bv_decide

theorem exists_target_byte21_iff (coefficients : Nat → Word) (initial target : History)
    (low wanted : BitVec 8) (w14 w15 : Word) (early : Vector Word 12) (a6 : Word) :
    (∃ d : Word, (target.x0 + d).setWidth 8 = wanted ∧
      valid21 coefficients initial {target with x0 := target.x0 + d} early a6 low w14 w15) ↔
    ∃ r : Word, lastResidual21 coefficients initial target low w14 w15 (early, a6) = some r ∧
      (target.x0 - r).setWidth 8 = wanted := by
  constructor
  · rintro ⟨d, hb, hv⟩
    exact ⟨-d, (lastResidual21_eq_some_iff ..).mpr hv, by simpa [BitVec.sub_eq_add_neg] using hb⟩
  · rintro ⟨r, hr, hb⟩
    refine ⟨-r, by simpa [BitVec.sub_eq_add_neg] using hb, ?_⟩
    apply (lastResidual21_eq_some_iff ..).mp
    simpa using hr

theorem count_lastResidual21 (coefficients : Nat → Word) (initial target : History)
    (low : BitVec 8) (w14 w15 d : Word) (candidates : List (Vector Word 12 × Word)) :
    (candidates.filterMap (lastResidual21 coefficients initial target low w14 w15)).count (-d) =
      candidates.countP (fun (early, a6) => decide
        (valid21 coefficients initial {target with x0 := target.x0 + d} early a6 low w14 w15)) := by
  rw [List.count_filterMap]
  apply List.countP_congr
  rintro ⟨early, a6⟩ _
  simpa only [beq_iff_eq, decide_eq_true_eq] using
    lastResidual21_eq_some_iff coefficients initial target low w14 w15 d early a6

def solutions21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (low : BitVec 8) (w14 w15 : Word) : List Word :=
  (lastCandidates21 coefficients initial target early low).filter fun a6 =>
    decide (valid21 coefficients initial target early a6 low w14 w15)

theorem mem_solutions21 (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word) :
    a6 ∈ solutions21 coefficients initial target early low w14 w15 ↔
      valid21 coefficients initial target early a6 low w14 w15 := by
  simp only [solutions21, List.mem_filter, decide_eq_true_eq, mem_lastCandidates21]
  unfold valid21
  exact ⟨And.right, fun h => ⟨⟨h.2.2.2.2.2.2.2, h.1⟩, h⟩⟩

theorem solutions21_length_le (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (low : BitVec 8) (w14 w15 : Word) :
    (solutions21 coefficients initial target early low w14 w15).length ≤ 256 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simp only [lastCandidates21, List.length_map]
  exact q0SolutionsLowByte_length_le _ _

/-- The concrete search returns at most eight candidates for each fixed early history. -/
theorem solutions21_length_le_eight (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (low : BitVec 8) (w14 w15 : Word) :
    (solutions21 coefficients initial target early low w14 w15).length ≤ 8 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simp only [lastCandidates21, List.length_map]
  exact q0SolutionsLowByte_length_le_eight _ _

/-- Each returned candidate reaches the target and satisfies all word constraints. -/
theorem solutions21_sound (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : a6 ∈ solutions21 coefficients initial target early low w14 w15) :
    run (stateOf initial) (inputs21 coefficients initial early a6 target) = stateOf target ∧
      valid21 coefficients initial target early a6 low w14 w15 :=
  ⟨inputs21_hits_target coefficients initial target early a6, by
    simp only [solutions21, List.mem_filter, decide_eq_true_eq] at h
    exact h.2⟩

/-- Choose coordinates a8 and a7 so that words 15 and 14 have prescribed values. -/
def shapedEarly21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 10) (w14 w15 : Word) : Vector Word 12 :=
  let a8 := impliedWord (coefficients 15)
    ⟨target.x6, target.x7, free[9], free[8], free[7], free[6], free[5], 0#32⟩ target.x5 - w15
  let a7 := impliedWord (coefficients 14)
    ⟨target.x7, free[9], free[8], free[7], free[6], free[5], a8, 0#32⟩ target.x6 - w14
  #v[free[0], free[1], free[2], free[3], free[4], a7, a8,
     free[5], free[6], free[7], free[8], free[9]]

private theorem impliedWord_setOldest' (k : Word) (x : History) (next want : Word) :
    impliedWord k {x with x7 := impliedWord k {x with x7 := 0#32} next - want} next = want := by
  rw [impliedWord_oldest]
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm want, BitVec.sub_add_cancel]

theorem shapedEarly21_word15 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 10) (a6 w14 w15 : Word) :
    word21 coefficients initial target (shapedEarly21 coefficients target free w14 w15) a6 15 = w15 := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  dsimp [shapedEarly21]
  exact impliedWord_setOldest' (coefficients 15)
    ⟨target.x6, target.x7, free[9], free[8], free[7], free[6], free[5], 0#32⟩ target.x5 w15

theorem shapedEarly21_word14 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 10) (a6 w14 w15 : Word) :
    word21 coefficients initial target (shapedEarly21 coefficients target free w14 w15) a6 14 = w14 := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  dsimp [shapedEarly21]
  exact impliedWord_setOldest' (coefficients 14)
    ⟨target.x7, free[9], free[8], free[7], free[6], free[5],
      impliedWord (coefficients 15)
        ⟨target.x6, target.x7, free[9], free[8], free[7], free[6], free[5], 0#32⟩ target.x5 - w15,
      0#32⟩ target.x6 w14

/-- A restricted context where a4 = a5 and the selector is all ones.
    The eight parameters contain a1–a3 and a9–a13. -/
def selectorEarly21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (a6 w14 w15 : Word) : Vector Word 12 :=
  let right : Vector Word 10 :=
    #v[0, 0, 0, 0, 0, free[3], free[4], free[5], free[6], free[7]]
  let pivot := shapedEarly21 coefficients target right w14 w15
  let a5 := 0xffffffff - (free[3] - temp2 pivot[6] pivot[5] a6)
  let context : Vector Word 10 :=
    #v[free[0], free[1], free[2], a5, a5, free[3], free[4], free[5], free[6], free[7]]
  shapedEarly21 coefficients target context w14 w15

theorem selectorEarly21_shaping (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (a6 w14 w15 : Word) :
    let early := selectorEarly21 coefficients target free a6 w14 w15
    early[3] = early[4] ∧
      early[4] = 0xffffffff - (early[7] - temp2 early[6] early[5] a6) := by
  dsimp [selectorEarly21, shapedEarly21]
  exact ⟨rfl, rfl⟩

theorem selectorEarly21_padding (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (a6 w14 w15 : Word) :
    let w := word21 coefficients initial target
      (selectorEarly21 coefficients target free a6 w14 w15) a6
    w 14 = w14 ∧ w 15 = w15 := by
  exact ⟨shapedEarly21_word14 coefficients initial target _ a6 w14 w15,
    shapedEarly21_word15 coefficients initial target _ a6 w14 w15⟩

/-- The ten free coordinates are a1–a5 and a9–a13. -/
def freeEarly21 (early : Vector Word 12) : Vector Word 10 :=
  #v[early[0], early[1], early[2], early[3], early[4],
     early[7], early[8], early[9], early[10], early[11]]

private theorem recoverOldest (k : Word) (x : History) (next oldest : Word) :
    impliedWord k {x with x7 := 0#32} next -
      impliedWord k {x with x7 := oldest} next = oldest := by
  rw [impliedWord_oldest k x next oldest]
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm oldest, BitVec.sub_add_cancel]

theorem shapedEarly21_complete (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) :
    let w := word21 coefficients initial target early a6
    shapedEarly21 coefficients target (freeEarly21 early) (w 14) (w 15) = early := by
  have h8 : impliedWord (coefficients 15)
      ⟨target.x6, target.x7, early[11], early[10], early[9], early[8], early[7], 0#32⟩ target.x5 -
        word21 coefficients initial target early a6 15 = early[6] := by
    simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
    exact recoverOldest (coefficients 15)
      ⟨target.x6, target.x7, early[11], early[10], early[9], early[8], early[7], 0#32⟩
      target.x5 early[6]
  have h7 : impliedWord (coefficients 14)
      ⟨target.x7, early[11], early[10], early[9], early[8], early[7], early[6], 0#32⟩ target.x6 -
        word21 coefficients initial target early a6 14 = early[5] := by
    simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
    exact recoverOldest (coefficients 14)
      ⟨target.x7, early[11], early[10], early[9], early[8], early[7], early[6], 0#32⟩
      target.x6 early[5]
  apply Vector.ext
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;> subst i
  all_goals dsimp [shapedEarly21, freeEarly21]
  all_goals try rfl
  · rw [h8]
    exact h7
  · exact h8

/-- The two prescribed words are satisfied for every choice of the free coordinates. -/
theorem shapedEarly21_padding (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 10) (a6 w14 w15 : Word) :
    let w := word21 coefficients initial target (shapedEarly21 coefficients target free w14 w15) a6
    w 14 = w14 ∧ w 15 = w15 :=
  ⟨shapedEarly21_word14 coefficients initial target free a6 w14 w15,
    shapedEarly21_word15 coefficients initial target free a6 w14 w15⟩

/-- The ten-coordinate representation retains every valid candidate from the
    twelve-coordinate representation. -/
theorem shapedEarly21_solutions_complete (coefficients : Nat → Word) (initial target : History)
    (early : Vector Word 12) (a6 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target early a6 low w14 w15) :
    a6 ∈ solutions21 coefficients initial target
      (shapedEarly21 coefficients target (freeEarly21 early) w14 w15) low w14 w15 := by
  have hshape := shapedEarly21_complete coefficients initial target early a6
  dsimp only at hshape
  have hwords := h
  unfold valid21 at hwords
  dsimp only at hwords
  rw [hwords.2.1, hwords.2.2.1] at hshape
  rw [hshape]
  exact (mem_solutions21 coefficients initial target early a6 low w14 w15).mpr h

#print axioms shapedEarly21_solutions_complete
#print axioms inputs21_last_step_iff
#print axioms mem_solutions21
#print axioms solutions21_sound

end WordRecurrences.Schedule21
