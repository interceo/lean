import MaskedQ0

set_option maxRecDepth 4096
namespace WordRecurrences.Schedule21

theorem majority_second_iff_mask (a3 a4 a5 : Word) :
    majority a5 a4 a3 = a4 ↔ (a4 ^^^ a5) &&& ~~~(a3 ^^^ a5) = 0 := by
  unfold majority
  bv_decide

theorem majority_second_iff_mask' (a6 a5 a4 : Word) :
    majority a6 a5 a4 = a5 ↔ (a4 ^^^ a5) &&& (a6 ^^^ a5) = 0 := by
  unfold majority
  bv_decide

theorem majority_third_iff_mask (a6 a5 a4 : Word) :
    majority a6 a5 a4 = a4 ↔ (a4 ^^^ a5) &&& ~~~(a6 ^^^ a5) = 0 := by
  unfold majority
  bv_decide

private theorem choose_ones (y z : Word) : choose 0xffffffff y z = y := by
  unfold choose
  bv_decide

private theorem choose_zero (y z : Word) : choose (0#32) y z = z := by
  unfold choose
  bv_decide

private theorem cancel_selector (x y z a s f k : Word) :
    x + (y - (z + a)) + (s + (a + f) + k) =
      x + (y - z) + (s + f + k) := by
  rw [← BitVec.add_zero (x + (y - z) + (s + f + k)), ← BitVec.add_left_neg a]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem majority_repeat_left (x y : Word) : majority x x y = x := by
  unfold majority
  bv_decide

private theorem majority_repeat_right (x y : Word) : majority x y y = y := by
  unfold majority
  bv_decide

theorem generalW9Affine (k a9 a8 a7 a6 next a2 a3 a4 a5 : Word)
    (he : a5 = 0xffffffff - (a9 - temp2 a8 a7 a6))
    (hm : (a4 ^^^ a5) &&& ~~~(a3 ^^^ a5) = 0) :
    impliedWord k ⟨a9, a8, a7, a6, a5, a4, a3, a2⟩ next =
      impliedWord k ⟨a9, a8, a7, a6, a5, a5, a5, 0#32⟩ next - a2 := by
  simp only [impliedWord, temp1Base, stateOf]
  have he' : a5 + (a9 - temp2 a8 a7 a6) = 0xffffffff := by
    rw [he, BitVec.sub_add_cancel]
  simp only [he', choose_ones]
  simp only [temp2, (majority_second_iff_mask a3 a4 a5).mpr hm,
    majority_repeat_left, cancel_selector, BitVec.sub_sub]
  simp only [BitVec.zero_add]
  ac_rfl

theorem generalW10Affine_zero (k a10 a9 a8 a7 a6 a5 a4 a3 next : Word)
    (he : a6 + (a10 - temp2 a9 a8 a7) = 0#32)
    (hm : (a4 ^^^ a5) &&& ~~~(a6 ^^^ a5) = 0) :
    impliedWord k ⟨a10, a9, a8, a7, a6, a5, a4, a3⟩ next =
      impliedWord k ⟨a10, a9, a8, a7, a6, a5, a5, 0#32⟩ next - a3 := by
  simp only [impliedWord, temp1Base, stateOf, he, choose_zero]
  simp only [temp2, (majority_third_iff_mask a6 a5 a4).mpr hm, majority_repeat_right, cancel_selector, BitVec.sub_sub]
  simp only [BitVec.zero_add]
  ac_rfl

theorem generalW10Affine_ones (k a10 a9 a8 a7 a6 a5 a4 a3 next : Word)
    (he : a6 + (a10 - temp2 a9 a8 a7) = 0xffffffff)
    (hm : (a4 ^^^ a5) &&& (a6 ^^^ a5) = 0) :
    impliedWord k ⟨a10, a9, a8, a7, a6, a5, a4, a3⟩ next =
      impliedWord k ⟨a10, a9, a8, a7, a6, a5, a5, 0#32⟩ next - a3 := by
  simp only [impliedWord, temp1Base, stateOf, he, choose_ones]
  simp only [temp2, (majority_second_iff_mask' a6 a5 a4).mpr hm, majority_repeat_right, BitVec.zero_add, BitVec.sub_sub]
  ac_rfl

/-- Six coordinates remain external parameters. The other early coordinates
    follow from the padding, the selectors or the three inverse fibers. -/
structure TripleContext21 where
  a1 : Word
  a9 : Word
  a10 : Word
  a11 : Word
  a12 : Word
  a13 : Word

private def triplePivot (coefficients : Nat → Word) (target : History)
    (ctx : TripleContext21) (w14 w15 : Word) : Vector Word 12 :=
  shapedEarly21 coefficients target
    #v[0, 0, 0, 0, 0, ctx.a9, ctx.a10, ctx.a11, ctx.a12, ctx.a13] w14 w15

/-- Select the all-zero or all-one value of e10. -/
def tripleA6 (coefficients : Nat → Word) (target : History)
    (ctx : TripleContext21) (ones : Bool) (w14 w15 : Word) : Word :=
  let right := triplePivot coefficients target ctx w14 w15
  (if ones then 0xffffffff else 0#32) - (ctx.a10 - temp2 ctx.a9 right[6] right[5])

/-- Select the all-one value of e9. -/
def tripleA5 (coefficients : Nat → Word) (target : History)
    (ctx : TripleContext21) (ones : Bool) (w14 w15 : Word) : Word :=
  let right := triplePivot coefficients target ctx w14 w15
  0xffffffff - (ctx.a9 - temp2 right[6] right[5] (tripleA6 coefficients target ctx ones w14 w15))

def tripleEarly21 (coefficients : Nat → Word) (target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 w14 w15 : Word) : Vector Word 12 :=
  shapedEarly21 coefficients target
    #v[ctx.a1, a2, a3, a4, tripleA5 coefficients target ctx ones w14 w15,
      ctx.a9, ctx.a10, ctx.a11, ctx.a12, ctx.a13] w14 w15

/-- Both selector masks constrain only the choices made in the inverse fibers. -/
def tripleMasks (ones : Bool) (a3 a4 a5 a6 : Word) : Prop :=
  (a4 ^^^ a5) &&& ~~~(a3 ^^^ a5) = 0 ∧
  (a4 ^^^ a5) &&& (if ones then a6 ^^^ a5 else ~~~(a6 ^^^ a5)) = 0

instance (ones : Bool) (a3 a4 a5 a6 : Word) : Decidable (tripleMasks ones a3 a4 a5 a6) := by
  unfold tripleMasks
  infer_instance

private theorem tripleWord9 (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 w14 w15 : Word)
    (h : let a5 := tripleA5 coefficients target ctx ones w14 w15
      (a4 ^^^ a5) &&& ~~~(a3 ^^^ a5) = 0) :
    let a6 := tripleA6 coefficients target ctx ones w14 w15
    let a5 := tripleA5 coefficients target ctx ones w14 w15
    let early := tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15
    let baseline := tripleEarly21 coefficients target ctx ones (0#32) a5 a5 w14 w15
    word21 coefficients initial target early a6 9 =
      word21 coefficients initial target baseline a6 9 - a2 := by
  simp only [word21, inputs21, impliedInputs, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  dsimp [tripleEarly21, shapedEarly21]
  exact generalW9Affine (coefficients 9) ctx.a9
    (triplePivot coefficients target ctx w14 w15)[6]
    (triplePivot coefficients target ctx w14 w15)[5]
    (tripleA6 coefficients target ctx ones w14 w15) ctx.a10 a2 a3 a4
    (tripleA5 coefficients target ctx ones w14 w15) rfl h

private theorem tripleWord10 (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 w14 w15 : Word)
    (h : let a5 := tripleA5 coefficients target ctx ones w14 w15
      let a6 := tripleA6 coefficients target ctx ones w14 w15
      (a4 ^^^ a5) &&& (if ones then a6 ^^^ a5 else ~~~(a6 ^^^ a5)) = 0) :
    let a6 := tripleA6 coefficients target ctx ones w14 w15
    let a5 := tripleA5 coefficients target ctx ones w14 w15
    let early := tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15
    let baseline := tripleEarly21 coefficients target ctx ones a2 (0#32) a5 w14 w15
    word21 coefficients initial target early a6 10 =
      word21 coefficients initial target baseline a6 10 - a3 := by
  simp only [word21, inputs21, impliedInputs, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  dsimp [tripleEarly21, shapedEarly21]
  cases ones
  · exact generalW10Affine_zero (coefficients 10) ctx.a10 ctx.a9
      (triplePivot coefficients target ctx w14 w15)[6]
      (triplePivot coefficients target ctx w14 w15)[5]
      (tripleA6 coefficients target ctx false w14 w15)
      (tripleA5 coefficients target ctx false w14 w15) a4 a3 ctx.a11
      (BitVec.sub_add_cancel _ _) h
  · exact generalW10Affine_ones (coefficients 10) ctx.a10 ctx.a9
      (triplePivot coefficients target ctx w14 w15)[6]
      (triplePivot coefficients target ctx w14 w15)[5]
      (tripleA6 coefficients target ctx true w14 w15)
      (tripleA5 coefficients target ctx true w14 w15) a4 a3 ctx.a11
      (BitVec.sub_add_cancel _ _) h

private theorem tripleWord11 (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 w14 w15 : Word) :
    let a6 := tripleA6 coefficients target ctx ones w14 w15
    let early := tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15
    let baseline := tripleEarly21 coefficients target ctx ones a2 a3 (0#32) w14 w15
    word21 coefficients initial target early a6 11 =
      word21 coefficients initial target baseline a6 11 - a4 := by
  dsimp only
  rw [word21_affine11, word21_affine11]
  dsimp [tripleEarly21, shapedEarly21]
  rw [BitVec.sub_zero]

def tripleA2Candidates (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (w14 w15 : Word) : List Word :=
  let a5 := tripleA5 coefficients target ctx ones w14 w15
  let a6 := tripleA6 coefficients target ctx ones w14 w15
  let early := tripleEarly21 coefficients target ctx ones (0#32) a5 a5 w14 w15
  let w := word21 coefficients initial target early a6
  let b1 := offset1 coefficients initial early
  q0Coordinates (w 16 - (w 0 + smallSigma1 w14 + (w 9 + b1))) b1

def tripleA3Candidates (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 w14 w15 : Word) : List Word :=
  let a5 := tripleA5 coefficients target ctx ones w14 w15
  let a6 := tripleA6 coefficients target ctx ones w14 w15
  let early := tripleEarly21 coefficients target ctx ones a2 (0#32) a5 w14 w15
  let w := word21 coefficients initial target early a6
  let b2 := offset2 coefficients initial early
  q0Coordinates (w 17 - (w 1 + smallSigma1 w15 + (w 10 + b2))) b2

def tripleA4Candidates (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 w14 w15 : Word) : List Word :=
  let a6 := tripleA6 coefficients target ctx ones w14 w15
  let early := tripleEarly21 coefficients target ctx ones a2 a3 (0#32) w14 w15
  let w := word21 coefficients initial target early a6
  let b3 := offset3 coefficients initial early
  q0Coordinates (w 18 - (w 2 + smallSigma1 (w 16) + (w 11 + b3))) b3

private theorem tripleLateWords (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 b2 b3 b4 w14 w15 : Word) :
    let a6 := tripleA6 coefficients target ctx ones w14 w15
    let x := word21 coefficients initial target
      (tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15) a6
    let y := word21 coefficients initial target
      (tripleEarly21 coefficients target ctx ones b2 b3 b4 w14 w15) a6
    x 13 = y 13 ∧ x 16 = y 16 ∧ x 17 = y 17 ∧ x 18 = y 18 := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  dsimp [tripleEarly21, shapedEarly21]
  exact ⟨rfl, rfl, rfl, rfl⟩


/-- Under the two masks, each level tests one of the first three schedule equations. -/
theorem firstThreeTriple_iff (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 w14 w15 : Word)
    (h : tripleMasks ones a3 a4 (tripleA5 coefficients target ctx ones w14 w15)
      (tripleA6 coefficients target ctx ones w14 w15)) :
    let early := tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15
    let w := word21 coefficients initial target early (tripleA6 coefficients target ctx ones w14 w15)
    (scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
     scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
     scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18) ↔
    (a2 ∈ tripleA2Candidates coefficients initial target ctx ones w14 w15 ∧
     a3 ∈ tripleA3Candidates coefficients initial target ctx ones a2 w14 w15 ∧
     a4 ∈ tripleA4Candidates coefficients initial target ctx ones a2 a3 w14 w15) := by
  dsimp only
  let a5 := tripleA5 coefficients target ctx ones w14 w15
  let a6 := tripleA6 coefficients target ctx ones w14 w15
  let early := tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15
  let e1 := tripleEarly21 coefficients target ctx ones (0#32) a5 a5 w14 w15
  let e2 := tripleEarly21 coefficients target ctx ones a2 (0#32) a5 w14 w15
  let e3 := tripleEarly21 coefficients target ctx ones a2 a3 (0#32) w14 w15
  let w := word21 coefficients initial target early a6
  let u := word21 coefficients initial target e1 a6
  let v := word21 coefficients initial target e2 a6
  let z := word21 coefficients initial target e3 a6
  let b1 := offset1 coefficients initial e1
  let b2 := offset2 coefficients initial e2
  let b3 := offset3 coefficients initial e3
  change (scheduleWord (w 14) (w 9) (w 1) (w 0) = w 16 ∧
     scheduleWord (w 15) (w 10) (w 2) (w 1) = w 17 ∧
     scheduleWord (w 16) (w 11) (w 3) (w 2) = w 18) ↔
    (a2 ∈ q0Coordinates (u 16 - (u 0 + smallSigma1 w14 + (u 9 + b1))) b1 ∧
     a3 ∈ q0Coordinates (v 17 - (v 1 + smallSigma1 w15 + (v 10 + b2))) b2 ∧
     a4 ∈ q0Coordinates (z 18 - (z 2 + smallSigma1 (z 16) + (z 11 + b3))) b3)
  have hm := h
  unfold tripleMasks at hm
  have hw9 : w 9 = u 9 - a2 := tripleWord9 coefficients initial target ctx ones a2 a3 a4 w14 w15 hm.1
  have hw10 : w 10 = v 10 - a3 := tripleWord10 coefficients initial target ctx ones a2 a3 a4 w14 w15 hm.2
  have hw11 : w 11 = z 11 - a4 := tripleWord11 coefficients initial target ctx ones a2 a3 a4 w14 w15
  have hw14 : w 14 = w14 := shapedEarly21_word14 coefficients initial target _ a6 w14 w15
  have hw15 : w 15 = w15 := shapedEarly21_word15 coefficients initial target _ a6 w14 w15
  have hl1 := tripleLateWords coefficients initial target ctx ones a2 a3 a4 0 a5 a5 w14 w15
  have hl2 := tripleLateWords coefficients initial target ctx ones a2 a3 a4 a2 0 a5 w14 w15
  have hl3 := tripleLateWords coefficients initial target ctx ones a2 a3 a4 a2 a3 0 w14 w15
  have hw16 : w 16 = u 16 := hl1.2.1
  have hw17 : w 17 = v 17 := hl2.2.2.1
  have hw18 : w 18 = z 18 := hl3.2.2.2
  have hw16z : w 16 = z 16 := hl3.2.1
  have hw0 : w 0 = u 0 := by
    simp only [w, u, word21, inputs21, impliedInputs, List.cons_append, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some]
    dsimp [early, e1, tripleEarly21, shapedEarly21]
  have hw1 : w 1 = a2 + b1 := by
    have hh := (word21_affine123 coefficients initial target early a6).1
    change w 1 = early[1] + offset1 coefficients initial early at hh
    rw [hh]
    dsimp [early, e1, b1, offset1, tripleEarly21, shapedEarly21]
  have hw2 : w 2 = a3 + b2 := by
    have hh := (word21_affine123 coefficients initial target early a6).2.1
    change w 2 = early[2] + offset2 coefficients initial early at hh
    rw [hh]
    dsimp [early, e2, b2, offset2, tripleEarly21, shapedEarly21]
  have hw3 : w 3 = a4 + b3 := by
    have hh := (word21_affine123 coefficients initial target early a6).2.2
    change w 3 = early[3] + offset3 coefficients initial early at hh
    rw [hh]
    dsimp [early, e3, b3, offset3, tripleEarly21, shapedEarly21]
  have hv1 : v 1 = a2 + b1 := by
    have hh := (word21_affine123 coefficients initial target e2 a6).1
    change v 1 = e2[1] + offset1 coefficients initial e2 at hh
    rw [hh]
    dsimp [e2, e1, b1, offset1, tripleEarly21, shapedEarly21]
  have hz2 : z 2 = a3 + b2 := by
    have hh := (word21_affine123 coefficients initial target e3 a6).2.1
    change z 2 = e3[2] + offset2 coefficients initial e3 at hh
    rw [hh]
    dsimp [e3, e2, b2, offset2, tripleEarly21, shapedEarly21]
  rw [hw9, hw10, hw11, hw14, hw15, hw16, hw17, hw18, hw0, hw1, hw2, hw3,
    hv1, hz2, ← hw16z, hw16]
  exact firstThreeSchedule_coordinates _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 


/-- Bits where the third coordinate must agree with the fifth. -/
def tripleLockedBits (ones : Bool) (a3 a5 a6 : Word) : Word :=
  (~~~(a3 ^^^ a5)) ||| (if ones then a6 ^^^ a5 else ~~~(a6 ^^^ a5))

theorem tripleMasks_iff_locked (ones : Bool) (a3 a4 a5 a6 : Word) :
    tripleMasks ones a3 a4 a5 a6 ↔
      (a4 ^^^ a5) &&& tripleLockedBits ones a3 a5 a6 = 0#32 := by
  cases ones <;> simp only [tripleMasks, tripleLockedBits, Bool.false_eq_true, ↓reduceIte]
  all_goals bv_decide

/-- Only low bits not fixed by either mask are enumerated. -/
def tripleA4MaskedCandidates (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 w14 w15 : Word) : List Word :=
  let a5 := tripleA5 coefficients target ctx ones w14 w15
  let a6 := tripleA6 coefficients target ctx ones w14 w15
  let early := tripleEarly21 coefficients target ctx ones a2 a3 (0#32) w14 w15
  let w := word21 coefficients initial target early a6
  let b3 := offset3 coefficients initial early
  q0CoordinatesMasked (w 18 - (w 2 + smallSigma1 (w 16) + (w 11 + b3))) b3
    (tripleLockedBits ones a3 a5 a6) a5

theorem mem_tripleA4MaskedCandidates (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 w14 w15 : Word) :
    a4 ∈ tripleA4MaskedCandidates coefficients initial target ctx ones a2 a3 w14 w15 ↔
      a4 ∈ tripleA4Candidates coefficients initial target ctx ones a2 a3 w14 w15 ∧
        tripleMasks ones a3 a4 (tripleA5 coefficients target ctx ones w14 w15)
          (tripleA6 coefficients target ctx ones w14 w15) := by
  simp only [tripleA4MaskedCandidates, mem_q0CoordinatesMasked, tripleA4Candidates,
    tripleMasks_iff_locked]

/-- The three inverse-fiber levels are followed by the complete validity check. -/
def tripleSolutions21 (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (low : BitVec 8) (w14 w15 : Word) :
    List (Word × Word × Word) :=
  (tripleA2Candidates coefficients initial target ctx ones w14 w15).flatMap fun a2 =>
    (tripleA3Candidates coefficients initial target ctx ones a2 w14 w15).flatMap fun a3 =>
      (tripleA4MaskedCandidates coefficients initial target ctx ones a2 a3 w14 w15).filterMap fun a4 =>
        let a6 := tripleA6 coefficients target ctx ones w14 w15
        let early := tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15
        if valid21 coefficients initial target early a6 low w14 w15 then some (a2, a3, a4) else none

theorem mem_tripleSolutions21 (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 : Word) (low : BitVec 8) (w14 w15 : Word) :
    (a2, a3, a4) ∈ tripleSolutions21 coefficients initial target ctx ones low w14 w15 ↔
      tripleMasks ones a3 a4 (tripleA5 coefficients target ctx ones w14 w15)
        (tripleA6 coefficients target ctx ones w14 w15) ∧
      valid21 coefficients initial target (tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15)
        (tripleA6 coefficients target ctx ones w14 w15) low w14 w15 := by
  simp only [tripleSolutions21, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x, _, y, _, z, hz, hout⟩
    split at hout
    next hv =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hout
      rcases hout with ⟨hx, hy, hz'⟩
      subst x
      subst y
      subst z
      exact ⟨(mem_tripleA4MaskedCandidates coefficients initial target ctx ones a2 a3 a4 w14 w15).mp hz |>.2, hv⟩
    next _ => cases hout
  · rintro ⟨hmask, hv⟩
    have hs := hv
    unfold valid21 at hs
    dsimp only at hs
    have hfirst := (firstThreeTriple_iff coefficients initial target ctx ones a2 a3 a4 w14 w15 hmask).mp
      ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
    have hmasked := (mem_tripleA4MaskedCandidates coefficients initial target ctx ones a2 a3 a4 w14 w15).mpr
      ⟨hfirst.2.2, hmask⟩
    refine ⟨a2, hfirst.1, a3, hfirst.2.1, a4, hmasked, ?_⟩
    simp only [ite_eq_left hv]

/-- The final validity check justifies every returned triple. -/
theorem tripleSolutions21_sound (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : (a2, a3, a4) ∈ tripleSolutions21 coefficients initial target ctx ones low w14 w15) :
    valid21 coefficients initial target (tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15)
      (tripleA6 coefficients target ctx ones w14 w15) low w14 w15 := by
  simp only [tripleSolutions21, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨x, _, y, _, z, _, hout⟩
  split at hout
  next hv =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hout
    rcases hout with ⟨hx, hy, hz⟩
    subst x
    subst y
    subst z
    exact hv
  next _ => cases hout

/-- The byte can be checked before either inverse-fiber enumeration. -/
def tripleBytePass (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (low : BitVec 8) (w14 w15 : Word) : Prop :=
  let a6 := tripleA6 coefficients target ctx ones w14 w15
  let early := tripleEarly21 coefficients target ctx ones 0 0 0 w14 w15
  (word21 coefficients initial target early a6 13).setWidth 8 = low

instance (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (low : BitVec 8) (w14 w15 : Word) :
    Decidable (tripleBytePass coefficients initial target ctx ones low w14 w15) := by
  unfold tripleBytePass
  dsimp only
  infer_instance

theorem tripleBytePass_of_valid (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target (tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15)
      (tripleA6 coefficients target ctx ones w14 w15) low w14 w15) :
    tripleBytePass coefficients initial target ctx ones low w14 w15 := by
  have hw := (tripleLateWords coefficients initial target ctx ones a2 a3 a4 0 0 0 w14 w15).1
  unfold valid21 at h
  dsimp only at h
  unfold tripleBytePass
  dsimp only
  rw [← hw]
  exact h.1

def filteredTripleSolutions21 (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (low : BitVec 8) (w14 w15 : Word) :
    List (Word × Word × Word) :=
  if tripleBytePass coefficients initial target ctx ones low w14 w15 then
    tripleSolutions21 coefficients initial target ctx ones low w14 w15
  else []

theorem mem_filteredTripleSolutions21 (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 : Word) (low : BitVec 8) (w14 w15 : Word) :
    (a2, a3, a4) ∈ filteredTripleSolutions21 coefficients initial target ctx ones low w14 w15 ↔
      tripleMasks ones a3 a4 (tripleA5 coefficients target ctx ones w14 w15)
        (tripleA6 coefficients target ctx ones w14 w15) ∧
      valid21 coefficients initial target (tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15)
        (tripleA6 coefficients target ctx ones w14 w15) low w14 w15 := by
  by_cases hb : tripleBytePass coefficients initial target ctx ones low w14 w15
  · simp only [filteredTripleSolutions21, ite_eq_left hb, mem_tripleSolutions21]
  · simp only [filteredTripleSolutions21, ite_eq_right hb, List.not_mem_nil, false_iff]
    rintro ⟨_, hv⟩
    exact hb (tripleBytePass_of_valid coefficients initial target ctx ones a2 a3 a4 low w14 w15 hv)

theorem filteredTripleSolutions21_sound (coefficients : Nat → Word) (initial target : History)
    (ctx : TripleContext21) (ones : Bool) (a2 a3 a4 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : (a2, a3, a4) ∈ filteredTripleSolutions21 coefficients initial target ctx ones low w14 w15) :
    valid21 coefficients initial target (tripleEarly21 coefficients target ctx ones a2 a3 a4 w14 w15)
      (tripleA6 coefficients target ctx ones w14 w15) low w14 w15 := by
  unfold filteredTripleSolutions21 at h
  split at h
  · exact tripleSolutions21_sound coefficients initial target ctx ones a2 a3 a4 low w14 w15 h
  · cases h

#print axioms mem_filteredTripleSolutions21
#print axioms filteredTripleSolutions21_sound
#print axioms tripleSolutions21_sound
#print axioms mem_tripleSolutions21
#print axioms mem_tripleA4MaskedCandidates

end WordRecurrences.Schedule21
