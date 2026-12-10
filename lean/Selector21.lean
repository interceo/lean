import Trajectory21

namespace WordRecurrences.Schedule21

/-- Context holds a1 and a9–a13. The values a2 and a3 are explored separately. -/
def selectorContext21 (coefficients : Nat → Word) (target : History)
    (context : Vector Word 6) (a6 a2 a3 w14 w15 : Word) : Vector Word 12 :=
  selectorEarly21 coefficients target
    #v[context[0], a2, a3, context[1], context[2], context[3], context[4], context[5]]
    a6 w14 w15

/-- First inverse-fiber step for a fixed restricted context. -/
def selectorA2Candidates (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 w14 w15 : Word) : List Word :=
  let early := selectorContext21 coefficients target context a6 0 0 w14 w15
  let w := word21 coefficients initial target early a6
  let b1 := offset1 coefficients initial early
  q0Coordinates (w 16 - (w 0 + smallSigma1 (w 14) + (w 9 + b1))) b1

/-- Second inverse-fiber step after selecting a2. -/
def selectorA3Candidates (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 a2 w14 w15 : Word) : List Word :=
  let early := selectorContext21 coefficients target context a6 a2 0 w14 w15
  let w := word21 coefficients initial target early a6
  let b2 := offset2 coefficients initial early
  q0Coordinates (w 17 - (w 1 + smallSigma1 (w 15) + (w 10 + b2))) b2

/-- Every returned pair is rechecked against all five schedule equations and
    the three word constraints. -/
def selectorPairs21 (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 : Word) (low : BitVec 8) (w14 w15 : Word) :
    List (Word × Word) :=
  (selectorA2Candidates coefficients initial target context a6 w14 w15).flatMap fun a2 =>
    (selectorA3Candidates coefficients initial target context a6 a2 w14 w15).filterMap fun a3 =>
      let early := selectorContext21 coefficients target context a6 a2 a3 w14 w15
      if valid21 coefficients initial target early a6 low w14 w15 then some (a2, a3) else none

private theorem selectorA2_complete (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target
      (selectorContext21 coefficients target context a6 a2 a3 w14 w15) a6 low w14 w15) :
    a2 ∈ selectorA2Candidates coefficients initial target context a6 w14 w15 := by
  let early := selectorContext21 coefficients target context a6 a2 a3 w14 w15
  have hs : early[3] = early[4] ∧
      early[4] = 0xffffffff - (early[7] - temp2 early[6] early[5] a6) :=
    selectorEarly21_shaping coefficients target
      #v[context[0], a2, a3, context[1], context[2], context[3], context[4], context[5]]
      a6 w14 w15
  have hvalid := h
  unfold valid21 at hvalid
  dsimp only at hvalid
  have hfirst := (inputs21_firstThree_iff coefficients initial target early a6 hs.1 hs.2).mp
    ⟨hvalid.2.2.2.1, hvalid.2.2.2.2.1, hvalid.2.2.2.2.2.1⟩
  let early0 := selectorContext21 coefficients target context a6 0 0 w14 w15
  have hp : early[1] = a2 := by
    dsimp [early, selectorContext21, selectorEarly21, shapedEarly21]
  have hroot := (mem_q0Coordinates early[1] _ _).mpr hfirst.1
  rw [hp] at hroot
  have hcommon : early[0] = early0[0] ∧ early[4] = early0[4] ∧
      early[5] = early0[5] ∧ early[6] = early0[6] ∧ early[7] = early0[7] ∧
      early[8] = early0[8] ∧ early[9] = early0[9] ∧ early[10] = early0[10] ∧
      early[11] = early0[11] := by
    dsimp [early, early0, selectorContext21, selectorEarly21, shapedEarly21]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb : offset1 coefficients initial early = offset1 coefficients initial early0 := by
    simp only [offset1, hcommon.1]
  have hw0 : word21 coefficients initial target early a6 0 =
      word21 coefficients initial target early0 a6 0 := by
    simp only [word21, inputs21, impliedInputs, List.cons_append, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, hcommon.1]
  have hw14 : word21 coefficients initial target early a6 14 =
      word21 coefficients initial target early0 a6 14 := by
    have h := selectorEarly21_padding coefficients initial target
      #v[context[0], a2, a3, context[1], context[2], context[3], context[4], context[5]]
      a6 w14 w15
    have h0 := selectorEarly21_padding coefficients initial target
      #v[context[0], 0, 0, context[1], context[2], context[3], context[4], context[5]]
      a6 w14 w15
    exact h.1.trans h0.1.symm
  have hw16 : word21 coefficients initial target early a6 16 =
      word21 coefficients initial target early0 a6 16 := by
    simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
    rw [hcommon.2.2.2.2.1, hcommon.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.1,
      hcommon.2.2.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.2.2]
  have hs0 : early0[3] = early0[4] ∧
      early0[4] = 0xffffffff - (early0[7] - temp2 early0[6] early0[5] a6) :=
    selectorEarly21_shaping coefficients target
      #v[context[0], 0, 0, context[1], context[2], context[3], context[4], context[5]]
      a6 w14 w15
  have hp0 : early0[1] = 0#32 := by
    dsimp [early0, selectorContext21, selectorEarly21, shapedEarly21]
  have hw9 : word21 coefficients initial target early0 a6 9 =
      impliedWord (coefficients 9)
        ⟨early[7], early[6], early[5], a6, early[4], early[4], 0#32, 0#32⟩ early[8] := by
    rw [word21_selector9 coefficients initial target early0 a6 hs0.1 hs0.2, hp0]
    rw [hcommon.2.2.2.2.1, hcommon.2.2.2.1, hcommon.2.2.1,
      hcommon.2.1, hcommon.2.2.2.2.2.1]
    exact BitVec.sub_zero _
  change a2 ∈ q0Coordinates
    (word21 coefficients initial target early0 a6 16 -
      (word21 coefficients initial target early0 a6 0 +
        smallSigma1 (word21 coefficients initial target early0 a6 14) +
        (word21 coefficients initial target early0 a6 9 + offset1 coefficients initial early0)))
    (offset1 coefficients initial early0)
  rw [← hb, ← hw0, ← hw14, ← hw16, hw9]
  exact hroot

private theorem selectorA3_complete (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target
      (selectorContext21 coefficients target context a6 a2 a3 w14 w15) a6 low w14 w15) :
    a3 ∈ selectorA3Candidates coefficients initial target context a6 a2 w14 w15 := by
  let early := selectorContext21 coefficients target context a6 a2 a3 w14 w15
  let early0 := selectorContext21 coefficients target context a6 a2 0 w14 w15
  have hs : early[3] = early[4] ∧
      early[4] = 0xffffffff - (early[7] - temp2 early[6] early[5] a6) :=
    selectorEarly21_shaping coefficients target
      #v[context[0], a2, a3, context[1], context[2], context[3], context[4], context[5]]
      a6 w14 w15
  have hvalid := h
  unfold valid21 at hvalid
  dsimp only at hvalid
  have hfirst := (inputs21_firstThree_iff coefficients initial target early a6 hs.1 hs.2).mp
    ⟨hvalid.2.2.2.1, hvalid.2.2.2.2.1, hvalid.2.2.2.2.2.1⟩
  have hp : early[2] = a3 := by
    dsimp [early, selectorContext21, selectorEarly21, shapedEarly21]
  have hroot := (mem_q0Coordinates early[2] _ _).mpr hfirst.2.1
  rw [hp] at hroot
  have hcommon : early[0] = early0[0] ∧ early[1] = early0[1] ∧
      early[3] = early0[3] ∧ early[4] = early0[4] ∧ early[5] = early0[5] ∧
      early[6] = early0[6] ∧ early[7] = early0[7] ∧ early[8] = early0[8] ∧
      early[9] = early0[9] ∧ early[10] = early0[10] ∧ early[11] = early0[11] := by
    dsimp [early, early0, selectorContext21, selectorEarly21, shapedEarly21]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb : offset2 coefficients initial early = offset2 coefficients initial early0 := by
    simp only [offset2, hcommon.1, hcommon.2.1]
  have hw1 : word21 coefficients initial target early a6 1 =
      word21 coefficients initial target early0 a6 1 := by
    simp only [word21, inputs21, impliedInputs, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, hcommon.1, hcommon.2.1]
  have hw15 : word21 coefficients initial target early a6 15 =
      word21 coefficients initial target early0 a6 15 := by
    have h := selectorEarly21_padding coefficients initial target
      #v[context[0], a2, a3, context[1], context[2], context[3], context[4], context[5]]
      a6 w14 w15
    have h0 := selectorEarly21_padding coefficients initial target
      #v[context[0], a2, 0, context[1], context[2], context[3], context[4], context[5]]
      a6 w14 w15
    exact h.2.trans h0.2.symm
  have hw17 : word21 coefficients initial target early a6 17 =
      word21 coefficients initial target early0 a6 17 := by
    simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
    rw [hcommon.2.2.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.2.2.1,
      hcommon.2.2.2.2.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.2.2.2.2]
  have hp0 : early0[2] = 0#32 := by
    dsimp [early0, selectorContext21, selectorEarly21, shapedEarly21]
  have hw10 : word21 coefficients initial target early0 a6 10 =
      impliedWord (coefficients 10)
        ⟨early[8], early[7], early[6], early[5], a6, early[4], early[3], 0#32⟩ early[9] := by
    rw [word21_affine10, hp0]
    rw [hcommon.2.2.2.2.2.2.2.1, hcommon.2.2.2.2.2.2.1,
      hcommon.2.2.2.2.2.1, hcommon.2.2.2.2.1, hcommon.2.2.2.1,
      hcommon.2.2.1, hcommon.2.2.2.2.2.2.2.2.1]
    exact BitVec.sub_zero _
  change a3 ∈ q0Coordinates
    (word21 coefficients initial target early0 a6 17 -
      (word21 coefficients initial target early0 a6 1 +
        smallSigma1 (word21 coefficients initial target early0 a6 15) +
        (word21 coefficients initial target early0 a6 10 + offset2 coefficients initial early0)))
    (offset2 coefficients initial early0)
  rw [← hb, ← hw1, ← hw15, ← hw17, hw10]
  have hw1' := (word21_affine123 coefficients initial target early a6).1
  rw [hw1']
  exact hroot

theorem selectorPairs21_complete (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : valid21 coefficients initial target
      (selectorContext21 coefficients target context a6 a2 a3 w14 w15) a6 low w14 w15) :
    (a2, a3) ∈ selectorPairs21 coefficients initial target context a6 low w14 w15 := by
  simp only [selectorPairs21, List.mem_flatMap, List.mem_filterMap]
  refine ⟨a2, selectorA2_complete coefficients initial target context a6 a2 a3 low w14 w15 h,
    a3, selectorA3_complete coefficients initial target context a6 a2 a3 low w14 w15 h, ?_⟩
  simp only [ite_eq_left h]

theorem selectorPairs21_sound (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word)
    (h : (a2, a3) ∈ selectorPairs21 coefficients initial target context a6 low w14 w15) :
    valid21 coefficients initial target (selectorContext21 coefficients target context a6 a2 a3 w14 w15)
      a6 low w14 w15 ∧
      run (stateOf initial)
        (inputs21 coefficients initial (selectorContext21 coefficients target context a6 a2 a3 w14 w15) a6 target) =
        stateOf target := by
  simp only [selectorPairs21, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨x, _, y, _, hy⟩
  split at hy
  next hv =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨hx, hy⟩
    subst x
    subst y
    constructor
    · exact hv
    · exact inputs21_hits_target coefficients initial target
        (selectorContext21 coefficients target context a6 a2 a3 w14 w15) a6
  next _ => cases hy

/-- The two-level search is exact within the selected context. -/
theorem mem_selectorPairs21 (coefficients : Nat → Word) (initial target : History)
    (context : Vector Word 6) (a6 a2 a3 : Word) (low : BitVec 8) (w14 w15 : Word) :
    (a2, a3) ∈ selectorPairs21 coefficients initial target context a6 low w14 w15 ↔
      valid21 coefficients initial target
        (selectorContext21 coefficients target context a6 a2 a3 w14 w15) a6 low w14 w15 :=
  ⟨fun h => (selectorPairs21_sound coefficients initial target context a6 a2 a3 low w14 w15 h).1,
    selectorPairs21_complete coefficients initial target context a6 a2 a3 low w14 w15⟩

#print axioms mem_selectorPairs21
#print axioms selectorPairs21_sound

end WordRecurrences.Schedule21
