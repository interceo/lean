import Trajectory21

namespace WordRecurrences.Schedule21

/-- All assignments to the first n free bits, with higher bits cleared. -/
private def lowAssignments (free : Word) : Nat → List Word
  | 0 => [0]
  | n + 1 =>
    let previous := lowAssignments free n
    if free.getLsbD n then
      previous ++ previous.map (fun x => x ||| BitVec.twoPow 32 n)
    else previous

private def lowProjection (x : Word) : Nat → Word
  | 0 => 0
  | n + 1 =>
    let previous := lowProjection x n
    if x.getLsbD n then previous ||| BitVec.twoPow 32 n else previous

private theorem lowProjection_mem (free a : Word) (n : Nat) :
    lowProjection (free &&& a) n ∈ lowAssignments free n := by
  induction n with
  | zero => simp [lowProjection, lowAssignments]
  | succ n ih =>
    cases hm : free.getLsbD n <;> cases ha : a.getLsbD n <;>
      simp only [lowProjection, lowAssignments, BitVec.getLsbD_and,
        hm, ha, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        List.mem_append, List.mem_map]
    all_goals try exact ih
    · exact Or.inl ih
    · exact Or.inr ⟨_, ih, rfl⟩

private theorem lowProjection_getLsbD (x : Word) (n i : Nat) (hi : i < 32) :
    (lowProjection x n).getLsbD i = (decide (i < n) && x.getLsbD i) := by
  induction n with
  | zero => simp [lowProjection]
  | succ n ih =>
    simp only [lowProjection]
    by_cases h : i = n
    · subst i
      cases hb : x.getLsbD n
      · simp [hb, ih]
      · simp [hi]
    · have hlt : i < n + 1 ↔ i < n := by omega
      cases x.getLsbD n <;>
        simp [ih, BitVec.getLsbD_twoPow, Ne.symm h, hlt]

private theorem lowProjection_fixed (mask value a : Word)
    (hm : (a ^^^ value) &&& mask = 0#32) :
    (lowProjection ((~~~mask) &&& a) 16 ||| ((value &&& mask).setWidth 16).setWidth 32) =
      (a.setWidth 16).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun x : Word => x.getLsbD i) hm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth, lowProjection_getLsbD _ _ _ hi, decide_eq_true hi]
  by_cases h : i < 16
  · simp only [h, decide_true, Bool.true_and]
    cases ha : a.getLsbD i <;> cases hv : value.getLsbD i <;>
      cases hm : mask.getLsbD i <;> simp_all
  · simp [h]

/-- The number of free positions among the low n bits. -/
def lowFreeBitCount (mask : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => lowFreeBitCount mask n + if (~~~mask).getLsbD n then 1 else 0

private theorem lowAssignments_length (mask : Word) (n : Nat) :
    (lowAssignments (~~~mask) n).length = 2 ^ lowFreeBitCount mask n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hm : (~~~mask).getLsbD n <;>
      simp [lowAssignments, lowFreeBitCount, hm, ih, Nat.pow_succ, Nat.mul_two]

/-- Enumerate free low bits of a, then reconstruct the corresponding word a+b. -/
def q0CoordinatesMasked (y b mask value : Word) : List Word :=
  let fixed := ((value &&& mask).setWidth 16).setWidth 32
  (lowAssignments (~~~mask) 16).filterMap fun bits =>
    let x := reconstructQ0 ((bits ||| fixed) + b) y
    let a := x - b
    if sigma0Difference x = y ∧ (a ^^^ value) &&& mask = 0#32 then some a else none

theorem mem_q0CoordinatesMasked (a y b mask value : Word) :
    a ∈ q0CoordinatesMasked y b mask value ↔
      a ∈ q0Coordinates y b ∧ (a ^^^ value) &&& mask = 0#32 := by
  simp only [q0CoordinatesMasked, List.mem_filterMap, mem_q0Coordinates, mem_q0Solutions]
  constructor
  · rintro ⟨bits, _, hout⟩
    split at hout
    next h =>
      have heq : reconstructQ0
          ((bits ||| ((value &&& mask).setWidth 16).setWidth 32) + b) y - b = a := by
        simpa only [Option.some.injEq] using hout
      have hx : reconstructQ0
          ((bits ||| ((value &&& mask).setWidth 16).setWidth 32) + b) y = a + b := by
        rw [← heq, BitVec.sub_add_cancel]
      simpa only [hx, BitVec.add_sub_cancel] using h
    next _ => cases hout
  · rintro ⟨rfl, hm⟩
    refine ⟨lowProjection ((~~~mask) &&& a) 16, lowProjection_mem (~~~mask) a 16, ?_⟩
    have hlo := lowProjection_fixed mask value a hm
    have hmask :
        ((lowProjection ((~~~mask) &&& a) 16 ||| ((value &&& mask).setWidth 16).setWidth 32) + b) &&& 0xffff =
          (a + b) &&& 0xffff := by
      rw [hlo]
      bv_decide
    have hrecon :
        reconstructQ0
          ((lowProjection ((~~~mask) &&& a) 16 ||| ((value &&& mask).setWidth 16).setWidth 32) + b)
          (sigma0Difference (a + b)) = a + b := by
      simpa only [reconstructQ0, hmask] using reconstructQ0_covers (a + b)
    rw [hrecon, BitVec.add_sub_cancel]
    simp [hm]

theorem q0CoordinatesMasked_length_le (y b mask value : Word) :
    (q0CoordinatesMasked y b mask value).length ≤ 2 ^ lowFreeBitCount mask 16 := by
  apply Nat.le_trans (List.length_filterMap_le _ _)
  rw [lowAssignments_length]
  exact Nat.le_refl _

#print axioms mem_q0CoordinatesMasked

end WordRecurrences.Schedule21
