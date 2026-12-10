import Trajectory21

namespace WordRecurrences.Schedule21

private def selectorRight21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 : Word) : Vector Word 12 :=
  shapedEarly21 coefficients target
    #v[0, 0, 0, 0, 0, free[3], free[4], free[5], free[6], free[7]] w14 w15

def selectorMask21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 : Word) : Word :=
  let right := selectorRight21 coefficients target free w14 w15
  right[6] ^^^ right[5]

private theorem majority_mask (a b c : Word) :
    majority a b c = (a &&& b) ||| ((a ^^^ b) &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

private theorem selectorPivot_eq_iff (a9 a8 a7 a6 seed : Word) :
    (0xffffffff - (a9 - temp2 a8 a7 a6)) =
      (0xffffffff - (a9 - temp2 a8 a7 seed)) ↔
      a6 &&& (a8 ^^^ a7) = seed &&& (a8 ^^^ a7) := by
  rw [BitVec.sub_right_inj, BitVec.sub_right_inj, temp2, temp2,
    BitVec.add_right_inj, majority_mask, majority_mask]
  constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
  all_goals
    have hb := congrArg (fun x : Word => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor] at hb ⊢
    cases ha8 : a8.getLsbD i <;> cases ha7 : a7.getLsbD i <;> simp_all

private def selectorCoordinate21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) : Word :=
  let right := selectorRight21 coefficients target free w14 w15
  0xffffffff - (free[3] - temp2 right[6] right[5] a6)

private theorem selectorEarly21_as_shaped (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) :
    selectorEarly21 coefficients target free a6 w14 w15 =
      let a5 := selectorCoordinate21 coefficients target free w14 w15 a6
      shapedEarly21 coefficients target
        #v[free[0], free[1], free[2], a5, a5, free[3], free[4], free[5], free[6], free[7]] w14 w15 := rfl

private theorem selectorEarly21_coordinate4 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) :
    (selectorEarly21 coefficients target free a6 w14 w15)[4] =
      selectorCoordinate21 coefficients target free w14 w15 a6 := rfl

theorem selectorEarly21_eq_iff (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 a6 seed : Word) :
    selectorEarly21 coefficients target free a6 w14 w15 =
      selectorEarly21 coefficients target free seed w14 w15 ↔
      a6 &&& selectorMask21 coefficients target free w14 w15 =
        seed &&& selectorMask21 coefficients target free w14 w15 := by
  have hp : selectorCoordinate21 coefficients target free w14 w15 a6 =
      selectorCoordinate21 coefficients target free w14 w15 seed ↔
      a6 &&& selectorMask21 coefficients target free w14 w15 =
        seed &&& selectorMask21 coefficients target free w14 w15 :=
    selectorPivot_eq_iff _ _ _ a6 seed
  constructor
  · intro h
    have h4 : (selectorEarly21 coefficients target free a6 w14 w15)[4] =
        (selectorEarly21 coefficients target free seed w14 w15)[4] :=
      congrArg (fun early : Vector Word 12 => early[4]) h
    rw [selectorEarly21_coordinate4, selectorEarly21_coordinate4] at h4
    exact hp.mp h4
  · intro h
    rw [selectorEarly21_as_shaped, selectorEarly21_as_shaped]
    dsimp only
    rw [hp.mpr h]

theorem selectorOffset13_fixed (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 a6 seed : Word) :
    offset13 coefficients (selectorEarly21 coefficients target free a6 w14 w15) target =
      offset13 coefficients (selectorEarly21 coefficients target free seed w14 w15) target := by
  dsimp [offset13, selectorEarly21, shapedEarly21]

theorem selectorLateWords_fixed (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 seed : Word) :
    let w := word21 coefficients initial target (selectorEarly21 coefficients target free a6 w14 w15) a6
    let fixed := word21 coefficients initial target (selectorEarly21 coefficients target free seed w14 w15) seed
    w 18 = fixed 18 ∧ w 20 = fixed 20 := by
  simp only [word21, inputs21, suffix, impliedInputs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, push]
  dsimp [selectorEarly21, shapedEarly21]
  exact ⟨rfl, rfl⟩

theorem selectorOffset5_word4_congr (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 seed : Word)
    (h : a6 &&& selectorMask21 coefficients target free w14 w15 =
      seed &&& selectorMask21 coefficients target free w14 w15) :
    let early := selectorEarly21 coefficients target free a6 w14 w15
    let fixed := selectorEarly21 coefficients target free seed w14 w15
    offset5 coefficients initial early = offset5 coefficients initial fixed ∧
      word21 coefficients initial target early a6 4 = word21 coefficients initial target fixed seed 4 := by
  dsimp only
  rw [(selectorEarly21_eq_iff coefficients target free w14 w15 a6 seed).mpr h]
  refine ⟨rfl, ?_⟩
  have hw := (inputs21_fixed_words coefficients initial target
    (selectorEarly21 coefficients target free seed w14 w15) a6 seed).1
  exact congrArg (fun w : Option Word => w.getD 0) hw

def selectorA6Low21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) : BitVec 8 :=
  (offset13 coefficients (selectorEarly21 coefficients target free 0 w14 w15) target).setWidth 8 - low

theorem selectorWord13_low_iff (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8) :
    (word21 coefficients initial target (selectorEarly21 coefficients target free a6 w14 w15) a6 13).setWidth 8 =
      low ↔ a6.setWidth 8 = selectorA6Low21 coefficients target free w14 w15 low := by
  have hw := inputs21_word13 coefficients initial target
    (selectorEarly21 coefficients target free a6 w14 w15) a6
  have h13 : word21 coefficients initial target
      (selectorEarly21 coefficients target free a6 w14 w15) a6 13 =
    offset13 coefficients (selectorEarly21 coefficients target free a6 w14 w15) target - a6 :=
    congrArg (fun w : Option Word => w.getD 0) hw
  rw [h13, selectorOffset13_fixed coefficients target free w14 w15 a6 0, selectorA6Low21]
  generalize offset13 coefficients (selectorEarly21 coefficients target free 0 w14 w15) target = d
  have hwSub : (d - a6).setWidth 8 = d.setWidth 8 - a6.setWidth 8 := by
    rw [BitVec.eq_sub_iff_add_eq, ← BitVec.setWidth_add _ _ (by decide : 8 ≤ 32),
      BitVec.sub_add_cancel]
  rw [hwSub, BitVec.sub_eq_iff_eq_add, BitVec.eq_sub_iff_add_eq,
    BitVec.add_comm (a6.setWidth 8), eq_comm (a := d.setWidth 8)]

def selectorLastStep21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8) : Prop :=
  let w := word21 coefficients initial target (selectorEarly21 coefficients target free a6 w14 w15) a6
  scheduleWord (w 18) (w 13) (w 5) (w 4) = w 20 ∧ (w 13).setWidth 8 = low

def selectorClassCandidates21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 seed : Word) (low : BitVec 8) : List Word :=
  let early := selectorEarly21 coefficients target free seed w14 w15
  let mask := selectorMask21 coefficients target free w14 w15
  (lastCandidates21 coefficients initial target early low).filter fun a6 =>
    decide (a6 &&& mask = seed &&& mask)

theorem mem_selectorClassCandidates21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 seed a6 : Word) (low : BitVec 8) :
    a6 ∈ selectorClassCandidates21 coefficients initial target free w14 w15 seed low ↔
      (a6 &&& selectorMask21 coefficients target free w14 w15 =
        seed &&& selectorMask21 coefficients target free w14 w15) ∧
      selectorLastStep21 coefficients initial target free w14 w15 a6 low := by
  simp only [selectorClassCandidates21, List.mem_filter, decide_eq_true_eq, mem_lastCandidates21]
  constructor
  · rintro ⟨hw, hm⟩
    refine ⟨hm, ?_⟩
    unfold selectorLastStep21
    rw [(selectorEarly21_eq_iff coefficients target free w14 w15 a6 seed).mpr hm]
    exact hw
  · rintro ⟨hm, hw⟩
    unfold selectorLastStep21 at hw
    rw [(selectorEarly21_eq_iff coefficients target free w14 w15 a6 seed).mpr hm] at hw
    exact ⟨hw, hm⟩

theorem selectorClassCandidates21_length_le (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 seed : Word) (low : BitVec 8) :
    (selectorClassCandidates21 coefficients initial target free w14 w15 seed low).length ≤ 256 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simp only [lastCandidates21, List.length_map]
  exact q0SolutionsLowByte_length_le _ _

/-- A fixed mask class contains at most eight distinct candidates. -/
theorem selectorClassCandidates21_length_le_eight (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 seed : Word) (low : BitVec 8) :
    (selectorClassCandidates21 coefficients initial target free w14 w15 seed low).length ≤ 8 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simp only [lastCandidates21, List.length_map]
  exact q0SolutionsLowByte_length_le_eight _ _

private def upperMaskAssignments (mask : Word) : Nat → List Word
  | 0 => [0]
  | n + 1 =>
    let assignments := upperMaskAssignments mask n
    if mask.getLsbD (n + 8) then
      assignments ++ assignments.map (fun x => x ||| BitVec.twoPow 32 (n + 8))
    else assignments

private def upperMaskProjection (word : Word) : Nat → Word
  | 0 => 0
  | n + 1 =>
    let lower := upperMaskProjection word n
    if word.getLsbD (n + 8) then lower ||| BitVec.twoPow 32 (n + 8) else lower

private theorem upperMaskProjection_mem (mask a6 : Word) (n : Nat) :
    upperMaskProjection (mask &&& a6) n ∈ upperMaskAssignments mask n := by
  induction n with
  | zero => simp [upperMaskProjection, upperMaskAssignments]
  | succ n ih =>
    cases hm : mask.getLsbD (n + 8) <;> cases ha : a6.getLsbD (n + 8) <;>
      simp only [upperMaskProjection, upperMaskAssignments, BitVec.getLsbD_and,
        hm, ha, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        List.mem_append, List.mem_map]
    all_goals try exact ih
    · exact Or.inl ih
    · exact Or.inr ⟨_, ih, rfl⟩

private theorem upperMaskProjection_getLsbD (x : Word) (n i : Nat) (hi : i < 32) :
    (upperMaskProjection x n).getLsbD i =
      (decide (8 ≤ i ∧ i < n + 8) && x.getLsbD i) := by
  induction n with
  | zero =>
    have h : ¬ (8 ≤ i ∧ i < 0 + 8) := by omega
    simp [upperMaskProjection, h]
  | succ n ih =>
    simp only [upperMaskProjection]
    by_cases h : i = n + 8
    · subst i
      have hnext : 8 ≤ n + 8 ∧ n + 8 < n + 1 + 8 := by omega
      cases hb : x.getLsbD (n + 8)
      · simp [hb, ih]
      · simp [hi, hnext]
    · have hlt : i < n + 1 + 8 ↔ i < n + 8 := by omega
      cases x.getLsbD (n + 8) <;>
        simp [ih, BitVec.getLsbD_twoPow, Ne.symm h, hlt]

/-- Number of positions in the selector mask above the prescribed byte. -/
def selectorUpperMaskBitCount (mask : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => selectorUpperMaskBitCount mask n + if mask.getLsbD (n + 8) then 1 else 0

private theorem upperMaskAssignments_length (mask : Word) (n : Nat) :
    (upperMaskAssignments mask n).length = 2 ^ selectorUpperMaskBitCount mask n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hm : mask.getLsbD (n + 8) <;>
      simp [upperMaskAssignments, selectorUpperMaskBitCount, hm, ih, Nat.pow_succ, Nat.mul_two]

private theorem upperMaskProjection_or_lowByte (mask a6 : Word) (low : BitVec 8)
    (hlow : a6.setWidth 8 = low) :
    a6 &&& mask =
      (upperMaskProjection (mask &&& a6) 24 ||| low.setWidth 32) &&& mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← hlow]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, upperMaskProjection_getLsbD _ _ _ hi,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 8
  · have hn : ¬ 8 ≤ i := by omega
    simp [h, hn, hi]
  · have hp : 8 ≤ i ∧ i < 24 + 8 := by omega
    simp [h, hp, Bool.and_comm]

def selectorClassSeeds21 (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) : List Word :=
  let mask := selectorMask21 coefficients target free w14 w15
  let a6Low := selectorA6Low21 coefficients target free w14 w15 low
  (upperMaskAssignments mask 24).map (fun x => x ||| a6Low.setWidth 32)

theorem selectorClassSeeds21_length (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) :
    (selectorClassSeeds21 coefficients target free w14 w15 low).length =
      2 ^ selectorUpperMaskBitCount (selectorMask21 coefficients target free w14 w15) 24 := by
  simp only [selectorClassSeeds21, List.length_map, upperMaskAssignments_length]

def maskedLastCandidates21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) : List Word :=
  (selectorClassSeeds21 coefficients target free w14 w15 low).flatMap (fun seed =>
    selectorClassCandidates21 coefficients initial target free w14 w15 seed low)

theorem mem_maskedLastCandidates21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8) :
    a6 ∈ maskedLastCandidates21 coefficients initial target free w14 w15 low ↔
      selectorLastStep21 coefficients initial target free w14 w15 a6 low := by
  simp only [maskedLastCandidates21, List.mem_flatMap, mem_selectorClassCandidates21]
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · intro h
    let mask := selectorMask21 coefficients target free w14 w15
    let a6Low := selectorA6Low21 coefficients target free w14 w15 low
    let maskedUpper := upperMaskProjection (mask &&& a6) 24
    have hlow : a6.setWidth 8 = a6Low :=
      (selectorWord13_low_iff coefficients initial target free w14 w15 a6 low).mp h.2
    refine ⟨maskedUpper ||| a6Low.setWidth 32, ?_, upperMaskProjection_or_lowByte mask a6 a6Low hlow, h⟩
    exact List.mem_map.mpr ⟨maskedUpper, upperMaskProjection_mem mask a6 24, rfl⟩

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (bound : Nat)
    (h : ∀ a, (f a).length ≤ bound) : (l.flatMap f).length ≤ l.length * bound := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa [List.flatMap_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h a) ih

theorem maskedLastCandidates21_length_le (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) :
    (maskedLastCandidates21 coefficients initial target free w14 w15 low).length ≤
      2 ^ selectorUpperMaskBitCount (selectorMask21 coefficients target free w14 w15) 24 * 256 := by
  rw [← selectorClassSeeds21_length coefficients target free w14 w15 low]
  exact length_flatMap_le _ _ 256 (fun seed =>
    selectorClassCandidates21_length_le coefficients initial target free w14 w15 seed low)

/-- The output bound counts at most eight candidates per full mask class. -/
theorem maskedLastCandidates21_length_le_eight (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) :
    (maskedLastCandidates21 coefficients initial target free w14 w15 low).length ≤
      2 ^ selectorUpperMaskBitCount (selectorMask21 coefficients target free w14 w15) 24 * 8 := by
  rw [← selectorClassSeeds21_length coefficients target free w14 w15 low]
  exact length_flatMap_le _ _ 8 (fun seed =>
    selectorClassCandidates21_length_le_eight coefficients initial target free w14 w15 seed low)

def maskedSolutions21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) : List Word :=
  (maskedLastCandidates21 coefficients initial target free w14 w15 low).filter fun a6 =>
    decide (valid21 coefficients initial target
      (selectorEarly21 coefficients target free a6 w14 w15) a6 low w14 w15)

theorem mem_maskedSolutions21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8) :
    a6 ∈ maskedSolutions21 coefficients initial target free w14 w15 low ↔
      valid21 coefficients initial target (selectorEarly21 coefficients target free a6 w14 w15)
        a6 low w14 w15 := by
  simp only [maskedSolutions21, List.mem_filter, decide_eq_true_eq, mem_maskedLastCandidates21]
  exact ⟨And.right, fun h => ⟨⟨h.2.2.2.2.2.2.2, h.1⟩, h⟩⟩

theorem selectorMask21_eq_xor (coefficients : Nat → Word) (target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) :
    let early := selectorEarly21 coefficients target free a6 w14 w15
    selectorMask21 coefficients target free w14 w15 = early[6] ^^^ early[5] := by
  dsimp [selectorMask21, selectorRight21, selectorEarly21, shapedEarly21]

private theorem upperMaskBitCount_zero (mask : Word) (n : Nat)
    (h : mask >>> 8 = 0) : selectorUpperMaskBitCount mask n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb : mask.getLsbD (n + 8) = false := by
      simpa [Nat.add_comm] using
        congrArg (fun x : Word => x.getLsbD n) h
    simp [selectorUpperMaskBitCount, ih, hb]

theorem maskedLastCandidates21_length_le_256 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8)
    (h : selectorMask21 coefficients target free w14 w15 >>> 8 = 0) :
    (maskedLastCandidates21 coefficients initial target free w14 w15 low).length ≤ 256 := by
  simpa [upperMaskBitCount_zero _ 24 h] using
    maskedLastCandidates21_length_le coefficients initial target free w14 w15 low

theorem maskedSolutions21_sound (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8)
    (h : a6 ∈ maskedSolutions21 coefficients initial target free w14 w15 low) :
    let early := selectorEarly21 coefficients target free a6 w14 w15
    run (stateOf initial) (inputs21 coefficients initial early a6 target) = stateOf target ∧
      valid21 coefficients initial target early a6 low w14 w15 := by
  simp only [maskedSolutions21, List.mem_filter, decide_eq_true_eq] at h
  exact ⟨inputs21_hits_target coefficients initial target _ a6, h.2⟩

/-- Bits 16–31 of a word, with the low half cleared. -/
def selectorHighMask21 (mask : Word) : Word :=
  (mask >>> 16) <<< 16

private theorem selectorHighMask_getLsbD (mask : Word) (i : Nat) (hi : i < 32) :
    (selectorHighMask21 mask).getLsbD i = (decide (16 ≤ i) && mask.getLsbD i) := by
  simp only [selectorHighMask21, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    decide_eq_true hi, Bool.true_and]
  by_cases h : i < 16
  · have hn : ¬ 16 ≤ i := by omega
    simp [h, hn]
  · have hh : 16 ≤ i := by omega
    simp [h, hh, Nat.add_sub_of_le hh]

private theorem upperMaskProjection_or_lowHalf (mask a6 : Word) :
    a6 &&& mask =
      (upperMaskProjection (selectorHighMask21 mask &&& a6) 24 |||
        (a6.setWidth 16).setWidth 32) &&& mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    upperMaskProjection_getLsbD _ _ _ hi, selectorHighMask_getLsbD _ _ hi,
    decide_eq_true hi, Bool.true_and]
  by_cases h : i < 16
  · have hn : ¬ 16 ≤ i := by omega
    simp [h, hn, hi]
  · have hp : 8 ≤ i ∧ i < 24 + 8 := by omega
    have hh : 16 ≤ i := by omega
    simp [h, hp, hh, Bool.and_comm]

/-- The unknown byte of the low half is enumerated explicitly. -/
private def lowHalfCandidate (n : Nat) (low : BitVec 8) : Word :=
  (BitVec.ofNat 32 n <<< 8) ||| low.setWidth 32

private theorem lowHalfCandidate_complete (a6 : Word) (low : BitVec 8)
    (hlow : a6.setWidth 8 = low) :
    lowHalfCandidate ((a6 >>> 8).setWidth 8).toNat low = (a6.setWidth 16).setWidth 32 := by
  have hc : BitVec.ofNat 32 ((a6 >>> 8).setWidth 8).toNat =
      ((a6 >>> 8).setWidth 8).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
    exact Nat.mod_eq_of_lt (Nat.lt_trans ((a6 >>> 8).setWidth 8).isLt (by decide))
  rw [lowHalfCandidate, hc, ← hlow]
  bv_decide

instance (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8) :
    Decidable (selectorLastStep21 coefficients initial target free w14 w15 a6 low) := by
  unfold selectorLastStep21
  infer_instance

/-- Try each low half once for each assignment of masked bits above it. -/
def fastMaskedLastCandidates21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) : List Word :=
  let mask := selectorMask21 coefficients target free w14 w15
  let a6Low := selectorA6Low21 coefficients target free w14 w15 low
  let assignments := upperMaskAssignments (selectorHighMask21 mask) 24
  (List.range 256).flatMap fun n =>
    let lo := lowHalfCandidate n a6Low
    assignments.filterMap fun high =>
      let seed := high ||| lo
      let early := selectorEarly21 coefficients target free seed w14 w15
      let b := offset5 coefficients initial early
      let d := offset13 coefficients early target
      let w := word21 coefficients initial target early seed
      let rhs := w 20 - (w 4 + smallSigma1 (w 18) + (d + b))
      let a6 := reconstructQ0 (lo + b) rhs - b
      if (a6.setWidth 16).setWidth 32 = lo ∧
          a6 &&& mask = seed &&& mask ∧
          selectorLastStep21 coefficients initial target free w14 w15 a6 low
      then some a6 else none

theorem mem_fastMaskedLastCandidates21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8) :
    a6 ∈ fastMaskedLastCandidates21 coefficients initial target free w14 w15 low ↔
      selectorLastStep21 coefficients initial target free w14 w15 a6 low := by
  simp only [fastMaskedLastCandidates21, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨n, _, high, _, h⟩
    split at h
    next hc =>
      simp only [Option.some.injEq] at h
      rw [h] at hc
      exact hc.2.2
    next _ => cases h
  · intro hlast
    let mask := selectorMask21 coefficients target free w14 w15
    let low6 := selectorA6Low21 coefficients target free w14 w15 low
    let n := ((a6 >>> 8).setWidth 8).toNat
    let lo := lowHalfCandidate n low6
    let high := upperMaskProjection (selectorHighMask21 mask &&& a6) 24
    let seed := high ||| lo
    let early := selectorEarly21 coefficients target free seed w14 w15
    let b := offset5 coefficients initial early
    let d := offset13 coefficients early target
    let w := word21 coefficients initial target early seed
    let rhs := w 20 - (w 4 + smallSigma1 (w 18) + (d + b))
    have hlow : a6.setWidth 8 = low6 :=
      (selectorWord13_low_iff coefficients initial target free w14 w15 a6 low).mp hlast.2
    have hlo : lo = (a6.setWidth 16).setWidth 32 := lowHalfCandidate_complete a6 low6 hlow
    have hmask : a6 &&& mask = seed &&& mask := by
      change a6 &&& mask = (high ||| lo) &&& mask
      rw [hlo]
      exact upperMaskProjection_or_lowHalf mask a6
    have hearly : selectorEarly21 coefficients target free a6 w14 w15 = early :=
      (selectorEarly21_eq_iff coefficients target free w14 w15 a6 seed).mpr hmask
    have hfixed : selectorLastStep21 coefficients initial target free w14 w15 a6 low := hlast
    unfold selectorLastStep21 at hfixed
    rw [hearly] at hfixed
    have hroots := (inputs21_last_step_iff coefficients initial target early a6 low).mp hfixed
    have hrhs : sigma0Difference (a6 + b) = rhs := by
      have hh := (mem_q0SolutionsLowByte _ _ _).mp hroots
      have hs := inputs21_fixed_words coefficients initial target early seed 0
      have h4 : word21 coefficients initial target early seed 4 =
          word21 coefficients initial target early 0 4 := by
        simpa [word21] using congrArg (fun x : Option Word => x.getD 0) hs.1
      have h18 : word21 coefficients initial target early seed 18 =
          word21 coefficients initial target early 0 18 := by
        simpa [word21] using congrArg (fun x : Option Word => x.getD 0) hs.2.1
      have h20 : word21 coefficients initial target early seed 20 =
          word21 coefficients initial target early 0 20 := by
        simpa [word21] using congrArg (fun x : Option Word => x.getD 0) hs.2.2
      change sigma0Difference (a6 + b) =
        word21 coefficients initial target early seed 20 -
          (word21 coefficients initial target early seed 4 +
            smallSigma1 (word21 coefficients initial target early seed 18) + (d + b))
      rw [h4, h18, h20]
      exact hh.1
    have hinput : (lo + b) &&& 0xffff = (a6 + b) &&& 0xffff := by
      rw [hlo]
      bv_decide
    have hrecon : reconstructQ0 (lo + b) rhs = a6 + b := by
      rw [← hrhs]
      simpa only [reconstructQ0, hinput] using reconstructQ0_covers (a6 + b)
    refine ⟨n, ((a6 >>> 8).setWidth 8).isLt, high,
      upperMaskProjection_mem (selectorHighMask21 mask) a6 24, ?_⟩
    change (if ((reconstructQ0 (lo + b) rhs - b).setWidth 16).setWidth 32 = lo ∧
        (reconstructQ0 (lo + b) rhs - b) &&& mask = seed &&& mask ∧
        selectorLastStep21 coefficients initial target free w14 w15 (reconstructQ0 (lo + b) rhs - b) low
      then some (reconstructQ0 (lo + b) rhs - b) else none) = some a6
    rw [hrecon, BitVec.add_sub_cancel]
    simp only [hlo, hmask, hlast, and_self, ite_eq_left]


theorem fastMaskedLastCandidates21_length_le (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) :
    (fastMaskedLastCandidates21 coefficients initial target free w14 w15 low).length ≤
      256 * 2 ^ selectorUpperMaskBitCount
        (selectorHighMask21 (selectorMask21 coefficients target free w14 w15)) 24 := by
  unfold fastMaskedLastCandidates21
  refine Nat.le_trans (length_flatMap_le _ _
    (2 ^ selectorUpperMaskBitCount
      (selectorHighMask21 (selectorMask21 coefficients target free w14 w15)) 24) ?_) ?_
  · intro n
    apply Nat.le_trans (List.length_filterMap_le _ _)
    rw [upperMaskAssignments_length]
    exact Nat.le_refl _
  · simp only [List.length_range]
    exact Nat.le_refl _

/-- Check every remaining constraint after the faster last-step enumeration. -/
def fastMaskedSolutions21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 : Word) (low : BitVec 8) : List Word :=
  (fastMaskedLastCandidates21 coefficients initial target free w14 w15 low).filter fun a6 =>
    decide (valid21 coefficients initial target
      (selectorEarly21 coefficients target free a6 w14 w15) a6 low w14 w15)

theorem mem_fastMaskedSolutions21 (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8) :
    a6 ∈ fastMaskedSolutions21 coefficients initial target free w14 w15 low ↔
      valid21 coefficients initial target (selectorEarly21 coefficients target free a6 w14 w15)
        a6 low w14 w15 := by
  simp only [fastMaskedSolutions21, List.mem_filter, decide_eq_true_eq,
    mem_fastMaskedLastCandidates21]
  exact ⟨And.right, fun h => ⟨⟨h.2.2.2.2.2.2.2, h.1⟩, h⟩⟩

theorem fastMaskedSolutions21_sound (coefficients : Nat → Word) (initial target : History)
    (free : Vector Word 8) (w14 w15 a6 : Word) (low : BitVec 8)
    (h : a6 ∈ fastMaskedSolutions21 coefficients initial target free w14 w15 low) :
    let early := selectorEarly21 coefficients target free a6 w14 w15
    run (stateOf initial) (inputs21 coefficients initial early a6 target) = stateOf target ∧
      valid21 coefficients initial target early a6 low w14 w15 := by
  simp only [fastMaskedSolutions21, List.mem_filter, decide_eq_true_eq] at h
  exact ⟨inputs21_hits_target coefficients initial target _ a6, h.2⟩

#print axioms fastMaskedSolutions21_sound
#print axioms mem_fastMaskedSolutions21

#print axioms mem_fastMaskedLastCandidates21
#print axioms fastMaskedLastCandidates21_length_le


#print axioms selectorEarly21_eq_iff
#print axioms mem_maskedLastCandidates21
#print axioms maskedSolutions21_sound
#print axioms mem_maskedSolutions21
#print axioms maskedLastCandidates21_length_le
end WordRecurrences.Schedule21
