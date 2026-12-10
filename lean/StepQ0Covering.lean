import Step19FiberAlgebra
import Step19Surjectivity
import Q0Fiber
import Q0Ordered
import Q0Carry
import Trajectory

namespace WordRecurrences.StepQ0Covering

open Schedule21 Step19FiberAlgebra

def InImageQ0 (y : Word) : Prop := ∃ x : Word, sigma0Difference x = y

def IsAdditiveCover (D : List Word) : Prop := ∀ y : Word, ∃ d ∈ D, InImageQ0 (y + d)

theorem inImageQ0_iff_mem_q0Solutions (y : Word) :
    InImageQ0 y ↔ ∃ x, x ∈ q0Solutions y := by
  simp only [InImageQ0, mem_q0Solutions]

theorem inImageQ0_iff_firstRoots_nonempty (c : Slice) (t1 : Word) :
    InImageQ0 (c.rhs16 0 c.selector c.selector (c.wanted16 t1)) ↔
      (c.firstRoots (c.wanted16 t1)).isEmpty = false := by
  rw [inImageQ0_iff_mem_q0Solutions, Slice.firstRoots, List.isEmpty_map, q0SolutionsOrdered_eq,
    List.isEmpty_eq_false_iff]
  exact ⟨fun ⟨_, hx⟩ => List.ne_nil_of_mem hx, List.exists_mem_of_ne_nil _⟩

/-- An additive cover supplies a slice with a first root, and hence a full low-16 lift. -/
theorem step19_universal_family_of_cover (D : List Word) (hD : IsAdditiveCover D)
    (t0 t1 baseRhs : Word) (shiftSlice : Word → Slice)
    (hstate : ∀ d ∈ D, (shiftSlice d).state16.e = t0)
    (hrhs : ∀ d ∈ D, let c := shiftSlice d
      c.rhs16 0 c.selector c.selector (c.wanted16 t1) = baseRhs + d)
    (t2Low : BitVec 16) :
    ∃ d ∈ D, let c := shiftSlice d
      ∃ family : Fin (2 ^ 16) → Vector Word 16, Function.Injective family ∧
        ∀ i, let seed := family i
          seed[13] = c.hi ++ c.low ∧ seed[14] = c.w14 ∧ seed[15] = c.w15 ∧
            (c.after seed 16).e = t0 ∧ (c.after seed 17).e = t1 ∧
            (c.after seed 18).e.setWidth 16 = t2Low := by
  obtain ⟨d, hd, himage⟩ := hD baseRhs
  have hr := (inImageQ0_iff_firstRoots_nonempty (shiftSlice d) t1).mp
    (by simpa only [hrhs d hd] using himage)
  exact ⟨d, hd, Step19Surjectivity.step19_exists_family_of_nonempty_firstRoots
    (shiftSlice d) t0 t1 t2Low (hstate d hd) hr⟩

theorem cover_size_ge_two {I : Word → Prop} (missing : Word) (hm : ¬ I missing)
    (D : List Word) (hD : ∀ y : Word, ∃ d ∈ D, I (y + d)) : 2 ≤ D.length := by
  cases D with
  | nil => simpa using hD 0
  | cons d ds =>
    cases ds with
    | nil =>
      obtain ⟨e, he, hi⟩ := hD (missing - d)
      have hd : e = d := by simpa using he
      exact False.elim (hm (by simpa only [hd, BitVec.sub_add_cancel] using hi))
    | cons e es => simp

theorem cover_size_lower_bound (D : List Word) (hD : IsAdditiveCover D) : 2 ≤ D.length := by
  exact cover_size_ge_two 3 (fun ⟨x, hx⟩ => sigma0Difference_ne_three x hx) D hD

theorem q0_bit0_constraint (x : Word) :
    (sigma0Difference x).getLsbD 0 = (x.getLsbD 7 ^^ x.getLsbD 18 ^^ x.getLsbD 3 ^^ x.getLsbD 0) := by
  have h : smallSigma0 x = x + sigma0Difference x := by
    rw [sigma0Difference, BitVec.add_comm x, BitVec.sub_add_cancel]
  have hb := congrArg (fun w : Word => w.getLsbD 0) h
  simp only [smallSigma0, BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_add (by decide : 0 < 32), BitVec.carry_zero, Bool.xor_false,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceLT, Nat.add_zero, ite_true] at hb
  rw [hb]
  cases x.getLsbD 0 <;> cases (sigma0Difference x).getLsbD 0 <;> rfl

theorem q0_zero_low16_iff (x : Word) :
    (sigma0Difference x).setWidth 16 = 0 ↔
      ∃ p : BitVec 15 × Bool, x = (low16Encode 0 p).val := by
  constructor
  · intro hx
    let s : {v : Word // (sigma0Difference v).setWidth 16 = 0} := ⟨x, hx⟩
    exact ⟨low16Decode 0 s, (congrArg Subtype.val (low16Encode_decode 0 s)).symm⟩
  · rintro ⟨p, rfl⟩
    exact (low16Encode 0 p).property

private theorem reconstruct_low16 (x y : Word) :
    (reconstructQ0 x y).setWidth 16 = x.setWidth 16 := by
  simp only [reconstructQ0, q0High, BitVec.setWidth_or, BitVec.setWidth_and, BitVec.setWidth_xor,
    BitVec.setWidth_shiftLeft_of_le (by decide : 16 ≤ 32),
    show (0xffff : Word).setWidth 16 = BitVec.allOnes 16 from rfl,
    show (0x00010000 : Word).setWidth 16 = 0#16 from rfl,
    show (0x00060000 : Word).setWidth 16 = 0#16 from rfl,
    show (0xfff80000 : Word).setWidth 16 = 0#16 from rfl,
    BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero, BitVec.zero_shiftLeft, BitVec.xor_zero]

private theorem narrow_index (n : Nat) (hn : n < 65536) :
    (BitVec.ofNat 32 n).setWidth 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

private theorem countP_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ a ∈ xs, p a = true → q a = true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases hp : p a = true
    · simpa only [List.countP_cons, hp, h a (by simp) hp, ite_true] using Nat.add_le_add_right htail 1
    · simp only [List.countP_cons, hp, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega

/-- A filter on the low half of every root bounds the length of the ordered fiber. -/
theorem q0_carry_fiber_bound_of_pred (y : Word) (P : BitVec 16 → Bool)
    (hP : ∀ x : Word, sigma0Difference x = y → P (x.setWidth 16) = true) :
    (q0SolutionsOrdered y).length ≤
      ((List.range 65536).filter fun n => P (BitVec.ofNat 16 n)).length := by
  unfold q0SolutionsOrdered
  rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  apply countP_le_of_imp
  intro n hn h
  have he : sigma0Difference (reconstructQ0 (BitVec.ofNat 32 n) y) = y := by
    by_cases hq : sigma0Difference (reconstructQ0 (BitVec.ofNat 32 n) y) = y
    · exact hq
    · simp [hq] at h
  simpa only [reconstruct_low16, narrow_index n (List.mem_range.mp hn)] using
    hP (reconstructQ0 (BitVec.ofNat 32 n) y) he

private def parityBit (y : Word) (lo : BitVec 15) : Bool :=
  (lowParity15 (lo.setWidth 32) y).getLsbD 15

/-- The low-half parity relation 0 ⊕ 4 ⊕ 15 determines bit 15 from the first 15 bits. -/
def low16ParityFilter (y : Word) (lo : BitVec 16) : Bool :=
  lo.getLsbD 15 == parityBit y (lo.setWidth 15)

private theorem mask_low15 (x : Word) : x &&& 0x7fff = (x.setWidth 15).setWidth 32 := by
  have hm : (0x7fff : Word) = (BitVec.allOnes 15).setWidth 32 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [hm, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and, Bool.and_comm]

private theorem low16Parity_required (x y : Word) (h : sigma0Difference x = y) :
    low16ParityFilter y (x.setWidth 16) = true := by
  have hb := congrArg (fun v : Word => v.getLsbD 15) (lowParity15_complete x y h)
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and,
    show (0x7fff : Word).getLsbD 15 = false from rfl, show (0xffff : Word).getLsbD 15 = true from rfl,
    Bool.and_false, Bool.and_true, Bool.false_or] at hb
  rw [mask_low15] at hb
  simpa only [low16ParityFilter, beq_iff_eq, parityBit, BitVec.getLsbD_setWidth,
    show decide (15 < 16) = true from rfl, Bool.true_and,
    BitVec.setWidth_setWidth (by decide : ¬(16 < 32 ∧ 16 < 15))] using hb.symm

private def parityEncode (y : Word) (lo : BitVec 15) : BitVec 16 :=
  BitVec.ofBool (parityBit y lo) ++ lo

private theorem parityEncode_low (y : Word) (lo : BitVec 15) :
    (parityEncode y lo).setWidth 15 = lo :=
  (BitVec.setWidth_eq_extractLsb' (by decide : 15 ≤ 16)).trans BitVec.extractLsb'_append_eq_right

private theorem parityEncode_passes (y : Word) (lo : BitVec 15) :
    low16ParityFilter y (parityEncode y lo) = true := by
  unfold low16ParityFilter
  rw [parityEncode_low]
  simp only [parityEncode, BitVec.getLsbD_append, Nat.lt_irrefl, ite_false, Nat.sub_self,
    BitVec.getLsbD_ofBool, decide_true, Bool.true_and, beq_self_eq_true]

private theorem parityEncode_unique (y : Word) (x : BitVec 16) (h : low16ParityFilter y x = true) :
    parityEncode y (x.setWidth 15) = x := by
  have hb : x.getLsbD 15 = parityBit y (x.setWidth 15) := beq_iff_eq.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [parityEncode, BitVec.getLsbD_append]
  split
  · rename_i hlt
    simp only [BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and]
  · have he : i = 15 := by omega
    rw [he]
    simpa only [Nat.sub_self, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] using hb.symm

private theorem parity_filter_length (y : Word) :
    ((List.range 65536).filter fun n => low16ParityFilter y (BitVec.ofNat 16 n)).length = 32768 := by
  let encode := fun i : Fin (2 ^ 15) => (parityEncode y (BitVec.ofFin i)).toNat
  let keys := (List.finRange (2 ^ 15)).map encode
  have hn : keys.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h eq =>
    h (by simpa only [parityEncode_low, BitVec.toFin_ofFin] using
      congrArg (fun x : BitVec 16 => (x.setWidth 15).toFin) (BitVec.eq_of_toNat_eq eq))))
  have hperm : ((List.range 65536).filter fun n => low16ParityFilter y (BitVec.ofNat 16 n)).Perm keys := by
    refine (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range) hn).2 ?_
    intro n
    change n ∈ (List.range 65536).filter _ ↔ n ∈ (List.finRange (2 ^ 15)).map encode
    rw [List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨hl, hp⟩
      let x := BitVec.ofNat 16 n
      refine ⟨(x.setWidth 15).toFin, List.mem_finRange _, ?_⟩
      change (parityEncode y (x.setWidth 15)).toNat = n
      rw [parityEncode_unique y x hp]
      exact Nat.mod_eq_of_lt hl
    · rintro ⟨i, _, rfl⟩
      let x := parityEncode y (BitVec.ofFin i)
      change x.toNat < 65536 ∧ low16ParityFilter y (BitVec.ofNat 16 x.toNat) = true
      exact ⟨x.isLt, by simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
        parityEncode_passes y (BitVec.ofFin i)⟩
  exact hperm.length_eq.trans (by simp only [keys, List.length_map, List.length_finRange])

theorem q0_parity_filter_32768 (y : Word) :
    ((List.range 65536).filter fun n => low16ParityFilter y (BitVec.ofNat 16 n)).length = 32768 ∧
    (q0SolutionsOrdered y).length ≤ 32768 := by
  refine ⟨parity_filter_length y, ?_⟩
  rw [← parity_filter_length y]
  exact q0_carry_fiber_bound_of_pred y (low16ParityFilter y) (fun x h => low16Parity_required x y h)

/-- Check the carry mask inferred from x and y using one bit-parallel transition. -/
def carryPass (x y : Word) : Bool :=
  let c := smallSigma0 x ^^^ x ^^^ y
  c == ((choose y (x ||| c) (x &&& c)) <<< 1)

theorem q0_eq_iff_carry_pass (x y : Word) :
    sigma0Difference x = y ↔ carryPass x y = true := by
  simpa only [carryPass, beq_iff_eq] using Q0Carry.q0_bitparallel_iff x y

/-- Reconstruct the one candidate for a given setting of the first fifteen low bits. -/
def low15Candidate (y : Word) (n : Nat) : Word :=
  let lo := BitVec.ofNat 32 n
  reconstructQ0 (lo ||| lowParity15 lo y) y

/-- The full q0 fiber is empty exactly when every parity candidate fails the carry test. -/
theorem not_inImageQ0_iff_low15_carry_fails (y : Word) :
    ¬ InImageQ0 y ↔ ∀ n : Nat, n < 32768 → carryPass (low15Candidate y n) y = false := by
  have hempty : ¬ InImageQ0 y ↔ q0SolutionsParity y = [] := by
    constructor
    · intro hn
      by_cases he : q0SolutionsParity y = []
      · exact he
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ he
        exact False.elim (hn ⟨x, (mem_q0SolutionsParity x y).mp hx⟩)
    · rintro he ⟨x, hx⟩
      have h := (mem_q0SolutionsParity x y).mpr hx
      rw [he] at h
      exact List.not_mem_nil h
  rw [hempty, q0SolutionsParity, List.filterMap_eq_nil_iff]
  change (∀ n ∈ List.range 32768,
    (if sigma0Difference (low15Candidate y n) = y then some (low15Candidate y n) else none) = none) ↔ _
  simp only [List.mem_range, q0_eq_iff_carry_pass, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true]

/-- Reconstruct the candidate with a fixed low byte and a given second byte. -/
def lowByteCandidate (y : Word) (low : BitVec 8) (n : Nat) : Word :=
  reconstructQ0 ((BitVec.ofNat 32 n <<< 8) ||| low.setWidth 32) y

private theorem lowByteCandidate_low (y : Word) (low : BitVec 8) (n : Nat) :
    (lowByteCandidate y low n).setWidth 8 = low := by
  have h := congrArg (BitVec.setWidth 8)
    (reconstruct_low16 ((BitVec.ofNat 32 n <<< 8) ||| low.setWidth 32) y)
  simpa only [lowByteCandidate, BitVec.setWidth_setWidth (by decide : ¬(16 < 32 ∧ 16 < 8)),
    BitVec.setWidth_or, BitVec.setWidth_shiftLeft_of_le (by decide : 8 ≤ 32),
    BitVec.shiftLeft_eq_zero (Nat.le_refl 8), BitVec.zero_or,
    BitVec.setWidth_setWidth (by decide : ¬(32 < 8 ∧ 32 < 8)), BitVec.setWidth_eq] using h

/-- An empty low-byte fiber is certified by checking just the 256 second-byte choices. -/
theorem q0_lowByte_empty_iff_carry_fails (y : Word) (low : BitVec 8) :
    (q0SolutionsLowByteOrdered y low).isEmpty = true ↔
      ∀ n : Nat, n < 256 → carryPass (lowByteCandidate y low n) y = false := by
  rw [← q0SolutionsLowByte_eq_ordered, List.isEmpty_iff, q0SolutionsLowByte, List.filterMap_eq_nil_iff]
  change (∀ n ∈ List.range 256,
    (if sigma0Difference (lowByteCandidate y low n) = y ∧
      (lowByteCandidate y low n).setWidth 8 = low then some (lowByteCandidate y low n) else none) = none) ↔ _
  simp only [List.mem_range, lowByteCandidate_low, and_true, q0_eq_iff_carry_pass,
    ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true]

/-- Failure of every carry candidate at each translate of one value disproves a cover. -/
theorem not_cover_of_carry_fails (D : List Word) (y : Word)
    (h : ∀ d ∈ D, ∀ n : Nat, n < 32768 → carryPass (low15Candidate (y + d) n) (y + d) = false) :
    ¬ IsAdditiveCover D := by
  intro hc
  obtain ⟨d, hd, himage⟩ := hc y
  exact (not_inImageQ0_iff_low15_carry_fails (y + d)).mpr (h d hd) himage

theorem noncover_two_consecutive_iff :
    ¬ IsAdditiveCover [0, 1] ↔ ∃ y : Word, ¬ InImageQ0 y ∧ ¬ InImageQ0 (y + 1) := by
  have ht (y : Word) : (∃ d ∈ ([0, 1] : List Word), InImageQ0 (y + d)) ↔
      InImageQ0 y ∨ InImageQ0 (y + 1) := by
    have hz : y + (0 : Word) = y := BitVec.add_zero y
    constructor
    · rintro ⟨d, hd, h⟩
      rcases (show d = 0 ∨ d = 1 by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hd) with rfl | rfl
      · exact Or.inl (by simpa only [hz] using h)
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨0, by simp, by simpa only [hz] using h⟩
      · exact ⟨1, by simp, h⟩
  simp only [IsAdditiveCover, ht, Classical.not_forall, not_or]

end WordRecurrences.StepQ0Covering
