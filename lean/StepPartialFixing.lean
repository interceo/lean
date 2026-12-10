import Trajectory
import ReferenceSchedule
import Step64MeetSplit

namespace WordRecurrences.StepPartialFixing

open ReferenceSchedule (word word_seed word_step)

private theorem rotate_bit (x : Word) (r i : Nat) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight, decide_eq_true hi, Bool.true_and, ← Nat.add_mod_mod]
  split <;> congr 1 <;> omega

private theorem rotate_xor (x y : Word) (r : Nat) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotate_bit _ _ _ hi, BitVec.getLsbD_xor]

theorem bigSigma0_xor (x y : Word) : bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  simp only [bigSigma0, rotate_xor]
  ac_rfl

theorem bigSigma1_xor (x y : Word) : bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  simp only [bigSigma1, rotate_xor]
  ac_rfl

theorem smallSigma0_xor (x y : Word) :
    smallSigma0 (x ^^^ y) = smallSigma0 x ^^^ smallSigma0 y := by
  simp only [smallSigma0, rotate_xor, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem smallSigma1_xor (x y : Word) :
    smallSigma1 (x ^^^ y) = smallSigma1 x ^^^ smallSigma1 y := by
  simp only [smallSigma1, rotate_xor, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem bigSigma0_zero : bigSigma0 0 = 0 := rfl
theorem bigSigma1_zero : bigSigma1 0 = 0 := rfl
theorem smallSigma0_zero : smallSigma0 0 = 0 := rfl
theorem smallSigma1_zero : smallSigma1 0 = 0 := rfl

private theorem rotate_one_bit (b i r : Nat) (hb : b < 32) (hi : i < 32) (hr : r < 32) :
    ((1#32 <<< b).rotateRight r).getLsbD i = decide (i = (b + 32 - r) % 32) := by
  rw [rotate_bit _ r i hi, show (1#32 <<< b) = BitVec.twoPow 32 b from rfl,
    BitVec.getLsbD_twoPow, decide_eq_true hb, Bool.true_and]
  congr 1
  apply propext
  omega

private theorem shift_one_bit (b i r : Nat) (hb : b < 32) :
    ((1#32 <<< b) >>> r).getLsbD i = decide (r ≤ b ∧ i = b - r) := by
  rw [BitVec.getLsbD_ushiftRight, show (1#32 <<< b) = BitVec.twoPow 32 b from rfl,
    BitVec.getLsbD_twoPow, decide_eq_true hb, Bool.true_and]
  congr 1
  apply propext
  omega

/-- The two rotation positions and, when retained, the right-shift position. -/
theorem smallSigma0_shiftLeft_low (b i : Nat) (hb : b < 32) :
    (smallSigma0 (1#32 <<< b)).getLsbD i =
      decide (i = (b + 25) % 32 ∨ i = (b + 14) % 32 ∨ (3 ≤ b ∧ i = b - 3)) := by
  by_cases hi : i < 32
  · simp only [smallSigma0, BitVec.getLsbD_xor, rotate_one_bit b i 7 hb hi (by decide),
      rotate_one_bit b i 18 hb hi (by decide), shift_one_bit b i 3 hb]
    by_cases h7 : i = (b + 25) % 32 <;> by_cases h18 : i = (b + 14) % 32 <;>
      by_cases h3 : 3 ≤ b ∧ i = b - 3 <;> simp_all <;> omega
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp only [decide_eq_false (show ¬ (i = (b + 25) % 32 ∨ i = (b + 14) % 32 ∨
      (3 ≤ b ∧ i = b - 3)) by omega)]

theorem smallSigma1_shiftLeft_low (b i : Nat) (hb : b < 32) :
    (smallSigma1 (1#32 <<< b)).getLsbD i =
      decide (i = (b + 15) % 32 ∨ i = (b + 13) % 32 ∨ (10 ≤ b ∧ i = b - 10)) := by
  by_cases hi : i < 32
  · simp only [smallSigma1, BitVec.getLsbD_xor, rotate_one_bit b i 17 hb hi (by decide),
      rotate_one_bit b i 19 hb hi (by decide), shift_one_bit b i 10 hb]
    by_cases h17 : i = (b + 15) % 32 <;> by_cases h19 : i = (b + 13) % 32 <;>
      by_cases h10 : 10 ≤ b ∧ i = b - 10 <;> simp_all <;> omega
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp only [decide_eq_false (show ¬ (i = (b + 15) % 32 ∨ i = (b + 13) % 32 ∨
      (10 ≤ b ∧ i = b - 10)) by omega)]

theorem smallSigmas_shiftLeft_of_ge (b : Nat) (hb : 32 ≤ b) :
    smallSigma0 (1#32 <<< b) = 0 ∧ smallSigma1 (1#32 <<< b) = 0 := by
  rw [BitVec.shiftLeft_eq_zero hb]
  exact ⟨smallSigma0_zero, smallSigma1_zero⟩

private theorem word_set_seed_ne (seed : Vector Word 16) (j i : Nat) (x : Word)
    (hj : j < 16) (hi : i < 16) (hne : j ≠ i) :
    word (seed.set j x hj) i = word seed i := by
  rw [word_seed _ i hi, word_seed _ i hi, Vector.getElem_set_ne hj hi hne]

theorem schedule_set_before_linear_slot (seed : Vector Word 16) (j i : Nat) (x : Word)
    (hj : 9 ≤ j) (hj' : j ≤ 13) (hi : 16 ≤ i) (hbefore : i < j + 7) :
    word (seed.set j x (by omega)) i = word seed i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have ht (k : Nat) (hk : k < i) (hne : j ≠ k) :
        word (seed.set j x (by omega)) k = word seed k := by
      by_cases hs : k < 16
      · exact word_set_seed_ne seed j k x (by omega) hs hne
      · exact ih k hk (by omega) (by omega)
    rw [word_step _ i hi, word_step _ i hi,
      ht (i - 2) (by omega) (by omega), ht (i - 7) (by omega) (by omega),
      ht (i - 15) (by omega) (by omega), ht (i - 16) (by omega) (by omega)]

theorem schedule_add_at_linear_slot (seed : Vector Word 16) (j : Nat) (d : Word)
    (hj : 9 ≤ j) (hj' : j ≤ 13) :
    word (seed.set j (seed[j]'(by omega) + d) (by omega)) (j + 7) = word seed (j + 7) + d := by
  let x := seed[j]'(by omega) + d
  have h2 : word (seed.set j x (by omega)) (j + 7 - 2) = word seed (j + 7 - 2) := by
    by_cases h : j + 7 - 2 < 16
    · exact word_set_seed_ne seed j _ x (by omega) h (by omega)
    · exact schedule_set_before_linear_slot seed j _ x hj hj' (by omega) (by omega)
  change word (seed.set j x (by omega)) (j + 7) = _
  rw [word_step _ (j + 7) (by omega), word_step seed (j + 7) (by omega), h2,
    word_set_seed_ne seed j (j + 7 - 15) x (by omega) (by omega) (by omega),
    word_set_seed_ne seed j (j + 7 - 16) x (by omega) (by omega) (by omega),
    Nat.add_sub_cancel, word_seed _ j (by omega), word_seed _ j (by omega), Vector.getElem_set_self]
  dsimp only [x]
  ac_rfl

private theorem setWidth_shiftLeft_zero (d : Word) (s : Nat) : (d <<< s).setWidth s = 0#s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, hi]

theorem schedule_high_shift_preserves_low (seed : Vector Word 16) (j s i : Nat) (d : Word)
    (hj : 9 ≤ j) (hj' : j ≤ 13) (hi : 16 ≤ i) (hend : i ≤ j + 7) :
    (word (seed.set j (seed[j]'(by omega) + (d <<< s)) (by omega)) i).setWidth s =
      (word seed i).setWidth s := by
  by_cases h : i < j + 7
  · rw [schedule_set_before_linear_slot seed j i _ hj hj' hi h]
  · rw [show i = j + 7 by omega, schedule_add_at_linear_slot seed j _ hj hj']
    by_cases hs : s ≤ 32
    · rw [BitVec.setWidth_add _ _ hs, setWidth_shiftLeft_zero d s, BitVec.add_zero]
    · rw [BitVec.shiftLeft_eq_zero (by omega), BitVec.add_zero]

/-- The left-associated sum has disjoint inputs at each of its three additions. -/
def CarryFree4 (a b c d : Word) : Prop :=
  a &&& b = 0 ∧ (a ^^^ b) &&& c = 0 ∧ (a ^^^ b ^^^ c) &&& d = 0

private theorem xor_and (a b c : Word) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases c.getLsbD i <;> simp

theorem carryFree4_of_pairwise (a b c d : Word)
    (hab : a &&& b = 0) (hac : a &&& c = 0) (had : a &&& d = 0)
    (hbc : b &&& c = 0) (hbd : b &&& d = 0) (hcd : c &&& d = 0) : CarryFree4 a b c d := by
  simp [CarryFree4, xor_and, hab, hac, had, hbc, hbd, hcd]

private theorem add_eq_xor_of_disjoint (a b : Word) (h : a &&& b = 0) : a + b = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, BitVec.carry_of_and_eq_zero h, Bool.xor_false]

theorem add4_eq_xor (a b c d : Word) (h : CarryFree4 a b c d) :
    a + b + c + d = a ^^^ b ^^^ c ^^^ d := by
  rw [add_eq_xor_of_disjoint a b h.1, add_eq_xor_of_disjoint (a ^^^ b) c h.2.1,
    add_eq_xor_of_disjoint (a ^^^ b ^^^ c) d h.2.2]

theorem add4_xor_eq (a b c d da db dc dd : Word) (h : CarryFree4 a b c d)
    (hp : CarryFree4 (a ^^^ da) (b ^^^ db) (c ^^^ dc) (d ^^^ dd)) :
    (a + b + c + d) ^^^ (da ^^^ db ^^^ dc ^^^ dd) =
      (a ^^^ da) + (b ^^^ db) + (c ^^^ dc) + (d ^^^ dd) := by
  rw [add4_eq_xor a b c d h, add4_eq_xor _ _ _ _ hp]
  ac_rfl

def linStep (d2 d7 d15 d16 : Word) : Word :=
  smallSigma1 d2 ^^^ d7 ^^^ smallSigma0 d15 ^^^ d16

def carryFreeAt (seed : Vector Word 16) (i : Nat) : Prop :=
  CarryFree4 (smallSigma1 (word seed (i - 2))) (word seed (i - 7))
    (smallSigma0 (word seed (i - 15))) (word seed (i - 16))

theorem schedule_step_xor_of_disjoint (seed pert : Vector Word 16) (Δ : Nat → Word)
    (i : Nat) (hi : 16 ≤ i) (h : carryFreeAt seed i) (hp : carryFreeAt pert i)
    (h2 : word pert (i - 2) = word seed (i - 2) ^^^ Δ (i - 2))
    (h7 : word pert (i - 7) = word seed (i - 7) ^^^ Δ (i - 7))
    (h15 : word pert (i - 15) = word seed (i - 15) ^^^ Δ (i - 15))
    (h16 : word pert (i - 16) = word seed (i - 16) ^^^ Δ (i - 16)) :
    word pert i = word seed i ^^^ linStep (Δ (i - 2)) (Δ (i - 7)) (Δ (i - 15)) (Δ (i - 16)) := by
  unfold carryFreeAt at hp
  rw [h2, h7, h15, h16, smallSigma1_xor, smallSigma0_xor] at hp
  rw [word_step pert i hi, word_step seed i hi, h2, h7, h15, h16, smallSigma1_xor, smallSigma0_xor]
  exact (add4_xor_eq _ _ _ _ _ _ _ _ h hp).symm

def msbMask : Word := 0x80000000#32

theorem add_msb_eq_xor_msb (x : Word) : x + msbMask = x ^^^ msbMask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : msbMask.toNat % 2 ^ i = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show i ≤ 31 by omega))
  have hc : BitVec.carry i x msbMask false = false := by
    rw [BitVec.carry, hm]
    simp [Nat.mod_lt x.toNat (Nat.two_pow_pos i)]
  simp only [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hc, Bool.xor_false]

def flipMSB (seed : Vector Word 16) (j : Fin 16) : Vector Word 16 :=
  seed.set j.val (seed[j.val] ^^^ msbMask) j.isLt

private theorem cancel_two_msb (a b c d : Word) :
    a + (b + msbMask) + c + (d + msbMask) = a + b + c + d := by
  calc
    _ = a + b + c + d + (msbMask + msbMask) := by ac_rfl
    _ = _ := by rw [show msbMask + msbMask = 0#32 from rfl, BitVec.add_zero]

theorem schedule_msb_pair_cancel (seed : Vector Word 16) (j : Nat) (hj : j < 7) :
    word (flipMSB (flipMSB seed ⟨j, by omega⟩) ⟨j + 9, by omega⟩) (16 + j) =
      word seed (16 + j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [Nat.reduceAdd, word_step, word_seed, Nat.reduceSub,
      flipMSB, Vector.getElem_set_self, Vector.getElem_set_ne, ← add_msb_eq_xor_msb, cancel_two_msb]

theorem schedule_msb_slot13_word20 (seed : Vector Word 16) :
    word (flipMSB seed 13) 20 = word seed 20 ^^^ msbMask := by
  change word (seed.set 13 (seed[13] ^^^ msbMask)) 20 = _
  simp only [← add_msb_eq_xor_msb]
  exact schedule_add_at_linear_slot seed 13 msbMask (by decide) (by decide)

theorem schedule_msb_slot13_unchanged (seed : Vector Word 16) (i : Nat)
    (hi : (16 ≤ i ∧ i ≤ 19) ∨ i = 21 ∨ i = 23 ∨ i = 25) :
    word (flipMSB seed 13) i = word seed i := by
  have h : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 21 ∨ i = 23 ∨ i = 25 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [word_step, word_seed, Nat.reduceSub, flipMSB, Vector.getElem_set_ne]

theorem schedule_msb_slot13_word27 (seed : Vector Word 16) :
    word (flipMSB seed 13) 27 = word seed 27 ^^^ msbMask := by
  rw [word_step _ 27 (by decide), word_step seed 27 (by decide),
    schedule_msb_slot13_unchanged seed 25 (by decide), schedule_msb_slot13_word20]
  simp (disch := decide) only [Nat.reduceSub, word_seed _ 12 (by decide), word_seed _ 11 (by decide),
    flipMSB, Vector.getElem_set_ne, ← add_msb_eq_xor_msb]
  ac_rfl

def vecXor (left right : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i => left[i.val] ^^^ right[i.val]

def linWord (seed : Vector Word 16) (i : Nat) : Word :=
  if h : i < 16 then seed[i]
  else linStep (linWord seed (i - 2)) (linWord seed (i - 7))
    (linWord seed (i - 15)) (linWord seed (i - 16))
termination_by i
decreasing_by all_goals omega

private theorem linWord_seed (seed : Vector Word 16) (i : Nat) (hi : i < 16) :
    linWord seed i = seed[i] := by
  rw [linWord, dite_eq_left hi]

private theorem linWord_step (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i) :
    linWord seed i = linStep (linWord seed (i - 2)) (linWord seed (i - 7))
      (linWord seed (i - 15)) (linWord seed (i - 16)) := by
  rw [linWord, dite_eq_right (Nat.not_lt_of_ge hi)]

theorem linWord_xor (s1 s2 : Vector Word 16) (i : Nat) :
    linWord (vecXor s1 s2) i = linWord s1 i ^^^ linWord s2 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · simp only [linWord_seed _ i h, vecXor, Vector.getElem_ofFn]
    · have h16 : 16 ≤ i := by omega
      simp (disch := omega) only [linWord_step _ i h16, ih, linStep, smallSigma0_xor, smallSigma1_xor]
      ac_rfl

def linMidOfSeed (m : Nat) (seed : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i => linWord seed (m + i.val)

private def linBackStep (win : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i =>
    if i.val = 0 then linStep win[13] win[8] win[0] win[15] else win[i.val - 1]

def linSeedOfMid : Nat → Vector Word 16 → Vector Word 16
  | 0, win => win
  | m + 1, win => linSeedOfMid m (linBackStep win)

private theorem linStep_cancel (a b c d : Word) : linStep a b c (linStep a b c d) = d := by
  unfold linStep
  rw [← BitVec.xor_assoc (smallSigma1 a ^^^ b ^^^ smallSigma0 c), BitVec.xor_self, BitVec.zero_xor]

private theorem linWord_advance (seed : Vector Word 16) (m : Nat) :
    linWord seed (m + 16) = linStep (linWord seed (m + 14)) (linWord seed (m + 9))
      (linWord seed (m + 1)) (linWord seed m) := by
  rw [linWord_step _ (m + 16) (by omega), show m + 16 - 2 = m + 14 by omega,
    show m + 16 - 7 = m + 9 by omega, show m + 16 - 15 = m + 1 by omega, Nat.add_sub_cancel]

private theorem linBackStep_linMidOfSeed_succ (m : Nat) (seed : Vector Word 16) :
    linBackStep (linMidOfSeed (m + 1) seed) = linMidOfSeed m seed := by
  apply Vector.ext
  intro i hi
  by_cases h : i = 0
  · subst i
    simp only [linBackStep, linMidOfSeed, Vector.getElem_ofFn, ite_true, Nat.add_zero,
      Nat.add_assoc, Nat.reduceAdd, linWord_advance, linStep_cancel]
  · simp only [linBackStep, linMidOfSeed, Vector.getElem_ofFn, ite_eq_right h,
      show m + 1 + (i - 1) = m + i by omega]

private theorem linMidOfSeed_one_linBackStep (win : Vector Word 16) :
    linMidOfSeed 1 (linBackStep win) = win := by
  apply Vector.ext
  intro i hi
  by_cases h : i < 15
  · simp only [linMidOfSeed, Vector.getElem_ofFn, linWord_seed _ _ (show 1 + i < 16 by omega),
      linBackStep, ite_eq_right (show 1 + i ≠ 0 by omega), show 1 + i - 1 = i by omega]
  · have hlast : i = 15 := by omega
    subst i
    simp (disch := decide) only [linMidOfSeed, Vector.getElem_ofFn, Nat.reduceAdd, linWord_step,
      linWord_seed, Nat.reduceSub, linBackStep, ite_true, ite_false, reduceCtorEq, linStep_cancel]

theorem linSeedOfMid_midOfSeed (m : Nat) (seed : Vector Word 16) :
    linSeedOfMid m (linMidOfSeed m seed) = seed := by
  induction m with
  | zero =>
    apply Vector.ext
    intro i hi
    simp only [linSeedOfMid, linMidOfSeed, Vector.getElem_ofFn, Nat.zero_add, linWord_seed _ i hi]
  | succ m ih => rw [linSeedOfMid, linBackStep_linMidOfSeed_succ, ih]

private theorem linSeedOfMid_injective (m : Nat) : Function.Injective (linSeedOfMid m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    intro left right h
    have hback : linBackStep left = linBackStep right := ih h
    simpa only [linMidOfSeed_one_linBackStep] using congrArg (linMidOfSeed 1) hback

theorem linMidOfSeed_linSeedOfMid (m : Nat) (win : Vector Word 16) :
    linMidOfSeed m (linSeedOfMid m win) = win :=
  linSeedOfMid_injective m (linSeedOfMid_midOfSeed m (linSeedOfMid m win))

theorem word_eq_linWord_of_zero_carries (seed : Vector Word 16) (N i : Nat) (hi : i ≤ N)
    (h : ∀ j, 16 ≤ j → j ≤ N → carryFreeAt seed j) : word seed i = linWord seed i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hs : i < 16
    · rw [word_seed seed i hs, linWord_seed seed i hs]
    · have h16 : 16 ≤ i := by omega
      rw [word_step seed i h16, linWord_step seed i h16]
      rw [add4_eq_xor _ _ _ _ (h i h16 hi)]
      simp (disch := omega) only [linStep, ih]

end WordRecurrences.StepPartialFixing
