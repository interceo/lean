import Trajectory
import ReferenceRoundState
import ReferenceSchedule

namespace WordRecurrences.Step19TriangularFold

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)

/-! ## 1. Complement-Kill Majority and Selector Identities -/

theorem majority_comp_middle (c x : Word) : majority (~~~c) x c = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

theorem majority_comp_right (c x : Word) : majority c x (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

theorem majority_eq_left (c x : Word) : majority c c x = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

theorem choose_allOnes (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

theorem choose_second_allOnes (e g : Word) : choose e 0xffffffff#32 g = e ||| g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases g.getLsbD i <;> rfl

/-! ## 2. Abelian-Group Helpers on `Word` -/

private theorem bv_add_left_comm (a b c : Word) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem add_neg_cancel_left (x y : Word) : x + (-x + y) = y := by
  rw [← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]

private theorem selector_allOnes (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc
    x + ((0xffffffff#32 + t - x) - t)
        = (x + -x) + (t + -t) + 0xffffffff#32 := by
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem cancel_two_pairs (a b x : Word) :
    (a + -a) + (b + -b) + x = x := by
  rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem cancel_one_pair (a x : Word) :
    (a + -a) + x = x := by
  rw [BitVec.add_right_neg, BitVec.zero_add]

/-! ## 3. The Round-19 Triangular Slice (`TriFold19`) -/

/-- Configuration for the 3-stage complement-kill triangular Round-19 fold. -/
structure TriFold19 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  a1 : Word

private def historyWord (h : History) : Nat → Word
  | 0 => h.x0
  | 1 => h.x1
  | 2 => h.x2
  | 3 => h.x3
  | 4 => h.x4
  | 5 => h.x5
  | 6 => h.x6
  | 7 => h.x7
  | _ => 0#32

def TriFold19.a9 (p : TriFold19) : Word :=
  0xffffffff#32 + (bigSigma0 p.c + p.c) - (~~~p.c)

def TriFold19.a10 (p : TriFold19) : Word :=
  temp2 p.a9 p.c p.c

def TriFold19.a11 (p : TriFold19) : Word :=
  0xffffffff#32 + temp2 p.a10 p.a9 p.c - p.c

def TriFold19.a (p : TriFold19) (a2 a4 a6 : Word) : Nat → Word
  | 0 => (historyOf p.initial).x0
  | 1 => p.a1
  | 2 => a2
  | 3 => p.c
  | 4 => a4
  | 5 => ~~~p.c
  | 6 => a6
  | 7 => p.c
  | 8 => p.c
  | 9 => p.a9
  | 10 => p.a10
  | 11 => p.a11
  | 12 => (historyOf p.target).x7
  | 13 => (historyOf p.target).x6
  | 14 => (historyOf p.target).x5
  | 15 => (historyOf p.target).x4
  | 16 => (historyOf p.target).x3
  | 17 => (historyOf p.target).x2
  | 18 => (historyOf p.target).x1
  | 19 => (historyOf p.target).x0
  | _ => 0#32

/-- Chronological observation stream starting with the eight entries of `historyOf p.initial`. -/
def TriFold19.observations (p : TriFold19) (a2 a4 a6 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf p.initial) (7 - i)
  else p.a a2 a4 a6 (i - 7)

def TriFold19.historyAt (p : TriFold19) (a2 a4 a6 : Word) (i : Nat) : History :=
  let v := p.observations a2 a4 a6
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def TriFold19.e (p : TriFold19) (a2 a4 a6 : Word) (i : Nat) : Word :=
  (stateOf (p.historyAt a2 a4 a6 i)).e

def TriFold19.w (p : TriFold19) (a2 a4 a6 : Word) (i : Nat) : Word :=
  impliedWord (p.coeff i) (p.historyAt a2 a4 a6 i) (p.observations a2 a4 a6 (i + 8))

def TriFold19.seedBlock (p : TriFold19) (a2 a4 a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => p.w a2 a4 a6 i

def TriFold19.localRes (p : TriFold19) (a2 a4 a6 : Word) (i : Nat) : Word :=
  p.w a2 a4 a6 i -
    (smallSigma1 (p.w a2 a4 a6 (i - 2)) + p.w a2 a4 a6 (i - 7) +
      smallSigma0 (p.w a2 a4 a6 (i - 15)) + p.w a2 a4 a6 (i - 16))

private theorem historyAt_9 (p : TriFold19) (a2 a4 a6 : Word) :
    p.historyAt a2 a4 a6 9 = ⟨p.a9, p.c, p.c, a6, ~~~p.c, a4, p.c, a2⟩ := rfl

private theorem historyAt_10 (p : TriFold19) (a2 a4 a6 : Word) :
    p.historyAt a2 a4 a6 10 = ⟨p.a10, p.a9, p.c, p.c, a6, ~~~p.c, a4, p.c⟩ := rfl

private theorem historyAt_11 (p : TriFold19) (a2 a4 a6 : Word) :
    p.historyAt a2 a4 a6 11 = ⟨p.a11, p.a10, p.a9, p.c, p.c, a6, ~~~p.c, a4⟩ := rfl

private theorem obs_17 (p : TriFold19) (a2 a4 a6 : Word) :
    p.observations a2 a4 a6 (9 + 8) = p.a10 := rfl

private theorem obs_18 (p : TriFold19) (a2 a4 a6 : Word) :
    p.observations a2 a4 a6 (10 + 8) = p.a11 := rfl

private theorem obs_19 (p : TriFold19) (a2 a4 a6 : Word) :
    p.observations a2 a4 a6 (11 + 8) = (historyOf p.target).x7 := rfl

theorem e9_eq_allOnes (p : TriFold19) (a2 a4 a6 : Word) :
    p.e a2 a4 a6 9 = 0xffffffff#32 := by
  rw [TriFold19.e, historyAt_9]
  change (~~~p.c) + (p.a9 - temp2 p.c p.c a6) = 0xffffffff#32
  have ht : temp2 p.c p.c a6 = bigSigma0 p.c + p.c := by
    simp only [temp2, majority_eq_left]
  rw [ht, TriFold19.a9]
  exact selector_allOnes (~~~p.c) (bigSigma0 p.c + p.c)

theorem e10_eq_a6 (p : TriFold19) (a2 a4 a6 : Word) :
    p.e a2 a4 a6 10 = a6 := by
  rw [TriFold19.e, historyAt_10]
  change a6 + (p.a10 - temp2 p.a9 p.c p.c) = a6
  rw [TriFold19.a10, BitVec.sub_self, BitVec.add_zero]

theorem e11_eq_allOnes (p : TriFold19) (a2 a4 a6 : Word) :
    p.e a2 a4 a6 11 = 0xffffffff#32 := by
  rw [TriFold19.e, historyAt_11]
  change p.c + (p.a11 - temp2 p.a10 p.a9 p.c) = 0xffffffff#32
  rw [TriFold19.a11]
  exact selector_allOnes p.c (temp2 p.a10 p.a9 p.c)

private theorem state_eq_history (p : TriFold19) (a2 a4 a6 : Word) (i : Nat) :
    state (p.w a2 a4 a6) p.coeff p.initial i = stateOf (p.historyAt a2 a4 a6 i) := by
  induction i with
  | zero => exact (stateOf_historyOf p.initial).symm
  | succ i ih =>
    change step (p.coeff i) (p.w a2 a4 a6 i) (state (p.w a2 a4 a6) p.coeff p.initial i) = _
    rw [ih, TriFold19.w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem trajectory_hits_target (p : TriFold19) (a2 a4 a6 : Word) :
    state (p.w a2 a4 a6) p.coeff p.initial 19 = p.target := by
  rw [state_eq_history]
  exact stateOf_historyOf p.target

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) → state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private theorem expanded_word_eq (p : TriFold19) (a2 a4 a6 : Word)
    (hz : ∀ i, 16 ≤ i → i < 19 → p.localRes a2 a4 a6 i = 0#32)
    (i : Nat) (hi : i < 19) :
    word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [word_seed _ i h, TriFold19.seedBlock, Vector.getElem_ofFn]
    · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact ((sub_eq_zero_iff _ _).mp (hz i (by omega) hi)).symm

theorem all_localRes_zero_iff_state_scheduled (p : TriFold19) (a2 a4 a6 : Word) :
    (∀ i, 16 ≤ i → i < 19 → p.localRes a2 a4 a6 i = 0#32) ↔
      (∀ i, i < 19 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
        state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 19 = p.target := by
  constructor
  · intro hz
    refine ⟨expanded_word_eq p a2 a4 a6 hz, ?_⟩
    exact (state_eq_of_words_eq _ _ _ _ 19 (expanded_word_eq p a2 a4 a6 hz)).trans
      (trajectory_hits_target p a2 a4 a6)
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (p.seedBlock a2 a4 a6) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

/-! ## 4. Strict 3-Stage Triangularity Theorems -/

def TriFold19.b1 (p : TriFold19) : Word :=
  p.w 0 0 0 1

def TriFold19.b3 (p : TriFold19) (a2 : Word) : Word :=
  p.w a2 0 0 3

def TriFold19.rhs16 (p : TriFold19) : Word :=
  p.w 0 0 0 16 - (smallSigma1 (p.w 0 0 0 14) + p.w 0 0 0 9 + p.w 0 0 0 0 + p.b1)

def TriFold19.rhs18 (p : TriFold19) (a2 : Word) : Word :=
  p.w a2 0 0 18 - (smallSigma1 (p.w a2 0 0 16) + p.w a2 0 0 11 + p.w a2 0 0 2 + p.b3 a2)

def TriFold19.G10 (p : TriFold19) (a4 : Word) : Word :=
  a4 + p.c - bigSigma0 p.c

def stage3F (c a4 g10 x : Word) : Word :=
  bigSigma0 x + majority x (~~~c) a4 - bigSigma1 x - (x ||| (g10 - x))

def TriFold19.Y17 (p : TriFold19) (a2 a4 : Word) : Word :=
  p.localRes a2 a4 0 17 + stage3F p.c a4 (p.G10 a4) 0

private theorem w1_affine_a2 (p : TriFold19) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 1 = a2 + p.b1 := by
  change impliedWord (p.coeff 1) (p.historyAt 0 0 0 1) a2 =
    a2 + impliedWord (p.coeff 1) (p.historyAt 0 0 0 1) 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem w3_affine_a4 (p : TriFold19) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 3 = a4 + p.b3 a2 := by
  change impliedWord (p.coeff 3) (p.historyAt a2 0 0 3) a4 =
    a4 + impliedWord (p.coeff 3) (p.historyAt a2 0 0 3) 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem w9_formula (p : TriFold19) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 9 =
      p.a10 - temp2 p.a9 p.c p.c -
        ((a2 + p.c - bigSigma0 (~~~p.c) - bigSigma0 p.c) +
          (bigSigma1 0xffffffff#32 + p.coeff 9)) := by
  have he9 : (~~~p.c) + (p.a9 - temp2 p.c p.c a6) = 0xffffffff#32 := e9_eq_allOnes p a2 a4 a6
  have hm_mid : temp2 (~~~p.c) a4 p.c = bigSigma0 (~~~p.c) + a4 := by
    simp only [temp2, majority_comp_middle]
  have hm_right : temp2 p.c a6 (~~~p.c) = bigSigma0 p.c + a6 := by
    simp only [temp2, majority_comp_right]
  rw [TriFold19.w, historyAt_9, obs_17]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he9, choose_allOnes, hm_mid, hm_right]
  congr 1
  calc
    (a2 + (a6 - (bigSigma0 (~~~p.c) + a4))) +
        (bigSigma1 0xffffffff#32 + (a4 + (p.c - (bigSigma0 p.c + a6))) + p.coeff 9)
        = (a4 + -a4) + (a6 + -a6) +
            ((a2 + p.c - bigSigma0 (~~~p.c) - bigSigma0 p.c) +
              (bigSigma1 0xffffffff#32 + p.coeff 9)) := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    _ = _ := cancel_two_pairs a4 a6 _

theorem w9_affine_a2 (p : TriFold19) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 9 = p.w 0 0 0 9 - a2 := by
  rw [w9_formula p a2 a4 a6, w9_formula p 0 0 0]
  have hz : (0 : Word) = 0#32 := rfl
  simp only [hz, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
    BitVec.zero_add, BitVec.add_comm, bv_add_left_comm, BitVec.add_assoc]

theorem w9_indep_a4_a6 (p : TriFold19) (a2 a4 a6 a4' a6' : Word) :
    p.w a2 a4 a6 9 = p.w a2 a4' a6' 9 := by
  rw [w9_affine_a2 p a2 a4 a6, w9_affine_a2 p a2 a4' a6']

theorem e16_indep_a4_a6 (p : TriFold19) (a2 a4 a6 a4' a6' : Word) :
    p.localRes a2 a4 a6 16 = p.localRes a2 a4' a6' 16 := by
  unfold TriFold19.localRes
  rw [show (16 - 2 : Nat) = 14 by rfl, show (16 - 7 : Nat) = 9 by rfl,
    show (16 - 15 : Nat) = 1 by rfl, show (16 - 16 : Nat) = 0 by rfl,
    w9_indep_a4_a6 p a2 a4 a6 a4' a6']
  rfl

private theorem q0_rearrange (w16 s1w14 w9_0 w0 a2 b1 s0w1 : Word) :
    w16 - (s1w14 + (w9_0 - a2) + s0w1 + w0) = 0#32 ↔
      s0w1 - (a2 + b1) = w16 - (s1w14 + w9_0 + w0 + b1) := by
  rw [sub_eq_zero_iff]
  constructor
  · intro h
    calc
      s0w1 - (a2 + b1)
          = (s1w14 + -s1w14) + (w9_0 + -w9_0) + (w0 + -w0) + (s0w1 - (a2 + b1)) := by
            simp only [BitVec.add_right_neg, BitVec.zero_add]
      _ = (s1w14 + (w9_0 - a2) + s0w1 + w0) - (s1w14 + w9_0 + w0 + b1) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = w16 - (s1w14 + w9_0 + w0 + b1) := by rw [← h]
  · intro h
    calc
      w16 = (s1w14 + -s1w14) + (w9_0 + -w9_0) + (w0 + -w0) + (b1 + -b1) + w16 := by
            simp only [BitVec.add_right_neg, BitVec.zero_add]
      _ = (w16 - (s1w14 + w9_0 + w0 + b1)) + (s1w14 + w9_0 + w0 + b1) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = (s0w1 - (a2 + b1)) + (s1w14 + w9_0 + w0 + b1) := by rw [← h]
      _ = (b1 + -b1) + (s1w14 + (w9_0 - a2) + s0w1 + w0) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_comm,
              bv_add_left_comm, BitVec.add_assoc]
      _ = s1w14 + (w9_0 - a2) + s0w1 + w0 := cancel_one_pair b1 _

theorem e16_iff_q0_a2 (p : TriFold19) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 16 = 0#32 ↔ sigma0Difference (a2 + p.b1) = p.rhs16 := by
  have hw0 : p.w a2 a4 a6 0 = p.w 0 0 0 0 := rfl
  have hw14 : p.w a2 a4 a6 14 = p.w 0 0 0 14 := rfl
  have hw16 : p.w a2 a4 a6 16 = p.w 0 0 0 16 := rfl
  unfold TriFold19.localRes TriFold19.rhs16 sigma0Difference
  rw [show (16 - 2 : Nat) = 14 by rfl, show (16 - 7 : Nat) = 9 by rfl,
    show (16 - 15 : Nat) = 1 by rfl, show (16 - 16 : Nat) = 0 by rfl,
    hw0, hw14, hw16, w1_affine_a2, w9_affine_a2]
  exact q0_rearrange ..

private theorem w11_formula (p : TriFold19) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 11 =
      (historyOf p.target).x7 - temp2 p.a11 p.a10 p.a9 -
        ((a4 + p.c - bigSigma0 p.c) + (bigSigma1 0xffffffff#32 + p.coeff 11)) := by
  have he11 : p.c + (p.a11 - temp2 p.a10 p.a9 p.c) = 0xffffffff#32 := e11_eq_allOnes p a2 a4 a6
  have he10 : a6 + (p.a10 - temp2 p.a9 p.c p.c) = a6 := e10_eq_a6 p a2 a4 a6
  have hm_right : temp2 p.c a6 (~~~p.c) = bigSigma0 p.c + a6 := by
    simp only [temp2, majority_comp_right]
  rw [TriFold19.w, historyAt_11, obs_19]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he11, choose_allOnes, he10, hm_right]
  congr 1
  calc
    (a4 + (p.c - (bigSigma0 p.c + a6))) + (bigSigma1 0xffffffff#32 + a6 + p.coeff 11)
        = (a6 + -a6) + ((a4 + p.c - bigSigma0 p.c) + (bigSigma1 0xffffffff#32 + p.coeff 11)) := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    _ = _ := cancel_one_pair a6 _

theorem w11_affine_a4 (p : TriFold19) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 11 = p.w 0 0 0 11 - a4 := by
  rw [w11_formula p a2 a4 a6, w11_formula p 0 0 0]
  have hz : (0 : Word) = 0#32 := rfl
  simp only [hz, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
    BitVec.zero_add, BitVec.add_comm, bv_add_left_comm, BitVec.add_assoc]

theorem w11_indep_a6 (p : TriFold19) (a2 a4 a6 a6' : Word) :
    p.w a2 a4 a6 11 = p.w a2 a4 a6' 11 := by
  rw [w11_affine_a4 p a2 a4 a6, w11_affine_a4 p a2 a4 a6']

theorem e18_indep_a6 (p : TriFold19) (a2 a4 a6 a6' : Word) :
    p.localRes a2 a4 a6 18 = p.localRes a2 a4 a6' 18 := by
  unfold TriFold19.localRes
  rw [show (18 - 2 : Nat) = 16 by rfl, show (18 - 7 : Nat) = 11 by rfl,
    show (18 - 15 : Nat) = 3 by rfl, show (18 - 16 : Nat) = 2 by rfl,
    w11_indep_a6 p a2 a4 a6 a6']
  rfl

theorem e18_iff_q0_a4 (p : TriFold19) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 18 = 0#32 ↔ sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2 := by
  have hw2 : p.w a2 a4 a6 2 = p.w a2 0 0 2 := rfl
  have hw16 : p.w a2 a4 a6 16 = p.w a2 0 0 16 := rfl
  have hw18 : p.w a2 a4 a6 18 = p.w a2 0 0 18 := rfl
  have hw11 : p.w a2 a4 a6 11 = p.w a2 0 0 11 - a4 := by
    rw [w11_affine_a4 p a2 a4 a6, w11_affine_a4 p a2 0 0, show (0 : Word) = 0#32 from rfl,
      BitVec.sub_zero]
  unfold TriFold19.localRes TriFold19.rhs18 sigma0Difference
  rw [show (18 - 2 : Nat) = 16 by rfl, show (18 - 7 : Nat) = 11 by rfl,
    show (18 - 15 : Nat) = 3 by rfl, show (18 - 16 : Nat) = 2 by rfl,
    hw2, hw16, hw18, w3_affine_a4, hw11]
  exact q0_rearrange ..

private def TriFold19.w10Base (p : TriFold19) : Word :=
  p.a11 - temp2 p.a10 p.a9 p.c - (p.c + p.c) - p.coeff 10

private theorem w10_formula (p : TriFold19) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 10 = p.w10Base + stage3F p.c a4 (p.G10 a4) a6 := by
  have he10 : a6 + (p.a10 - temp2 p.a9 p.c p.c) = a6 := e10_eq_a6 p a2 a4 a6
  have he9 : (~~~p.c) + (p.a9 - temp2 p.c p.c a6) = 0xffffffff#32 := e9_eq_allOnes p a2 a4 a6
  have hg : a4 + (p.c - temp2 p.c a6 (~~~p.c)) = p.G10 a4 - a6 := by
    simp only [temp2, majority_comp_right, TriFold19.G10, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [TriFold19.w, historyAt_10, obs_18]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he10, he9, hg, choose_second_allOnes]
  simp only [TriFold19.w10Base, temp2, stage3F, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.neg_neg, BitVec.add_comm, bv_add_left_comm, BitVec.add_assoc]

private theorem e17_rearrange (w17 s1w15 b s0w2 w1 f f0 : Word) :
    w17 - (s1w15 + (b + f) + s0w2 + w1) =
      (w17 - (s1w15 + (b + f0) + s0w2 + w1) + f0) - f := by
  calc
    w17 - (s1w15 + (b + f) + s0w2 + w1)
        = (f0 + -f0) + (w17 - (s1w15 + (b + f) + s0w2 + w1)) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = (w17 - (s1w15 + (b + f0) + s0w2 + w1) + f0) - f := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_comm,
            bv_add_left_comm, BitVec.add_assoc]

theorem e17_eq_stage3 (p : TriFold19) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 17 = 0#32 ↔ stage3F p.c a4 (p.G10 a4) a6 = p.Y17 a2 a4 := by
  have hw1 : p.w a2 a4 a6 1 = p.w a2 a4 0 1 := rfl
  have hw2 : p.w a2 a4 a6 2 = p.w a2 a4 0 2 := rfl
  have hw15 : p.w a2 a4 a6 15 = p.w a2 a4 0 15 := rfl
  have hw17 : p.w a2 a4 a6 17 = p.w a2 a4 0 17 := rfl
  have hres : p.localRes a2 a4 a6 17 =
      p.Y17 a2 a4 - stage3F p.c a4 (p.G10 a4) a6 := by
    unfold TriFold19.Y17 TriFold19.localRes
    rw [show (17 - 2 : Nat) = 15 by rfl, show (17 - 7 : Nat) = 10 by rfl,
      show (17 - 15 : Nat) = 2 by rfl, show (17 - 16 : Nat) = 1 by rfl,
      hw1, hw2, hw15, hw17, w10_formula p a2 a4 a6, w10_formula p a2 a4 0]
    exact e17_rearrange ..
  rw [hres, sub_eq_zero_iff, eq_comm]

/-! ## 5. Exact 23-Bit Non-Contiguous LSB→MSB Bit-Peel Uniqueness for Stage 3 -/

private theorem stage3F_eq_iff_add (c a4 g10 y x : Word) :
    stage3F c a4 g10 x = y ↔
      bigSigma0 x + majority x (~~~c) a4 = (y + (x ||| (g10 - x))) + bigSigma1 x := by
  unfold stage3F
  constructor
  · intro h
    rw [← h]
    calc
      bigSigma0 x + majority x (~~~c) a4
          = (bigSigma1 x + -bigSigma1 x) + ((x ||| (g10 - x)) + -(x ||| (g10 - x))) +
              (bigSigma0 x + majority x (~~~c) a4) := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      _ = _ := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
  · intro h
    calc
      bigSigma0 x + majority x (~~~c) a4 - bigSigma1 x - (x ||| (g10 - x))
          = ((y + (x ||| (g10 - x))) + bigSigma1 x) - bigSigma1 x - (x ||| (g10 - x)) := by
            rw [h]
      _ = (bigSigma1 x + -bigSigma1 x) + ((x ||| (g10 - x)) + -(x ||| (g10 - x))) + y := by
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
      _ = y := cancel_two_pairs _ _ _

private theorem setWidth_eq_of_getLsbD {k : Nat} (_hk : k ≤ 32) {x x' : Word}
    (h : ∀ j, j < k → x.getLsbD j = x'.getLsbD j) :
    x.setWidth k = x'.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  exact h j hj

private theorem getLsbD_eq_of_setWidth {k : Nat} {x x' : Word}
    (h : x.setWidth k = x'.setWidth k) {j : Nat} (hj : j < k) :
    x.getLsbD j = x'.getLsbD j := by
  have := congrArg (fun w : BitVec k => w.getLsbD j) h
  simpa only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and] using this

private theorem setWidth_sub_eq {k : Nat} (hk : k ≤ 32) (a b : Word) :
    (a - b).setWidth k = a.setWidth k - b.setWidth k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
  have hmod : ∀ n, (n % 2 ^ 32) % 2 ^ k = n % 2 ^ k := by
    intro n
    rw [hpow, Nat.mod_mul_right_mod]
  rw [hmod]
  have h1 : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ k =
      ((2 ^ 32 - b.toNat) % 2 ^ k + a.toNat % 2 ^ k) % 2 ^ k := Nat.add_mod _ _ _
  have h2 : (2 ^ k - b.toNat % 2 ^ k + a.toNat % 2 ^ k) % 2 ^ k =
      ((2 ^ k - b.toNat % 2 ^ k) % 2 ^ k + a.toNat % 2 ^ k) % 2 ^ k := by
    rw [Nat.add_mod, Nat.mod_mod]
  rw [h1, h2]
  congr 1
  congr 1
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hbk : b.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hdiv : b.toNat = 2 ^ k * (b.toNat / 2 ^ k) + b.toNat % 2 ^ k := (Nat.div_add_mod _ _).symm
  have hq : b.toNat / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← hpow]
    exact hb
  have hsub : 2 ^ 32 - b.toNat = 2 ^ k * (2 ^ (32 - k) - 1 - b.toNat / 2 ^ k) + (2 ^ k - b.toNat % 2 ^ k) := by
    have hmul : 2 ^ k * (2 ^ (32 - k) - 1 - b.toNat / 2 ^ k) + 2 ^ k * (b.toNat / 2 ^ k) + 2 ^ k = 2 ^ 32 := by
      have h1' : 2 ^ (32 - k) - 1 - b.toNat / 2 ^ k + b.toNat / 2 ^ k + 1 = 2 ^ (32 - k) := by omega
      calc
        2 ^ k * (2 ^ (32 - k) - 1 - b.toNat / 2 ^ k) + 2 ^ k * (b.toNat / 2 ^ k) + 2 ^ k
            = 2 ^ k * (2 ^ (32 - k) - 1 - b.toNat / 2 ^ k + b.toNat / 2 ^ k) + 2 ^ k * 1 := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = 2 ^ k * (2 ^ (32 - k) - 1 - b.toNat / 2 ^ k + b.toNat / 2 ^ k + 1) := by
              rw [← Nat.mul_add]
        _ = 2 ^ k * 2 ^ (32 - k) := by rw [h1']
        _ = 2 ^ 32 := hpow.symm
    omega
  rw [hsub, Nat.mul_add_mod]

private theorem getLsbD_rotateRight_mod (x : Word) (r j : Nat) (hr : r < 32) (hj : j < 32) :
    (x.rotateRight r).getLsbD j = x.getLsbD ((j + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hj, decide_true, Bool.true_and, Nat.mod_eq_of_lt hr]
  split
  · congr 1; omega
  · congr 1; omega

private theorem getLsbD_bigSigma0 (x : Word) (j : Nat) (hj : j < 32) :
    (bigSigma0 x).getLsbD j =
      ((x.getLsbD ((j + 2) % 32) ^^ x.getLsbD ((j + 13) % 32)) ^^ x.getLsbD ((j + 22) % 32)) := by
  simp only [bigSigma0, BitVec.getLsbD_xor,
    getLsbD_rotateRight_mod x 2 j (by decide) hj,
    getLsbD_rotateRight_mod x 13 j (by decide) hj,
    getLsbD_rotateRight_mod x 22 j (by decide) hj]

private theorem getLsbD_bigSigma1 (x : Word) (j : Nat) (hj : j < 32) :
    (bigSigma1 x).getLsbD j =
      ((x.getLsbD ((j + 6) % 32) ^^ x.getLsbD ((j + 11) % 32)) ^^ x.getLsbD ((j + 25) % 32)) := by
  simp only [bigSigma1, BitVec.getLsbD_xor,
    getLsbD_rotateRight_mod x 6 j (by decide) hj,
    getLsbD_rotateRight_mod x 11 j (by decide) hj,
    getLsbD_rotateRight_mod x 25 j (by decide) hj]

private theorem xor_right_cancel {a b c d : Bool} (ha : a = c) (h : (a ^^ b) = (c ^^ d)) : b = d := by
  rw [ha] at h
  cases c <;> cases b <;> cases d <;> simp_all

private theorem xor_mid_cancel {a b c a' b' c' : Bool}
    (ha : a = a') (hc : c = c') (h : ((a ^^ b) ^^ c) = ((a' ^^ b') ^^ c')) : b = b' := by
  rw [ha, hc] at h
  cases a' <;> cases b <;> cases b' <;> cases c' <;> simp_all

/-- Exact 23-bit non-contiguous LSB→MSB bit-peel uniqueness for Stage 3:
    bits `0..19` and `22..24` uniquely determine `25..31` (from bit-equations `0..6`)
    and then `20` and `21` (from bit-equations `7..8`). -/
theorem stage3_peel_deduces_high_bits (c a4 g10 y x x' : Word)
    (hx : stage3F c a4 g10 x = y)
    (hx' : stage3F c a4 g10 x' = y)
    (hagree : ∀ i, i < 20 ∨ (22 ≤ i ∧ i ≤ 24) → x.getLsbD i = x'.getLsbD i) :
    x = x' := by
  have heq : bigSigma0 x + majority x (~~~c) a4 = (y + (x ||| (g10 - x))) + bigSigma1 x :=
    (stage3F_eq_iff_add c a4 g10 y x).mp hx
  have heq' : bigSigma0 x' + majority x' (~~~c) a4 = (y + (x' ||| (g10 - x'))) + bigSigma1 x' :=
    (stage3F_eq_iff_add c a4 g10 y x').mp hx'
  have hm_eq (k : Nat) (hk : k ≤ 20) :
      (majority x (~~~c) a4).setWidth k = (majority x' (~~~c) a4).setWidth k := by
    apply setWidth_eq_of_getLsbD (by omega)
    intro j hj
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hagree j (Or.inl (by omega))]
  have hyu_eq (k : Nat) (hk : k ≤ 20) :
      (y + (x ||| (g10 - x))).setWidth k = (y + (x' ||| (g10 - x'))).setWidth k := by
    have hxk : x.setWidth k = x'.setWidth k :=
      setWidth_eq_of_getLsbD (by omega) (fun j hj => hagree j (Or.inl (by omega)))
    simp only [BitVec.setWidth_add _ _ (by omega : k ≤ 32), BitVec.setWidth_or,
      setWidth_sub_eq (by omega : k ≤ 32), hxk]
  -- Phase 1 (i = 0..6): strong induction deduces x[i + 25] = x'[i + 25] from bigSigma1[i].
  have hhi25 : ∀ i, i < 7 → x.getLsbD (i + 25) = x'.getLsbD (i + 25) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hs0 : (bigSigma0 x).setWidth (i + 1) = (bigSigma0 x').setWidth (i + 1) := by
        apply setWidth_eq_of_getLsbD (by omega)
        intro j hj
        rw [getLsbD_bigSigma0 x j (by omega), getLsbD_bigSigma0 x' j (by omega)]
        have h1 : x.getLsbD ((j + 2) % 32) = x'.getLsbD ((j + 2) % 32) :=
          hagree _ (Or.inl (by omega))
        have h2 : x.getLsbD ((j + 13) % 32) = x'.getLsbD ((j + 13) % 32) :=
          hagree _ (Or.inl (by omega))
        have h3 : x.getLsbD ((j + 22) % 32) = x'.getLsbD ((j + 22) % 32) := by
          rw [Nat.mod_eq_of_lt (by omega)]
          by_cases h24 : j + 22 ≤ 24
          · exact hagree _ (Or.inr ⟨by omega, h24⟩)
          · have heqidx : j + 22 = (j - 3) + 25 := by omega
            rw [heqidx]
            exact ih (j - 3) (by omega) (by omega)
        rw [h1, h2, h3]
      have hsw : (bigSigma0 x).setWidth (i + 1) + (majority x (~~~c) a4).setWidth (i + 1) =
          (y + (x ||| (g10 - x))).setWidth (i + 1) + (bigSigma1 x).setWidth (i + 1) := by
        simpa only [← BitVec.setWidth_add _ _ (by omega : i + 1 ≤ 32)] using
          congrArg (BitVec.setWidth (i + 1)) heq
      have hsw' : (bigSigma0 x').setWidth (i + 1) + (majority x' (~~~c) a4).setWidth (i + 1) =
          (y + (x' ||| (g10 - x'))).setWidth (i + 1) + (bigSigma1 x').setWidth (i + 1) := by
        simpa only [← BitVec.setWidth_add _ _ (by omega : i + 1 ≤ 32)] using
          congrArg (BitVec.setWidth (i + 1)) heq'
      have hmid : (y + (x ||| (g10 - x))).setWidth (i + 1) + (bigSigma1 x).setWidth (i + 1) =
          (y + (x ||| (g10 - x))).setWidth (i + 1) + (bigSigma1 x').setWidth (i + 1) := by
        calc
          _ = (bigSigma0 x).setWidth (i + 1) + (majority x (~~~c) a4).setWidth (i + 1) := hsw.symm
          _ = (bigSigma0 x').setWidth (i + 1) + (majority x' (~~~c) a4).setWidth (i + 1) := by
            rw [hs0, hm_eq (i + 1) (by omega)]
          _ = (y + (x' ||| (g10 - x'))).setWidth (i + 1) + (bigSigma1 x').setWidth (i + 1) := hsw'
          _ = _ := by rw [hyu_eq (i + 1) (by omega)]
      have hs1 := (BitVec.add_right_inj _).mp hmid
      have hbit := getLsbD_eq_of_setWidth hs1 (Nat.lt_succ_self i)
      rw [getLsbD_bigSigma1 x i (by omega), getLsbD_bigSigma1 x' i (by omega),
        Nat.mod_eq_of_lt (show i + 6 < 32 by omega),
        Nat.mod_eq_of_lt (show i + 11 < 32 by omega),
        Nat.mod_eq_of_lt (show i + 25 < 32 by omega)] at hbit
      have ha : (x.getLsbD (i + 6) ^^ x.getLsbD (i + 11)) =
          (x'.getLsbD (i + 6) ^^ x'.getLsbD (i + 11)) := by
        rw [hagree (i + 6) (Or.inl (by omega)), hagree (i + 11) (Or.inl (by omega))]
      exact xor_right_cancel ha hbit
  -- Helper: agreement on all bits except 20 and 21.
  have hnot2021 : ∀ t, t < 32 → t ≠ 20 → t ≠ 21 → x.getLsbD t = x'.getLsbD t := by
    intro t ht h20 h21
    by_cases hlt20 : t < 20
    · exact hagree t (Or.inl hlt20)
    · by_cases hle24 : t ≤ 24
      · exact hagree t (Or.inr ⟨by omega, hle24⟩)
      · have heqidx : t = (t - 25) + 25 := by omega
        rw [heqidx]
        exact hhi25 (t - 25) (by omega)
  -- Phase 2 (i = 7): deduce x[20] = x'[20] from bigSigma0[7].
  have h20 : x.getLsbD 20 = x'.getLsbD 20 := by
    have hs1 : (bigSigma1 x).setWidth 8 = (bigSigma1 x').setWidth 8 := by
      apply setWidth_eq_of_getLsbD (by decide)
      intro j hj
      rw [getLsbD_bigSigma1 x j (by omega), getLsbD_bigSigma1 x' j (by omega)]
      rw [hnot2021 _ (Nat.mod_lt _ (by decide)) (by omega) (by omega),
        hnot2021 _ (Nat.mod_lt _ (by decide)) (by omega) (by omega),
        hnot2021 _ (Nat.mod_lt _ (by decide)) (by omega) (by omega)]
    have hsw : (bigSigma0 x).setWidth 8 + (majority x (~~~c) a4).setWidth 8 =
        (y + (x ||| (g10 - x))).setWidth 8 + (bigSigma1 x).setWidth 8 := by
      simpa only [← BitVec.setWidth_add _ _ (by decide : 8 ≤ 32)] using congrArg (BitVec.setWidth 8) heq
    have hsw' : (bigSigma0 x').setWidth 8 + (majority x' (~~~c) a4).setWidth 8 =
        (y + (x' ||| (g10 - x'))).setWidth 8 + (bigSigma1 x').setWidth 8 := by
      simpa only [← BitVec.setWidth_add _ _ (by decide : 8 ≤ 32)] using congrArg (BitVec.setWidth 8) heq'
    have hmid : (bigSigma0 x).setWidth 8 + (majority x (~~~c) a4).setWidth 8 =
        (bigSigma0 x').setWidth 8 + (majority x (~~~c) a4).setWidth 8 := by
      calc
        _ = (y + (x ||| (g10 - x))).setWidth 8 + (bigSigma1 x).setWidth 8 := hsw
        _ = (y + (x' ||| (g10 - x'))).setWidth 8 + (bigSigma1 x').setWidth 8 := by
          rw [hyu_eq 8 (by decide), hs1]
        _ = (bigSigma0 x').setWidth 8 + (majority x' (~~~c) a4).setWidth 8 := hsw'.symm
        _ = _ := by rw [hm_eq 8 (by decide)]
    have hs0 := (BitVec.add_left_inj _).mp hmid
    have hbit := getLsbD_eq_of_setWidth hs0 (show 7 < 8 by decide)
    rw [getLsbD_bigSigma0 x 7 (by decide), getLsbD_bigSigma0 x' 7 (by decide)] at hbit
    exact xor_mid_cancel (hnot2021 9 (by decide) (by decide) (by decide))
      (hnot2021 29 (by decide) (by decide) (by decide)) hbit
  -- Phase 3 (i = 8): deduce x[21] = x'[21] from bigSigma0[8].
  have h21 : x.getLsbD 21 = x'.getLsbD 21 := by
    have hs1 : (bigSigma1 x).setWidth 9 = (bigSigma1 x').setWidth 9 := by
      apply setWidth_eq_of_getLsbD (by decide)
      intro j hj
      rw [getLsbD_bigSigma1 x j (by omega), getLsbD_bigSigma1 x' j (by omega)]
      rw [hnot2021 _ (Nat.mod_lt _ (by decide)) (by omega) (by omega),
        hnot2021 _ (Nat.mod_lt _ (by decide)) (by omega) (by omega),
        hnot2021 _ (Nat.mod_lt _ (by decide)) (by omega) (by omega)]
    have hsw : (bigSigma0 x).setWidth 9 + (majority x (~~~c) a4).setWidth 9 =
        (y + (x ||| (g10 - x))).setWidth 9 + (bigSigma1 x).setWidth 9 := by
      simpa only [← BitVec.setWidth_add _ _ (by decide : 9 ≤ 32)] using congrArg (BitVec.setWidth 9) heq
    have hsw' : (bigSigma0 x').setWidth 9 + (majority x' (~~~c) a4).setWidth 9 =
        (y + (x' ||| (g10 - x'))).setWidth 9 + (bigSigma1 x').setWidth 9 := by
      simpa only [← BitVec.setWidth_add _ _ (by decide : 9 ≤ 32)] using congrArg (BitVec.setWidth 9) heq'
    have hmid : (bigSigma0 x).setWidth 9 + (majority x (~~~c) a4).setWidth 9 =
        (bigSigma0 x').setWidth 9 + (majority x (~~~c) a4).setWidth 9 := by
      calc
        _ = (y + (x ||| (g10 - x))).setWidth 9 + (bigSigma1 x).setWidth 9 := hsw
        _ = (y + (x' ||| (g10 - x'))).setWidth 9 + (bigSigma1 x').setWidth 9 := by
          rw [hyu_eq 9 (by decide), hs1]
        _ = (bigSigma0 x').setWidth 9 + (majority x' (~~~c) a4).setWidth 9 := hsw'.symm
        _ = _ := by rw [hm_eq 9 (by decide)]
    have hs0 := (BitVec.add_left_inj _).mp hmid
    have hbit := getLsbD_eq_of_setWidth hs0 (show 8 < 9 by decide)
    rw [getLsbD_bigSigma0 x 8 (by decide), getLsbD_bigSigma0 x' 8 (by decide)] at hbit
    exact xor_mid_cancel (hnot2021 10 (by decide) (by decide) (by decide))
      (hnot2021 30 (by decide) (by decide) (by decide)) hbit
  -- Combine all 32 bits.
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hi20 : i = 20
  · subst hi20; exact h20
  · by_cases hi21 : i = 21
    · subst hi21; exact h21
    · exact hnot2021 i hi hi20 hi21

/-! ## 6. Complete 3-Stage Round-19 Triangular Equivalence -/

theorem triangular_three_stage_iff_target (p : TriFold19) (a2 a4 a6 : Word) :
    (sigma0Difference (a2 + p.b1) = p.rhs16 ∧
      sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2 ∧
      stage3F p.c a4 (p.G10 a4) a6 = p.Y17 a2 a4) ↔
      (∀ i, i < 19 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
        state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 19 = p.target := by
  rw [← all_localRes_zero_iff_state_scheduled p a2 a4 a6,
    ← e16_iff_q0_a2 p a2 a4 a6, ← e18_iff_q0_a4 p a2 a4 a6, ← e17_eq_stage3 p a2 a4 a6]
  constructor
  · rintro ⟨h16, h18, h17⟩ i hi16 hi19
    rcases (show i = 16 ∨ i = 17 ∨ i = 18 by omega) with rfl | rfl | rfl
    · exact h16
    · exact h17
    · exact h18
  · intro h
    exact ⟨h 16 (by decide) (by decide), h 18 (by decide) (by decide), h 17 (by decide) (by decide)⟩

end WordRecurrences.Step19TriangularFold
