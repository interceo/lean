import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step19FiberAlgebra
import Step21FullSeparable

namespace WordRecurrences.Step20CompKillFold

private def historyWord (h : History) : Nat → Word
  | 0 => h.x0
  | 1 => h.x1
  | 2 => h.x2
  | 3 => h.x3
  | 4 => h.x4
  | 5 => h.x5
  | 6 => h.x6
  | 7 => h.x7
  | _ => 0

private theorem choose_allOnes (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_second_allOnes (x z : Word) : choose x 0xffffffff#32 z = x ||| z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((x &&& BitVec.allOnes 32) ^^^ (~~~x &&& z)).getLsbD i = (x ||| z).getLsbD i
  simp only [BitVec.and_allOnes, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority_repeat_left (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_comp_outer_left (c y : Word) : majority (~~~c) y c = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_right (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem temp2_repeat_left (x y : Word) : temp2 x x y = bigSigma0 x + x := by
  simp only [temp2, majority_repeat_left]

private theorem temp2_comp_outer_left (c y : Word) : temp2 (~~~c) y c = bigSigma0 (~~~c) + y := by
  simp only [temp2, majority_comp_outer_left]

private theorem temp2_comp_outer_right (c y : Word) : temp2 c y (~~~c) = bigSigma0 c + y := by
  simp only [temp2, majority_comp_outer_right]

private theorem selector_allOnes_cancel (x y : Word) :
    x + ((0xffffffff#32 + y - x) - y) = 0xffffffff#32 := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    x + (0xffffffff#32 + y + -x + -y) = 0xffffffff#32 + (x + -x) + (y + -y) := by ac_rfl
    _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  constructor
  · intro h
    simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h
  · intro h
    rw [h, BitVec.sub_self]

/-- Unconditional 2-word coupled offset-`(-1, 7)` kill law inside `impliedWord`. -/
theorem impliedWord_coupled_m1_7_invariant (k : Word) (h : History) (nxt x : Word) :
    impliedWord k { h with x7 := h.x7 + x } (nxt + x) = impliedWord k h nxt := by
  have cancel (A B C x : Word) :
      A + x + -B + (-(C + x)) = A + -B + -C := by
    simp only [BitVec.neg_add, BitVec.sub_eq_add_neg]
    calc
      A + x + -B + (-C + -x) = (x + -x) + (A + -B + -C) := by ac_rfl
      _ = A + -B + -C := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  simp only [impliedWord, temp1Base, stateOf, BitVec.sub_eq_add_neg]
  have hre : h.x7 + x + (h.x3 + -temp2 h.x4 h.x5 h.x6) +
      (bigSigma1 (h.x4 + (h.x0 + -temp2 h.x1 h.x2 h.x3)) +
        choose (h.x4 + (h.x0 + -temp2 h.x1 h.x2 h.x3))
          (h.x5 + (h.x1 + -temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 + -temp2 h.x3 h.x4 h.x5)) + k) =
      (h.x7 + (h.x3 + -temp2 h.x4 h.x5 h.x6) +
        (bigSigma1 (h.x4 + (h.x0 + -temp2 h.x1 h.x2 h.x3)) +
          choose (h.x4 + (h.x0 + -temp2 h.x1 h.x2 h.x3))
            (h.x5 + (h.x1 + -temp2 h.x2 h.x3 h.x4))
            (h.x6 + (h.x2 + -temp2 h.x3 h.x4 h.x5)) + k)) + x := by ac_rfl
  rw [hre]
  exact cancel ..

/-! ### Shared complement-kill bridge words (`a9..a12`) and Stage-3 1D map -/

def a9Of (c : Word) : Word :=
  0xffffffff#32 + (bigSigma0 c + c) - (~~~c)

def a10Of (c : Word) : Word :=
  temp2 (a9Of c) c c

def a11Of (c : Word) : Word :=
  0xffffffff#32 + temp2 (a10Of c) (a9Of c) c - c

def a12Of (c : Word) : Word :=
  0xffffffff#32 + temp2 (a11Of c) (a10Of c) (a9Of c) - c

def stage3F (c a4 G10 a6 : Word) : Word :=
  bigSigma0 a6 + majority a6 (~~~c) a4 - bigSigma1 a6 - (a6 ||| (G10 - a6))

def G10Of (c a4 : Word) : Word :=
  a4 + c - bigSigma0 c

/-! ### Common algebraic cancellation lemmas for `w9`, `w10`, `w11`, `w12` -/

private theorem e9_cancel (c a6 : Word) :
    ~~~c + (a9Of c - temp2 c c a6) = 0xffffffff#32 := by
  rw [temp2_repeat_left]
  exact selector_allOnes_cancel (~~~c) (bigSigma0 c + c)

private theorem e10_cancel (c a6 : Word) :
    a6 + (a10Of c - temp2 (a9Of c) c c) = a6 := by
  simp only [a10Of, BitVec.sub_self, BitVec.add_zero]

private theorem e11_cancel (c : Word) :
    c + (a11Of c - temp2 (a10Of c) (a9Of c) c) = 0xffffffff#32 :=
  selector_allOnes_cancel c (temp2 (a10Of c) (a9Of c) c)

private theorem e12_cancel (c : Word) :
    c + (a12Of c - temp2 (a11Of c) (a10Of c) (a9Of c)) = 0xffffffff#32 :=
  selector_allOnes_cancel c (temp2 (a11Of c) (a10Of c) (a9Of c))

private theorem w9_affine_a2_core (k c a2 a4 a6 : Word) :
    impliedWord k ⟨a9Of c, c, c, a6, ~~~c, a4, c, a2⟩ (a10Of c) =
      impliedWord k ⟨a9Of c, c, c, 0, ~~~c, 0, c, 0⟩ (a10Of c) - a2 := by
  have he9 : ~~~c + (a9Of c - temp2 c c a6) = 0xffffffff#32 := e9_cancel c a6
  have he9_0 : ~~~c + (a9Of c - temp2 c c 0) = 0xffffffff#32 := e9_cancel c 0
  have cancel (T A B C D K a2 a4 a6 : Word) :
      T - (a2 + (a6 - (A + a4)) + (B + (a4 + (C - (D + a6))) + K)) =
        T - (0 + (0 - (A + 0)) + (B + (0 + (C - (D + 0))) + K)) - a2 := by
    have hz : (0 : Word) = 0#32 := rfl
    simp only [hz, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
      BitVec.zero_add, BitVec.add_zero]
    calc
      T + (-a2 + (-a6 + (A + a4)) + (-B + (-a4 + (-C + (D + a6))) + -K))
        = (a6 + -a6) + (a4 + -a4) + (T + (A + (-B + (-C + D) + -K)) + -a2) := by ac_rfl
      _ = _ := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he9, he9_0, choose_allOnes, choose_allOnes,
    temp2_comp_outer_left, temp2_comp_outer_left,
    temp2_comp_outer_right, temp2_comp_outer_right]
  exact cancel (a10Of c - temp2 (a9Of c) c c) (bigSigma0 (~~~c))
    (bigSigma1 0xffffffff#32) c (bigSigma0 c) k a2 a4 a6

private theorem w11_affine_a4_core (k c a4 a6 : Word) :
    impliedWord k ⟨a11Of c, a10Of c, a9Of c, c, c, a6, ~~~c, a4⟩ (a12Of c) =
      impliedWord k ⟨a11Of c, a10Of c, a9Of c, c, c, 0, ~~~c, 0⟩ (a12Of c) - a4 := by
  have he11 : c + (a11Of c - temp2 (a10Of c) (a9Of c) c) = 0xffffffff#32 := e11_cancel c
  have he10 : a6 + (a10Of c - temp2 (a9Of c) c c) = a6 := e10_cancel c a6
  have he10_0 : 0 + (a10Of c - temp2 (a9Of c) c c) = 0 := e10_cancel c 0
  have cancel (T B C D K a4 a6 : Word) :
      T - (a4 + (C - (D + a6)) + (B + a6 + K)) =
        T - (0 + (C - (D + 0)) + (B + 0 + K)) - a4 := by
    have hz : (0 : Word) = 0#32 := rfl
    simp only [hz, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
      BitVec.zero_add, BitVec.add_zero]
    calc
      T + (-a4 + (-C + (D + a6)) + (-B + -a6 + -K))
        = (a6 + -a6) + (T + ((-C + D) + (-B + -K)) + -a4) := by ac_rfl
      _ = _ := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he11, he10, he10_0, choose_allOnes, choose_allOnes,
    temp2_comp_outer_right, temp2_comp_outer_right]
  exact cancel (a12Of c - temp2 (a11Of c) (a10Of c) (a9Of c))
    (bigSigma1 0xffffffff#32) c (bigSigma0 c) k a4 a6

private theorem w12_indep_a6_core (k c a6 a13 : Word) :
    impliedWord k ⟨a12Of c, a11Of c, a10Of c, a9Of c, c, c, a6, ~~~c⟩ a13 =
      impliedWord k ⟨a12Of c, a11Of c, a10Of c, a9Of c, c, c, 0, ~~~c⟩ a13 := by
  have he12 : c + (a12Of c - temp2 (a11Of c) (a10Of c) (a9Of c)) = 0xffffffff#32 := e12_cancel c
  have he11 : c + (a11Of c - temp2 (a10Of c) (a9Of c) c) = 0xffffffff#32 := e11_cancel c
  have he9 : ~~~c + (a9Of c - temp2 c c a6) = 0xffffffff#32 := e9_cancel c a6
  have he9_0 : ~~~c + (a9Of c - temp2 c c 0) = 0xffffffff#32 := e9_cancel c 0
  simp only [impliedWord, temp1Base, stateOf]
  rw [he12, he11, he9, he9_0, choose_allOnes, choose_allOnes]

private theorem w10_stage3_core (k c a4 a6 : Word) :
    impliedWord k ⟨a10Of c, a9Of c, c, c, a6, ~~~c, a4, c⟩ (a11Of c) =
      impliedWord k ⟨a10Of c, a9Of c, c, c, 0, ~~~c, a4, c⟩ (a11Of c) +
        stage3F c a4 (G10Of c a4) a6 - stage3F c a4 (G10Of c a4) 0 := by
  have he10 : a6 + (a10Of c - temp2 (a9Of c) c c) = a6 := e10_cancel c a6
  have he10_0 : 0 + (a10Of c - temp2 (a9Of c) c c) = 0 := e10_cancel c 0
  have he9 : ~~~c + (a9Of c - temp2 c c a6) = 0xffffffff#32 := e9_cancel c a6
  have he9_0 : ~~~c + (a9Of c - temp2 c c 0) = 0xffffffff#32 := e9_cancel c 0
  have hg10 : a4 + (c - temp2 c a6 (~~~c)) = G10Of c a4 - a6 := by
    simp only [temp2_comp_outer_right, G10Of, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  have hg10_0 : a4 + (c - temp2 c 0 (~~~c)) = G10Of c a4 - 0 := by
    simp only [temp2_comp_outer_right, G10Of, BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  have diff_eq (T C K x y : Word) :
      T - ((C - x) + K) = T - ((C - y) + K) + x - y := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      T + (-C + x + -K) = (y + -y) + (T + (-C + x + -K)) := by
        simp only [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  simp only [impliedWord, temp1Base, stateOf]
  rw [he10, he10_0, he9, he9_0, hg10, hg10_0, choose_second_allOnes, choose_second_allOnes]
  have hpack (x : Word) :
      (c + (c - temp2 x (~~~c) a4)) + (bigSigma1 x + (x ||| (G10Of c a4 - x)) + k) =
        ((c + c) - stage3F c a4 (G10Of c a4) x) + k := by
    simp only [temp2, stage3F, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hpack a6, hpack 0]
  exact diff_eq (a11Of c - temp2 (a10Of c) (a9Of c) c) (c + c) k
    (stage3F c a4 (G10Of c a4) a6) (stage3F c a4 (G10Of c a4) 0)

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      ReferenceRoundState.state u coeff initial n = ReferenceRoundState.state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [ReferenceRoundState.state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private theorem q0_sub_eq_zero_iff (u b rhs : Word) :
    rhs - (smallSigma0 (u + b) - u) = 0#32 ↔ sigma0Difference (u + b) = rhs - b := by
  rw [sub_eq_zero_iff]
  constructor
  · intro h
    calc
      sigma0Difference (u + b) = (smallSigma0 (u + b) - u) - b := by
        simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = rhs - b := by rw [← h]
  · intro h
    calc
      rhs = (rhs - b) + b := (BitVec.sub_add_cancel rhs b).symm
      _ = sigma0Difference (u + b) + b := by rw [← h]
      _ = smallSigma0 (u + b) - u := by
        simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc
          smallSigma0 (u + b) + (-u + -b) + b = (smallSigma0 (u + b) + -u) + (-b + b) := by ac_rfl
          _ = smallSigma0 (u + b) + -u := by simp only [BitVec.add_left_neg, BitVec.add_zero]

/-! ### Part 1: Round-20 `3/4` Complement-Kill Slice (`CompKill20`) -/

structure CompKill20 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace CompKill20

def a9 (s : CompKill20) : Word := a9Of s.c
def a10 (s : CompKill20) : Word := a10Of s.c
def a11 (s : CompKill20) : Word := a11Of s.c
def a12 (s : CompKill20) : Word := a12Of s.c

def a (s : CompKill20) (a1 a2 a4 a6 : Word) : Nat → Word
  | 0 => (historyOf s.initial).x0
  | 1 => a1
  | 2 => a2
  | 3 => s.c
  | 4 => a4
  | 5 => ~~~s.c
  | 6 => a6
  | 7 => s.c
  | 8 => s.c
  | 9 => s.a9
  | 10 => s.a10
  | 11 => s.a11
  | 12 => s.a12
  | i + 13 => historyWord (historyOf s.target) (20 - (i + 13))

private def observations (s : CompKill20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf s.initial) (7 - i)
  else s.a a1 a2 a4 a6 (i - 7)

def historyAt (s : CompKill20) (a1 a2 a4 a6 : Word) (i : Nat) : History :=
  let v := s.observations a1 a2 a4 a6
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def e (s : CompKill20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  (stateOf (s.historyAt a1 a2 a4 a6 i)).e

def w (s : CompKill20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt a1 a2 a4 a6 i) (s.observations a1 a2 a4 a6 (i + 8))

def seedBlock (s : CompKill20) (a1 a2 a4 a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w a1 a2 a4 a6 i

def localRes (s : CompKill20) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  s.w a1 a2 a4 a6 i - (smallSigma1 (s.w a1 a2 a4 a6 (i - 2)) + s.w a1 a2 a4 a6 (i - 7) +
    smallSigma0 (s.w a1 a2 a4 a6 (i - 15)) + s.w a1 a2 a4 a6 (i - 16))

def b1 (s : CompKill20) (a1 : Word) : Word :=
  s.w a1 0 0 0 1

def rhs16 (s : CompKill20) (a1 : Word) : Word :=
  s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0 - s.b1 a1

def b3 (s : CompKill20) (a1 a2 : Word) : Word :=
  s.w a1 a2 0 0 3

def rhs18 (s : CompKill20) (a1 a2 : Word) : Word :=
  s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 0 0 11 - s.w a1 a2 0 0 2 -
    s.b3 a1 a2

def G10 (s : CompKill20) (a4 : Word) : Word :=
  G10Of s.c a4

def Y17 (s : CompKill20) (a1 a2 a4 : Word) : Word :=
  s.localRes a1 a2 a4 0 17 + stage3F s.c a4 (s.G10 a4) 0

private theorem state_eq_history (s : CompKill20) (a1 a2 a4 a6 : Word) (i : Nat) :
    ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial i =
      stateOf (s.historyAt a1 a2 a4 a6 i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change ReferenceRoundState.step (s.coeff i) (s.w a1 a2 a4 a6 i)
      (ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

private theorem expanded_word_eq (s : CompKill20) (a1 a2 a4 a6 : Word)
    (hz : ∀ i, 16 ≤ i → i < 20 → s.localRes a1 a2 a4 a6 i = 0#32)
    (i : Nat) (hi : i < 20) :
    ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [ReferenceSchedule.word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [ReferenceSchedule.word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact ((sub_eq_zero_iff _ _).mp (hz i (by omega) hi)).symm

private theorem all_localRes_zero_iff (s : CompKill20) (a1 a2 a4 a6 : Word) :
    (∀ i, 16 ≤ i → i < 20 → s.localRes a1 a2 a4 a6 i = 0#32) ↔
      (∀ i, i < 20 → ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i) ∧
        ReferenceRoundState.state (ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6))
          s.coeff s.initial 20 = s.target := by
  constructor
  · intro hz
    have hw := s.expanded_word_eq a1 a2 a4 a6 hz
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 20 hw).trans ?_⟩
    exact (s.state_eq_history a1 a2 a4 a6 20).trans (stateOf_historyOf s.target)
  · intro ⟨hw, _⟩ i h16 hi
    have hs := ReferenceSchedule.word_step (s.seedBlock a1 a2 a4 a6) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

end CompKill20

theorem e9_eq_allOnes (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.e a1 a2 a4 a6 9 = 0xffffffff#32 :=
  e9_cancel s.c a6

theorem e10_eq_a6 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.e a1 a2 a4 a6 10 = a6 :=
  e10_cancel s.c a6

theorem e11_eq_allOnes (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.e a1 a2 a4 a6 11 = 0xffffffff#32 :=
  e11_cancel s.c

theorem e12_eq_allOnes (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.e a1 a2 a4 a6 12 = 0xffffffff#32 :=
  e12_cancel s.c

theorem trajectory20_hits_target (s : CompKill20) (a1 a2 a4 a6 : Word) :
    ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial 20 = s.target :=
  (s.state_eq_history a1 a2 a4 a6 20).trans (stateOf_historyOf s.target)

theorem e16_indep_a4_a6 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 16 = s.localRes a1 a2 0 0 16 := by
  have hw9 : s.w a1 a2 a4 a6 9 = s.w a1 a2 0 0 9 := by
    exact (w9_affine_a2_core (s.coeff 9) s.c a2 a4 a6).trans
      (w9_affine_a2_core (s.coeff 9) s.c a2 0 0).symm
  change s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 a4 a6 9 +
      smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0) =
    s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 0 0 9 +
      smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0)
  rw [hw9]

theorem e16_iff_q0_a2 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 16 = 0#32 ↔ sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 := by
  rw [e16_indep_a4_a6 s a1 a2 a4 a6]
  have hw1 : s.w a1 a2 0 0 1 = a2 + s.b1 a1 := by
    change impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) a2 =
      a2 + impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw9 : s.w a1 a2 0 0 9 = s.w a1 0 0 0 9 - a2 :=
    w9_affine_a2_core (s.coeff 9) s.c a2 0 0
  have hrew : s.localRes a1 a2 0 0 16 =
      (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0) -
        (smallSigma0 (a2 + s.b1 a1) - a2) := by
    change s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 0 0 9 +
        smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0) = _
    rw [hw1, hw9]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew]
  exact q0_sub_eq_zero_iff a2 (s.b1 a1) _

theorem e18_indep_a6 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 18 = s.localRes a1 a2 a4 0 18 := by
  have hw11 : s.w a1 a2 a4 a6 11 = s.w a1 a2 a4 0 11 :=
    (w11_affine_a4_core (s.coeff 11) s.c a4 a6).trans
      (w11_affine_a4_core (s.coeff 11) s.c a4 0).symm
  change s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 a6 11 +
      smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2) =
    s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 0 11 +
      smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2)
  rw [hw11]

theorem e18_iff_q0_a4 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 18 = 0#32 ↔ sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 := by
  rw [e18_indep_a6 s a1 a2 a4 a6]
  have hw3 : s.w a1 a2 a4 0 3 = a4 + s.b3 a1 a2 := by
    change impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4 =
      a4 + impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw11 : s.w a1 a2 a4 0 11 = s.w a1 a2 0 0 11 - a4 :=
    w11_affine_a4_core (s.coeff 11) s.c a4 0
  have hrew : s.localRes a1 a2 a4 0 18 =
      (s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 0 0 11 - s.w a1 a2 0 0 2) -
        (smallSigma0 (a4 + s.b3 a1 a2) - a4) := by
    change s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 0 11 +
        smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2) = _
    rw [hw3, hw11]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew]
  exact q0_sub_eq_zero_iff a4 (s.b3 a1 a2) _

theorem w12_indep_a6 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.w a1 a2 a4 a6 12 = s.w a1 a2 a4 0 12 :=
  w12_indep_a6_core (s.coeff 12) s.c a6 (historyWord (historyOf s.target) 7)

theorem e19_indep_a6 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 19 = s.localRes a1 a2 a4 0 19 := by
  change s.w a1 a2 a4 0 19 - (smallSigma1 (s.w a1 a2 a4 0 17) + s.w a1 a2 a4 a6 12 +
      smallSigma0 (s.w a1 a2 a4 0 4) + s.w a1 a2 a4 0 3) =
    s.w a1 a2 a4 0 19 - (smallSigma1 (s.w a1 a2 a4 0 17) + s.w a1 a2 a4 0 12 +
      smallSigma0 (s.w a1 a2 a4 0 4) + s.w a1 a2 a4 0 3)
  rw [w12_indep_a6 s a1 a2 a4 a6]

theorem e17_eq_stage3 (s : CompKill20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 17 = 0#32 ↔ stage3F s.c a4 (s.G10 a4) a6 = s.Y17 a1 a2 a4 := by
  have hw10 : s.w a1 a2 a4 a6 10 =
      s.w a1 a2 a4 0 10 + stage3F s.c a4 (s.G10 a4) a6 - stage3F s.c a4 (s.G10 a4) 0 :=
    w10_stage3_core (s.coeff 10) s.c a4 a6
  have hrew : s.localRes a1 a2 a4 a6 17 =
      s.Y17 a1 a2 a4 - stage3F s.c a4 (s.G10 a4) a6 := by
    change s.w a1 a2 a4 0 17 - (smallSigma1 (s.w a1 a2 a4 0 15) + s.w a1 a2 a4 a6 10 +
        smallSigma0 (s.w a1 a2 a4 0 2) + s.w a1 a2 a4 0 1) =
      (s.w a1 a2 a4 0 17 - (smallSigma1 (s.w a1 a2 a4 0 15) + s.w a1 a2 a4 0 10 +
        smallSigma0 (s.w a1 a2 a4 0 2) + s.w a1 a2 a4 0 1) + stage3F s.c a4 (s.G10 a4) 0) -
        stage3F s.c a4 (s.G10 a4) a6
    rw [hw10]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew, sub_eq_zero_iff, eq_comm]

theorem round20_three_quarter_iff (s : CompKill20) (a1 a2 a4 a6 : Word) :
    (sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 ∧
      sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 ∧
      s.localRes a1 a2 a4 0 19 = 0#32 ∧
      stage3F s.c a4 (s.G10 a4) a6 = s.Y17 a1 a2 a4) ↔
      (∀ i, i < 20 → ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i) ∧
        ReferenceRoundState.state (ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6))
          s.coeff s.initial 20 = s.target := by
  rw [← s.all_localRes_zero_iff a1 a2 a4 a6]
  rw [← e16_iff_q0_a2 s a1 a2 a4 a6, ← e18_iff_q0_a4 s a1 a2 a4 a6,
    ← e19_indep_a6 s a1 a2 a4 a6, ← e17_eq_stage3 s a1 a2 a4 a6]
  constructor
  · rintro ⟨h16, h18, h19, h17⟩ i hi16 hi20
    have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
    rcases hcase with rfl | rfl | rfl | rfl
    · exact h16
    · exact h17
    · exact h18
    · exact h19
  · intro hall
    exact ⟨hall 16 (by decide) (by decide), hall 18 (by decide) (by decide),
      hall 19 (by decide) (by decide), hall 17 (by decide) (by decide)⟩

/-! ### Part 2: Round-21 Triple-`q0` Complement-Kill Fold (`TripleQ0_21`) -/

structure TripleQ0_21 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  a13 : Word

namespace TripleQ0_21

def a9 (s : TripleQ0_21) : Word := a9Of s.c
def a10 (s : TripleQ0_21) : Word := a10Of s.c
def a11 (s : TripleQ0_21) : Word := a11Of s.c
def a12 (s : TripleQ0_21) : Word := a12Of s.c

def a (s : TripleQ0_21) (a1 a2 a4 a6 : Word) : Nat → Word
  | 0 => (historyOf s.initial).x0
  | 1 => a1
  | 2 => a2
  | 3 => s.c
  | 4 => a4
  | 5 => ~~~s.c
  | 6 => a6
  | 7 => s.c
  | 8 => s.c
  | 9 => s.a9
  | 10 => s.a10
  | 11 => s.a11
  | 12 => s.a12
  | 13 => s.a13
  | i + 14 => historyWord (historyOf s.target) (21 - (i + 14))

private def observations (s : TripleQ0_21) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf s.initial) (7 - i)
  else s.a a1 a2 a4 a6 (i - 7)

def historyAt (s : TripleQ0_21) (a1 a2 a4 a6 : Word) (i : Nat) : History :=
  let v := s.observations a1 a2 a4 a6
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : TripleQ0_21) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt a1 a2 a4 a6 i) (s.observations a1 a2 a4 a6 (i + 8))

def seedBlock (s : TripleQ0_21) (a1 a2 a4 a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w a1 a2 a4 a6 i

def localRes (s : TripleQ0_21) (a1 a2 a4 a6 : Word) (i : Nat) : Word :=
  s.w a1 a2 a4 a6 i - (smallSigma1 (s.w a1 a2 a4 a6 (i - 2)) + s.w a1 a2 a4 a6 (i - 7) +
    smallSigma0 (s.w a1 a2 a4 a6 (i - 15)) + s.w a1 a2 a4 a6 (i - 16))

def b1 (s : TripleQ0_21) (a1 : Word) : Word :=
  s.w a1 0 0 0 1

def rhs16 (s : TripleQ0_21) (a1 : Word) : Word :=
  s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0 - s.b1 a1

def b3 (s : TripleQ0_21) (a1 a2 : Word) : Word :=
  s.w a1 a2 0 0 3

def rhs18 (s : TripleQ0_21) (a1 a2 : Word) : Word :=
  s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 0 0 11 - s.w a1 a2 0 0 2 -
    s.b3 a1 a2

def b5 (s : TripleQ0_21) (a1 a2 a4 : Word) : Word :=
  s.w a1 a2 a4 0 5

def rhs20 (s : TripleQ0_21) (a1 a2 a4 : Word) : Word :=
  s.w a1 a2 a4 0 20 - smallSigma1 (s.w a1 a2 a4 0 18) - s.w a1 a2 a4 0 13 - s.w a1 a2 a4 0 4 -
    s.b5 a1 a2 a4

private theorem state_eq_history (s : TripleQ0_21) (a1 a2 a4 a6 : Word) (i : Nat) :
    ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial i =
      stateOf (s.historyAt a1 a2 a4 a6 i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change ReferenceRoundState.step (s.coeff i) (s.w a1 a2 a4 a6 i)
      (ReferenceRoundState.state (s.w a1 a2 a4 a6) s.coeff s.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

private theorem expanded_word_eq (s : TripleQ0_21) (a1 a2 a4 a6 : Word)
    (hz : ∀ i, 16 ≤ i → i < 21 → s.localRes a1 a2 a4 a6 i = 0#32)
    (i : Nat) (hi : i < 21) :
    ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [ReferenceSchedule.word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [ReferenceSchedule.word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact ((sub_eq_zero_iff _ _).mp (hz i (by omega) hi)).symm

private theorem all_localRes_zero_iff (s : TripleQ0_21) (a1 a2 a4 a6 : Word) :
    (∀ i, 16 ≤ i → i < 21 → s.localRes a1 a2 a4 a6 i = 0#32) ↔
      (∀ i, i < 21 → ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i) ∧
        ReferenceRoundState.state (ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6))
          s.coeff s.initial 21 = s.target := by
  constructor
  · intro hz
    have hw := s.expanded_word_eq a1 a2 a4 a6 hz
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 21 hw).trans ?_⟩
    exact (s.state_eq_history a1 a2 a4 a6 21).trans (stateOf_historyOf s.target)
  · intro ⟨hw, _⟩ i h16 hi
    have hs := ReferenceSchedule.word_step (s.seedBlock a1 a2 a4 a6) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

end TripleQ0_21

theorem e16_21_iff_q0_a2 (s : TripleQ0_21) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 16 = 0#32 ↔ sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1 := by
  have hw1 : s.w a1 a2 0 0 1 = a2 + s.b1 a1 := by
    change impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) a2 =
      a2 + impliedWord (s.coeff 1) (s.historyAt a1 0 0 0 1) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw9 : s.w a1 a2 a4 a6 9 = s.w a1 0 0 0 9 - a2 :=
    w9_affine_a2_core (s.coeff 9) s.c a2 a4 a6
  have hrew : s.localRes a1 a2 a4 a6 16 =
      (s.w a1 0 0 0 16 - smallSigma1 (s.w a1 0 0 0 14) - s.w a1 0 0 0 9 - s.w a1 0 0 0 0) -
        (smallSigma0 (a2 + s.b1 a1) - a2) := by
    change s.w a1 0 0 0 16 - (smallSigma1 (s.w a1 0 0 0 14) + s.w a1 a2 a4 a6 9 +
        smallSigma0 (s.w a1 a2 0 0 1) + s.w a1 0 0 0 0) = _
    rw [hw1, hw9]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew]
  exact q0_sub_eq_zero_iff a2 (s.b1 a1) _

theorem e18_21_iff_q0_a4 (s : TripleQ0_21) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 18 = 0#32 ↔ sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2 := by
  have hw3 : s.w a1 a2 a4 0 3 = a4 + s.b3 a1 a2 := by
    change impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) a4 =
      a4 + impliedWord (s.coeff 3) (s.historyAt a1 a2 0 0 3) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw11 : s.w a1 a2 a4 a6 11 = s.w a1 a2 0 0 11 - a4 :=
    w11_affine_a4_core (s.coeff 11) s.c a4 a6
  have hrew : s.localRes a1 a2 a4 a6 18 =
      (s.w a1 a2 0 0 18 - smallSigma1 (s.w a1 a2 0 0 16) - s.w a1 a2 0 0 11 - s.w a1 a2 0 0 2) -
        (smallSigma0 (a4 + s.b3 a1 a2) - a4) := by
    change s.w a1 a2 0 0 18 - (smallSigma1 (s.w a1 a2 0 0 16) + s.w a1 a2 a4 a6 11 +
        smallSigma0 (s.w a1 a2 a4 0 3) + s.w a1 a2 0 0 2) = _
    rw [hw3, hw11]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew]
  exact q0_sub_eq_zero_iff a4 (s.b3 a1 a2) _

theorem e19_21_indep_a6 (s : TripleQ0_21) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 19 = s.localRes a1 a2 a4 0 19 := by
  have hw12 : s.w a1 a2 a4 a6 12 = s.w a1 a2 a4 0 12 :=
    w12_indep_a6_core (s.coeff 12) s.c a6 s.a13
  change s.w a1 a2 a4 0 19 - (smallSigma1 (s.w a1 a2 a4 0 17) + s.w a1 a2 a4 a6 12 +
      smallSigma0 (s.w a1 a2 a4 0 4) + s.w a1 a2 a4 0 3) =
    s.w a1 a2 a4 0 19 - (smallSigma1 (s.w a1 a2 a4 0 17) + s.w a1 a2 a4 0 12 +
      smallSigma0 (s.w a1 a2 a4 0 4) + s.w a1 a2 a4 0 3)
  rw [hw12]

theorem e20_21_iff_q0_a6 (s : TripleQ0_21) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 a6 20 = 0#32 ↔
      sigma0Difference (a6 + s.b5 a1 a2 a4) = s.rhs20 a1 a2 a4 := by
  have hw5 : s.w a1 a2 a4 a6 5 = a6 + s.b5 a1 a2 a4 := by
    change impliedWord (s.coeff 5) (s.historyAt a1 a2 a4 0 5) a6 =
      a6 + impliedWord (s.coeff 5) (s.historyAt a1 a2 a4 0 5) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw13 : s.w a1 a2 a4 a6 13 = s.w a1 a2 a4 0 13 - a6 :=
    impliedWord_oldest (s.coeff 13) (s.historyAt a1 a2 a4 0 13)
      (historyWord (historyOf s.target) 7) a6
  have hrew : s.localRes a1 a2 a4 a6 20 =
      (s.w a1 a2 a4 0 20 - smallSigma1 (s.w a1 a2 a4 0 18) - s.w a1 a2 a4 0 13 - s.w a1 a2 a4 0 4) -
        (smallSigma0 (a6 + s.b5 a1 a2 a4) - a6) := by
    change s.w a1 a2 a4 0 20 - (smallSigma1 (s.w a1 a2 a4 0 18) + s.w a1 a2 a4 a6 13 +
        smallSigma0 (s.w a1 a2 a4 a6 5) + s.w a1 a2 a4 0 4) = _
    rw [hw5, hw13]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hrew]
  exact q0_sub_eq_zero_iff a6 (s.b5 a1 a2 a4) _

theorem round21_triple_q0_reduces_to_two (s : TripleQ0_21) (a1 a2 a4 a6 : Word)
    (h16 : sigma0Difference (a2 + s.b1 a1) = s.rhs16 a1)
    (h18 : sigma0Difference (a4 + s.b3 a1 a2) = s.rhs18 a1 a2)
    (h20 : sigma0Difference (a6 + s.b5 a1 a2 a4) = s.rhs20 a1 a2 a4) :
    (s.localRes a1 a2 a4 a6 17 = 0#32 ∧ s.localRes a1 a2 a4 0 19 = 0#32) ↔
      (∀ i, i < 21 → ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6) i = s.w a1 a2 a4 a6 i) ∧
        ReferenceRoundState.state (ReferenceSchedule.word (s.seedBlock a1 a2 a4 a6))
          s.coeff s.initial 21 = s.target := by
  rw [← s.all_localRes_zero_iff a1 a2 a4 a6, ← e19_21_indep_a6 s a1 a2 a4 a6]
  have r16 : s.localRes a1 a2 a4 a6 16 = 0#32 := (e16_21_iff_q0_a2 s a1 a2 a4 a6).mpr h16
  have r18 : s.localRes a1 a2 a4 a6 18 = 0#32 := (e18_21_iff_q0_a4 s a1 a2 a4 a6).mpr h18
  have r20 : s.localRes a1 a2 a4 a6 20 = 0#32 := (e20_21_iff_q0_a6 s a1 a2 a4 a6).mpr h20
  constructor
  · rintro ⟨r17, r19⟩ i hi16 hi21
    have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · exact r16
    · exact r17
    · exact r18
    · exact r19
    · exact r20
  · intro hall
    exact ⟨hall 17 (by decide) (by decide), hall 19 (by decide) (by decide)⟩

end WordRecurrences.Step20CompKillFold
