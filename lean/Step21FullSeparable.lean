import Trajectory
import ReferenceRoundState
import ReferenceSchedule

namespace WordRecurrences.Step21FullSeparable

structure Config where
  rounds : Nat
  coeff : Nat → Word
  initial : State
  target : State
  c5 : Word
  c6 : Word

structure LeftVars where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word

structure RightVars where
  a7 : Word
  a8 : Word
  a11 : Word
  a12 : Word
  a13 : Word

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

def a9 (c : Config) (R : RightVars) : Word :=
  temp2 R.a8 R.a7 c.c6 - c.c5

def a10 (c : Config) (R : RightVars) : Word :=
  temp2 (a9 c R) R.a8 R.a7 - c.c6

private def laterA (c : Config) (R : RightVars) (i : Nat) : Word :=
  if c.rounds - 7 ≤ i ∧ i ≤ c.rounds then
    historyWord (historyOf c.target) (c.rounds - i)
  else
    match i with
    | 11 => R.a11
    | 12 => R.a12
    | 13 => R.a13
    | _ => 0

def a (c : Config) (L : LeftVars) (R : RightVars) : Nat → Word
  | 0 => (historyOf c.initial).x0
  | 1 => L.a1
  | 2 => L.a2
  | 3 => L.a3
  | 4 => L.a4
  | 5 => c.c5
  | 6 => c.c6
  | 7 => R.a7
  | 8 => R.a8
  | 9 => a9 c R
  | 10 => a10 c R
  | i + 11 => laterA c R (i + 11)

/-- Stream in chronological order, starting with the eight entries of the initial history. -/
private def observations (c : Config) (L : LeftVars) (R : RightVars) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf c.initial) (7 - i)
  else a c L R (i - 7)

def historyAt (c : Config) (L : LeftVars) (R : RightVars) (i : Nat) : History :=
  let v := observations c L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def e (c : Config) (L : LeftVars) (R : RightVars) (i : Nat) : Word :=
  (stateOf (historyAt c L R i)).e

def w (c : Config) (L : LeftVars) (R : RightVars) (i : Nat) : Word :=
  impliedWord (c.coeff i) (historyAt c L R i) (observations c L R (i + 8))

def seedBlock (c : Config) (L : LeftVars) (R : RightVars) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => w c L R i

def localRes (c : Config) (L : LeftVars) (R : RightVars) (i : Nat) : Word :=
  w c L R i - (smallSigma1 (w c L R (i - 2)) + w c L R (i - 7) +
    smallSigma0 (w c L R (i - 15)) + w c L R (i - 16))

private theorem expanded_word_eq (c : Config) (L : LeftVars) (R : RightVars)
    (hz : ∀ i, 16 ≤ i → i < c.rounds → localRes c L R i = 0#32)
    (i : Nat) (hi : i < c.rounds) :
    ReferenceSchedule.word (seedBlock c L R) i = w c L R i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [ReferenceSchedule.word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [ReferenceSchedule.word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact (by
        simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
        w c L R i = _).symm

private theorem a_later (c : Config) (L : LeftVars) (R : RightVars) (i : Nat)
    (hi : 11 ≤ i) : a c L R i = laterA c R i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem observations_target (c : Config) (L : LeftVars) (R : RightVars)
    (hN : 19 ≤ c.rounds) (j : Nat) (hj : j ≤ 7) :
    observations c L R (c.rounds + j) = historyWord (historyOf c.target) (7 - j) := by
  rw [observations, ite_eq_right (by omega), a_later _ _ _ _ (by omega)]
  unfold laterA
  rw [ite_eq_left ⟨by omega, by omega⟩, show c.rounds - (c.rounds + j - 7) = 7 - j by omega]

private theorem historyAt_target (c : Config) (L : LeftVars) (R : RightVars)
    (hN : 19 ≤ c.rounds) : historyAt c L R c.rounds = historyOf c.target := by
  simp (disch := decide) only [historyAt, observations_target c L R hN,
    show observations c L R c.rounds = _ from observations_target c L R hN 0 (by decide),
    Nat.reduceSub, historyWord]

private theorem state_eq_history (c : Config) (L : LeftVars) (R : RightVars) (i : Nat) :
    ReferenceRoundState.state (w c L R) c.coeff c.initial i = stateOf (historyAt c L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf c.initial).symm
  | succ i ih =>
    change ReferenceRoundState.step (c.coeff i) (w c L R i)
      (ReferenceRoundState.state (w c L R) c.coeff c.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem trajectory_hits_target (c : Config) (L : LeftVars) (R : RightVars)
    (hN : 19 ≤ c.rounds) :
    ReferenceRoundState.state (w c L R) c.coeff c.initial c.rounds = c.target :=
  (state_eq_history c L R c.rounds).trans
    ((congrArg stateOf (historyAt_target c L R hN)).trans (stateOf_historyOf c.target))

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      ReferenceRoundState.state u coeff initial n = ReferenceRoundState.state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [ReferenceRoundState.state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

theorem all_localRes_zero_iff_state_scheduled (c : Config) (L : LeftVars) (R : RightVars)
    (hN : 19 ≤ c.rounds) :
    (∀ i, 16 ≤ i → i < c.rounds → localRes c L R i = 0#32) ↔
      (∀ i, i < c.rounds → ReferenceSchedule.word (seedBlock c L R) i = w c L R i) ∧
        ReferenceRoundState.state (ReferenceSchedule.word (seedBlock c L R))
          c.coeff c.initial c.rounds = c.target := by
  constructor
  · exact fun hz => ⟨expanded_word_eq c L R hz,
      (state_eq_of_words_eq _ _ _ _ _ (expanded_word_eq c L R hz)).trans
        (trajectory_hits_target c L R hN)⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := ReferenceSchedule.word_step (seedBlock c L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

private theorem selector_cancel (x y : Word) : x + ((y - x) - y) = 0#32 := by
  rw [BitVec.sub_sub, BitVec.add_comm x y, ← BitVec.sub_sub, BitVec.sub_self,
    BitVec.zero_sub, BitVec.add_right_neg]

theorem e9_eq_zero (c : Config) (L : LeftVars) (R : RightVars) : e c L R 9 = 0#32 :=
  selector_cancel c.c5 (temp2 R.a8 R.a7 c.c6)

theorem e10_eq_zero (c : Config) (L : LeftVars) (R : RightVars) : e c L R 10 = 0#32 :=
  selector_cancel c.c6 (temp2 (a9 c R) R.a8 R.a7)

private theorem observations_small (c : Config) (L : LeftVars) (R S : RightVars)
    (i : Nat) (hi : i ≤ 13) : observations c L R i = observations c L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega)
    with h | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp only [observations, ite_eq_left h]

theorem words_0_to_5_indep_R (c : Config) (L : LeftVars) (R S : RightVars)
    (i : Nat) (hi : i ≤ 5) : w c L R i = w c L S i := by
  simp (disch := omega) only [w, historyAt, observations_small c L R S]

private theorem a_indep_L (c : Config) (L M : LeftVars) (R : RightVars)
    (i : Nat) (hi : 5 ≤ i) : a c L R i = a c M R i := by
  rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ 11 ≤ i by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | rfl | rw [a_later c L R i h, a_later c M R i h]

private theorem observations_large (c : Config) (L M : LeftVars) (R : RightVars)
    (i : Nat) (hi : 12 ≤ i) : observations c L R i = observations c M R i := by
  rw [observations, observations, ite_eq_right (by omega), ite_eq_right (by omega),
    a_indep_L c L M R (i - 7) (by omega)]

theorem words_from_12_indep_L (c : Config) (L M : LeftVars) (R : RightVars)
    (i : Nat) (hi : 12 ≤ i) : w c L R i = w c M R i := by
  simp (disch := omega) only [w, historyAt, observations_large c L M R]

private theorem choose_zero (y z : Word) : choose 0#32 y z = z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, Bool.false_and, Bool.false_xor, Bool.not_false, Bool.true_and,
    decide_true]

private theorem add_eq_zero_iff_eq_neg (x y : Word) : x + y = 0#32 ↔ x = -y := by
  constructor
  · intro h
    calc
      x = x + y - y := (BitVec.add_sub_cancel x y).symm
      _ = 0#32 - y := by rw [h]
      _ = -y := BitVec.zero_sub y
  · intro h
    rw [h, BitVec.add_left_neg]

def w9Left (c : Config) (L : LeftVars) : Word :=
  temp2 c.c5 L.a4 L.a3 + temp2 c.c6 c.c5 L.a4 - L.a2 - L.a3 - c.c6

def w9Right (c : Config) (R : RightVars) : Word :=
  -c.c6 - R.a7 - c.coeff 9

theorem word9_separable (c : Config) (L : LeftVars) (R : RightVars) :
    w c L R 9 = w9Left c L + w9Right c R := by
  have he9 : c.c5 + (a9 c R - temp2 R.a8 R.a7 c.c6) = 0#32 := e9_eq_zero c L R
  have ha10 : a10 c R - temp2 (a9 c R) R.a8 R.a7 = -c.c6 := by
    simp only [a10, BitVec.sub_eq_add_neg]
    rw [BitVec.add_comm _ (-c.c6), BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]
  change a10 c R - temp2 (a9 c R) R.a8 R.a7 -
      ((L.a2 + (c.c6 - temp2 c.c5 L.a4 L.a3)) +
        (bigSigma1 (c.c5 + (a9 c R - temp2 R.a8 R.a7 c.c6)) +
          choose (c.c5 + (a9 c R - temp2 R.a8 R.a7 c.c6))
            (L.a4 + (R.a8 - temp2 R.a7 c.c6 c.c5))
            (L.a3 + (R.a7 - temp2 c.c6 c.c5 L.a4)) +
          c.coeff 9)) =
    w9Left c L + w9Right c R
  rw [he9, ha10, choose_zero]
  change -c.c6 -
      ((L.a2 + (c.c6 - temp2 c.c5 L.a4 L.a3)) +
        (0#32 + (L.a3 + (R.a7 - temp2 c.c6 c.c5 L.a4)) + c.coeff 9)) =
    w9Left c L + w9Right c R
  simp only [w9Left, w9Right, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.neg_neg]
  ac_rfl

def w10Left (c : Config) (L : LeftVars) : Word :=
  temp2 c.c6 c.c5 L.a4 - L.a3 - L.a4

def w10Right (c : Config) (R : RightVars) : Word :=
  a c ⟨0, 0, 0, 0⟩ R 11 - temp2 (a10 c R) (a9 c R) R.a8 - R.a7 -
    (R.a8 - temp2 R.a7 c.c6 c.c5) - c.coeff 10

theorem word10_separable (c : Config) (L : LeftVars) (R : RightVars) :
    w c L R 10 = w10Left c L + w10Right c R := by
  have he10 : c.c6 + (a10 c R - temp2 (a9 c R) R.a8 R.a7) = 0#32 := e10_eq_zero c L R
  change a c ⟨0, 0, 0, 0⟩ R 11 - temp2 (a10 c R) (a9 c R) R.a8 -
      ((L.a3 + (R.a7 - temp2 c.c6 c.c5 L.a4)) +
        (bigSigma1 (c.c6 + (a10 c R - temp2 (a9 c R) R.a8 R.a7)) +
          choose (c.c6 + (a10 c R - temp2 (a9 c R) R.a8 R.a7))
            (c.c5 + (a9 c R - temp2 R.a8 R.a7 c.c6))
            (L.a4 + (R.a8 - temp2 R.a7 c.c6 c.c5)) +
          c.coeff 10)) =
    w10Left c L + w10Right c R
  rw [he10, choose_zero]
  change a c ⟨0, 0, 0, 0⟩ R 11 - temp2 (a10 c R) (a9 c R) R.a8 -
      ((L.a3 + (R.a7 - temp2 c.c6 c.c5 L.a4)) +
        (0#32 + (L.a4 + (R.a8 - temp2 R.a7 c.c6 c.c5)) + c.coeff 10)) =
    w10Left c L + w10Right c R
  simp only [w10Left, w10Right, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.neg_neg]
  ac_rfl

theorem word11_separable (c : Config) (L : LeftVars) (R : RightVars) :
    w c L R 11 = w c ⟨0, 0, 0, 0⟩ R 11 - L.a4 :=
  impliedWord_oldest (c.coeff 11) (historyAt c ⟨0, 0, 0, 0⟩ R 11)
    (observations c ⟨0, 0, 0, 0⟩ R 19) L.a4

def leftPart (c : Config) (i : Nat) (L : LeftVars) : Word :=
  let midL := match i with
    | 16 => w9Left c L
    | 17 => w10Left c L
    | 18 => -L.a4
    | _ => 0#32;
  -(midL + smallSigma0 (w c L ⟨0, 0, 0, 0, 0⟩ (i - 15)) + w c L ⟨0, 0, 0, 0, 0⟩ (i - 16))

def rightPart (c : Config) (i : Nat) (R : RightVars) : Word :=
  let midR := match i with
    | 16 => w9Right c R
    | 17 => w10Right c R
    | _ => w c ⟨0, 0, 0, 0⟩ R (i - 7)
  w c ⟨0, 0, 0, 0⟩ R i - (smallSigma1 (w c ⟨0, 0, 0, 0⟩ R (i - 2)) + midR)

private theorem localRes_split (a b cL cR d e : Word) :
    a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

theorem localRes_separable (c : Config) (L : LeftVars) (R : RightVars)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    localRes c L R i = leftPart c i L + rightPart c i R := by
  unfold localRes leftPart rightPart
  rw [words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R i (by omega),
    words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R (i - 2) (by omega),
    words_0_to_5_indep_R c L R ⟨0, 0, 0, 0, 0⟩ (i - 15) (by omega),
    words_0_to_5_indep_R c L R ⟨0, 0, 0, 0, 0⟩ (i - 16) (by omega)]
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · rw [show 16 - 7 = 9 by rfl, word9_separable]; exact localRes_split ..
  · rw [show 17 - 7 = 10 by rfl, word10_separable]; exact localRes_split ..
  · have hw11 : w c L R 11 = -L.a4 + w c ⟨0, 0, 0, 0⟩ R 11 := by
      rw [word11_separable, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [show 18 - 7 = 11 by rfl, hw11]; exact localRes_split ..
  · rw [show 19 - 7 = 12 by rfl, words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R 12 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _
  · rw [show 20 - 7 = 13 by rfl, words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R 13 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _

theorem localRes_eq_zero_iff (c : Config) (L : LeftVars) (R : RightVars)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    localRes c L R i = 0#32 ↔ leftPart c i L = -rightPart c i R := by
  rw [localRes_separable c L R i h16 h20, add_eq_zero_iff_eq_neg]

theorem scheduled_target_iff_left_eq_neg_right (c : Config) (L : LeftVars) (R : RightVars)
    (h19 : 19 ≤ c.rounds) (h21 : c.rounds ≤ 21) :
    (∀ i, 16 ≤ i → i < c.rounds → leftPart c i L = -rightPart c i R) ↔
      (∀ i, i < c.rounds → ReferenceSchedule.word (seedBlock c L R) i = w c L R i) ∧
        ReferenceRoundState.state (ReferenceSchedule.word (seedBlock c L R))
          c.coeff c.initial c.rounds = c.target := by
  rw [← all_localRes_zero_iff_state_scheduled c L R h19]
  constructor
  · intro h i h16 hi
    exact (localRes_eq_zero_iff c L R i h16 (by omega)).mpr (h i h16 hi)
  · intro h i h16 hi
    exact (localRes_eq_zero_iff c L R i h16 (by omega)).mp (h i h16 hi)

end WordRecurrences.Step21FullSeparable
