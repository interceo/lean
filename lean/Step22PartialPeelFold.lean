import Trajectory
import ReferenceRoundState
import ReferenceSchedule

namespace WordRecurrences.Step22PartialPeelFold

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)

/-!
# Round-21 Zero-RAM Linear-`a6`/`a7` Families and Round-22 `2^88` Partial-Peel Separable Structure

This module formalizes three algebraic breakthroughs using pure `BitVec` algebra
(**zero `bv_decide`**, **zero `sorry`**):

1. **`DualQ0LinearA6_21`** (Round 21, `2^64` zero-RAM): `a3 = a7 = a8 = c`, `a5 = ~~~c`,
   `e9 = e11 = 0xffffffff`, `e12 = 0`, free `a10, a13`. Eliminates `E16` (`q0(a2)`),
   `E18` (`q0(a4)`), and `E19` (strictly linear `+a6`, solved in 1 subtraction).
2. **`ShiftedA7_21`** (Round 21, `2^64` zero-RAM): `+1`-shifted center `a4 = a8 = a9 = c`,
   `a6 = ~~~c`, `e10 = e12 = 0xffffffff`, `e13 = 0`, free `a1, a2, a11`. Eliminates `E17`
   (`q0(a3)`), `E19` (`q0(a5)`), and `E20` (strictly linear `+a7`, solved in 1 subtraction).
3. **`R22PartialPeel`** (Round 22, `2^88` time / `2^72` RAM): `a5 = a6 = a7 = 0`,
   `e9 = 0xffffffff`, `e10 = 0`, `e14 = 0xffffffff`, `L = (a1, a2, a3, a4)`,
   `R = (a8, a11, a12, a13)`. Proves:
   - exact 6-equation additive separation (`E16..E21`),
   - exact amortized `k_L = 0` (`L16` depends on `(a3, a4)` strictly via `a4 &&& ~~~a3`),
   - high-16-bit `Maj`-kill (`a13 >>> 16 = a12 >>> 16 → majority a13 a12 a11 >>> 16 = a13 >>> 16`),
   - exact `W[14]` elimination of `e12` (`bigSigma0 a11`) via `e14 = 0xffffffff`.
-/

/-! ## Shared Bitwise and Abelian-Group Helpers -/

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

theorem majority_zero_left (y z : Word) : majority 0#32 y z = y &&& z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

theorem majority_zero_right (x : Word) : majority x 0#32 0#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.false_xor]

theorem choose_zero (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false,
    Bool.true_and]

theorem choose_allOnes (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

/-- High-16-bit `Maj`-kill: when `a13` and `a12` agree on bits `16..31`,
the top 16 bits of `majority a13 a12 a11` are independent of `a11`. -/
theorem majority_hi16_indep_of_eq (a13 a12 a11 : Word)
    (h : a13 >>> 16 = a12 >>> 16) :
    majority a13 a12 a11 >>> 16 = a13 >>> 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (fun w : Word => w.getLsbD i) h
  simp only [majority, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and] at hbit ⊢
  rw [hbit]
  cases a12.getLsbD (16 + i) <;> cases a11.getLsbD (16 + i) <;> rfl

/-- Disjoint bit-partition addition: `(a &&& b) + (a &&& ~~~b) = a` (zero carries). -/
private theorem and_add_and_not (a b : Word) : (a &&& b) + (a &&& ~~~b) = a := by
  have hcarry : ∀ n, BitVec.carry n (a &&& b) (a &&& ~~~b) false = false := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [BitVec.carry_succ, ih]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
      cases a.getLsbD n <;> cases b.getLsbD n <;> cases decide (n < 32) <;> rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
    Bool.xor_false]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem and_sub_self (a b : Word) : (a &&& b) - a = -(a &&& ~~~b) := by
  have h := and_add_and_not a b
  calc
    (a &&& b) - a = (a &&& b) - ((a &&& b) + (a &&& ~~~b)) := by rw [h]
    _ = ((a &&& b) + -(a &&& b)) + -(a &&& ~~~b) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    _ = -(a &&& ~~~b) := by rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem add_eq_zero_iff_eq_neg (x y : Word) : x + y = 0#32 ↔ x = -y := by
  constructor
  · intro h
    calc
      x = x + y - y := (BitVec.add_sub_cancel x y).symm
      _ = 0#32 - y := by rw [h]
      _ = -y := BitVec.zero_sub y
  · intro h
    rw [h, BitVec.add_left_neg]

private theorem selector_zero (x t : Word) : x + ((t - x) - t) = 0#32 := by
  calc
    x + ((t - x) - t) = (x + -x) + (t + -t) := by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

private theorem selector_allOnes (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc
    x + ((0xffffffff#32 + t - x) - t)
        = (x + -x) + (t + -t) + 0xffffffff#32 := by
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem cancel_one_pair (a x : Word) : (a + -a) + x = x := by
  rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem q0_rearrange (wHi s1 wMid wLo a b s0 : Word) :
    wHi - (s1 + (wMid - a) + s0 + wLo) =
      (wHi - s1 - wMid - wLo - b) - (s0 - (a + b)) := by
  calc
    wHi - (s1 + (wMid - a) + s0 + wLo)
        = (b - b) + (wHi - (s1 + (wMid - a) + s0 + wLo)) := by
          rw [BitVec.sub_self, BitVec.zero_add]
    _ = (wHi - s1 - wMid - wLo - b) - (s0 - (a + b)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        ac_rfl

private theorem cancel_two_pairs (a b x : Word) : (a + -a) + (b + -b) + x = x := by
  rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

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

private theorem temp2_eq_left (c x : Word) : temp2 c c x = bigSigma0 c + c := by
  simp only [temp2, majority_eq_left]

private theorem temp2_comp_middle (c x : Word) : temp2 (~~~c) x c = bigSigma0 (~~~c) + x := by
  simp only [temp2, majority_comp_middle]

private theorem temp2_comp_right (c x : Word) : temp2 c x (~~~c) = bigSigma0 c + x := by
  simp only [temp2, majority_comp_right]

/-! ## Section 1: Round-21 `DualQ0LinearA6_21` (`2^64` Zero-RAM) -/

/-- Round-21 complement-kill slice with `e9 = -1`, `e11 = -1`, `e12 = 0`, and free `a10, a13`. -/
structure DualQ0LinearA6_21 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  a1 : Word
  a10 : Word
  a13 : Word

namespace DualQ0LinearA6_21

def a9 (p : DualQ0LinearA6_21) : Word :=
  0xffffffff#32 + (bigSigma0 p.c + p.c) - (~~~p.c)

def a11 (p : DualQ0LinearA6_21) : Word :=
  0xffffffff#32 + temp2 p.a10 p.a9 p.c - p.c

def a12 (p : DualQ0LinearA6_21) : Word :=
  temp2 p.a11 p.a10 p.a9 - p.c

def a (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) : Nat → Word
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
  | 12 => p.a12
  | 13 => p.a13
  | 14 => (historyOf p.target).x7
  | 15 => (historyOf p.target).x6
  | 16 => (historyOf p.target).x5
  | 17 => (historyOf p.target).x4
  | 18 => (historyOf p.target).x3
  | 19 => (historyOf p.target).x2
  | 20 => (historyOf p.target).x1
  | 21 => (historyOf p.target).x0
  | _ => 0#32

private def obs (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf p.initial) (7 - i)
  else p.a a2 a4 a6 (i - 7)

def historyAt (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) (i : Nat) : History :=
  let v := p.obs a2 a4 a6
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def e (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) (i : Nat) : Word :=
  (stateOf (p.historyAt a2 a4 a6 i)).e

def w (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) (i : Nat) : Word :=
  impliedWord (p.coeff i) (p.historyAt a2 a4 a6 i) (p.obs a2 a4 a6 (i + 8))

def seedBlock (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => p.w a2 a4 a6 i

def localRes (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) (i : Nat) : Word :=
  p.w a2 a4 a6 i -
    (smallSigma1 (p.w a2 a4 a6 (i - 2)) + p.w a2 a4 a6 (i - 7) +
      smallSigma0 (p.w a2 a4 a6 (i - 15)) + p.w a2 a4 a6 (i - 16))

theorem e9_eq_allOnes (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.e a2 a4 a6 9 = 0xffffffff#32 := by
  change (~~~p.c) + (p.a9 - temp2 p.c p.c a6) = 0xffffffff#32
  rw [temp2_eq_left, a9]
  exact selector_allOnes (~~~p.c) (bigSigma0 p.c + p.c)

theorem e11_eq_allOnes (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.e a2 a4 a6 11 = 0xffffffff#32 := by
  change p.c + (p.a11 - temp2 p.a10 p.a9 p.c) = 0xffffffff#32
  rw [a11]
  exact selector_allOnes p.c (temp2 p.a10 p.a9 p.c)

theorem e12_eq_zero (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.e a2 a4 a6 12 = 0#32 := by
  change p.c + (p.a12 - temp2 p.a11 p.a10 p.a9) = 0#32
  rw [a12]
  exact selector_zero p.c (temp2 p.a11 p.a10 p.a9)

private theorem state_eq_history (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) (i : Nat) :
    state (p.w a2 a4 a6) p.coeff p.initial i = stateOf (p.historyAt a2 a4 a6 i) := by
  induction i with
  | zero => exact (stateOf_historyOf p.initial).symm
  | succ i ih =>
    change step (p.coeff i) (p.w a2 a4 a6 i) (state (p.w a2 a4 a6) p.coeff p.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem trajectory_hits_target (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    state (p.w a2 a4 a6) p.coeff p.initial 21 = p.target := by
  have h21 : p.historyAt a2 a4 a6 21 = historyOf p.target := rfl
  exact (p.state_eq_history a2 a4 a6 21).trans
    ((congrArg stateOf h21).trans (stateOf_historyOf p.target))

private theorem expanded_word_eq (p : DualQ0LinearA6_21) (a2 a4 a6 : Word)
    (hz : ∀ i, 16 ≤ i → i < 21 → p.localRes a2 a4 a6 i = 0#32)
    (i : Nat) (hi : i < 21) :
    word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact (by
        simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
        p.w a2 a4 a6 i = _).symm

theorem all_localRes_zero_iff_state_scheduled (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    (∀ i, 16 ≤ i → i < 21 → p.localRes a2 a4 a6 i = 0#32) ↔
      (∀ i, i < 21 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
        state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 21 = p.target := by
  constructor
  · exact fun hz => ⟨p.expanded_word_eq a2 a4 a6 hz,
      (state_eq_of_words_eq _ _ _ _ 21 (p.expanded_word_eq a2 a4 a6 hz)).trans
        (p.trajectory_hits_target a2 a4 a6)⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (p.seedBlock a2 a4 a6) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

-- Words W[0], W[1], W[2], W[3], W[4], W[14..20] independence helpers
theorem w0_indep (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 0 = p.w 0#32 0#32 0#32 0 := rfl

def b1 (p : DualQ0LinearA6_21) : Word := p.w 0#32 0#32 0#32 1

theorem w1_eq_a2_add_b1 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 1 = a2 + p.b1 := by
  change impliedWord (p.coeff 1) (p.historyAt 0#32 0#32 0#32 1) a2 =
    a2 + impliedWord (p.coeff 1) (p.historyAt 0#32 0#32 0#32 1) 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg]
  ac_rfl

theorem w2_indep_a4_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 2 = p.w a2 0#32 0#32 2 := rfl

def b3 (p : DualQ0LinearA6_21) (a2 : Word) : Word := p.w a2 0#32 0#32 3

theorem w3_eq_a4_add_b3 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 3 = a4 + p.b3 a2 := by
  change impliedWord (p.coeff 3) (p.historyAt a2 0#32 0#32 3) a4 =
    a4 + impliedWord (p.coeff 3) (p.historyAt a2 0#32 0#32 3) 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg]
  ac_rfl

theorem w4_indep_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 4 = p.w a2 a4 0#32 4 := rfl

theorem w14_indep (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 14 = p.w 0#32 0#32 0#32 14 := rfl
theorem w16_indep (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 16 = p.w 0#32 0#32 0#32 16 := rfl
theorem w17_indep (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 17 = p.w 0#32 0#32 0#32 17 := rfl
theorem w18_indep (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 18 = p.w 0#32 0#32 0#32 18 := rfl
theorem w19_indep (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 19 = p.w 0#32 0#32 0#32 19 := rfl

-- Complement-kill cancellation in W[9]: independent of (a4, a6) and affine `-a2`
theorem w9_closed (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 9 =
      p.a10 - (bigSigma0 p.a9 + p.c) -
        (a2 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) + bigSigma1 0xffffffff#32 + p.coeff 9) := by
  have he9 : (~~~p.c) + (p.a9 - temp2 p.c p.c a6) = 0xffffffff#32 := p.e9_eq_allOnes a2 a4 a6
  change p.a10 - temp2 p.a9 p.c p.c -
      ((a2 + (a6 - temp2 (~~~p.c) a4 p.c)) +
        (bigSigma1 ((~~~p.c) + (p.a9 - temp2 p.c p.c a6)) +
          choose ((~~~p.c) + (p.a9 - temp2 p.c p.c a6))
            (a4 + (p.c - temp2 p.c a6 (~~~p.c)))
            (p.c + (p.c - temp2 a6 (~~~p.c) a4)) +
          p.coeff 9)) = _
  rw [he9, choose_allOnes, temp2_comp_middle, temp2_comp_right]
  have hm9 : majority p.a9 p.c p.c = p.c := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases p.a9.getLsbD i <;> cases p.c.getLsbD i <;> rfl
  simp only [temp2, hm9]
  have hsum :
      (a2 + (a6 - (bigSigma0 (~~~p.c) + a4))) +
        (bigSigma1 0xffffffff#32 + (a4 + (p.c - (bigSigma0 p.c + a6))) + p.coeff 9) =
      a2 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) + bigSigma1 0xffffffff#32 + p.coeff 9 := by
    calc
      (a2 + (a6 - (bigSigma0 (~~~p.c) + a4))) +
          (bigSigma1 0xffffffff#32 + (a4 + (p.c - (bigSigma0 p.c + a6))) + p.coeff 9)
          = (a6 + -a6) + (a4 + -a4) +
              (a2 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) +
                bigSigma1 0xffffffff#32 + p.coeff 9) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = _ := cancel_two_pairs a6 a4 _
  rw [hsum]

theorem w9_indep_a4_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 9 = p.w a2 0#32 0#32 9 := by
  rw [w9_closed, w9_closed]

theorem w9_affine_a2 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 9 = p.w 0#32 0#32 0#32 9 - a2 := by
  rw [w9_closed, w9_closed]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

def rhs16 (p : DualQ0LinearA6_21) : Word :=
  p.w 0#32 0#32 0#32 16 - smallSigma1 (p.w 0#32 0#32 0#32 14) -
    p.w 0#32 0#32 0#32 9 - p.w 0#32 0#32 0#32 0 - p.b1

theorem e16_indep_a4_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 16 = p.localRes a2 0#32 0#32 16 := by
  change p.w a2 a4 a6 16 -
      (smallSigma1 (p.w a2 a4 a6 14) + p.w a2 a4 a6 9 +
        smallSigma0 (p.w a2 a4 a6 1) + p.w a2 a4 a6 0) =
    p.w a2 0#32 0#32 16 -
      (smallSigma1 (p.w a2 0#32 0#32 14) + p.w a2 0#32 0#32 9 +
        smallSigma0 (p.w a2 0#32 0#32 1) + p.w a2 0#32 0#32 0)
  rw [w16_indep p a2 a4 a6, w16_indep p a2 0#32 0#32,
    w14_indep p a2 a4 a6, w14_indep p a2 0#32 0#32,
    w9_indep_a4_a6 p a2 a4 a6,
    w1_eq_a2_add_b1 p a2 a4 a6, w1_eq_a2_add_b1 p a2 0#32 0#32,
    w0_indep p a2 a4 a6, w0_indep p a2 0#32 0#32]

theorem e16_iff_q0_a2 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 16 = 0#32 ↔ sigma0Difference (a2 + p.b1) = p.rhs16 := by
  have heq :
      p.localRes a2 a4 a6 16 = p.rhs16 - sigma0Difference (a2 + p.b1) := by
    change p.w a2 a4 a6 16 -
        (smallSigma1 (p.w a2 a4 a6 14) + p.w a2 a4 a6 9 +
          smallSigma0 (p.w a2 a4 a6 1) + p.w a2 a4 a6 0) =
      p.rhs16 - sigma0Difference (a2 + p.b1)
    rw [w16_indep, w14_indep, w9_affine_a2, w1_eq_a2_add_b1, w0_indep]
    calc
      p.w 0#32 0#32 0#32 16 -
          (smallSigma1 (p.w 0#32 0#32 0#32 14) + (p.w 0#32 0#32 0#32 9 - a2) +
            smallSigma0 (a2 + p.b1) + p.w 0#32 0#32 0#32 0)
          = (p.b1 + -p.b1) +
              (p.w 0#32 0#32 0#32 16 -
                (smallSigma1 (p.w 0#32 0#32 0#32 14) + (p.w 0#32 0#32 0#32 9 - a2) +
                  smallSigma0 (a2 + p.b1) + p.w 0#32 0#32 0#32 0)) :=
            (cancel_one_pair p.b1 _).symm
      _ = p.rhs16 - sigma0Difference (a2 + p.b1) := by
            simp only [rhs16, sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add,
              BitVec.neg_neg]
            ac_rfl
  rw [heq, sub_eq_zero_iff, eq_comm]

-- Complement-kill cancellation in W[11] (for arbitrary free a10!): independent of a6 and affine `-a4`
theorem w11_closed (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 11 =
      p.a12 - temp2 p.a11 p.a10 p.a9 -
        (a4 + (p.c - bigSigma0 p.c) + (p.a10 - temp2 p.a9 p.c p.c) +
          bigSigma1 0xffffffff#32 + p.coeff 11) := by
  have he11 : p.c + (p.a11 - temp2 p.a10 p.a9 p.c) = 0xffffffff#32 := p.e11_eq_allOnes a2 a4 a6
  change p.a12 - temp2 p.a11 p.a10 p.a9 -
      ((a4 + (p.c - temp2 p.c a6 (~~~p.c))) +
        (bigSigma1 (p.c + (p.a11 - temp2 p.a10 p.a9 p.c)) +
          choose (p.c + (p.a11 - temp2 p.a10 p.a9 p.c))
            (a6 + (p.a10 - temp2 p.a9 p.c p.c))
            ((~~~p.c) + (p.a9 - temp2 p.c p.c a6)) +
          p.coeff 11)) = _
  rw [he11, choose_allOnes, temp2_comp_right]
  have hsum :
      (a4 + (p.c - (bigSigma0 p.c + a6))) +
        (bigSigma1 0xffffffff#32 + (a6 + (p.a10 - temp2 p.a9 p.c p.c)) + p.coeff 11) =
      a4 + (p.c - bigSigma0 p.c) + (p.a10 - temp2 p.a9 p.c p.c) +
        bigSigma1 0xffffffff#32 + p.coeff 11 := by
    calc
      (a4 + (p.c - (bigSigma0 p.c + a6))) +
          (bigSigma1 0xffffffff#32 + (a6 + (p.a10 - temp2 p.a9 p.c p.c)) + p.coeff 11)
          = (a6 + -a6) +
              (a4 + (p.c - bigSigma0 p.c) + (p.a10 - temp2 p.a9 p.c p.c) +
                bigSigma1 0xffffffff#32 + p.coeff 11) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = _ := cancel_one_pair a6 _
  rw [hsum]

theorem w11_indep_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 11 = p.w a2 a4 0#32 11 := by
  rw [w11_closed, w11_closed]

theorem w11_affine_a4 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 11 = p.w 0#32 0#32 0#32 11 - a4 := by
  rw [w11_closed, w11_closed]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

def rhs18 (p : DualQ0LinearA6_21) (a2 : Word) : Word :=
  p.w 0#32 0#32 0#32 18 - smallSigma1 (p.w 0#32 0#32 0#32 16) -
    p.w 0#32 0#32 0#32 11 - p.w a2 0#32 0#32 2 - p.b3 a2

theorem e18_indep_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 18 = p.localRes a2 a4 0#32 18 := by
  change p.w a2 a4 a6 18 -
      (smallSigma1 (p.w a2 a4 a6 16) + p.w a2 a4 a6 11 +
        smallSigma0 (p.w a2 a4 a6 3) + p.w a2 a4 a6 2) =
    p.w a2 a4 0#32 18 -
      (smallSigma1 (p.w a2 a4 0#32 16) + p.w a2 a4 0#32 11 +
        smallSigma0 (p.w a2 a4 0#32 3) + p.w a2 a4 0#32 2)
  rw [w18_indep p a2 a4 a6, w18_indep p a2 a4 0#32,
    w16_indep p a2 a4 a6, w16_indep p a2 a4 0#32,
    w11_indep_a6 p a2 a4 a6,
    w3_eq_a4_add_b3 p a2 a4 a6, w3_eq_a4_add_b3 p a2 a4 0#32,
    w2_indep_a4_a6 p a2 a4 a6, w2_indep_a4_a6 p a2 a4 0#32]

theorem e18_iff_q0_a4 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 18 = 0#32 ↔ sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2 := by
  have heq :
      p.localRes a2 a4 a6 18 = p.rhs18 a2 - sigma0Difference (a4 + p.b3 a2) := by
    change p.w a2 a4 a6 18 -
        (smallSigma1 (p.w a2 a4 a6 16) + p.w a2 a4 a6 11 +
          smallSigma0 (p.w a2 a4 a6 3) + p.w a2 a4 a6 2) =
      p.rhs18 a2 - sigma0Difference (a4 + p.b3 a2)
    rw [w18_indep, w16_indep, w11_affine_a4, w3_eq_a4_add_b3, w2_indep_a4_a6]
    exact q0_rearrange (p.w 0#32 0#32 0#32 18) (smallSigma1 (p.w 0#32 0#32 0#32 16))
      (p.w 0#32 0#32 0#32 11) (p.w a2 0#32 0#32 2) a4 (p.b3 a2) (smallSigma0 (a4 + p.b3 a2))
  rw [heq, sub_eq_zero_iff, eq_comm]

-- Exact linearity of W[12] and E19 in a6 (from e12 = 0 => choose 0 e11 e10 = e10 = a6 + C10)!
theorem w12_closed (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 12 =
      p.a13 - temp2 p.a12 p.a11 p.a10 -
        (0xffffffff#32 + ((a6 + (p.a10 - temp2 p.a9 p.c p.c)) + p.coeff 12)) := by
  have he12 : p.c + (p.a12 - temp2 p.a11 p.a10 p.a9) = 0#32 := p.e12_eq_zero a2 a4 a6
  have he9 : (~~~p.c) + (p.a9 - temp2 p.c p.c a6) = 0xffffffff#32 := p.e9_eq_allOnes a2 a4 a6
  change p.a13 - temp2 p.a12 p.a11 p.a10 -
      (((~~~p.c) + (p.a9 - temp2 p.c p.c a6)) +
        (bigSigma1 (p.c + (p.a12 - temp2 p.a11 p.a10 p.a9)) +
          choose (p.c + (p.a12 - temp2 p.a11 p.a10 p.a9))
            (p.c + (p.a11 - temp2 p.a10 p.a9 p.c))
            (a6 + (p.a10 - temp2 p.a9 p.c p.c)) +
          p.coeff 12)) = _
  rw [he12, he9, choose_zero]
  have hs0 : bigSigma1 0#32 = 0#32 := by decide
  rw [hs0, BitVec.zero_add]

theorem w12_affine_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 12 = p.w 0#32 0#32 0#32 12 - a6 := by
  rw [w12_closed, w12_closed]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

def right19_0 (p : DualQ0LinearA6_21) : Word :=
  p.w 0#32 0#32 0#32 19 - smallSigma1 (p.w 0#32 0#32 0#32 17) - p.w 0#32 0#32 0#32 12

/-- Closed-form 1-subtraction solution of `a6` from `E19 = 0`. -/
def solveA6 (p : DualQ0LinearA6_21) (a2 a4 : Word) : Word :=
  smallSigma0 (p.w a2 a4 0#32 4) + (a4 + p.b3 a2) - p.right19_0

theorem e19_iff_solveA6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 19 = 0#32 ↔ a6 = p.solveA6 a2 a4 := by
  have heq : p.localRes a2 a4 a6 19 = a6 - p.solveA6 a2 a4 := by
    change p.w a2 a4 a6 19 -
        (smallSigma1 (p.w a2 a4 a6 17) + p.w a2 a4 a6 12 +
          smallSigma0 (p.w a2 a4 a6 4) + p.w a2 a4 a6 3) =
      a6 - p.solveA6 a2 a4
    rw [w19_indep, w17_indep, w12_affine_a6, w4_indep_a6, w3_eq_a4_add_b3]
    simp only [solveA6, right19_0, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [heq, sub_eq_zero_iff]

/-- Full Round-21 equivalence for `DualQ0LinearA6_21`: `E16`, `E18`, `E19` collapse to
`q0(a2)`, `q0(a4)`, and 1-subtraction `solveA6`, leaving only `E17` and `E20` (`2^64` zero-RAM). -/
theorem dualQ0_linearA6_21_iff (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    (sigma0Difference (a2 + p.b1) = p.rhs16 ∧
      sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2 ∧
      a6 = p.solveA6 a2 a4 ∧
      p.localRes a2 a4 a6 17 = 0#32 ∧
      p.localRes a2 a4 a6 20 = 0#32) ↔
    (∀ i, i < 21 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
      state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 21 = p.target := by
  rw [← p.all_localRes_zero_iff_state_scheduled a2 a4 a6,
    ← p.e16_iff_q0_a2 a2 a4 a6, ← p.e18_iff_q0_a4 a2 a4 a6, ← p.e19_iff_solveA6 a2 a4 a6]
  constructor
  · rintro ⟨h16, h18, h19, h17, h20⟩ i hi16 hi21
    have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · exact h16
    · exact h17
    · exact h18
    · exact h19
    · exact h20
  · intro h
    exact ⟨h 16 (by decide) (by decide), h 18 (by decide) (by decide),
      h 19 (by decide) (by decide), h 17 (by decide) (by decide),
      h 20 (by decide) (by decide)⟩

end DualQ0LinearA6_21

/-! ## Section 2: Round-21 `ShiftedA7_21` (`+1`-Shifted Center, `2^64` Zero-RAM) -/

/-- Round-21 `+1`-shifted complement-kill slice: `a4 = a8 = a9 = c`, `a6 = ~~~c`,
`e10 = e12 = 0xffffffff`, `e13 = 0`, free `a1, a2, a11`. -/
structure ShiftedA7_21 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  a1 : Word
  a2 : Word
  a11 : Word

namespace ShiftedA7_21

def a10 (p : ShiftedA7_21) : Word :=
  0xffffffff#32 + (bigSigma0 p.c + p.c) - (~~~p.c)

def a12 (p : ShiftedA7_21) : Word :=
  0xffffffff#32 + temp2 p.a11 p.a10 p.c - p.c

def a13 (p : ShiftedA7_21) : Word :=
  temp2 p.a12 p.a11 p.a10 - p.c

def a (p : ShiftedA7_21) (a3 a5 a7 : Word) : Nat → Word
  | 0 => (historyOf p.initial).x0
  | 1 => p.a1
  | 2 => p.a2
  | 3 => a3
  | 4 => p.c
  | 5 => a5
  | 6 => ~~~p.c
  | 7 => a7
  | 8 => p.c
  | 9 => p.c
  | 10 => p.a10
  | 11 => p.a11
  | 12 => p.a12
  | 13 => p.a13
  | 14 => (historyOf p.target).x7
  | 15 => (historyOf p.target).x6
  | 16 => (historyOf p.target).x5
  | 17 => (historyOf p.target).x4
  | 18 => (historyOf p.target).x3
  | 19 => (historyOf p.target).x2
  | 20 => (historyOf p.target).x1
  | 21 => (historyOf p.target).x0
  | _ => 0#32

private def obs (p : ShiftedA7_21) (a3 a5 a7 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf p.initial) (7 - i)
  else p.a a3 a5 a7 (i - 7)

def historyAt (p : ShiftedA7_21) (a3 a5 a7 : Word) (i : Nat) : History :=
  let v := p.obs a3 a5 a7
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def e (p : ShiftedA7_21) (a3 a5 a7 : Word) (i : Nat) : Word :=
  (stateOf (p.historyAt a3 a5 a7 i)).e

def w (p : ShiftedA7_21) (a3 a5 a7 : Word) (i : Nat) : Word :=
  impliedWord (p.coeff i) (p.historyAt a3 a5 a7 i) (p.obs a3 a5 a7 (i + 8))

def seedBlock (p : ShiftedA7_21) (a3 a5 a7 : Word) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => p.w a3 a5 a7 i

def localRes (p : ShiftedA7_21) (a3 a5 a7 : Word) (i : Nat) : Word :=
  p.w a3 a5 a7 i -
    (smallSigma1 (p.w a3 a5 a7 (i - 2)) + p.w a3 a5 a7 (i - 7) +
      smallSigma0 (p.w a3 a5 a7 (i - 15)) + p.w a3 a5 a7 (i - 16))

theorem e10_eq_allOnes (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.e a3 a5 a7 10 = 0xffffffff#32 := by
  change (~~~p.c) + (p.a10 - temp2 p.c p.c a7) = 0xffffffff#32
  rw [temp2_eq_left, a10]
  exact selector_allOnes (~~~p.c) (bigSigma0 p.c + p.c)

theorem e12_eq_allOnes (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.e a3 a5 a7 12 = 0xffffffff#32 := by
  change p.c + (p.a12 - temp2 p.a11 p.a10 p.c) = 0xffffffff#32
  rw [a12]
  exact selector_allOnes p.c (temp2 p.a11 p.a10 p.c)

theorem e13_eq_zero (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.e a3 a5 a7 13 = 0#32 := by
  change p.c + (p.a13 - temp2 p.a12 p.a11 p.a10) = 0#32
  rw [a13]
  exact selector_zero p.c (temp2 p.a12 p.a11 p.a10)

private theorem state_eq_history (p : ShiftedA7_21) (a3 a5 a7 : Word) (i : Nat) :
    state (p.w a3 a5 a7) p.coeff p.initial i = stateOf (p.historyAt a3 a5 a7 i) := by
  induction i with
  | zero => exact (stateOf_historyOf p.initial).symm
  | succ i ih =>
    change step (p.coeff i) (p.w a3 a5 a7 i) (state (p.w a3 a5 a7) p.coeff p.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem trajectory_hits_target (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    state (p.w a3 a5 a7) p.coeff p.initial 21 = p.target := by
  have h21 : p.historyAt a3 a5 a7 21 = historyOf p.target := rfl
  exact (p.state_eq_history a3 a5 a7 21).trans
    ((congrArg stateOf h21).trans (stateOf_historyOf p.target))

private theorem expanded_word_eq (p : ShiftedA7_21) (a3 a5 a7 : Word)
    (hz : ∀ i, 16 ≤ i → i < 21 → p.localRes a3 a5 a7 i = 0#32)
    (i : Nat) (hi : i < 21) :
    word (p.seedBlock a3 a5 a7) i = p.w a3 a5 a7 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact (by
        simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
        p.w a3 a5 a7 i = _).symm

theorem all_localRes_zero_iff_state_scheduled (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    (∀ i, 16 ≤ i → i < 21 → p.localRes a3 a5 a7 i = 0#32) ↔
      (∀ i, i < 21 → word (p.seedBlock a3 a5 a7) i = p.w a3 a5 a7 i) ∧
        state (word (p.seedBlock a3 a5 a7)) p.coeff p.initial 21 = p.target := by
  constructor
  · exact fun hz => ⟨p.expanded_word_eq a3 a5 a7 hz,
      (state_eq_of_words_eq _ _ _ _ 21 (p.expanded_word_eq a3 a5 a7 hz)).trans
        (p.trajectory_hits_target a3 a5 a7)⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (p.seedBlock a3 a5 a7) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

theorem w1_indep (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 1 = p.w 0#32 0#32 0#32 1 := rfl

def b2 (p : ShiftedA7_21) : Word := p.w 0#32 0#32 0#32 2

theorem w2_eq_a3_add_b2 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 2 = a3 + p.b2 := by
  change impliedWord (p.coeff 2) (p.historyAt 0#32 0#32 0#32 2) a3 =
    a3 + impliedWord (p.coeff 2) (p.historyAt 0#32 0#32 0#32 2) 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg]
  ac_rfl

theorem w3_indep_a5_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 3 = p.w a3 0#32 0#32 3 := rfl

def b4 (p : ShiftedA7_21) (a3 : Word) : Word := p.w a3 0#32 0#32 4

theorem w4_eq_a5_add_b4 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 4 = a5 + p.b4 a3 := by
  change impliedWord (p.coeff 4) (p.historyAt a3 0#32 0#32 4) a5 =
    a5 + impliedWord (p.coeff 4) (p.historyAt a3 0#32 0#32 4) 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg]
  ac_rfl

theorem w5_indep_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 5 = p.w a3 a5 0#32 5 := rfl

theorem w15_indep (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 15 = p.w 0#32 0#32 0#32 15 := rfl
theorem w17_indep (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 17 = p.w 0#32 0#32 0#32 17 := rfl
theorem w18_indep (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 18 = p.w 0#32 0#32 0#32 18 := rfl
theorem w19_indep (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 19 = p.w 0#32 0#32 0#32 19 := rfl
theorem w20_indep (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 20 = p.w 0#32 0#32 0#32 20 := rfl

theorem w10_closed (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 10 =
      p.a11 - (bigSigma0 p.a10 + p.c) -
        (a3 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) + bigSigma1 0xffffffff#32 + p.coeff 10) := by
  have he10 : (~~~p.c) + (p.a10 - temp2 p.c p.c a7) = 0xffffffff#32 := p.e10_eq_allOnes a3 a5 a7
  change p.a11 - temp2 p.a10 p.c p.c -
      ((a3 + (a7 - temp2 (~~~p.c) a5 p.c)) +
        (bigSigma1 ((~~~p.c) + (p.a10 - temp2 p.c p.c a7)) +
          choose ((~~~p.c) + (p.a10 - temp2 p.c p.c a7))
            (a5 + (p.c - temp2 p.c a7 (~~~p.c)))
            (p.c + (p.c - temp2 a7 (~~~p.c) a5)) +
          p.coeff 10)) = _
  rw [he10, choose_allOnes, temp2_comp_middle, temp2_comp_right]
  have hm10 : majority p.a10 p.c p.c = p.c := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases p.a10.getLsbD i <;> cases p.c.getLsbD i <;> rfl
  simp only [temp2, hm10]
  have hsum :
      (a3 + (a7 - (bigSigma0 (~~~p.c) + a5))) +
        (bigSigma1 0xffffffff#32 + (a5 + (p.c - (bigSigma0 p.c + a7))) + p.coeff 10) =
      a3 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) + bigSigma1 0xffffffff#32 + p.coeff 10 := by
    calc
      (a3 + (a7 - (bigSigma0 (~~~p.c) + a5))) +
          (bigSigma1 0xffffffff#32 + (a5 + (p.c - (bigSigma0 p.c + a7))) + p.coeff 10)
          = (a7 + -a7) + (a5 + -a5) +
              (a3 - bigSigma0 (~~~p.c) + (p.c - bigSigma0 p.c) +
                bigSigma1 0xffffffff#32 + p.coeff 10) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = _ := cancel_two_pairs a7 a5 _
  rw [hsum]

theorem w10_indep_a5_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 10 = p.w a3 0#32 0#32 10 := by
  rw [w10_closed, w10_closed]

theorem w10_affine_a3 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 10 = p.w 0#32 0#32 0#32 10 - a3 := by
  rw [w10_closed, w10_closed]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

def rhs17 (p : ShiftedA7_21) : Word :=
  p.w 0#32 0#32 0#32 17 - smallSigma1 (p.w 0#32 0#32 0#32 15) -
    p.w 0#32 0#32 0#32 10 - p.w 0#32 0#32 0#32 1 - p.b2

theorem e17_indep_a5_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.localRes a3 a5 a7 17 = p.localRes a3 0#32 0#32 17 := by
  change p.w a3 a5 a7 17 -
      (smallSigma1 (p.w a3 a5 a7 15) + p.w a3 a5 a7 10 +
        smallSigma0 (p.w a3 a5 a7 2) + p.w a3 a5 a7 1) =
    p.w a3 0#32 0#32 17 -
      (smallSigma1 (p.w a3 0#32 0#32 15) + p.w a3 0#32 0#32 10 +
        smallSigma0 (p.w a3 0#32 0#32 2) + p.w a3 0#32 0#32 1)
  rw [w17_indep p a3 a5 a7, w17_indep p a3 0#32 0#32,
    w15_indep p a3 a5 a7, w15_indep p a3 0#32 0#32,
    w10_indep_a5_a7 p a3 a5 a7,
    w2_eq_a3_add_b2 p a3 a5 a7, w2_eq_a3_add_b2 p a3 0#32 0#32,
    w1_indep p a3 a5 a7, w1_indep p a3 0#32 0#32]

theorem e17_iff_q0_a3 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.localRes a3 a5 a7 17 = 0#32 ↔ sigma0Difference (a3 + p.b2) = p.rhs17 := by
  have heq :
      p.localRes a3 a5 a7 17 = p.rhs17 - sigma0Difference (a3 + p.b2) := by
    change p.w a3 a5 a7 17 -
        (smallSigma1 (p.w a3 a5 a7 15) + p.w a3 a5 a7 10 +
          smallSigma0 (p.w a3 a5 a7 2) + p.w a3 a5 a7 1) =
      p.rhs17 - sigma0Difference (a3 + p.b2)
    rw [w17_indep, w15_indep, w10_affine_a3, w2_eq_a3_add_b2, w1_indep]
    calc
      p.w 0#32 0#32 0#32 17 -
          (smallSigma1 (p.w 0#32 0#32 0#32 15) + (p.w 0#32 0#32 0#32 10 - a3) +
            smallSigma0 (a3 + p.b2) + p.w 0#32 0#32 0#32 1)
          = (p.b2 + -p.b2) +
              (p.w 0#32 0#32 0#32 17 -
                (smallSigma1 (p.w 0#32 0#32 0#32 15) + (p.w 0#32 0#32 0#32 10 - a3) +
                  smallSigma0 (a3 + p.b2) + p.w 0#32 0#32 0#32 1)) :=
            (cancel_one_pair p.b2 _).symm
      _ = p.rhs17 - sigma0Difference (a3 + p.b2) := by
            simp only [rhs17, sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add,
              BitVec.neg_neg]
            ac_rfl
  rw [heq, sub_eq_zero_iff, eq_comm]

theorem w12_closed (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 12 =
      p.a13 - temp2 p.a12 p.a11 p.a10 -
        (a5 + (p.c - bigSigma0 p.c) + (p.a11 - temp2 p.a10 p.c p.c) +
          bigSigma1 0xffffffff#32 + p.coeff 12) := by
  have he12 : p.c + (p.a12 - temp2 p.a11 p.a10 p.c) = 0xffffffff#32 := p.e12_eq_allOnes a3 a5 a7
  change p.a13 - temp2 p.a12 p.a11 p.a10 -
      ((a5 + (p.c - temp2 p.c a7 (~~~p.c))) +
        (bigSigma1 (p.c + (p.a12 - temp2 p.a11 p.a10 p.c)) +
          choose (p.c + (p.a12 - temp2 p.a11 p.a10 p.c))
            (a7 + (p.a11 - temp2 p.a10 p.c p.c))
            ((~~~p.c) + (p.a10 - temp2 p.c p.c a7)) +
          p.coeff 12)) = _
  rw [he12, choose_allOnes, temp2_comp_right]
  have hsum :
      (a5 + (p.c - (bigSigma0 p.c + a7))) +
        (bigSigma1 0xffffffff#32 + (a7 + (p.a11 - temp2 p.a10 p.c p.c)) + p.coeff 12) =
      a5 + (p.c - bigSigma0 p.c) + (p.a11 - temp2 p.a10 p.c p.c) +
        bigSigma1 0xffffffff#32 + p.coeff 12 := by
    calc
      (a5 + (p.c - (bigSigma0 p.c + a7))) +
          (bigSigma1 0xffffffff#32 + (a7 + (p.a11 - temp2 p.a10 p.c p.c)) + p.coeff 12)
          = (a7 + -a7) +
              (a5 + (p.c - bigSigma0 p.c) + (p.a11 - temp2 p.a10 p.c p.c) +
                bigSigma1 0xffffffff#32 + p.coeff 12) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = _ := cancel_one_pair a7 _
  rw [hsum]

theorem w12_indep_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 12 = p.w a3 a5 0#32 12 := by
  rw [w12_closed, w12_closed]

theorem w12_affine_a5 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 12 = p.w 0#32 0#32 0#32 12 - a5 := by
  rw [w12_closed, w12_closed]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

def rhs19 (p : ShiftedA7_21) (a3 : Word) : Word :=
  p.w 0#32 0#32 0#32 19 - smallSigma1 (p.w 0#32 0#32 0#32 17) -
    p.w 0#32 0#32 0#32 12 - p.w a3 0#32 0#32 3 - p.b4 a3

theorem e19_indep_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.localRes a3 a5 a7 19 = p.localRes a3 a5 0#32 19 := by
  change p.w a3 a5 a7 19 -
      (smallSigma1 (p.w a3 a5 a7 17) + p.w a3 a5 a7 12 +
        smallSigma0 (p.w a3 a5 a7 4) + p.w a3 a5 a7 3) =
    p.w a3 a5 0#32 19 -
      (smallSigma1 (p.w a3 a5 0#32 17) + p.w a3 a5 0#32 12 +
        smallSigma0 (p.w a3 a5 0#32 4) + p.w a3 a5 0#32 3)
  rw [w19_indep p a3 a5 a7, w19_indep p a3 a5 0#32,
    w17_indep p a3 a5 a7, w17_indep p a3 a5 0#32,
    w12_indep_a7 p a3 a5 a7,
    w4_eq_a5_add_b4 p a3 a5 a7, w4_eq_a5_add_b4 p a3 a5 0#32,
    w3_indep_a5_a7 p a3 a5 a7, w3_indep_a5_a7 p a3 a5 0#32]

theorem e19_iff_q0_a5 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.localRes a3 a5 a7 19 = 0#32 ↔ sigma0Difference (a5 + p.b4 a3) = p.rhs19 a3 := by
  have heq :
      p.localRes a3 a5 a7 19 = p.rhs19 a3 - sigma0Difference (a5 + p.b4 a3) := by
    change p.w a3 a5 a7 19 -
        (smallSigma1 (p.w a3 a5 a7 17) + p.w a3 a5 a7 12 +
          smallSigma0 (p.w a3 a5 a7 4) + p.w a3 a5 a7 3) =
      p.rhs19 a3 - sigma0Difference (a5 + p.b4 a3)
    rw [w19_indep, w17_indep, w12_affine_a5, w4_eq_a5_add_b4, w3_indep_a5_a7]
    exact q0_rearrange (p.w 0#32 0#32 0#32 19) (smallSigma1 (p.w 0#32 0#32 0#32 17))
      (p.w 0#32 0#32 0#32 12) (p.w a3 0#32 0#32 3) a5 (p.b4 a3) (smallSigma0 (a5 + p.b4 a3))
  rw [heq, sub_eq_zero_iff, eq_comm]

theorem w13_closed (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 13 =
      (historyOf p.target).x7 - temp2 p.a13 p.a12 p.a11 -
        (0xffffffff#32 + ((a7 + (p.a11 - temp2 p.a10 p.c p.c)) + p.coeff 13)) := by
  have he13 : p.c + (p.a13 - temp2 p.a12 p.a11 p.a10) = 0#32 := p.e13_eq_zero a3 a5 a7
  have he10 : (~~~p.c) + (p.a10 - temp2 p.c p.c a7) = 0xffffffff#32 := p.e10_eq_allOnes a3 a5 a7
  change (historyOf p.target).x7 - temp2 p.a13 p.a12 p.a11 -
      (((~~~p.c) + (p.a10 - temp2 p.c p.c a7)) +
        (bigSigma1 (p.c + (p.a13 - temp2 p.a12 p.a11 p.a10)) +
          choose (p.c + (p.a13 - temp2 p.a12 p.a11 p.a10))
            (p.c + (p.a12 - temp2 p.a11 p.a10 p.c))
            (a7 + (p.a11 - temp2 p.a10 p.c p.c)) +
          p.coeff 13)) = _
  rw [he13, he10, choose_zero]
  have hs0 : bigSigma1 0#32 = 0#32 := by decide
  rw [hs0, BitVec.zero_add]

theorem w13_affine_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 13 = p.w 0#32 0#32 0#32 13 - a7 := by
  rw [w13_closed, w13_closed]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

def right20_0 (p : ShiftedA7_21) : Word :=
  p.w 0#32 0#32 0#32 20 - smallSigma1 (p.w 0#32 0#32 0#32 18) - p.w 0#32 0#32 0#32 13

/-- Closed-form 1-subtraction solution of `a7` from `E20 = 0`. -/
def solveA7 (p : ShiftedA7_21) (a3 a5 : Word) : Word :=
  smallSigma0 (p.w a3 a5 0#32 5) + (a5 + p.b4 a3) - p.right20_0

theorem e20_iff_solveA7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.localRes a3 a5 a7 20 = 0#32 ↔ a7 = p.solveA7 a3 a5 := by
  have heq : p.localRes a3 a5 a7 20 = a7 - p.solveA7 a3 a5 := by
    change p.w a3 a5 a7 20 -
        (smallSigma1 (p.w a3 a5 a7 18) + p.w a3 a5 a7 13 +
          smallSigma0 (p.w a3 a5 a7 5) + p.w a3 a5 a7 4) =
      a7 - p.solveA7 a3 a5
    rw [w20_indep, w18_indep, w13_affine_a7, w5_indep_a7, w4_eq_a5_add_b4]
    simp only [solveA7, right20_0, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [heq, sub_eq_zero_iff]

/-- Full Round-21 equivalence for `ShiftedA7_21`: `E17`, `E19`, `E20` collapse to
`q0(a3)`, `q0(a5)`, and 1-subtraction `solveA7`, leaving only `E16` and `E18` (`2^64` zero-RAM). -/
theorem shiftedA7_21_iff (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    (sigma0Difference (a3 + p.b2) = p.rhs17 ∧
      sigma0Difference (a5 + p.b4 a3) = p.rhs19 a3 ∧
      a7 = p.solveA7 a3 a5 ∧
      p.localRes a3 a5 a7 16 = 0#32 ∧
      p.localRes a3 a5 a7 18 = 0#32) ↔
    (∀ i, i < 21 → word (p.seedBlock a3 a5 a7) i = p.w a3 a5 a7 i) ∧
      state (word (p.seedBlock a3 a5 a7)) p.coeff p.initial 21 = p.target := by
  rw [← p.all_localRes_zero_iff_state_scheduled a3 a5 a7,
    ← p.e17_iff_q0_a3 a3 a5 a7, ← p.e19_iff_q0_a5 a3 a5 a7, ← p.e20_iff_solveA7 a3 a5 a7]
  constructor
  · rintro ⟨h17, h19, h20, h16, h18⟩ i hi16 hi21
    have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · exact h16
    · exact h17
    · exact h18
    · exact h19
    · exact h20
  · intro h
    exact ⟨h 17 (by decide) (by decide), h 19 (by decide) (by decide),
      h 20 (by decide) (by decide), h 16 (by decide) (by decide),
      h 18 (by decide) (by decide)⟩

end ShiftedA7_21

/-! ## Section 3: Round-22 `R22PartialPeel` (`2^88` Time / `2^72` RAM Exact Structure) -/

/-- Round-22 `m = 9` separable slice with `a5 = a6 = a7 = 0`, `e9 = -1`, `e10 = 0`, `e14 = -1`. -/
structure R22PartialPeel where
  coeff : Nat → Word
  initial : State
  target : State

structure R22Left where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word

structure R22Right where
  a8 : Word
  a11 : Word
  a12 : Word
  a13 : Word

namespace R22PartialPeel

def a9 (R : R22Right) : Word :=
  0xffffffff#32 + temp2 R.a8 0#32 0#32

def a10 (R : R22Right) : Word :=
  temp2 (a9 R) R.a8 0#32

def a14 (R : R22Right) : Word :=
  0xffffffff#32 + temp2 R.a13 R.a12 R.a11 - a10 R

def a (c : R22PartialPeel) (L : R22Left) (R : R22Right) : Nat → Word
  | 0 => (historyOf c.initial).x0
  | 1 => L.a1
  | 2 => L.a2
  | 3 => L.a3
  | 4 => L.a4
  | 5 => 0#32
  | 6 => 0#32
  | 7 => 0#32
  | 8 => R.a8
  | 9 => a9 R
  | 10 => a10 R
  | 11 => R.a11
  | 12 => R.a12
  | 13 => R.a13
  | 14 => a14 R
  | 15 => (historyOf c.target).x7
  | 16 => (historyOf c.target).x6
  | 17 => (historyOf c.target).x5
  | 18 => (historyOf c.target).x4
  | 19 => (historyOf c.target).x3
  | 20 => (historyOf c.target).x2
  | 21 => (historyOf c.target).x1
  | 22 => (historyOf c.target).x0
  | _ => 0#32

private def obs (c : R22PartialPeel) (L : R22Left) (R : R22Right) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf c.initial) (7 - i)
  else c.a L R (i - 7)

def historyAt (c : R22PartialPeel) (L : R22Left) (R : R22Right) (i : Nat) : History :=
  let v := c.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def e (c : R22PartialPeel) (L : R22Left) (R : R22Right) (i : Nat) : Word :=
  (stateOf (c.historyAt L R i)).e

def w (c : R22PartialPeel) (L : R22Left) (R : R22Right) (i : Nat) : Word :=
  impliedWord (c.coeff i) (c.historyAt L R i) (c.obs L R (i + 8))

def seedBlock (c : R22PartialPeel) (L : R22Left) (R : R22Right) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => c.w L R i

def localRes (c : R22PartialPeel) (L : R22Left) (R : R22Right) (i : Nat) : Word :=
  c.w L R i -
    (smallSigma1 (c.w L R (i - 2)) + c.w L R (i - 7) +
      smallSigma0 (c.w L R (i - 15)) + c.w L R (i - 16))

theorem e9_eq_allOnes (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    c.e L R 9 = 0xffffffff#32 := by
  change 0#32 + (a9 R - temp2 R.a8 0#32 0#32) = 0xffffffff#32
  rw [a9]
  simpa only [BitVec.sub_zero] using selector_allOnes 0#32 (temp2 R.a8 0#32 0#32)

theorem e10_eq_zero (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    c.e L R 10 = 0#32 := by
  change 0#32 + (a10 R - temp2 (a9 R) R.a8 0#32) = 0#32
  rw [a10]
  simpa only [BitVec.sub_zero] using selector_zero 0#32 (temp2 (a9 R) R.a8 0#32)

theorem e14_eq_allOnes (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    c.e L R 14 = 0xffffffff#32 := by
  change a10 R + (a14 R - temp2 R.a13 R.a12 R.a11) = 0xffffffff#32
  rw [a14]
  exact selector_allOnes (a10 R) (temp2 R.a13 R.a12 R.a11)

private theorem state_eq_history (c : R22PartialPeel) (L : R22Left) (R : R22Right) (i : Nat) :
    state (c.w L R) c.coeff c.initial i = stateOf (c.historyAt L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf c.initial).symm
  | succ i ih =>
    change step (c.coeff i) (c.w L R i) (state (c.w L R) c.coeff c.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem trajectory22_hits_target (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    state (c.w L R) c.coeff c.initial 22 = c.target := by
  have h22 : c.historyAt L R 22 = historyOf c.target := rfl
  exact (c.state_eq_history L R 22).trans
    ((congrArg stateOf h22).trans (stateOf_historyOf c.target))

private theorem expanded_word_eq (c : R22PartialPeel) (L : R22Left) (R : R22Right)
    (hz : ∀ i, 16 ≤ i → i < 22 → c.localRes L R i = 0#32)
    (i : Nat) (hi : i < 22) :
    word (c.seedBlock L R) i = c.w L R i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact (by
        simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
        c.w L R i = _).symm

theorem all_localRes_zero_iff_state_scheduled_22 (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    (∀ i, 16 ≤ i → i < 22 → c.localRes L R i = 0#32) ↔
      (∀ i, i < 22 → word (c.seedBlock L R) i = c.w L R i) ∧
        state (word (c.seedBlock L R)) c.coeff c.initial 22 = c.target := by
  constructor
  · exact fun hz => ⟨c.expanded_word_eq L R hz,
      (state_eq_of_words_eq _ _ _ _ 22 (c.expanded_word_eq L R hz)).trans
        (c.trajectory22_hits_target L R)⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (c.seedBlock L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

-- Independence of early words `w[0..6]` from `R`, and late words `w[12..21]` from `L`
private theorem obs_small (c : R22PartialPeel) (L : R22Left) (R S : R22Right)
    (i : Nat) (hi : i ≤ 14) : c.obs L R i = c.obs L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 by omega)
    with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | simp only [obs, ite_eq_left h]

theorem words_0_to_6_indep_R (c : R22PartialPeel) (L : R22Left) (R S : R22Right)
    (i : Nat) (hi : i ≤ 6) : c.w L R i = c.w L S i := by
  simp (disch := omega) only [w, historyAt, obs_small c L R S]

private theorem a_indep_L (c : R22PartialPeel) (L M : R22Left) (R : R22Right)
    (i : Nat) (hi : 5 ≤ i) : c.a L R i = c.a M R i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 => rfl
  | _ + 23 => rfl

private theorem obs_large (c : R22PartialPeel) (L M : R22Left) (R : R22Right)
    (i : Nat) (hi : 12 ≤ i) : c.obs L R i = c.obs M R i := by
  rw [obs, obs, ite_eq_right (by omega), ite_eq_right (by omega),
    a_indep_L c L M R (i - 7) (by omega)]

theorem words_from_12_indep_L (c : R22PartialPeel) (L M : R22Left) (R : R22Right)
    (i : Nat) (hi : 12 ≤ i) : c.w L R i = c.w M R i := by
  simp (disch := omega) only [w, historyAt, obs_large c L M R]

-- Separability of bridge words W[9], W[10], W[11]
def w9Left (L : R22Left) : Word :=
  -(L.a2 + (L.a4 &&& ~~~L.a3))

def w9Right (c : R22PartialPeel) (R : R22Right) : Word :=
  -(R.a8 + bigSigma1 0xffffffff#32 + c.coeff 9)

theorem word9_separable (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    c.w L R 9 = w9Left L + w9Right c R := by
  have he9 : 0#32 + (a9 R - temp2 R.a8 0#32 0#32) = 0xffffffff#32 := c.e9_eq_allOnes L R
  have ha10 : a10 R - temp2 (a9 R) R.a8 0#32 = 0#32 := by
    rw [a10, BitVec.sub_self]
  have ht0 : temp2 0#32 0#32 0#32 = 0#32 := by decide
  have ht_l : temp2 0#32 L.a4 L.a3 = L.a4 &&& L.a3 := by
    have hs0 : bigSigma0 0#32 = 0#32 := by decide
    simp only [temp2, hs0, BitVec.zero_add, majority_zero_left]
  change a10 R - temp2 (a9 R) R.a8 0#32 -
      ((L.a2 + (0#32 - temp2 0#32 L.a4 L.a3)) +
        (bigSigma1 (0#32 + (a9 R - temp2 R.a8 0#32 0#32)) +
          choose (0#32 + (a9 R - temp2 R.a8 0#32 0#32))
            (L.a4 + (R.a8 - temp2 0#32 0#32 0#32))
            (L.a3 + (0#32 - temp2 0#32 0#32 L.a4)) +
          c.coeff 9)) =
    w9Left L + w9Right c R
  rw [he9, ha10, choose_allOnes, ht0, ht_l]
  have hpart : (L.a4 &&& L.a3) - L.a4 = -(L.a4 &&& ~~~L.a3) := and_sub_self L.a4 L.a3
  calc
    0#32 - ((L.a2 + (0#32 - (L.a4 &&& L.a3))) +
        (bigSigma1 0xffffffff#32 + (L.a4 + (R.a8 - 0#32)) + c.coeff 9))
        = ((L.a4 &&& L.a3) - L.a4) + (-L.a2 + -(R.a8 + bigSigma1 0xffffffff#32 + c.coeff 9)) := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero,
            BitVec.zero_add, BitVec.add_zero]
          ac_rfl
    _ = -(L.a4 &&& ~~~L.a3) + (-L.a2 + -(R.a8 + bigSigma1 0xffffffff#32 + c.coeff 9)) := by
          rw [hpart]
    _ = w9Left L + w9Right c R := by
          have hneg : -(L.a2 + (L.a4 &&& ~~~L.a3)) = -L.a2 + -(L.a4 &&& ~~~L.a3) := by
            rw [BitVec.neg_add, BitVec.sub_eq_add_neg]
          rw [w9Left, w9Right, hneg, ← BitVec.add_assoc,
            BitVec.add_comm (-(L.a4 &&& ~~~L.a3)) (-L.a2)]

def w10Left (L : R22Left) : Word :=
  -L.a3 - L.a4

def w10Right (c : R22PartialPeel) (R : R22Right) : Word :=
  R.a11 - temp2 (a10 R) (a9 R) R.a8 - R.a8 - c.coeff 10

theorem word10_separable (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    c.w L R 10 = w10Left L + w10Right c R := by
  have he10 : 0#32 + (a10 R - temp2 (a9 R) R.a8 0#32) = 0#32 := c.e10_eq_zero L R
  have ht0 : temp2 0#32 0#32 0#32 = 0#32 := by decide
  have ht04 : temp2 0#32 0#32 L.a4 = 0#32 := by
    have hs0 : bigSigma0 0#32 = 0#32 := by decide
    have hm : majority 0#32 0#32 L.a4 = 0#32 := majority_eq_left 0#32 L.a4
    simp only [temp2, hs0, hm, BitVec.zero_add]
  have hs10 : bigSigma1 0#32 = 0#32 := by decide
  change R.a11 - temp2 (a10 R) (a9 R) R.a8 -
      ((L.a3 + (0#32 - temp2 0#32 0#32 L.a4)) +
        (bigSigma1 (0#32 + (a10 R - temp2 (a9 R) R.a8 0#32)) +
          choose (0#32 + (a10 R - temp2 (a9 R) R.a8 0#32))
            (0#32 + (a9 R - temp2 R.a8 0#32 0#32))
            (L.a4 + (R.a8 - temp2 0#32 0#32 0#32)) +
          c.coeff 10)) =
    w10Left L + w10Right c R
  rw [he10, choose_zero, hs10, ht0, ht04]
  simp only [w10Left, w10Right, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.neg_zero, BitVec.add_zero]
  ac_rfl

theorem word11_separable (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    c.w L R 11 = c.w ⟨0, 0, 0, 0⟩ R 11 - L.a4 :=
  impliedWord_oldest (c.coeff 11) (c.historyAt ⟨0, 0, 0, 0⟩ R 11)
    (c.obs ⟨0, 0, 0, 0⟩ R 19) L.a4

def leftMid (i : Nat) (L : R22Left) : Word :=
  match i with
  | 16 => w9Left L
  | 17 => w10Left L
  | 18 => -L.a4
  | _ => 0#32

def rightMid (c : R22PartialPeel) (i : Nat) (R : R22Right) : Word :=
  match i with
  | 16 => w9Right c R
  | 17 => w10Right c R
  | _ => c.w ⟨0, 0, 0, 0⟩ R (i - 7)

def leftPart (c : R22PartialPeel) (i : Nat) (L : R22Left) : Word :=
  -(leftMid i L + smallSigma0 (c.w L ⟨0, 0, 0, 0⟩ (i - 15)) + c.w L ⟨0, 0, 0, 0⟩ (i - 16))

def rightPart (c : R22PartialPeel) (i : Nat) (R : R22Right) : Word :=
  c.w ⟨0, 0, 0, 0⟩ R i - (smallSigma1 (c.w ⟨0, 0, 0, 0⟩ R (i - 2)) + c.rightMid i R)

private theorem localRes_split (a b cL cR d e : Word) :
    a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- Exact 6-equation additive separation on Round 22 (`E16..E21`). -/
theorem localRes_separable_22 (c : R22PartialPeel) (L : R22Left) (R : R22Right)
    (i : Nat) (h16 : 16 ≤ i) (h21 : i ≤ 21) :
    c.localRes L R i = c.leftPart i L + c.rightPart i R := by
  unfold localRes leftPart rightPart
  rw [words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R i (by omega),
    words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R (i - 2) (by omega),
    words_0_to_6_indep_R c L R ⟨0, 0, 0, 0⟩ (i - 15) (by omega),
    words_0_to_6_indep_R c L R ⟨0, 0, 0, 0⟩ (i - 16) (by omega)]
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [leftMid, rightMid]
    rw [show 16 - 7 = 9 by rfl, word9_separable]; exact localRes_split ..
  · dsimp only [leftMid, rightMid]
    rw [show 17 - 7 = 10 by rfl, word10_separable]; exact localRes_split ..
  · dsimp only [leftMid, rightMid]
    have hw11 : c.w L R 11 = -L.a4 + c.w ⟨0, 0, 0, 0⟩ R 11 := by
      rw [word11_separable, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [show 18 - 7 = 11 by rfl, hw11]; exact localRes_split ..
  · dsimp only [leftMid, rightMid]
    rw [show 19 - 7 = 12 by rfl, words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R 12 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _
  · dsimp only [leftMid, rightMid]
    rw [show 20 - 7 = 13 by rfl, words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R 13 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _
  · dsimp only [leftMid, rightMid]
    rw [show 21 - 7 = 14 by rfl, words_from_12_indep_L c L ⟨0, 0, 0, 0⟩ R 14 (by decide)]
    simpa only [BitVec.zero_add] using localRes_split _ _ 0#32 _ _ _

/-- Full 22-round MITM equivalence across all 6 equations `E16..E21`. -/
theorem scheduled_target22_iff_left_eq_neg_right (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    (∀ i, 16 ≤ i → i < 22 → c.leftPart i L = -c.rightPart i R) ↔
      (∀ i, i < 22 → word (c.seedBlock L R) i = c.w L R i) ∧
        state (word (c.seedBlock L R)) c.coeff c.initial 22 = c.target := by
  rw [← c.all_localRes_zero_iff_state_scheduled_22 L R]
  constructor
  · intro h i h16 hi
    rw [c.localRes_separable_22 L R i h16 (by omega), add_eq_zero_iff_eq_neg]
    exact h i h16 hi
  · intro h i h16 hi
    exact (add_eq_zero_iff_eq_neg _ _).mp
      (by rw [← c.localRes_separable_22 L R i h16 (by omega)]; exact h i h16 hi)

/-- Exact amortized `k_L = 0` theorem: `L16` depends on `(a3, a4)` strictly through `a4 &&& ~~~a3`,
so each `q0(a2)` root instantaneously lifts to all `(a3, a4)` pairs sharing `a4 &&& ~~~a3` (`1.5^32` pairs). -/
theorem l16_depends_only_on_and_not (c : R22PartialPeel)
    (a1 a2 a3 a4 a3' a4' : Word)
    (h : a4 &&& ~~~a3 = a4' &&& ~~~a3') :
    c.leftPart 16 ⟨a1, a2, a3, a4⟩ = c.leftPart 16 ⟨a1, a2, a3', a4'⟩ := by
  have hw0 : c.w ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0⟩ 0 = c.w ⟨a1, a2, a3', a4'⟩ ⟨0, 0, 0, 0⟩ 0 := rfl
  have hw1 : c.w ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0⟩ 1 = c.w ⟨a1, a2, a3', a4'⟩ ⟨0, 0, 0, 0⟩ 1 := rfl
  change -(w9Left ⟨a1, a2, a3, a4⟩ + smallSigma0 (c.w ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0⟩ 1) +
      c.w ⟨a1, a2, a3, a4⟩ ⟨0, 0, 0, 0⟩ 0) =
    -(w9Left ⟨a1, a2, a3', a4'⟩ + smallSigma0 (c.w ⟨a1, a2, a3', a4'⟩ ⟨0, 0, 0, 0⟩ 1) +
      c.w ⟨a1, a2, a3', a4'⟩ ⟨0, 0, 0, 0⟩ 0)
  rw [w9Left, w9Left, h, hw0, hw1]

/-- Exact `e14 = 0xffffffff` collapse of `W[14]`: `choose 0xffffffff e13 e12 = e13` eliminates `e12`
(and hence `bigSigma0 R.a11`) completely from `W[14]`, enabling the `2^{15.88}` greedy bit-peel on `R16(a11)`. -/
theorem w14_e14_allOnes_indep_s0_a11 (c : R22PartialPeel) (L : R22Left) (R : R22Right) :
    c.w L R 14 =
      (historyOf c.target).x7 - temp2 (a14 R) R.a13 R.a12 -
        ((0#32 + (R.a11 - temp2 (a10 R) (a9 R) R.a8)) +
          (bigSigma1 0xffffffff#32 + (a9 R + (R.a13 - temp2 R.a12 R.a11 (a10 R))) +
            c.coeff 14)) := by
  have he14 : a10 R + (a14 R - temp2 R.a13 R.a12 R.a11) = 0xffffffff#32 := c.e14_eq_allOnes L R
  change (historyOf c.target).x7 - temp2 (a14 R) R.a13 R.a12 -
      ((0#32 + (R.a11 - temp2 (a10 R) (a9 R) R.a8)) +
        (bigSigma1 (a10 R + (a14 R - temp2 R.a13 R.a12 R.a11)) +
          choose (a10 R + (a14 R - temp2 R.a13 R.a12 R.a11))
            (a9 R + (R.a13 - temp2 R.a12 R.a11 (a10 R)))
            (R.a8 + (R.a12 - temp2 R.a11 (a10 R) (a9 R))) +
          c.coeff 14)) = _
  rw [he14, choose_allOnes]

/-- High-16-bit `Maj`-kill on `a14`: when `R.a13 >>> 16 = R.a12 >>> 16`, the majority term inside
`a14 R` is independent of `R.a11` on bits `16..31`. -/
theorem a14_maj_hi16_indep (R : R22Right) (h : R.a13 >>> 16 = R.a12 >>> 16) :
    majority R.a13 R.a12 R.a11 >>> 16 = R.a13 >>> 16 :=
  majority_hi16_indep_of_eq R.a13 R.a12 R.a11 h

end R22PartialPeel

end WordRecurrences.Step22PartialPeelFold
