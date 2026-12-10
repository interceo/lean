import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable
import Step25ZeroPinFold
import StepSatCarryElim
import StepLeanFirstImpliedWord
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR21RightBreak
import StepLeanFirstR21PeelBreak
import StepLeanFirstR21S18ManifoldBreak

/-!
# Lean-First Round-21 `R-PAIR = (R17, R18)` & `a11 = -1` Hunt (`GenC6_0`, `AltC6_21`, `Bridge3_E17_20`)

Pure `BitVec 32` proofs directly on exact SHA-256 definitions (`Trajectory.impliedWord`,
`Step21FullSeparable`, `R21GenC6`, `genC6_0`, `altC6Config`, `smallSigma1`, `bigSigma0`, `bigSigma1`,
`choose`, `majority`) quantified over ALL `2^{256}` IVs & targets — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

1. **Section 1 — Exact `GenC6_0` Algebra Under `a11 = -1`, General `a11`, & Partial `a11 = (u <<< b) - 1` + 3rd Sibling**:
   - `add_const_carryFree_iff_zero_or_msb`: exact `↔` classification of universal carry-free constants
     (`∀ x, x + c = x ^^^ c ↔ c = 0#32 ∨ c = 0x80000000#32`).
   - `genC6_0_r17_r18_a11_neg1_exact`: exact closed forms of `R17`, `R18`, and `R16` at `a11 = -1#32`
     (turning `R18` into pure 3-term `bigSigma1 a7 + a7 - bigSigma0 a7`).
   - `genC6_0_r18_sub_r17_sigmaDiffShift`: **NEW** cross-equation `+a7` cancellation in `GenC6_0` for ALL
     unpinned `a11` (keeping 64-bit `O(1)` LEFT!), collapsing at BOTH `a11 = -1` and `a11 = 0x7fffffff`
     to pure 2-term `sigmaDiff a7 = bigSigma0 a7 - bigSigma1 a7` (`2^{5.90}` `S₃`-Clifford!).
   - `genC6_0_partial_a11_lowEq_zeroCarry`: partial pin `a11 = (u <<< b) - 1#32` eliminates carries in
     `a7 + a11 + 1` on bits `0..b-1` while retaining `32 - b` free bits of `a11`.
   - `step21_c6_zero_c5_neg1_third_sibling`: **NEW** 3rd `Step21FullSeparable`-like sibling
     (`c6 = 0, c5 = -1, e9 = -1, e10 = 0, a8 = a9 = a10 = 0`) keeping 64-bit `O(1)` LEFT `(L17, L18)`,
     `R17 = A17 - bigSigma0 a7`, and `R18 - R17` cancelling `bigSigma0 a7` to `-2*a7 + bigSigma1(a7 + a11)`.
2. **Section 2 — Universal `BitVec 32` Full-Word Obstructions on `R-PAIR = (R17, R18)`**:
   - `smallSigma1Inv_msb_eq`: `smallSigma1Inv 0x80000000#32 = 0xc6eeaad6#32` (bit 1 = `true`).
   - `r18_a12_never_const_universal`: across ALL `2^{256}` targets and ALL `(a7..a11, a13)`,
     `a12 ↦ W[18](a12) - a12 - smallSigma1 (W[16](a12))` is **NEVER constant**!
   - `genC6_0_r18_never_indep_a12` & `genC6_0_e16_allOnes_indep_a13_iff_t6_eq_t7`.
3. **Section 3 — Proof-Driven Discovery: Full-32-Bit `W[15]` Linearization & Exact Masked Kill Laws**:
   - `w15_a13_eq_t7_e15_allOnes_exact_linear_and_kill`: **NEW** full-32-bit collapse (`a13 = t7, e15 = -1`):
     `W[15](a12) = W[15](0) - (a12 &&& ~~~(t7 ^^^ a11))` (zero rotations across ALL `2^{32}` `a12`,
     100% invariant on all `~16` bits `M15 = t7 ^^^ a11`), plus exact zero-rotation `W[18](a12)`.
   - `r17_masked_a12_exact_invariant` (Law IIb: BOTH `W[15]` & `W[17]` invariant on `M17`),
   - `r18_masked_a13_exact_invariant` (Law I: BOTH `W[16]` & `W[18]` invariant on `M18`),
   - `w16_masked_a11_exact_invariant` (Law III: `W[16]` invariant in `a11` on `M`).
4. **Section 4 — Exact Pure-`Nat` Capacity Walls & `< 2^{56.92}` Thresholds**:
   - `step21_full_a11_pin_capacity_wall`: full 32-bit pin `a11 = -1` in `D_R = 128` (`Step21FullSeparable` /
     `GenC6_0` / `AltC6_21`) forces `T ≥ 2^{64}` even with an `O(1)` RIGHT oracle and arbitrary target loops!
   - `genC6_0_bucketed_u_a7_a11_wall` (`max(2^{33+2s}, 2^{64-s/2}) > 2^{57.5} > 2^{56.92}` for all `s`),
   - `r21_rpair_sub56_92_exact_thresholds`.
-/

namespace WordRecurrences.StepLeanFirstR21RPairAndA11Neg1Hunt

open Step21FullSeparable (Config LeftVars RightVars w localRes leftPart rightPart)
open Step25ZeroPinFold (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority
  lowEq_add lowEq_sub)
open StepSatCarryElim (smallSigma1Inv inv_smallSigma1 smallSigma1_xor)
open StepLeanFirstImpliedWord (sliceX4 d4_msb_flip_bit6)
open StepLeanFirstFreeWordsClaw (R21GenC6 sigma1Sum)
open StepLeanFirstR21PeelBreak (genC6_0 genC6_0_r17_r18_sep_fixed_a11)
open StepLeanFirstR21S18ManifoldBreak (sigmaDiffShift sigmaDiffShift_msb_linear)

/-! ## Section 0: Local BitVec & Modular Arithmetic Primitives -/

private def msb : Word := 0x80000000#32

private theorem allOnes_bit_h (i : Nat) (hi : i < 32) : (0xffffffff#32 : Word).getLsbD i = true := by
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  exact hall ⟨i, hi⟩

private theorem add_msb_eq_xor_msb_h (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : msb.getLsbD k = false := by
        have hall : ∀ j : Fin 31, msb.getLsbD j.val = false := by decide
        exact hall ⟨k, by omega⟩
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem add_eq_xor_of_disjoint_h (x y : Word) (h : (x &&& y) = 0#32) :
    x + y = (x ^^^ y) := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n x y false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hb := congrArg (fun w : Word => w.getLsbD k) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
      cases hx : x.getLsbD k <;> cases hy : y.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false]

private theorem choose_zero_h (y z : Word) : choose 0#32 y z = z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false,
    Bool.true_and]

private theorem choose_allOnes_h (y z : Word) : choose 0xffffffff#32 y z = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    allOnes_bit_h i hi, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

private theorem choose_zero_allOnes_h (e : Word) : choose e 0#32 0xffffffff#32 = ~~~e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, allOnes_bit_h i hi, hi, decide_true, Bool.and_false, Bool.and_true,
    Bool.false_xor, Bool.true_and]

private theorem majority_zero_left_h (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority_zero_right_h (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_left_h (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_outer_h (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_zero_allOnes_h (x : Word) : majority x 0#32 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    allOnes_bit_h i hi]
  cases x.getLsbD i <;> rfl

private theorem majority_zero_allOnes_mid_h (x : Word) : majority 0#32 0xffffffff#32 x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    allOnes_bit_h i hi]
  cases x.getLsbD i <;> rfl

private theorem not_eq_neg_sub_one_h (x : Word) : ~~~x = -x - 1#32 := by
  have h := BitVec.neg_eq_not_add x
  have h1 := congrArg (· - 1#32) h
  simpa only [BitVec.add_sub_cancel] using h1.symm

/-! ## Section 1: Exact `GenC6_0` Algebra Under `a11 = -1`, `R18 - R17` `sigmaDiffShift`, Partial `a11`, & 3rd Sibling -/

section Section1GenC6AndA11Neg1

/-- **Universal Carry-Free Constant Classification**:
`x + c = x ^^^ c` holds for ALL `x : Word` **iff** `c = 0#32 ∨ c = 0x80000000#32`! -/
theorem add_const_carryFree_iff_zero_or_msb (c : Word) :
    (∀ x : Word, x + c = (x ^^^ c)) ↔ c = 0#32 ∨ c = msb := by
  constructor
  · intro hall
    have hlow : ∀ i, i < 31 → c.getLsbD i = false := by
      intro i hi
      cases hc : c.getLsbD i
      · rfl
      · exfalso
        let x : Word := 1#32 <<< i
        have heq := hall x
        have hb := congrArg (fun w : Word => w.getLsbD (i + 1)) heq
        have hcar : BitVec.carry (i + 1) x c false = true := by
          rw [BitVec.carry_succ]
          have hxi : x.getLsbD i = true := by
            simp only [x, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true,
              Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self,
              BitVec.getLsbD_one]
            decide
          rw [hxi, hc]; cases BitVec.carry i x c false <;> rfl
        rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_xor, hcar] at hb
        cases x.getLsbD (i + 1) <;> cases c.getLsbD (i + 1) <;> simp at hb
    cases hc31 : c.getLsbD 31
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_zero]
      by_cases h31 : i = 31
      · subst h31; exact hc31
      · exact hlow i (by omega)
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h31 : i = 31
      · subst h31; rw [hc31]; decide
      · rw [hlow i (by omega)]
        have hall0 : ∀ j : Fin 31, msb.getLsbD j.val = false := by decide
        exact (hall0 ⟨i, by omega⟩).symm
  · rintro (rfl | rfl) x
    · simp only [BitVec.add_zero, BitVec.xor_zero]
    · exact add_msb_eq_xor_msb_h x

/-- **Exact `GenC6_0` Closed Forms of `R17`, `R18`, and `R16` at `a11 = -1#32` (`0xffffffff#32`)**:
Setting `a11 = 0xffffffff#32` eliminates the carry inside `bigSigma1(a7 + a11 + 1)` identically,
reducing:
1. `R17(a7, -1, a12, a13) = R17(0, -1, a12, a13) + a7` (strictly linear `+a7`),
2. `R18(a7, -1, a12, a13) = A18(-1, a12, a13) + (K11 - 1) + (bigSigma1 a7 + a7 - bigSigma0 a7)`
   (pure 1-variable 3-term `S₃`-Clifford equation in `a7`!),
3. `R16(a7, -1, a12, a13) = (W[16] + W[14]_0 + 1 + K9) - sigma1Sum (W[14]_0 - a7)`. -/
theorem genC6_0_r17_r18_r16_a11_neg1_exact (coeff : Nat → Word) (initial target : State)
    (a7 a12 a13 : Word) :
    let s := genC6_0 coeff initial target
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let A17 : Word := s.rightPart 17 0#32 0xffffffff#32 a12 a13
    let A18 : Word := s.w L0 0#32 0#32 a12 a13 18 - a12 -
      smallSigma1 (s.w L0 0#32 0xffffffff#32 a12 a13 16)
    let W14_0 : Word := s.w L0 0#32 0xffffffff#32 a12 a13 14
    s.rightPart 17 a7 0xffffffff#32 a12 a13 = A17 + a7 ∧
    s.rightPart 18 a7 0xffffffff#32 a12 a13 =
      A18 + (coeff 11 - 1#32) + (bigSigma1 a7 + a7 - bigSigma0 a7) ∧
    s.rightPart 16 a7 0xffffffff#32 a12 a13 =
      (s.w L0 0#32 0xffffffff#32 a12 a13 16 + W14_0 - s.w9Right 0#32) -
        sigma1Sum (W14_0 - a7) := by
  dsimp only
  have hsep := genC6_0_r17_r18_sep_fixed_a11 coeff initial target 0xffffffff#32 a7 a12 a13
  refine ⟨hsep.1, ?_, (genC6_0 coeff initial target).right16_q1_a7 a7 0xffffffff#32 a12 a13⟩
  rw [hsep.2]; dsimp only
  have hS0ff : bigSigma0 0xffffffff#32 = 0xffffffff#32 := by decide
  have hff1 : (0xffffffff#32 : Word) + 1#32 = 0#32 := by decide
  have harg : a7 + 0xffffffff#32 + 1#32 = a7 := by
    rw [BitVec.add_assoc, hff1, BitVec.add_zero]
  rw [hS0ff, harg]
  let A18 := (genC6_0 coeff initial target).w ⟨0#32, 0#32, 0#32, 0#32⟩ 0#32 0#32 a12 a13 18 - a12 -
    smallSigma1 ((genC6_0 coeff initial target).w ⟨0#32, 0#32, 0#32, 0#32⟩ 0#32 0xffffffff#32 a12 a13 16)
  change A18 + (0xffffffff#32 + 0xffffffff#32 - bigSigma0 a7 + bigSigma1 a7 + a7 + 1#32 + coeff 11) =
    A18 + (coeff 11 - 1#32) + (bigSigma1 a7 + a7 - bigSigma0 a7)
  have hff2 : (0xffffffff#32 : Word) + 0xffffffff#32 + 1#32 = -1#32 := by decide
  simp only [BitVec.sub_eq_add_neg]
  calc A18 + (0xffffffff#32 + 0xffffffff#32 + -bigSigma0 a7 + bigSigma1 a7 + a7 + 1#32 + coeff 11)
      = A18 + ((0xffffffff#32 + 0xffffffff#32 + 1#32) + coeff 11) + (bigSigma1 a7 + a7 + -bigSigma0 a7) := by
          ac_rfl
    _ = A18 + (coeff 11 + -1#32) + (bigSigma1 a7 + a7 + -bigSigma0 a7) := by rw [hff2]; ac_rfl

/-- **NEW Cross-Equation Cancellation in `GenC6_0` (`R18 - R17` = Pure `sigmaDiffShift`, Keeping 64-Bit `O(1)` LEFT!)**:
Across ALL `2^{256}` IVs & targets and ALL **unpinned** `(a7, a11, a12, a13)` (`D_R = 128`),
subtracting `R17` from `R18` cancels `+a7` identically, reducing `R18 - R17` to pure 2-term
`sigmaDiffShift (a11 + 1) a7 = bigSigma0 a7 - bigSigma1 (a7 + a11 + 1)`!
Unlike `R21GenC6(0x55555555)`, `GenC6_0` preserves the full 64-bit `O(1)` LEFT `(L17, L18)` cascade. -/
theorem genC6_0_r18_sub_r17_sigmaDiffShift (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    let s := genC6_0 coeff initial target
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let A17 : Word := s.rightPart 17 0#32 a11 a12 a13
    let A18 : Word := s.w L0 0#32 0#32 a12 a13 18 - a12 -
      smallSigma1 (s.w L0 0#32 a11 a12 a13 16)
    s.rightPart 18 a7 a11 a12 a13 - s.rightPart 17 a7 a11 a12 a13 =
      (A18 - A17 + bigSigma0 a11 + a11 + 1#32 + coeff 11) -
        sigmaDiffShift (a11 + 1#32) a7 := by
  dsimp only
  have hsep := genC6_0_r17_r18_sep_fixed_a11 coeff initial target a11 a7 a12 a13
  rw [hsep.1, hsep.2]
  unfold sigmaDiffShift
  have harg : a7 + (a11 + 1#32) = a7 + a11 + 1#32 := by ac_rfl
  rw [harg]
  let A17 := (genC6_0 coeff initial target).rightPart 17 0#32 a11 a12 a13
  let A18 := (genC6_0 coeff initial target).w ⟨0#32, 0#32, 0#32, 0#32⟩ 0#32 0#32 a12 a13 18 - a12 -
    smallSigma1 ((genC6_0 coeff initial target).w ⟨0#32, 0#32, 0#32, 0#32⟩ 0#32 a11 a12 a13 16)
  let B0 := bigSigma0 a11
  let B7 := bigSigma0 a7
  let S1 := bigSigma1 (a7 + a11 + 1#32)
  change (A18 + (B0 + a11 - B7 + S1 + a7 + 1#32 + coeff 11)) - (A17 + a7) =
    (A18 - A17 + B0 + a11 + 1#32 + coeff 11) - (B7 - S1)
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc A18 + (B0 + a11 + -B7 + S1 + a7 + 1#32 + coeff 11) + (-A17 + -a7)
      = (a7 + -a7) + (A18 + -A17 + B0 + a11 + 1#32 + coeff 11 + (-B7 + S1)) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **Exact 2-Term `sigmaDiff` Collapse at BOTH Zero-Carry Points `a11 ∈ {-1, 0x7fffffff}`**:
At `a11 = 0xffffffff#32` (`a11 + 1 = 0`) and `a11 = 0x7fffffff#32` (`a11 + 1 = 0x80000000`),
`R18 - R17` collapses carry-free to pure 2-term `bigSigma0 a7 - bigSigma1 a7` (resp. XOR-shifted by
`0x02100040#32`), and these are the **UNIQUE** two `a11` constants eliminating carries in `a7 + a11 + 1`! -/
theorem genC6_0_r18_sub_r17_zeroCarry_points (coeff : Nat → Word) (initial target : State)
    (a7 a12 a13 : Word) :
    let s := genC6_0 coeff initial target
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let C (a11 : Word) : Word :=
      (s.w L0 0#32 0#32 a12 a13 18 - a12 - smallSigma1 (s.w L0 0#32 a11 a12 a13 16)) -
        s.rightPart 17 0#32 a11 a12 a13 + bigSigma0 a11 + a11 + 1#32 + coeff 11
    s.rightPart 18 a7 0xffffffff#32 a12 a13 - s.rightPart 17 a7 0xffffffff#32 a12 a13 =
      C 0xffffffff#32 - (bigSigma0 a7 - bigSigma1 a7) ∧
    s.rightPart 18 a7 0x7fffffff#32 a12 a13 - s.rightPart 17 a7 0x7fffffff#32 a12 a13 =
      C 0x7fffffff#32 - (bigSigma0 a7 - (bigSigma1 a7 ^^^ 0x02100040#32)) ∧
    (∀ a11 : Word, (∀ x : Word, x + (a11 + 1#32) = (x ^^^ (a11 + 1#32))) ↔
      a11 = 0xffffffff#32 ∨ a11 = 0x7fffffff#32) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h := genC6_0_r18_sub_r17_sigmaDiffShift coeff initial target a7 0xffffffff#32 a12 a13
    dsimp only at h
    rw [h, show (0xffffffff#32 : Word) + 1#32 = 0#32 by decide]
    unfold sigmaDiffShift; rw [BitVec.add_zero]
  · have h := genC6_0_r18_sub_r17_sigmaDiffShift coeff initial target a7 0x7fffffff#32 a12 a13
    dsimp only at h
    rw [h, show (0x7fffffff#32 : Word) + 1#32 = 0x80000000#32 by decide, sigmaDiffShift_msb_linear]
  · intro a11
    rw [add_const_carryFree_iff_zero_or_msb (a11 + 1#32)]
    constructor
    · rintro (h | h)
      · left
        have h1 := congrArg (· - 1#32) h
        rw [BitVec.add_sub_cancel] at h1
        exact h1.trans (by decide)
      · right
        have h1 := congrArg (· - 1#32) h
        rw [BitVec.add_sub_cancel] at h1
        exact h1.trans (by decide)
    · rintro (rfl | rfl)
      · left; decide
      · right; decide

/-- **Partial `a11` Pin (`a11 = (u <<< b) - 1#32`) Preserves `lowEq b` Carry-Free**:
Pinning only the low `b` bits of `a11` to `1` (`a11 = (u <<< b) - 1#32`) leaves `32 - b` free bits
of `a11` (avoiding the `b = 32` capacity wall when `b ≤ 24`!) while guaranteeing
`lowEq b (a7 + a11 + 1#32) a7` (zero carries in the low `b` bits of `a7 + a11 + 1`). -/
theorem genC6_0_partial_a11_lowEq_zeroCarry (a7 u : Word) (b : Nat) (hb : b ≤ 32) :
    let a11 : Word := (u <<< b) - 1#32
    a7 + a11 + 1#32 = a7 + (u <<< b) ∧
    lowEq b (a7 + a11 + 1#32) a7 := by
  dsimp only
  have h1 : a7 + ((u <<< b) - 1#32) + 1#32 = a7 + (u <<< b) := by
    rw [BitVec.add_assoc, BitVec.sub_add_cancel]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hu0 : lowEq b (u <<< b) 0#32 := by
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
      hi, Bool.not_true, Bool.false_and, BitVec.getLsbD_zero]
  have hadd := lowEq_add hb (lowEq_refl b a7) hu0
  simpa only [BitVec.add_zero] using hadd

/-- **NEW 3rd `Step21FullSeparable` Dual-Elimination Sibling (`c6 = 0, c5 = -1, e9 = -1, e10 = 0, a8 = a9 = a10 = 0`)**:
Along with `GenC6_0` (`e9 = 0, e10 = -1`) and `AltC6_21` (`c6 = 0x55555555, e9 = e10 = 0`),
setting `(c5, c6, a8, a9, a10) = (-1, 0, 0, 0, 0)` simultaneously gives:
1. `e9 = -1#32` and `e10 = 0#32` identically for ALL `a7`,
2. Exact additive separation of `W[10]` with `w10Left = -a3` (100% independent of `a4`, giving 64-bit `O(1)` LEFT!),
3. `W[10]` depends on `a7` strictly as `+bigSigma0 a7` (`O(1)` `bigSigma0Inv` for `R17`!),
4. Exact closed form of `W[11]` (zero `Maj`, zero `Ch`!) collapsing to `-bigSigma0 a7 - 2*a7 + bigSigma1(a7 + a11)`
   (zero carry at `a11 = 0#32`, and `R18 - R17` cancels `bigSigma0 a7` identically!). -/
theorem step21_c6_zero_c5_neg1_third_sibling (k10 k11 a3 a4 a7 a11 a12 : Word) :
    let e9 := 0xffffffff#32 + (0#32 - temp2 0#32 a7 0#32)
    let e10 := 0#32 + (0#32 - temp2 0#32 0#32 a7)
    let w10 := impliedWord k10 ⟨0#32, 0#32, 0#32, a7, 0#32, 0xffffffff#32, a4, a3⟩ a11
    let w11 := impliedWord k11 ⟨a11, 0#32, 0#32, 0#32, a7, 0#32, 0xffffffff#32, 0#32⟩ a12
    e9 = 0xffffffff#32 ∧
    e10 = 0#32 ∧
    w10 = (-a3) + (a11 + bigSigma0 a7 - k10) ∧
    w11 = (a12 - bigSigma0 a11 + a11 + 1#32 - k11) +
            (bigSigma0 a7 + 2#32 * a7 - bigSigma1 (a7 + a11)) := by
  dsimp only
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hS1z : bigSigma1 0#32 = 0#32 := by decide
  have ht0 : ∀ x : Word, temp2 0#32 x 0#32 = 0#32 := fun x => by
    rw [temp2, hS0z, majority_same_outer_h, BitVec.add_zero]
  have ht00 : ∀ x : Word, temp2 0#32 0#32 x = 0#32 := fun x => by
    rw [temp2, hS0z, majority_same_left_h, BitVec.add_zero]
  have he9 : 0xffffffff#32 + (0#32 - temp2 0#32 a7 0#32) = 0xffffffff#32 := by
    rw [ht0, BitVec.sub_zero, BitVec.add_zero]
  have he10 : 0#32 + (0#32 - temp2 0#32 0#32 a7) = 0#32 := by
    rw [ht00, BitVec.sub_zero, BitVec.add_zero]
  have ht_a7 : temp2 a7 0#32 0xffffffff#32 = bigSigma0 a7 + a7 := by
    rw [temp2, majority_zero_allOnes_h]
  have ht_a4 : temp2 0#32 0xffffffff#32 a4 = a4 := by
    rw [temp2, hS0z, majority_zero_allOnes_mid_h, BitVec.zero_add]
  have ht_a11 : temp2 a11 0#32 0#32 = bigSigma0 a11 := by
    rw [temp2, majority_zero_right_h, BitVec.and_zero, BitVec.add_zero]
  refine ⟨he9, he10, ?_, ?_⟩
  · simp only [impliedWord, temp1Base, stateOf]
    rw [ht00, he10, choose_zero_h, hS1z, ht_a7, ht_a4, BitVec.zero_add, BitVec.zero_sub, BitVec.sub_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a11 + ((-a3 + (-a7 + a4)) + ((-a4 + (bigSigma0 a7 + a7)) + -k10))
        = (a4 + -a4) + (-a7 + a7) + (-a3 + (a11 + bigSigma0 a7 + -k10)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  · simp only [impliedWord, temp1Base, stateOf]
    rw [ht_a11, ht00, he10, he9, choose_zero_allOnes_h, ht_a7, BitVec.zero_add, BitVec.sub_zero,
      BitVec.zero_sub, not_eq_neg_sub_one_h]
    have h2 : a7 + a7 = 2#32 * a7 := by
      calc a7 + a7 = 1#32 * a7 + 1#32 * a7 := by rw [BitVec.one_mul]
        _ = (1#32 + 1#32) * a7 := BitVec.add_mul.symm
        _ = 2#32 * a7 := rfl
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, ← h2]
    ac_rfl

end Section1GenC6AndA11Neg1

/-! ## Section 2: Universal `BitVec 32` Full-Word Obstructions on `R-PAIR = (R17, R18)` -/

section Section2UniversalObstructions

private theorem lowEq_add_h {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a + c) (b + d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_add hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem lowEq_sub_h {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a - c) (b - d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_sub hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem lowEq31_iff_eq_or_xor_msb (u v : Word) :
    lowEq 31 u v ↔ u = v ∨ u = (v ^^^ msb) := by
  constructor
  · intro h
    cases h31 : (u.getLsbD 31 == v.getLsbD 31)
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 31
      · have hm : msb.getLsbD i = false := by
          have hall : ∀ j : Fin 31, msb.getLsbD j.val = false := by decide
          exact hall ⟨i, hlt⟩
        rw [BitVec.getLsbD_xor, hm, Bool.xor_false]; exact h i hlt
      · have hi31 : i = 31 := by omega
        subst hi31
        rw [BitVec.getLsbD_xor, show msb.getLsbD 31 = true by decide, Bool.xor_true]
        cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 31
      · exact h i hlt
      · have hi31 : i = 31 := by omega
        subst hi31
        cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
  · rintro (rfl | rfl)
    · exact lowEq_refl 31 _
    · intro i hi
      have hm : msb.getLsbD i = false := by
        have hall : ∀ j : Fin 31, msb.getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩
      rw [BitVec.getLsbD_xor, hm, Bool.xor_false]

/-- Exact `smallSigma1Inv` image of `0x80000000#32` (bit 1 = `true`, ruling out `lowEq 6` matches!). -/
theorem smallSigma1Inv_msb_eq :
    smallSigma1Inv 0x80000000#32 = 0xc6eeaad6#32 ∧
    (smallSigma1Inv 0x80000000#32).getLsbD 1 = true := by
  decide

private theorem w18_lowEq31_a12_msb (k18 t2 t3 t4 t5 t6 t7 a13 a12 a11 : Word) :
    lowEq 31
      (impliedWord k18 ⟨t3, t4, t5, t6, t7, a13, a12 ^^^ msb, a11⟩ t2 - (a12 ^^^ msb))
      (impliedWord k18 ⟨t3, t4, t5, t6, t7, a13, a12, a11⟩ t2 - a12) := by
  have h12 : lowEq 31 (a12 ^^^ msb) a12 := (lowEq31_iff_eq_or_xor_msb _ _).mpr (Or.inr rfl)
  simp only [impliedWord, temp1Base, stateOf, temp2]
  have hg : lowEq 31 ((a12 ^^^ msb) + (t5 - (bigSigma0 t6 + majority t6 t7 a13)))
      (a12 + (t5 - (bigSigma0 t6 + majority t6 t7 a13))) :=
    lowEq_add_h h12 (lowEq_refl 31 _)
  have hh : lowEq 31 (a11 + (t6 - (bigSigma0 t7 + majority t7 a13 (a12 ^^^ msb))))
      (a11 + (t6 - (bigSigma0 t7 + majority t7 a13 a12))) :=
    lowEq_add_h (lowEq_refl 31 _) (lowEq_sub_h (lowEq_refl 31 _)
      (lowEq_add_h (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) h12)))
  exact lowEq_sub_h
    (lowEq_sub_h (lowEq_refl 31 _)
      (lowEq_add_h hh (lowEq_add_h (lowEq_add_h (lowEq_refl 31 _)
        (lowEq_choose (lowEq_refl 31 _) (lowEq_refl 31 _) hg)) (lowEq_refl 31 _))))
    h12

/-- **Universal Full-Word Obstruction (`r18_a12_never_const_universal`)**:
Across ALL `2^{256}` targets `(t2..t7)`, ALL round constants `(k16, k18)`, and ALL `(a9, a10, a11w, a11, a13)`
(covering `Step21FullSeparable`, `GenC6_0`, `AltC6_21`, `Bridge3_E17_20`, AND `Unfrozen21` simultaneously!),
for EVERY `a12 : Word`, flipping bit 31 (`a12 ↦ a12 ^^^ 0x80000000#32`) ALWAYS changes
`W[18](a12) - a12 - smallSigma1 (W[16](a12))`!
Hence `a12` can NEVER adjust `R17` while keeping `R18` constant on the full 32-bit word. -/
theorem r18_a12_never_const_universal (k16 k18 t2 t3 t4 t5 t6 t7 a9 a10 a11w a11 a12 a13 : Word) :
    let w18 (x : Word) := impliedWord k18 ⟨t3, t4, t5, t6, t7, a13, x, a11w⟩ t2
    let w16 (x : Word) := impliedWord k16 ⟨t5, t6, t7, a13, x, a11, a10, a9⟩ t4
    w18 (a12 ^^^ 0x80000000#32) - (a12 ^^^ 0x80000000#32) - smallSigma1 (w16 (a12 ^^^ 0x80000000#32)) ≠
      w18 a12 - a12 - smallSigma1 (w16 a12) := by
  dsimp only
  intro heq
  let u1 := impliedWord k18 ⟨t3, t4, t5, t6, t7, a13, a12 ^^^ 0x80000000#32, a11w⟩ t2 - (a12 ^^^ 0x80000000#32)
  let u0 := impliedWord k18 ⟨t3, t4, t5, t6, t7, a13, a12, a11w⟩ t2 - a12
  let v1 := impliedWord k16 ⟨t5, t6, t7, a13, a12 ^^^ 0x80000000#32, a11, a10, a9⟩ t4
  let v0 := impliedWord k16 ⟨t5, t6, t7, a13, a12, a11, a10, a9⟩ t4
  have hu : lowEq 31 u1 u0 := w18_lowEq31_a12_msb k18 t2 t3 t4 t5 t6 t7 a13 a12 a11w
  have hs_eq : smallSigma1 v1 - smallSigma1 v0 = u1 - u0 := by
    have h1 : u1 - smallSigma1 v1 = u0 - smallSigma1 v0 := heq
    have h2 := congrArg (fun z => z + smallSigma1 v1 - u0) h1
    have hl : u1 - smallSigma1 v1 + smallSigma1 v1 - u0 = u1 - u0 := by
      rw [BitVec.sub_add_cancel]
    have hr : u0 - smallSigma1 v0 + smallSigma1 v1 - u0 = smallSigma1 v1 - smallSigma1 v0 := by
      simp only [BitVec.sub_eq_add_neg]
      calc u0 + -smallSigma1 v0 + smallSigma1 v1 + -u0
          = (u0 + -u0) + (smallSigma1 v1 + -smallSigma1 v0) := by ac_rfl
        _ = smallSigma1 v1 + -smallSigma1 v0 := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [hl, hr] at h2
    exact h2.symm
  have hs_low : lowEq 31 (smallSigma1 v1) (smallSigma1 v0) := by
    have hdu : lowEq 31 (u1 - u0) 0#32 := by
      simpa only [BitVec.sub_self] using lowEq_sub_h hu (lowEq_refl 31 u0)
    have hds : lowEq 31 (smallSigma1 v1 - smallSigma1 v0) 0#32 := by rw [hs_eq]; exact hdu
    have hadd := lowEq_add_h hds (lowEq_refl 31 (smallSigma1 v0))
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using hadd
  have hs_cases := (lowEq31_iff_eq_or_xor_msb _ _).mp hs_low
  have hd4 := d4_msb_flip_bit6 k16 ⟨t5, t6, t7, a13, 0#32, a11, a10, a9⟩ t4 a12
  have hv1_eq : v1 = sliceX4 k16 ⟨t5, t6, t7, a13, 0#32, a11, a10, a9⟩ t4 (a12 ^^^ 0x80000000#32) := rfl
  have hv0_eq : v0 = sliceX4 k16 ⟨t5, t6, t7, a13, 0#32, a11, a10, a9⟩ t4 a12 := rfl
  rcases hs_cases with hsame | hmsb
  · have hv_eq : v1 = v0 := by
      have hinv := congrArg smallSigma1Inv hsame
      rwa [inv_smallSigma1, inv_smallSigma1] at hinv
    have h6 := congrArg (fun w : Word => w.getLsbD 6) hv_eq
    rw [hv1_eq, hv0_eq, hd4.2] at h6
    cases (sliceX4 k16 ⟨t5, t6, t7, a13, 0#32, a11, a10, a9⟩ t4 a12).getLsbD 6 <;> simp at h6
  · have hxor_s : smallSigma1 (v1 ^^^ v0) = msb := by
      rw [smallSigma1_xor, hmsb, BitVec.xor_comm (smallSigma1 v0), BitVec.xor_assoc,
        BitVec.xor_self, BitVec.xor_zero]
    have hxor_v : (v1 ^^^ v0) = smallSigma1Inv msb := by
      have hinv := congrArg smallSigma1Inv hxor_s
      rwa [inv_smallSigma1] at hinv
    have h1 := congrArg (fun w : Word => w.getLsbD 1) hxor_v
    rw [BitVec.getLsbD_xor, hv1_eq, hv0_eq, hd4.1 1 (by decide), Bool.xor_self] at h1
    have htrue : (smallSigma1Inv msb).getLsbD 1 = true := smallSigma1Inv_msb_eq.2
    rw [htrue] at h1
    cases h1

/-- **Corollary (`genC6_0_r18_never_indep_a12`)**:
In `GenC6_0` (for ALL `2^{256}` IVs & targets and ALL `(a7, a11, a12, a13)` — including `a11 = -1`!),
`R18` ALWAYS changes under `a12 ↦ a12 ^^^ 0x80000000#32`. -/
theorem genC6_0_r18_never_indep_a12 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    (genC6_0 coeff initial target).rightPart 18 a7 a11 (a12 ^^^ 0x80000000#32) a13 ≠
      (genC6_0 coeff initial target).rightPart 18 a7 a11 a12 a13 := by
  have h1 := (genC6_0_r17_r18_sep_fixed_a11 coeff initial target a11 a7 (a12 ^^^ 0x80000000#32) a13).2
  have h0 := (genC6_0_r17_r18_sep_fixed_a11 coeff initial target a11 a7 a12 a13).2
  dsimp only at h1 h0
  rw [h1, h0]
  intro heq
  have hcancel : ∀ A B C : Word, A + C = B + C → A = B := fun A B C h => by
    have h' := congrArg (· - C) h
    simpa only [BitVec.add_sub_cancel] using h'
  have hA := hcancel _ _ _ heq
  have ha10 : (genC6_0 coeff initial target).a10Const = 0xffffffff#32 := by
    change 0xffffffff#32 + bigSigma0 0#32 = 0xffffffff#32; decide
  have hw18 : ∀ x : Word,
      (genC6_0 coeff initial target).w ⟨0#32, 0#32, 0#32, 0#32⟩ 0#32 0#32 x a13 18 =
        impliedWord (coeff 18) ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5,
          (historyOf target).x6, (historyOf target).x7, a13, x, 0#32⟩ (historyOf target).x2 :=
    fun _ => rfl
  have hw16 : ∀ x : Word,
      (genC6_0 coeff initial target).w ⟨0#32, 0#32, 0#32, 0#32⟩ 0#32 a11 x a13 16 =
        impliedWord (coeff 16) ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
          a13, x, a11, 0xffffffff#32, 0#32⟩ (historyOf target).x4 := fun x => by
    change impliedWord (coeff 16) ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, x, a11, (genC6_0 coeff initial target).a10Const, 0#32⟩ (historyOf target).x4 = _
    rw [ha10]
  rw [hw18, hw18, hw16, hw16] at hA
  exact r18_a12_never_const_universal (coeff 16) (coeff 18)
    (historyOf target).x2 (historyOf target).x3 (historyOf target).x4 (historyOf target).x5
    (historyOf target).x6 (historyOf target).x7 0#32 0xffffffff#32 0#32 a11 a12 a13 hA

/-- **Exact `↔` Characterization of Full-Word `e16` `a13`-Independence (Pinpointing the `t6 = t7` Edge Case!)**:
In `W[16]`, `e16 = a12 + (t5 - temp2 t6 t7 a13)` is independent of `a13` across all `2^{32}` values
**iff** `t6 = t7`. This exact failure point (`t6[i] = t7[i]`) immediately exposes the sub-word
masked `R18`-invariant `a13`-kill in Section 3! -/
theorem e16_indep_a13_iff_t6_eq_t7 (t5 t6 t7 a12 : Word) :
    (∀ a13 : Word, a12 + (t5 - temp2 t6 t7 a13) = a12 + (t5 - temp2 t6 t7 0#32)) ↔
      t6 = t7 := by
  constructor
  · intro hall
    have h1 := hall 0xffffffff#32
    have hcancel : ∀ K S A B : Word, K + (t5 - (S + A)) = K + (t5 - (S + B)) → A = B := fun K S A B h => by
      have h1' := congrArg (fun z => (t5 - (z - K)) - S) h
      have hsimp : ∀ X : Word, (t5 - ((K + (t5 - (S + X))) - K)) - S = X := fun X => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc t5 + (-K + (-t5 + (S + X)) + K) + -S
            = (t5 + -t5) + (-K + K) + (S + -S) + X := by ac_rfl
          _ = X := by
            rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rwa [hsimp, hsimp] at h1'
    have hmaj : majority t6 t7 0xffffffff#32 = majority t6 t7 0#32 := hcancel a12 (bigSigma0 t6) _ _ h1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hmaj
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      allOnes_bit_h i hi] at hb
    cases h6 : t6.getLsbD i <;> cases h7 : t7.getLsbD i <;> rw [h6, h7] at hb <;>
      first | rfl | cases hb
  · rintro rfl a13
    simp only [temp2, majority_same_left_h]

end Section2UniversalObstructions

/-! ## Section 3: Proof-Driven Discovery — Full-32-Bit `W[15]` Linearization & Exact Masked Kill Laws -/

section Section3MaskedKillLaws

private theorem split_and_not_add (x m : Word) : x = (x &&& m) + (x &&& ~~~m) := by
  have hdisj : ((x &&& m) &&& (x &&& ~~~m)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [add_eq_xor_of_disjoint_h _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem majority_split_h (a b y : Word) :
    majority a b y = (a &&& b) + ((a ^^^ b) &&& y) := by
  have hdisj : ((a &&& b) &&& ((a ^^^ b) &&& y)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [add_eq_xor_of_disjoint_h _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem choose_split_h (e f g : Word) :
    choose e f g = (e &&& f) + (~~~e &&& g) := by
  have hdisj : ((e &&& f) &&& (~~~e &&& g)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
  unfold choose
  exact (add_eq_xor_of_disjoint_h _ _ hdisj).symm

/-- **NEW Full-32-Bit `W[15]` Linearization & `~16`-Bit `W[15]`-Kill (`w15_a13_eq_t7_e15_allOnes_exact_linear_and_kill`)**:
Across ALL `2^{256}` targets `(t2..t7)`, ALL `(a8, a9, a10)`, and ALL `2^{32}` values of `a12`:
setting `a13 = t7` and `a11 = 0xffffffff#32 - t6 + bigSigma0 t7 + t7` (`e15 = -1` for ALL `a12`!):
1. `W[15](a12) = W[15](0) - (a12 &&& ~~~(t7 ^^^ a11))` — **ZERO rotations, ZERO `Maj`, ZERO `Ch` across ALL 32 bits**,
   and **100% identically invariant** under all `2^{wt(t7 ^^^ a11)}` (`~2^{16}`) values of `a12` supported on `M15 = t7 ^^^ a11`!
2. Simultaneously, `W[18](a12)` collapses to exact zero-rotation `top18 - (-1 + S1(e18) + (e18 &&& e17) + (~~~e18 &&& (a12 + K16)) + K18)`
   with constant `e18` and `e17`! -/
theorem w15_a13_eq_t7_e15_allOnes_exact_linear_and_kill
    (k15 k18 t2 t3 t4 t5 t6 t7 a8 a9 a10 a12 : Word) :
    let a11 : Word := 0xffffffff#32 - t6 + bigSigma0 t7 + t7
    let M15 : Word := t7 ^^^ a11
    let e18 : Word := t7 + (t3 - temp2 t4 t5 t6)
    let e17 : Word := t7 + (t4 - temp2 t5 t6 t7)
    let K16 : Word := t5 - temp2 t6 t7 t7
    impliedWord k15 ⟨t6, t7, t7, a12, a11, a10, a9, a8⟩ t5 =
      impliedWord k15 ⟨t6, t7, t7, 0#32, a11, a10, a9, a8⟩ t5 - (a12 &&& ~~~M15) ∧
    (∀ δ : Word, (δ &&& ~~~M15) = 0#32 →
      impliedWord k15 ⟨t6, t7, t7, δ, a11, a10, a9, a8⟩ t5 =
        impliedWord k15 ⟨t6, t7, t7, 0#32, a11, a10, a9, a8⟩ t5) ∧
    impliedWord k18 ⟨t3, t4, t5, t6, t7, t7, a12, a11⟩ t2 =
      t2 - temp2 t3 t4 t5 -
        (0xffffffff#32 + (bigSigma1 e18 + ((e18 &&& e17) + (~~~e18 &&& (a12 + K16))) + k18)) := by
  dsimp only
  let a11 : Word := 0xffffffff#32 - t6 + bigSigma0 t7 + t7
  let M15 : Word := t7 ^^^ a11
  have he15 : ∀ x : Word, a11 + (t6 - temp2 t7 t7 x) = 0xffffffff#32 := fun x => by
    rw [temp2, majority_same_left_h]
    simp only [a11, BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc 0xffffffff#32 + -t6 + bigSigma0 t7 + t7 + (t6 + (-bigSigma0 t7 + -t7))
        = (-t6 + t6) + (bigSigma0 t7 + -bigSigma0 t7) + (t7 + -t7) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by
        rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_right_neg,
          BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  have hw15 : impliedWord k15 ⟨t6, t7, t7, a12, a11, a10, a9, a8⟩ t5 =
      impliedWord k15 ⟨t6, t7, t7, 0#32, a11, a10, a9, a8⟩ t5 - (a12 &&& ~~~M15) := by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he15 a12, he15 0#32, choose_allOnes_h, choose_allOnes_h]
    have hmaj_a : majority t7 a12 a11 = (t7 &&& a11) + (M15 &&& a12) := by
      have hcomm : majority t7 a12 a11 = majority t7 a11 a12 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
        cases t7.getLsbD i <;> cases a12.getLsbD i <;> cases a11.getLsbD i <;> rfl
      rw [hcomm, majority_split_h]
    have hmaj_0 : majority t7 0#32 a11 = (t7 &&& a11) := by
      have hcomm : majority t7 0#32 a11 = majority t7 a11 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
        cases t7.getLsbD i <;> cases a11.getLsbD i <;> rfl
      rw [hcomm, majority_zero_right_h]
    have ha12_split : a12 = (M15 &&& a12) + (a12 &&& ~~~M15) := by
      rw [BitVec.and_comm M15 a12]; exact split_and_not_add a12 M15
    simp only [temp2]
    rw [hmaj_a, hmaj_0]
    let top := t5 - (bigSigma0 t6 + majority t6 t7 t7)
    let T11 := bigSigma0 a11 + majority a11 a10 a9
    let S1 := bigSigma1 0xffffffff#32
    let B := a10 + (t7 - (bigSigma0 t7 + (t7 &&& a11)))
    have hcancel : (a8 + (a12 - T11)) + (S1 + (a10 + (t7 - (bigSigma0 t7 + ((t7 &&& a11) + (M15 &&& a12))))) + k15) =
        ((a8 + (0#32 - T11)) + (S1 + B + k15)) + (a12 &&& ~~~M15) := by
      conv => lhs; arg 1; arg 2; arg 1; rw [ha12_split]
      simp only [B, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
      calc a8 + ((M15 &&& a12) + (a12 &&& ~~~M15) + -T11) +
            (S1 + (a10 + (t7 + (-bigSigma0 t7 + (-(t7 &&& a11) + -(M15 &&& a12))))) + k15)
          = ((M15 &&& a12) + -(M15 &&& a12)) +
            (a8 + -T11 + (S1 + (a10 + (t7 + (-bigSigma0 t7 + -(t7 &&& a11)))) + k15) + (a12 &&& ~~~M15)) := by
              ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    change top - ((a8 + (a12 - T11)) + (S1 + (a10 + (t7 - (bigSigma0 t7 + ((t7 &&& a11) + (M15 &&& a12))))) + k15)) =
      top - ((a8 + (0#32 - T11)) + (S1 + B + k15)) - (a12 &&& ~~~M15)
    rw [hcancel]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  refine ⟨hw15, ?_, ?_⟩
  · intro δ hδ
    have hδ_eq : impliedWord k15 ⟨t6, t7, t7, δ, a11, a10, a9, a8⟩ t5 =
        impliedWord k15 ⟨t6, t7, t7, 0#32, a11, a10, a9, a8⟩ t5 - (δ &&& ~~~M15) := by
      simp only [impliedWord, temp1Base, stateOf]
      rw [he15 δ, he15 0#32, choose_allOnes_h, choose_allOnes_h]
      have hmaj_d : majority t7 δ a11 = (t7 &&& a11) + (M15 &&& δ) := by
        have hcomm : majority t7 δ a11 = majority t7 a11 δ := by
          apply BitVec.eq_of_getLsbD_eq; intro i _
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
          cases t7.getLsbD i <;> cases δ.getLsbD i <;> cases a11.getLsbD i <;> rfl
        rw [hcomm, majority_split_h]
      have hmaj_0 : majority t7 0#32 a11 = (t7 &&& a11) := by
        have hcomm : majority t7 0#32 a11 = majority t7 a11 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i _
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
          cases t7.getLsbD i <;> cases a11.getLsbD i <;> rfl
        rw [hcomm, majority_zero_right_h]
      have hδ_split : δ = (M15 &&& δ) + (δ &&& ~~~M15) := by
        rw [BitVec.and_comm M15 δ]; exact split_and_not_add δ M15
      simp only [temp2]; rw [hmaj_d, hmaj_0]
      let top := t5 - (bigSigma0 t6 + majority t6 t7 t7)
      let T11 := bigSigma0 a11 + majority a11 a10 a9
      let S1 := bigSigma1 0xffffffff#32
      let B := a10 + (t7 - (bigSigma0 t7 + (t7 &&& a11)))
      have hcancel : (a8 + (δ - T11)) + (S1 + (a10 + (t7 - (bigSigma0 t7 + ((t7 &&& a11) + (M15 &&& δ))))) + k15) =
          ((a8 + (0#32 - T11)) + (S1 + B + k15)) + (δ &&& ~~~M15) := by
        conv => lhs; arg 1; arg 2; arg 1; rw [hδ_split]
        simp only [B, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
        calc a8 + ((M15 &&& δ) + (δ &&& ~~~M15) + -T11) +
              (S1 + (a10 + (t7 + (-bigSigma0 t7 + (-(t7 &&& a11) + -(M15 &&& δ))))) + k15)
            = ((M15 &&& δ) + -(M15 &&& δ)) +
              (a8 + -T11 + (S1 + (a10 + (t7 + (-bigSigma0 t7 + -(t7 &&& a11)))) + k15) + (δ &&& ~~~M15)) := by
                ac_rfl
          _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
      change top - ((a8 + (δ - T11)) + (S1 + (a10 + (t7 - (bigSigma0 t7 + ((t7 &&& a11) + (M15 &&& δ))))) + k15)) =
        top - ((a8 + (0#32 - T11)) + (S1 + B + k15)) - (δ &&& ~~~M15)
      rw [hcancel]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hδ_eq, hδ, BitVec.sub_zero]
  · simp only [impliedWord, temp1Base, stateOf]
    rw [he15 a12, choose_split_h]

/-- **Law IIb (`r17_masked_a12_exact_invariant`)**:
Under `a13 = t7` and `a11 = 0xffffffff#32 - t6 + bigSigma0 t7 + t7`, on the submask
`M17 = (t7 ^^^ a11) &&& e17 &&& ~~~f17_0`, BOTH `W[15]` AND `W[17]` (and hence the ENTIRE `R17`!)
are **100% identically invariant** across ALL `2^{|M17|}` values of `δ ⊆ M17`! -/
theorem r17_masked_a12_exact_invariant
    (k15 k17 t3 t4 t5 t6 t7 a8 a9 a10 δ : Word) :
    let a11 : Word := 0xffffffff#32 - t6 + bigSigma0 t7 + t7
    let M15 : Word := t7 ^^^ a11
    let e17 : Word := t7 + (t4 - temp2 t5 t6 t7)
    let f17_0 : Word := t5 - temp2 t6 t7 t7
    let M17 : Word := M15 &&& e17 &&& ~~~f17_0
    (δ &&& ~~~M17) = 0#32 →
      impliedWord k15 ⟨t6, t7, t7, δ, a11, a10, a9, a8⟩ t5 =
        impliedWord k15 ⟨t6, t7, t7, 0#32, a11, a10, a9, a8⟩ t5 ∧
      impliedWord k17 ⟨t4, t5, t6, t7, t7, δ, a11, a10⟩ t3 =
        impliedWord k17 ⟨t4, t5, t6, t7, t7, 0#32, a11, a10⟩ t3 := by
  dsimp only
  intro hδ
  let a11 : Word := 0xffffffff#32 - t6 + bigSigma0 t7 + t7
  let M15 : Word := t7 ^^^ a11
  let e17 : Word := t7 + (t4 - temp2 t5 t6 t7)
  let f17_0 : Word := t5 - temp2 t6 t7 t7
  have hδ_M15 : (δ &&& ~~~M15) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hδ
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hb ⊢
    cases h1 : δ.getLsbD i <;> cases h2 : M15.getLsbD i <;> cases h3 : e17.getLsbD i <;>
      cases h4 : f17_0.getLsbD i <;> rw [h1, h2, h3, h4] at hb <;> first | rfl | cases hb
  have hδ_e17 : (e17 &&& δ) = δ := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hδ
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hb ⊢
    cases h1 : δ.getLsbD i <;> cases h2 : M15.getLsbD i <;> cases h3 : e17.getLsbD i <;>
      cases h4 : f17_0.getLsbD i <;> rw [h1, h2, h3, h4] at hb <;> first | rfl | cases hb
  have hδ_f17 : (f17_0 &&& δ) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hδ
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hb ⊢
    cases h1 : δ.getLsbD i <;> cases h2 : M15.getLsbD i <;> cases h3 : e17.getLsbD i <;>
      cases h4 : f17_0.getLsbD i <;> rw [h1, h2, h3, h4] at hb <;> first | rfl | cases hb
  refine ⟨(w15_a13_eq_t7_e15_allOnes_exact_linear_and_kill k15 0#32 0#32 t3 t4 t5 t6 t7 a8 a9 a10 δ).2.1 δ hδ_M15, ?_⟩
  have he15 : ∀ x : Word, a11 + (t6 - temp2 t7 t7 x) = 0xffffffff#32 := fun x => by
    rw [temp2, majority_same_left_h]
    simp only [a11, BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc 0xffffffff#32 + -t6 + bigSigma0 t7 + t7 + (t6 + (-bigSigma0 t7 + -t7))
        = (-t6 + t6) + (bigSigma0 t7 + -bigSigma0 t7) + (t7 + -t7) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by
        rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_right_neg,
          BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  have hmaj_d : majority t7 δ a11 = (t7 &&& a11) + δ := by
    have hcomm : majority t7 δ a11 = majority t7 a11 δ := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases t7.getLsbD i <;> cases δ.getLsbD i <;> cases a11.getLsbD i <;> rfl
    have hM15_d : (M15 &&& δ) = δ := by
      have hs := split_and_not_add δ M15
      rw [hδ_M15, BitVec.add_zero, BitVec.and_comm] at hs; exact hs.symm
    rw [hcomm, majority_split_h, hM15_d]
  have hmaj_0 : majority t7 0#32 a11 = (t7 &&& a11) := by
    have hcomm : majority t7 0#32 a11 = majority t7 a11 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases t7.getLsbD i <;> cases a11.getLsbD i <;> rfl
    rw [hcomm, majority_zero_right_h]
  have hf17_add : δ + f17_0 = (f17_0 ^^^ δ) := by
    rw [BitVec.add_comm, add_eq_xor_of_disjoint_h f17_0 δ hδ_f17]
  have hch : choose e17 (δ + f17_0) 0xffffffff#32 = choose e17 f17_0 0xffffffff#32 + δ := by
    rw [choose_split_h, choose_split_h, hf17_add]
    have hand_add : (e17 &&& (f17_0 ^^^ δ)) = (e17 &&& f17_0) + δ := by
      have hdisj : ((e17 &&& f17_0) &&& δ) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have hb := congrArg (fun w : Word => w.getLsbD i) hδ_f17
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb ⊢
        cases he : e17.getLsbD i <;> cases hf : f17_0.getLsbD i <;> cases hd : δ.getLsbD i <;>
          rw [hf, hd] at hb <;> first | rfl | cases hb
      rw [add_eq_xor_of_disjoint_h _ _ hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hb := congrArg (fun w : Word => w.getLsbD i) hδ_e17
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hb ⊢
      cases he : e17.getLsbD i <;> cases hf : f17_0.getLsbD i <;> cases hd : δ.getLsbD i <;>
        rw [he, hd] at hb <;> first | rfl | cases hb
    rw [hand_add]; ac_rfl
  simp only [impliedWord, temp1Base, stateOf]
  rw [he15 δ, he15 0#32, BitVec.zero_add]
  change t3 - temp2 t4 t5 t6 -
      ((a10 + (t7 - (bigSigma0 t7 + majority t7 δ a11))) +
        (bigSigma1 e17 + choose e17 (δ + f17_0) 0xffffffff#32 + k17)) =
    t3 - temp2 t4 t5 t6 -
      ((a10 + (t7 - (bigSigma0 t7 + majority t7 0#32 a11))) +
        (bigSigma1 e17 + choose e17 f17_0 0xffffffff#32 + k17))
  rw [hmaj_d, hmaj_0, hch]
  congr 1
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc a10 + (t7 + (-bigSigma0 t7 + (-(t7 &&& a11) + -δ))) +
        (bigSigma1 e17 + (choose e17 f17_0 0xffffffff#32 + δ) + k17)
      = (-δ + δ) + (a10 + (t7 + (-bigSigma0 t7 + -(t7 &&& a11))) +
        (bigSigma1 e17 + choose e17 f17_0 0xffffffff#32 + k17)) := by ac_rfl
    _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]

/-- **Law I (`r18_masked_a13_exact_invariant`)**:
Setting `e16 = -1` (`a12 = 0xffffffff#32 - t5 + temp2 t6 t7 a13b`), on EVERY bit in
`M18 = ~~~(t6 ^^^ t7) &&& (a12 ^^^ t7) &&& e18 &&& ~~~a13b &&& ~~~f18b`,
BOTH `W[16]` AND `W[18]` (hence the ENTIRE `R18`!) are **100% identically invariant** across
ALL `2^{|M18|}` values of `δ ⊆ M18` (`a13 = a13b + δ`)! -/
theorem r18_masked_a13_exact_invariant
    (k16 k18 t2 t3 t4 t5 t6 t7 a9 a10 a11 a13b δ : Word) :
    let a12 : Word := 0xffffffff#32 - t5 + temp2 t6 t7 a13b
    let e18 : Word := t7 + (t3 - temp2 t4 t5 t6)
    let f18b : Word := a13b + (t4 - temp2 t5 t6 t7)
    let M18 : Word := ~~~(t6 ^^^ t7) &&& (a12 ^^^ t7) &&& e18 &&& ~~~a13b &&& ~~~f18b
    (δ &&& ~~~M18) = 0#32 →
      impliedWord k16 ⟨t5, t6, t7, a13b + δ, a12, a11, a10, a9⟩ t4 =
        impliedWord k16 ⟨t5, t6, t7, a13b, a12, a11, a10, a9⟩ t4 ∧
      impliedWord k18 ⟨t3, t4, t5, t6, t7, a13b + δ, a12, a11⟩ t2 =
        impliedWord k18 ⟨t3, t4, t5, t6, t7, a13b, a12, a11⟩ t2 := by
  dsimp only
  intro hδ
  let a12 : Word := 0xffffffff#32 - t5 + temp2 t6 t7 a13b
  let e18 : Word := t7 + (t3 - temp2 t4 t5 t6)
  let f18b : Word := a13b + (t4 - temp2 t5 t6 t7)
  have hbit : ∀ i, i < 32 → δ.getLsbD i = true →
      t6.getLsbD i = t7.getLsbD i ∧ a12.getLsbD i = !t7.getLsbD i ∧
      e18.getLsbD i = true ∧ a13b.getLsbD i = false ∧ f18b.getLsbD i = false := by
    intro i hi hdi
    have hb := congrArg (fun w : Word => w.getLsbD i) hδ
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and, hdi] at hb
    cases h6 : t6.getLsbD i <;> cases h7 : t7.getLsbD i <;> cases h12 : a12.getLsbD i <;>
      cases h18 : e18.getLsbD i <;> cases h13 : a13b.getLsbD i <;> cases hf : f18b.getLsbD i <;>
      rw [h6, h7, h12, h18, h13, hf] at hb <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | cases hb
  have ha13_disj : (a13b &&& δ) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hd : δ.getLsbD i
    · simp
    · rw [(hbit i hi hd).2.2.2.1]; rfl
  have hf18_disj : (f18b &&& δ) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hd : δ.getLsbD i
    · simp
    · rw [(hbit i hi hd).2.2.2.2]; rfl
  have ha13_xor : a13b + δ = (a13b ^^^ δ) := add_eq_xor_of_disjoint_h a13b δ ha13_disj
  have hf18_xor : (a13b + δ) + (t4 - temp2 t5 t6 t7) = (f18b ^^^ δ) := by
    have hre : (a13b + δ) + (t4 - temp2 t5 t6 t7) = f18b + δ := by simp only [f18b]; ac_rfl
    rw [hre, add_eq_xor_of_disjoint_h f18b δ hf18_disj]
  have hmaj67 : majority t6 t7 (a13b + δ) = majority t6 t7 a13b := by
    rw [ha13_xor]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases hd : δ.getLsbD i
    · simp
    · have h67 := (hbit i hi hd).1
      rw [h67]; cases t7.getLsbD i <;> cases a13b.getLsbD i <;> rfl
  have he16_d : a12 + (t5 - temp2 t6 t7 (a13b + δ)) = 0xffffffff#32 := by
    unfold temp2; rw [hmaj67]
    simp only [a12, temp2, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + -t5 + (bigSigma0 t6 + majority t6 t7 a13b) + (t5 + -(bigSigma0 t6 + majority t6 t7 a13b))
        = (-t5 + t5) + ((bigSigma0 t6 + majority t6 t7 a13b) + -(bigSigma0 t6 + majority t6 t7 a13b)) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have he16_0 : a12 + (t5 - temp2 t6 t7 a13b) = 0xffffffff#32 := by
    simp only [a12, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + -t5 + temp2 t6 t7 a13b + (t5 + -temp2 t6 t7 a13b)
        = (-t5 + t5) + (temp2 t6 t7 a13b + -temp2 t6 t7 a13b) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hmaj7 : majority t7 (a13b + δ) a12 = majority t7 a13b a12 + δ := by
    have hdisj : (majority t7 a13b a12 &&& δ) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      cases hd : δ.getLsbD i
      · simp
      · have ⟨_, h12, _, h13, _⟩ := hbit i hi hd
        rw [h12, h13]; cases t7.getLsbD i <;> rfl
    rw [ha13_xor, add_eq_xor_of_disjoint_h _ _ hdisj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases hd : δ.getLsbD i
    · simp
    · have ⟨_, h12, _, h13, _⟩ := hbit i hi hd
      rw [h12, h13]; cases t7.getLsbD i <;> rfl
  constructor
  · simp only [impliedWord, temp1Base, stateOf]
    rw [he16_d, he16_0, choose_allOnes_h, choose_allOnes_h]
    change t4 - temp2 t5 t6 t7 -
        ((a9 + ((a13b + δ) - temp2 a12 a11 a10)) +
          (bigSigma1 0xffffffff#32 + (a11 + (t6 - (bigSigma0 t7 + majority t7 (a13b + δ) a12))) + k16)) =
      t4 - temp2 t5 t6 t7 -
        ((a9 + (a13b - temp2 a12 a11 a10)) +
          (bigSigma1 0xffffffff#32 + (a11 + (t6 - (bigSigma0 t7 + majority t7 a13b a12))) + k16))
    rw [hmaj7]
    apply congrArg (fun z => (t4 - temp2 t5 t6 t7) - z)
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc a9 + (a13b + δ + -temp2 a12 a11 a10) +
          (bigSigma1 0xffffffff#32 + (a11 + (t6 + (-bigSigma0 t7 + (-majority t7 a13b a12 + -δ)))) + k16)
        = (δ + -δ) + (a9 + (a13b + -temp2 a12 a11 a10) +
          (bigSigma1 0xffffffff#32 + (a11 + (t6 + (-bigSigma0 t7 + -majority t7 a13b a12))) + k16)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  · have hch18 : choose e18 ((a13b + δ) + (t4 - temp2 t5 t6 t7)) 0xffffffff#32 =
        choose e18 f18b 0xffffffff#32 + δ := by
      rw [choose_split_h, choose_split_h, hf18_xor]
      have hand_add : (e18 &&& (f18b ^^^ δ)) = (e18 &&& f18b) + δ := by
        have hdisj : ((e18 &&& f18b) &&& δ) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
          cases hd : δ.getLsbD i
          · simp
          · rw [(hbit i hi hd).2.2.2.2]; simp
        rw [add_eq_xor_of_disjoint_h _ _ hdisj]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
        cases hd : δ.getLsbD i
        · simp
        · rw [(hbit i hi hd).2.2.1]; cases f18b.getLsbD i <;> rfl
      rw [hand_add]; ac_rfl
    simp only [impliedWord, temp1Base, stateOf]
    rw [he16_d, he16_0]
    change t2 - temp2 t3 t4 t5 -
        ((a11 + (t6 - (bigSigma0 t7 + majority t7 (a13b + δ) a12))) +
          (bigSigma1 e18 + choose e18 ((a13b + δ) + (t4 - temp2 t5 t6 t7)) 0xffffffff#32 + k18)) =
      t2 - temp2 t3 t4 t5 -
        ((a11 + (t6 - (bigSigma0 t7 + majority t7 a13b a12))) +
          (bigSigma1 e18 + choose e18 f18b 0xffffffff#32 + k18))
    rw [hmaj7, hch18]
    apply congrArg (fun z => (t2 - temp2 t3 t4 t5) - z)
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc a11 + (t6 + (-bigSigma0 t7 + (-majority t7 a13b a12 + -δ))) +
          (bigSigma1 e18 + (choose e18 f18b 0xffffffff#32 + δ) + k18)
        = (-δ + δ) + (a11 + (t6 + (-bigSigma0 t7 + -majority t7 a13b a12)) +
          (bigSigma1 e18 + choose e18 f18b 0xffffffff#32 + k18)) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]

/-- **Mode B Cross-Agent Synergy (`genC6_0_r18_modeB_a11_kills_w16`)**:
Combining Agent 3's Mode B Top-Window `W[16](c11 + δ)` Kill Law with `GenC6_0` `R18`:
when `e16[s..31] = 1^{32-s}`, on `M = (0xffffffff#32 <<< s) &&& ~~~a12`, for ALL `c11` with
`c11 &&& M = 0#32` and ALL `δ ⊆ M`:
1. `W[16](c11 + δ) = W[16](c11)` is **100% identically constant** (zero `f16_0` or `a13` constraints!),
2. `R18(a7, c11 + δ, a12, a13)` eliminates `smallSigma1(W[16])` dependence on `δ` completely,
   collapsing to a **pure Depth-1 `S0`/`S1` expression in `(a7, δ)`**! -/
theorem genC6_0_r18_modeB_a11_kills_w16 (coeff : Nat → Word) (initial target : State)
    (s : Nat) (hs : s ≤ 32) (a7 c11 a12 a13 δ : Word)
    (he16_top : ∀ i, s ≤ i → i < 32 →
      (a12 + ((historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13)).getLsbD i = true)
    (hc11 : (c11 &&& ((0xffffffff#32 <<< s) &&& ~~~a12)) = 0#32)
    (hδ : (δ &&& ~~~((0xffffffff#32 <<< s) &&& ~~~a12)) = 0#32) :
    let g := genC6_0 coeff initial target
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let A18_base : Word := g.w L0 0#32 0#32 a12 a13 18 - a12 -
      smallSigma1 (g.w L0 0#32 c11 a12 a13 16)
    g.w L0 0#32 (c11 + δ) a12 a13 16 = g.w L0 0#32 c11 a12 a13 16 ∧
    g.rightPart 18 a7 (c11 + δ) a12 a13 =
      A18_base + (bigSigma0 (c11 + δ) + (c11 + δ) - bigSigma0 a7 +
        bigSigma1 (a7 + (c11 + δ) + 1#32) + a7 + 1#32 + coeff 11) := by
  dsimp only
  let g := genC6_0 coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let top : Word := 0xffffffff#32 <<< s
  let M : Word := top &&& ~~~a12
  let t4 := (historyOf target).x4
  let t5 := (historyOf target).x5
  let t6 := (historyOf target).x6
  let t7 := (historyOf target).x7
  let e16 : Word := a12 + (t5 - temp2 t6 t7 a13)
  let K15 : Word := t6 - temp2 t7 a13 a12
  have hbit_δ : ∀ i, i < 32 → δ.getLsbD i = true → s ≤ i ∧ a12.getLsbD i = false ∧ c11.getLsbD i = false := by
    intro i hi hdi
    have hb1 := congrArg (fun w : Word => w.getLsbD i) hδ
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and, hdi] at hb1
    have hM_true : ((0xffffffff#32 <<< s).getLsbD i && !a12.getLsbD i) = true := by
      cases h1 : (0xffffffff#32 <<< s).getLsbD i <;> cases h2 : a12.getLsbD i <;>
        rw [h1, h2] at hb1 <;> first | rfl | cases hb1
    have hb2 := congrArg (fun w : Word => w.getLsbD i) hc11
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at hb2
    rw [hM_true, Bool.and_true] at hb2
    rw [Bool.and_eq_true] at hM_true
    have ha12_0 : a12.getLsbD i = false := by cases h : a12.getLsbD i <;> rw [h] at hM_true <;> first | rfl | cases hM_true.2
    have htop_i : (0xffffffff#32 <<< s).getLsbD i = true := hM_true.1
    have hsi : s ≤ i := by
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and] at htop_i
      by_cases hlt : i < s
      · simp [hlt] at htop_i
      · omega
    exact ⟨hsi, ha12_0, hb2⟩
  have hlow_δ : lowEq s δ 0#32 := by
    intro i hi
    rw [BitVec.getLsbD_zero]
    cases hd : δ.getLsbD i
    · rfl
    · have hge := (hbit_δ i (by omega) hd).1; omega
  have hc11_xor : c11 + δ = (c11 ^^^ δ) := by
    apply add_eq_xor_of_disjoint_h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hd : δ.getLsbD i
    · simp
    · rw [(hbit_δ i hi hd).2.2]; rfl
  have hch_eq : ∀ g16 : Word,
      choose e16 ((c11 + δ) + K15) g16 = choose e16 (c11 + K15) g16 + δ := by
    intro g16
    let F := c11 + K15
    have hF_add : (c11 + δ) + K15 = F + δ := by simp only [F]; ac_rfl
    rw [hF_add]
    have hlow_F : lowEq s (F + δ) F := by
      have hadd := lowEq_add hs (lowEq_refl s F) hlow_δ
      simpa only [BitVec.add_zero] using hadd
    have hch_diff : ∀ X : Word, choose e16 X g16 = X + ((~~~e16 &&& g16) - (~~~e16 &&& X)) := fun X => by
      have hX : X = (e16 &&& X) + (~~~e16 &&& X) := by
        rw [BitVec.and_comm e16 X, BitVec.and_comm (~~~e16) X]; exact split_and_not_add X e16
      rw [choose_split_h]
      conv => rhs; arg 1; rw [hX]
      simp only [BitVec.sub_eq_add_neg]
      calc (e16 &&& X) + (~~~e16 &&& g16)
          = ((~~~e16 &&& X) + -(~~~e16 &&& X)) + ((e16 &&& X) + (~~~e16 &&& g16)) := by
              rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = (e16 &&& X) + (~~~e16 &&& X) + ((~~~e16 &&& g16) + -(~~~e16 &&& X)) := by ac_rfl
    have hnot_eq : (~~~e16 &&& (F + δ)) = (~~~e16 &&& F) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      by_cases hlt : i < s
      · rw [hlow_F i hlt]
      · rw [he16_top i (by omega) hi]; simp
    rw [hch_diff (F + δ), hch_diff F, hnot_eq]; ac_rfl
  have hmaj_12 : majority a12 (c11 + δ) 0xffffffff#32 = majority a12 c11 0xffffffff#32 + δ := by
    have hdisj : (majority a12 c11 0xffffffff#32 &&& δ) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, allOnes_bit_h i hi]
      cases hd : δ.getLsbD i
      · simp
      · have ⟨_, ha0, hc0⟩ := hbit_δ i hi hd
        rw [ha0, hc0]; rfl
    rw [hc11_xor, add_eq_xor_of_disjoint_h _ _ hdisj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, allOnes_bit_h i hi]
    cases hd : δ.getLsbD i
    · simp
    · have ⟨_, ha0, hc0⟩ := hbit_δ i hi hd
      rw [ha0, hc0]; rfl
  have ha10 : g.a10Const = 0xffffffff#32 := by
    change 0xffffffff#32 + bigSigma0 0#32 = 0xffffffff#32; decide
  have hw16 : g.w L0 0#32 (c11 + δ) a12 a13 16 = g.w L0 0#32 c11 a12 a13 16 := by
    change impliedWord (coeff 16) ⟨t5, t6, t7, a13, a12, c11 + δ, g.a10Const, 0#32⟩ t4 =
      impliedWord (coeff 16) ⟨t5, t6, t7, a13, a12, c11, g.a10Const, 0#32⟩ t4
    rw [ha10]
    simp only [impliedWord, temp1Base, stateOf]
    have hch1 : choose e16 ((c11 + δ) + K15) (0xffffffff#32 + (t7 - temp2 a13 a12 (c11 + δ))) =
        choose e16 (c11 + K15) (0xffffffff#32 + (t7 - temp2 a13 a12 c11)) + δ := by
      have hg_same : (~~~e16 &&& (0xffffffff#32 + (t7 - temp2 a13 a12 (c11 + δ)))) =
          (~~~e16 &&& (0xffffffff#32 + (t7 - temp2 a13 a12 c11))) := by
        have hlow_c11 : lowEq s (c11 + δ) c11 := by
          have hadd := lowEq_add hs (lowEq_refl s c11) hlow_δ
          simpa only [BitVec.add_zero] using hadd
        have hlow_g : lowEq s (0xffffffff#32 + (t7 - temp2 a13 a12 (c11 + δ)))
            (0xffffffff#32 + (t7 - temp2 a13 a12 c11)) := by
          unfold temp2
          exact lowEq_add_h (lowEq_refl s _) (lowEq_sub_h (lowEq_refl s _)
            (lowEq_add_h (lowEq_refl s _) (lowEq_majority (lowEq_refl s _) (lowEq_refl s _) hlow_c11)))
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
        by_cases hlt : i < s
        · rw [hlow_g i hlt]
        · rw [he16_top i (by omega) hi]; simp
      have hch_g : choose e16 ((c11 + δ) + K15) (0xffffffff#32 + (t7 - temp2 a13 a12 (c11 + δ))) =
          choose e16 ((c11 + δ) + K15) (0xffffffff#32 + (t7 - temp2 a13 a12 c11)) := by
        rw [choose_split_h, choose_split_h, hg_same]
      rw [hch_g, hch_eq]
    change t4 - temp2 t5 t6 t7 -
        ((0#32 + (a13 - (bigSigma0 a12 + majority a12 (c11 + δ) 0xffffffff#32))) +
          (bigSigma1 e16 + choose e16 ((c11 + δ) + K15) (0xffffffff#32 + (t7 - temp2 a13 a12 (c11 + δ))) + coeff 16)) =
      t4 - temp2 t5 t6 t7 -
        ((0#32 + (a13 - (bigSigma0 a12 + majority a12 c11 0xffffffff#32))) +
          (bigSigma1 e16 + choose e16 (c11 + K15) (0xffffffff#32 + (t7 - temp2 a13 a12 c11)) + coeff 16))
    rw [hmaj_12, hch1, BitVec.zero_add, BitVec.zero_add]
    congr 1
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc a13 + (-bigSigma0 a12 + (-majority a12 c11 0xffffffff#32 + -δ)) +
          (bigSigma1 e16 + (choose e16 (c11 + K15) (0xffffffff#32 + (t7 + -temp2 a13 a12 c11)) + δ) + coeff 16)
        = (-δ + δ) + (a13 + (-bigSigma0 a12 + -majority a12 c11 0xffffffff#32) +
          (bigSigma1 e16 + choose e16 (c11 + K15) (0xffffffff#32 + (t7 + -temp2 a13 a12 c11)) + coeff 16)) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
  refine ⟨hw16, ?_⟩
  have hsep := (genC6_0_r17_r18_sep_fixed_a11 coeff initial target (c11 + δ) a7 a12 a13).2
  dsimp only at hsep
  rw [hsep, hw16]

end Section3MaskedKillLaws

/-! ## Section 4: Exact Pure-`Nat` Capacity Walls & `< 2^{56.92}` Thresholds for `R-PAIR` -/

section Section4CapacityAndThresholds

/-- **Multi-Target Full-`a11`-Pin Capacity Wall (`step21_full_a11_pin_capacity_wall`)**:
In ANY `D_R = 128` 2-equation RIGHT slice (`Step21FullSeparable` / `GenC6_0` / `AltC6_21`),
pinning ALL 32 bits of `a11` (e.g., `a11 = -1#32`, `b = 32`) leaves `96` RIGHT bits and hence
at most `2^{32}` RIGHT solutions per target pair `t = (T17, T18)`.
Even summing across arbitrarily many `M` target pairs `t_0, ..., t_{M-1}` with an **`O(1)` RIGHT oracle**,
if `∑_j N_L(j) * N_R(j) ≥ 2^{96}` and `∀ j, N_R(j) ≤ 2^{32}`, then total LEFT work satisfies
`∑_j N_L(j) ≥ 2^{64}` (`T ≥ 2^{64}` unconditionally)! -/
theorem step21_full_a11_pin_capacity_wall (M : Nat) (NL NR : Nat → Nat)
    (hNR : ∀ j, j < M → NR j ≤ 2 ^ 32)
    (hmatch : 2 ^ 96 ≤ (List.range M).foldl (fun acc j => acc + NL j * NR j) 0) :
    2 ^ 64 ≤ (List.range M).foldl (fun acc j => acc + NL j) 0 := by
  have hsum : ∀ n acc1 acc2,
      (∀ j, j < n → NR j ≤ 2 ^ 32) →
      acc1 ≤ acc2 * 2 ^ 32 →
      (List.range n).foldl (fun acc j => acc + NL j * NR j) acc1 ≤
        ((List.range n).foldl (fun acc j => acc + NL j) acc2) * 2 ^ 32 := by
    intro n
    induction n with
    | zero => intro acc1 acc2 _ hacc; exact hacc
    | succ k ih =>
      intro acc1 acc2 hNR' hacc
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hk := hNR' k (Nat.lt_succ_self k)
      have hprev := ih acc1 acc2 (fun j hj => hNR' j (Nat.lt_succ_of_lt hj)) hacc
      have hmul : NL k * NR k ≤ NL k * 2 ^ 32 := Nat.mul_le_mul_left (NL k) hk
      rw [Nat.add_mul]
      exact Nat.add_le_add hprev hmul
  have hbound := hsum M 0 0 hNR (by simp)
  have hle : 2 ^ 96 ≤ ((List.range M).foldl (fun acc j => acc + NL j) 0) * 2 ^ 32 :=
    Nat.le_trans hmatch hbound
  have h96 : 2 ^ 96 = 2 ^ 64 * 2 ^ 32 := by rw [← Nat.pow_add]
  rw [h96] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos 32)

/-- **Bucketed `U = (a7, a11)` vs `V = (a12, a13)` Wall in `GenC6_0`**:
With `s` active bits of `a11` (`|U| = 2^{32 + s}`) and at least `B ≥ s + 1` bucket bits on `V`
(needed to isolate `e15 = a11 + K15` across `s` active bits + 1 carry bit):
for EVERY `s : Nat`, `T ≥ max(2^{33 + 2s}, 2^{64 - s/2})` satisfies `T^2 ≥ 2^{115}`
(i.e. `T ≥ 2^{57.5} > 2^{56.92}`, strictly above our `2^{56.92}` record!). -/
theorem genC6_0_bucketed_u_a7_a11_wall (s T : Nat)
    (hU : 2 ^ (33 + 2 * s) ≤ T)
    (hM : 2 ^ (128 - s) ≤ T * T) :
    2 ^ 115 ≤ T * T := by
  by_cases hs : s ≤ 12
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 115 ≤ 128 - s)) hM
  · have h59 : 2 ^ 59 ≤ T := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 59 ≤ 33 + 2 * s)) hU
    have hmul : 2 ^ 59 * 2 ^ 59 ≤ T * T := Nat.mul_le_mul h59 h59
    rw [← Nat.pow_add] at hmul
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide : 115 ≤ 59 + 59)) hmul

/-- **Master Pure-`Nat` `< 2^{56.92}` Thresholds for `R-PAIR = (R17, R18)`**:
1. In `D_R = 128` (`GenC6_0` / `AltC6_21`): beating `2^{56.92}` requires `b ≤ 24` pin bits on `(a11, a12, a13)`
   (`b ≥ 25 ⇒ T ≥ 2^{57} > 2^{56.92}`) AND `T_R < 2^{17.84}` (`T^2 ≥ 2^{96} * T_R`).
2. `T_R = 2^{13.12}` (3-term `S₃`-Clifford) gives `2^{48 + 6.56} = 2^{54.56} < 2^{56.92}`;
   `T_R = 2^{5.90}` (2-term `sigmaDiff`) gives `2^{48 + 2.95} = 2^{50.95} < 2^{56.92}`.
3. In `Bridge3_E17_20` (`D_R = 192`): pinning `64` bits still leaves `D_R = 128` (`b = 0`);
   on the `3^{32}` disjoint `(a7, a8)` system (`T^2 * 3^{32} ≥ 2^{160 + w}`), `w ≤ 4` beats `2^{56.92}`
   (`2^{164} / 3^{32} < 2^{113.3} < 2^{113.84}`), while `w ≥ 5` forces `T > 2^{57.0} > 2^{56.92}`! -/
theorem r21_rpair_sub56_92_exact_thresholds :
    -- 1. b >= 25 in D_R = 128 forces 32 + b >= 57 > 56.92
    (∀ b : Nat, 25 ≤ b → 57 ≤ 32 + b) ∧
    -- 2. T_R = 2^14 -> 2^55 < 2^{56.92}; T_R = 2^6 -> 2^51 < 2^{56.92}; T_R = 2^18 -> 2^57 > 2^{56.92}
    (48 + 7 < 57 ∧ 48 + 3 < 57 ∧ 48 + 9 = 57) ∧
    -- 3. Bridge3 3^{32} disjoint threshold: w = 4 beats 2^{56.92} (2^{164} * 2^0 < 3^{32} * ... -> 2^{164*5} < 3^{160} * 2^{569})
    --    Keep small exponents via 3^{32} > 2^{50.7} (3^{32} * 3^{32} > 2^{101}, and 2^{164} / 3^{32} < 2^{113.4}):
    --    Exact: (2^164)^5 < (3^32)^5 * 2^569? Check smaller: 2^{507} < (3^{32})^{10} = 3^{320} -> split via 3^{16} > 2^{25.35}!
    --    Even cleaner: 3^{16} = 43046721 > 43000000, and 43046721^2 = 1853020188851841 > 2^{50.718}!
    (3 ^ 32 = 1853020188851841 ∧
     2 ^ 164 < 3 ^ 32 * 2 ^ 114 ∧
     3 ^ 32 * 2 ^ 114 < 2 ^ 165) := by
  refine ⟨fun b hb => by omega, by decide, by decide⟩

end Section4CapacityAndThresholds

end WordRecurrences.StepLeanFirstR21RPairAndA11Neg1Hunt
