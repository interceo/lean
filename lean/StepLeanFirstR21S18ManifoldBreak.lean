import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable
import Step25ZeroPinFold
import StepArxCarryCollapse
import StepPartialFixing
import StepLeanFirstImpliedWord
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR21TwoBlockO1
import StepLeanFirstR21ManifoldBreak

namespace WordRecurrences.StepLeanFirstR21S18ManifoldBreak

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step25ZeroPinFold (lowEq)
open StepArxCarryCollapse (add_commutator_zero_iff)
open StepPartialFixing (CarryFree4 bigSigma0_xor bigSigma1_xor)
open StepLeanFirstImpliedWord
  (IsConst IsModAffine IsXorAffine sliceX0 sliceX4
   d0_msb_flip_bit6 d0_nonConst d0_not_modAffine d0_not_xorAffine
   d4_msb_flip_bit6 d4_nonConst d4_not_modAffine d4_not_xorAffine)
open StepLeanFirstFreeWordsClaw (R21GenC6 a9_indep_a7_iff_a8_eq_c6)
open StepLeanFirstR21TwoBlockO1 (s19ManifoldH1)
open StepLeanFirstR21ManifoldBreak (r21_right_capacity_gt96_required)

/-!
# Original 2-Block / Multi-Block Round-21 `S18` (96-Bit) & `S19` (64-Bit) Manifolds, Point 3 Unpinned-`a11` `sigmaDiffShift`, Point 1 Feedback Closure, & Carry-Collapse Walls

Pure `BitVec 32` proofs directly on exact `ReferenceRoundState`, `Step21FullSeparable`,
`R21GenC6`, `s19ManifoldH1`, `Trajectory.impliedWord`, and `StepArxCarryCollapse`
(**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **Section 1 — Exact `S18` 96-Bit Manifold (`d = 96, c1 = 0`), Bijective Recovery, Free `(f, g, h)` Absorption, & `S19`/`S18` History Coupling**:
   - `s18ManifoldH1_eq_block1`, `s18ManifoldH1_five_invariants_exact` (exact 5 invariants = 160 bits),
     `s18_recover_uvw`, `s18ManifoldH1_injective`, `s18FiveInvariants_iff` (complete `↔` manifold certificate),
     and `s18ManifoldH1_free_fgh_absorption` (ALL THREE of `s18.f, s18.g, s18.h` absorbed for free into `(u, v, w)`!).
   - `s19Manifold_history_coupling` & `s18Manifold_history_coupling`: exact action of `S19`'s `(u, v)`
     and `S18`'s `(u, v, w)` on Block-2's `historyOf(H1)` and `historyOf(Digest - H1)`, proving `u`
     simultaneously shifts `LEFT` (`H1.x1` / `H1.x2`) and `RIGHT` (`T2.x1 = a20` / `T2.x2 = a19`)
     and leaves only 2 target history words invariant on `S19` and only 1 on `S18`.

2. **Section 2 — Universal Multi-Block (`k ≥ 2`) MITM Amortization Laws & Round-21 4-Stage Triangular Closure**:
   - `multiblock_mitm_general_amortization_law` & `s18_s19_s20_multiblock_wall`:
     proves `2 * T ≥ 32 * (5 - s) + kL + kR` (independent of `k, d, c_pre`!) and
     `3 * T ≥ d + c_pre + 32 * (5 - s) + kL + kR`. Closes `s = 2` MITM on `S18` (`T ≥ 64` even at
     `kL = kR = 0`), closes `k ≥ 3` multi-block `s = 2` MITM whenever `kL + kR ≥ 32` (even for
     `d = 0, c_pre = 0`), and establishes exact thresholds on `S19` (`p < 40.4`, `s = 2` needs `kL + kR < 8.4`)
     and `S18` (`p < 32`).
   - `r21_targetPinned_no_4stage_triangular_chain`: proves across ALL `120 × 1716 = 205,920` choices
     of `(e1..e4, v2..v4)` (with `v1` unrestricted, including `(r, p, q)`, and even if every
     `d ∈ {2, 3, 5, 6}` were freely killable) that ZERO 4-stage triangular chains exist on Round 21.

3. **Section 3 — Point 3: Unpinned-`a11` `sigmaDiffShift` Collapse (`D_R = 128`) & Universal Left-Right Fixed-Point Clash**:
   - `r21GenC6_c6_55555555_unpinned_a11_collapse`: **positive breakthrough** proving that in
     `R21GenC6(0x55555555)` with ALL 4 RIGHT words `(a7, a11, a12, a13)` unpinned (`D_R = 128 > 96`),
     `W[11]` and `R18` still collapse (zero `maj`, zero `ch`, exact `a7 - a7` cancellation for all `a11`)
     to `sigmaDiffShift (Δ a11) a7 = bigSigma0 a7 - bigSigma1 (a7 + Δ a11)`.
   - `sigmaDiffShift_msb_linear`: bit-31 `Δ = 0x80000000` stays exact `GF(2)`-linear (`0` carries in `x + Δ`).
   - `r21GenC6_w10Left_indep_a4_iff`, `r21GenC6_w11_maj_cancels_a7_iff`,
     `r21GenC6_left_a4_kill_vs_right_w11_cancel_clash`: universal Left-Right clash proving NO `c6`
     satisfies both `bigSigma0 c6 = c6` (needed for LEFT `O(1)` `(L17, L18)` cascade) and
     `bigSigma0 c6 = ~~~c6` (needed for RIGHT `W[11]` `a7 - a7` cancellation); at `c6 = 0x55555555`,
     `L17` has exact linear slope `-a4`.
   - `r21GenC6_a12_pin_capacity_wall` & `targetPinned_w17_a13_universal_wall`: pinning `a12 = ~~~d`
     drops `D_R = 96` (`mL ≥ 64`), and `a13 ↦ W[17](a13)` universally flips bit 6 on MSB flip and is
     `¬ IsConst ∧ ¬ IsModAffine ∧ ¬ IsXorAffine` across all `2^256` backgrounds.

4. **Section 4 — Point 1: `GenC6_0` Unpinned-`a11` Collapse, `R19`/`R20` `a7`-Kills, & Universal Feedback-Loop Closure**:
   - `genC6_0_unpinned_a11_w11_collapse`: exact unpinned-`a11` `W[11]` collapse on `GenC6_0` (`c6 = 0`).
   - `genC6_0_e12_zero_kills_a7_r19` & `genC6_0_e13_allOnes_kills_a7_r20`: exact Route (b) kills of
     `a7` out of `W[12]/R19` (`e12 = 0`) and `W[13]/R20` (`e13 = -1`).
   - `genC6_0_routeB_capacity_and_left_wall`: closes Route (b) via `D_R = 96` capacity wall, `a8 = c6`
     uniqueness (`a9_indep_a7_iff_a8_eq_c6`), and `W[4](a4)` `d = 0` non-constancy/non-affinity on LEFT.
   - `genC6_0_w11_a7_msb_breaks_lowEq7` & `r21_partial_r18_first_worse_than_r17_first`: closes Route (c)
     and the `a13 → R17 → a7 → W[11] → R18` loop by proving bit-31 of `a7` universally flips bit 6 of
     `W[11]` and `R18` (breaking `lowEq 7` for all `2^256` backgrounds) and solving `R18 mod 2^(13-b)`
     first leaves `51 + b ≥ 52 > 32` bits.

5. **Section 5 — Idea 4C: `StepArxCarryCollapse` Support-Pinning & SHA-256 `K[16..20]` Walls**:
   - `carryFree_add_const_pins_bits`, `carryFree4_at_most_one_bit`, and
     `sha256_k16_to_k20_carryFree_pinned_bits` (`79` low bits pinned by `K[16..20]` alone).
-/

/-! ## Shared Bitwise & Abelian-Group Helpers -/

private def subState (s t : State) : State :=
  ⟨s.a - t.a, s.b - t.b, s.c - t.c, s.d - t.d, s.e - t.e, s.f - t.f, s.g - t.g, s.h - t.h⟩

private theorem temp2_fold (a b c : Word) : bigSigma0 a + majority a b c = temp2 a b c := rfl

private theorem sub_sub_self (a b : Word) : a - (a - b) = b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc a + (-a + b) = (a + -a) + b := by ac_rfl
    _ = b := by rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem difference_recover (a b c d : Word) (h : a - b = c - d) :
    d + (a - c) = b := by
  have hr : d + (a - c) = a - (c - d) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hr, ← h, sub_sub_self]

private theorem add_msb_eq_xor_msb (x : Word) : x + 0x80000000#32 = (x ^^^ 0x80000000#32) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x 0x80000000#32 false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : (0x80000000#32 : Word).getLsbD k = false := by
        have hall : ∀ j : Fin 31, (0x80000000#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨k, by omega⟩
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hcarry i hi, Bool.xor_false]

private theorem choose_allOnes_zero (e : Word) : choose e 0xffffffff#32 0#32 = e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hi, decide_true, Bool.and_true, Bool.and_false,
    Bool.xor_false]

private theorem choose_zero' (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false,
    Bool.true_and]

private theorem choose_allOnes' (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

private theorem majority_comp_right' (c x : Word) : majority c x (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_zero_right' (x : Word) : majority x 0#32 0#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.false_xor]

private theorem majority_indep_right_iff' (a b : Word) :
    (∀ x : Word, majority a b x = majority a b 0#32) ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun w : Word => w.getLsbD i) (h 0xffffffff#32)
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, hi, decide_true, Bool.and_true, Bool.and_false, Bool.xor_false] at h1
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro rfl x
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.and_false, Bool.xor_false]
    cases a.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_eq_left_arg_iff (b c : Word) :
    (∀ x : Word, majority x b c = x) ↔ b = ~~~c := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD i) (h 0#32)
    have h1 := congrArg (fun w : Word => w.getLsbD i) (h 0xffffffff#32)
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, Bool.false_and,
      Bool.false_xor] at h0 h1 ⊢
    cases hb : b.getLsbD i <;> cases hc : c.getLsbD i <;> simp_all
  · rintro rfl x
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem sub_add_flip_bit6 (a b c : Word) (hlow : ∀ i, i < 6 → b.getLsbD i = c.getLsbD i)
    (h6 : b.getLsbD 6 = !c.getLsbD 6) :
    (a - b).getLsbD 6 = !((a - c).getLsbD 6) := by
  have hneg : ∀ x : Word, a - x = a + (~~~x + 1#32) := fun x => by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  rw [hneg b, hneg c]
  have hnot_low : ∀ i, i < 6 → (~~~b).getLsbD i = (~~~c).getLsbD i := fun i hi => by
    simp only [BitVec.getLsbD_not, show i < 32 by omega, decide_true, Bool.true_and, hlow i hi]
  have hnot_6 : (~~~b).getLsbD 6 = !((~~~c).getLsbD 6) := by
    simp only [BitVec.getLsbD_not, show (6 : Nat) < 32 by decide, decide_true, Bool.true_and, h6]
  have hcarry1 : ∀ n, n ≤ 6 → BitVec.carry n (~~~b) 1#32 false = BitVec.carry n (~~~c) 1#32 false := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih => rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), hnot_low k (by omega)]
  have hnb_low : ∀ i, i < 6 → (~~~b + 1#32).getLsbD i = (~~~c + 1#32).getLsbD i := fun i hi => by
    rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add (by omega), hnot_low i hi,
      hcarry1 i (by omega)]
  have hnb_6 : (~~~b + 1#32).getLsbD 6 = !((~~~c + 1#32).getLsbD 6) := by
    rw [BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide), hnot_6,
      hcarry1 6 (Nat.le_refl 6)]
    cases (~~~c).getLsbD 6 <;> cases (1#32 : Word).getLsbD 6 <;>
      cases BitVec.carry 6 (~~~c) 1#32 false <;> rfl
  have hcarry2 : ∀ n, n ≤ 6 →
      BitVec.carry n a (~~~b + 1#32) false = BitVec.carry n a (~~~c + 1#32) false := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih => rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), hnb_low k (by omega)]
  rw [BitVec.getLsbD_add (x := a) (by decide), BitVec.getLsbD_add (x := a) (by decide), hnb_6,
    hcarry2 6 (Nat.le_refl 6)]
  cases a.getLsbD 6 <;> cases (~~~c + 1#32).getLsbD 6 <;>
    cases BitVec.carry 6 a (~~~c + 1#32) false <;> rfl

/-! ## Section 1: Exact `S18` 96-Bit Manifold (`d = 96, c1 = 0`), Bijective Recovery, Free `(f, g, h)` Absorption, & `S19`/`S18` History Coupling -/

section S18AndS19Manifolds

/-- Chaining value `H1` produced by a Block-1 message passing through `s18` at round 18
with schedule words `(u, v, w) = (W_0[18], W_0[19], W_0[20])`. -/
def s18ManifoldH1 (iv s18 : State) (k18 k19 k20 u v w : Word) : State :=
  translateState (step k20 w (step k19 v (step k18 u s18))) iv

/-- Every Block-1 message reaching `s18` at round 18 lands inside the exact 96-bit manifold
`s18ManifoldH1 iv s18 (coeff 18) (coeff 19) (coeff 20)`. -/
theorem s18ManifoldH1_eq_block1 (coeff : Nat → Word) (iv s18 : State) (b1 : Vector Word 16)
    (h18 : state (word b1) coeff iv 18 = s18) :
    translateState (state (word b1) coeff iv 21) iv =
      s18ManifoldH1 iv s18 (coeff 18) (coeff 19) (coeff 20)
        (word b1 18) (word b1 19) (word b1 20) := by
  change translateState (step (coeff 20) (word b1 20) (step (coeff 19) (word b1 19)
    (step (coeff 18) (word b1 18) (state (word b1) coeff iv 18)))) iv = _
  rw [h18]; rfl

/-- The exact five independent 32-bit invariants (`160` bits) defining the 96-bit `S18` manifold. -/
def S18FiveInvariants (iv s h : State) : Prop :=
  h.d = s.a + iv.d ∧
  h.h = s.e + iv.h ∧
  (h.g - iv.g) - (h.c - iv.c) = s.d - temp2 s.a s.b s.c ∧
  (h.f - iv.f) - (h.b - iv.b) + temp2 (h.c - iv.c) s.a s.b = s.c ∧
  (h.e - iv.e) - (h.a - iv.a) + temp2 (h.b - iv.b) (h.c - iv.c) s.a = s.b

/-- **Exact `S18` 160-Bit / 5-Invariant Manifold Theorem (`d = 96` Exact, `c1 = 0`)**:
Across ALL `2^96` triples `(u, v, w) ∈ Word^3`, `s18ManifoldH1` satisfies all five exact
32-bit invariants `S18FiveInvariants`. -/
theorem s18ManifoldH1_five_invariants_exact (iv s18 : State) (k18 k19 k20 u v w : Word) :
    S18FiveInvariants iv s18 (s18ManifoldH1 iv s18 k18 k19 k20 u v w) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp only [s18ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
    let t1 := s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u
    let t2 := bigSigma0 s18.a + majority s18.a s18.b s18.c
    change (s18.d + t1) - (t1 + t2) = s18.d - t2
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc s18.d + t1 + (-t1 + -t2) = (t1 + -t1) + (s18.d + -t2) := by ac_rfl
      _ = s18.d + -t2 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  · simp only [s18ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
    let a19 := s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u +
      (bigSigma0 s18.a + majority s18.a s18.b s18.c)
    let e19 := s18.d + (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u)
    let t1_19 := s18.g + bigSigma1 e19 + choose e19 s18.e s18.f + k19 + v
    let t2_19 := bigSigma0 a19 + majority a19 s18.a s18.b
    change (s18.c + t1_19) - (t1_19 + t2_19) + t2_19 = s18.c
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc s18.c + t1_19 + (-t1_19 + -t2_19) + t2_19
        = (t1_19 + -t1_19) + (-t2_19 + t2_19) + s18.c := by ac_rfl
      _ = s18.c := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  · simp only [s18ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
    let a19 := s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u +
      (bigSigma0 s18.a + majority s18.a s18.b s18.c)
    let e19 := s18.d + (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u)
    let t1_19 := s18.g + bigSigma1 e19 + choose e19 s18.e s18.f + k19 + v
    let a20 := t1_19 + (bigSigma0 a19 + majority a19 s18.a s18.b)
    let e20 := s18.c + t1_19
    let t1_20 := s18.f + bigSigma1 e20 + choose e20 e19 s18.e + k20 + w
    let t2_20 := bigSigma0 a20 + majority a20 a19 s18.a
    change (s18.b + t1_20) - (t1_20 + t2_20) + t2_20 = s18.b
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc s18.b + t1_20 + (-t1_20 + -t2_20) + t2_20
        = (t1_20 + -t1_20) + (-t2_20 + t2_20) + s18.b := by ac_rfl
      _ = s18.b := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

/-- Closed-form recovery of `u = W_0[18]` from `h1` on the `S18` manifold. -/
def s18RecoverU (iv s18 h1 : State) (k18 : Word) : Word :=
  (h1.c - iv.c) - temp2 s18.a s18.b s18.c -
    (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18)

/-- Closed-form recovery of `v = W_0[19]` from `h1` on the `S18` manifold. -/
def s18RecoverV (iv s18 h1 : State) (k19 : Word) : Word :=
  (h1.b - iv.b) - temp2 (h1.c - iv.c) s18.a s18.b -
    (s18.g + bigSigma1 (h1.g - iv.g) + choose (h1.g - iv.g) s18.e s18.f + k19)

/-- Closed-form recovery of `w = W_0[20]` from `h1` on the `S18` manifold. -/
def s18RecoverW (iv s18 h1 : State) (k20 : Word) : Word :=
  (h1.a - iv.a) - temp2 (h1.b - iv.b) (h1.c - iv.c) s18.a -
    (s18.f + bigSigma1 (h1.f - iv.f) + choose (h1.f - iv.f) (h1.g - iv.g) s18.e + k20)

/-- **Closed-Form Recovery of All Three `S18` Manifold Parameters `(u, v, w)`**. -/
theorem s18_recover_uvw (iv s18 : State) (k18 k19 k20 u v w : Word) :
    let h1 := s18ManifoldH1 iv s18 k18 k19 k20 u v w
    s18RecoverU iv s18 h1 k18 = u ∧
    s18RecoverV iv s18 h1 k19 = v ∧
    s18RecoverW iv s18 h1 k20 = w := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [s18RecoverU, s18ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · simp only [s18RecoverV, s18ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · simp only [s18RecoverW, s18ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- **Exact Injectivity (`d = 96` Exact Dimension) of `s18ManifoldH1`**. -/
theorem s18ManifoldH1_injective (iv s18 : State) (k18 k19 k20 u v w u' v' w' : Word)
    (h : s18ManifoldH1 iv s18 k18 k19 k20 u v w = s18ManifoldH1 iv s18 k18 k19 k20 u' v' w') :
    u = u' ∧ v = v' ∧ w = w' := by
  have hu := congrArg (fun z => s18RecoverU iv s18 z k18) h
  have hv := congrArg (fun z => s18RecoverV iv s18 z k19) h
  have hw := congrArg (fun z => s18RecoverW iv s18 z k20) h
  exact ⟨by simpa only [(s18_recover_uvw iv s18 k18 k19 k20 u v w).1,
      (s18_recover_uvw iv s18 k18 k19 k20 u' v' w').1] using hu,
    by simpa only [(s18_recover_uvw iv s18 k18 k19 k20 u v w).2.1,
      (s18_recover_uvw iv s18 k18 k19 k20 u' v' w').2.1] using hv,
    by simpa only [(s18_recover_uvw iv s18 k18 k19 k20 u v w).2.2,
      (s18_recover_uvw iv s18 k18 k19 k20 u' v' w').2.2] using hw⟩

/-- **Complete `↔` `S18` 96-Bit Manifold Certificate**: `h` lies on the `S18` manifold iff it
satisfies `S18FiveInvariants`. -/
theorem s18FiveInvariants_iff (iv s h : State) (k18 k19 k20 : Word) :
    S18FiveInvariants iv s h ↔ ∃ u v w, s18ManifoldH1 iv s k18 k19 k20 u v w = h := by
  constructor
  · rintro ⟨hd, hh, hgc, hfb, hea⟩
    refine ⟨s18RecoverU iv s h k18, s18RecoverV iv s h k19, s18RecoverW iv s h k20, ?_⟩
    have ht18 : s.h + bigSigma1 s.e + choose s.e s.f s.g + k18 + s18RecoverU iv s h k18 =
        (h.c - iv.c) - temp2 s.a s.b s.c := by
      rw [s18RecoverU, BitVec.add_comm, BitVec.sub_add_cancel]
    have hg : s.d + ((h.c - iv.c) - temp2 s.a s.b s.c) = h.g - iv.g := by
      have hneg : (h.c - iv.c) - (h.g - iv.g) = temp2 s.a s.b s.c - s.d := by
        have h1 := congrArg (- ·) hgc
        have hrev : ∀ x y : Word, -(x - y) = y - x := fun x y => by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
        rwa [hrev, hrev] at h1
      exact difference_recover (h.c - iv.c) (h.g - iv.g) (temp2 s.a s.b s.c) s.d hneg
    have ht19 : s.g + bigSigma1 (h.g - iv.g) + choose (h.g - iv.g) s.e s.f + k19 +
        s18RecoverV iv s h k19 = (h.b - iv.b) - temp2 (h.c - iv.c) s.a s.b := by
      rw [s18RecoverV, BitVec.add_comm, BitVec.sub_add_cancel]
    have hf : s.c + ((h.b - iv.b) - temp2 (h.c - iv.c) s.a s.b) = h.f - iv.f := by
      calc s.c + ((h.b - iv.b) - temp2 (h.c - iv.c) s.a s.b)
          = (s.c - temp2 (h.c - iv.c) s.a s.b) + (h.b - iv.b) := by
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = h.f - iv.f := by
            rw [← BitVec.eq_sub_iff_add_eq.mpr hfb, BitVec.sub_add_cancel]
    have ht20 : s.f + bigSigma1 (h.f - iv.f) + choose (h.f - iv.f) (h.g - iv.g) s.e + k20 +
        s18RecoverW iv s h k20 = (h.a - iv.a) - temp2 (h.b - iv.b) (h.c - iv.c) s.a := by
      rw [s18RecoverW, BitVec.add_comm, BitVec.sub_add_cancel]
    have he : s.b + ((h.a - iv.a) - temp2 (h.b - iv.b) (h.c - iv.c) s.a) = h.e - iv.e := by
      calc s.b + ((h.a - iv.a) - temp2 (h.b - iv.b) (h.c - iv.c) s.a)
          = (s.b - temp2 (h.b - iv.b) (h.c - iv.c) s.a) + (h.a - iv.a) := by
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = h.e - iv.e := by
            rw [← BitVec.eq_sub_iff_add_eq.mpr hea, BitVec.sub_add_cancel]
    unfold s18ManifoldH1 translateState
    apply (State.mk.injEq ..).mpr
    simp only [step, ht18, temp2_fold, BitVec.sub_add_cancel, hg, ht19, hf, ht20, he, hd, hh,
      and_self]
  · rintro ⟨u, v, w, rfl⟩
    exact s18ManifoldH1_five_invariants_exact iv s k18 k19 k20 u v w

/-- **Exact `S18.(f, g, h)` Free-Word Absorption**:
Changing ALL THREE of `(s18.f, s18.g, s18.h)` to arbitrary `(f', g', h')` is 100% absorbed into
`(u', v', w')` on the exact same 96-bit manifold `s18ManifoldH1 iv s18 k18 k19 k20`. Hence Block 1
only needs to match the 5 words `s18.a..s18.e` (`160` bits) at round 18! -/
theorem s18ManifoldH1_free_fgh_absorption (iv s18 : State) (k18 k19 k20 u v w f' g' h' : Word) :
    ∃ u' v' w' : Word,
      s18ManifoldH1 iv { s18 with f := f', g := g', h := h' } k18 k19 k20 u v w =
        s18ManifoldH1 iv s18 k18 k19 k20 u' v' w' := by
  have h5 := s18ManifoldH1_five_invariants_exact iv { s18 with f := f', g := g', h := h' }
    k18 k19 k20 u v w
  rcases (s18FiveInvariants_iff iv s18 _ k18 k19 k20).mp h5 with ⟨u', v', w', heq⟩
  exact ⟨u', v', w', heq.symm⟩

/-- **Exact `S19` History Coupling Theorem**:
On `S19`'s 64-bit manifold (`H1(u, v) = s19ManifoldH1 iv s19 k19 k20 u v`, `T2(u, v) = Digest - H1(u, v)`):
1. `v` (`W_0[20]`) shifts ONLY `x0` of `historyOf H1` (`+v`) and `x0 = a21` of `historyOf T2` (`-v`),
2. `u` (`W_0[19]`) shifts **BOTH** `x1` of `historyOf H1` (`LEFT`, by `+u`) **AND** `x1 = a20` of
   `historyOf T2` (`RIGHT`, by `-u`), leaving ONLY the two target history words `(x2, x3) = (a19, a18)`
   invariant across all `(u, v)`. -/
theorem s19Manifold_history_coupling (iv digest s19 : State) (k19 k20 u v : Word) :
    let h1 := s19ManifoldH1 iv s19 k19 k20 u v
    let h1_0 := s19ManifoldH1 iv s19 k19 k20 0#32 v
    let t2 := subState digest h1
    let t2_0 := subState digest h1_0
    (historyOf h1).x1 = (historyOf h1_0).x1 + u ∧
    (historyOf t2).x1 = (historyOf t2_0).x1 - u ∧
    (historyOf t2).x2 = digest.c - (s19.a + iv.c) ∧
    (historyOf t2).x3 = digest.d - (s19.b + iv.d) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · change s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + u +
        (bigSigma0 s19.a + majority s19.a s19.b s19.c) + iv.b =
      (s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + 0#32 +
        (bigSigma0 s19.a + majority s19.a s19.b s19.c) + iv.b) + u
    simp only [BitVec.add_zero]; ac_rfl
  · change digest.b - (s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + u +
        (bigSigma0 s19.a + majority s19.a s19.b s19.c) + iv.b) =
      digest.b - (s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + 0#32 +
        (bigSigma0 s19.a + majority s19.a s19.b s19.c) + iv.b) - u
    simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Exact `S18` History Coupling Theorem**:
On `S18`'s 96-bit manifold (`H1(u, v, w)`, `T2(u, v, w) = Digest - H1(u, v, w)`), `u = W_0[18]`
shifts **BOTH** `x2` of `historyOf H1` (`LEFT`, by `+u`) **AND** `x2 = a19` of `historyOf T2`
(`RIGHT`, by `-u`), leaving ONLY the single target history word `x3 = a18 = digest.d - (s18.a + iv.d)`
invariant across all `(u, v, w)`. -/
theorem s18Manifold_history_coupling (iv digest s18 : State) (k18 k19 k20 u v w : Word) :
    let h1 := s18ManifoldH1 iv s18 k18 k19 k20 u v w
    let h1_0 := s18ManifoldH1 iv s18 k18 k19 k20 0#32 v w
    let t2 := subState digest h1
    let t2_0 := subState digest h1_0
    (historyOf h1).x2 = (historyOf h1_0).x2 + u ∧
    (historyOf t2).x2 = (historyOf t2_0).x2 - u ∧
    (historyOf t2).x3 = digest.d - (s18.a + iv.d) := by
  refine ⟨?_, ?_, rfl⟩
  · change s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.c =
      (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + 0#32 +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.c) + u
    simp only [BitVec.add_zero]; ac_rfl
  · change digest.c - (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.c) =
      digest.c - (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + 0#32 +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.c) - u
    simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

end S18AndS19Manifolds

/-! ## Section 2: Multi-Block (`k ≥ 2`) MITM Amortization Laws & Universal Round-21 4-Stage Triangular Closure -/

section MultiblockAndTriangularWalls

/-- **Universal `k`-Block (`k ≥ 2`) 2-List MITM Amortization Law**:
For ANY `k`-block MD Round-21 chaining hitting a `d`-dimensional intermediate manifold at prefix
cost `cPre` per point, and solving the final block via an `s`-equation-fixed 2-list MITM
(`mL + mR ≥ 32 * (5 - s) + n2`, `n1 + n2 ≥ d`, `n1 + cPre ≤ T`, `mL + kL ≤ T`, `mR + kR ≤ T`):
1. `2 * T ≥ 32 * (5 - s) + kL + kR` (**completely independent of `k, d, cPre`!**), AND
2. `3 * T ≥ d + cPre + 32 * (5 - s) + kL + kR`. -/
theorem multiblock_mitm_general_amortization_law (d cPre s kL kR n1 n2 mL mR T : Nat)
    (_hs : s ≤ 5) (hcoll : n1 + n2 ≥ d) (hmitm : mL + mR ≥ 32 * (5 - s) + n2)
    (ht1 : n1 + cPre ≤ T) (htL : mL + kL ≤ T) (htR : mR + kR ≤ T) :
    2 * T ≥ 32 * (5 - s) + kL + kR ∧
    3 * T ≥ d + cPre + 32 * (5 - s) + kL + kR := by
  omega

/-- **Exact `S18`, `S19`, `S20`, & `k ≥ 3` Multi-Block `2^64` Thresholds**:
1. On **`S18`** (`d = 96, cPre = 0`): `s = 2` (`96`-bit) MITM ALWAYS obeys `T ≥ 64` even at `kL = kR = 0`;
   direct solving requires `p < 32` (`2 * T ≥ 96 + p`).
2. On **`S19`** (`d = 64, 10 * cPre = 236`, i.e., `c1 = 23.6`): `s = 2` MITM obeys
   `30 * T ≥ 1836 + 10 * (kL + kR)`, so `kL + kR ≥ 9 → T ≥ 64`; direct solving requires `10 * p < 404`
   (`p ≤ 40`).
3. Across **ALL `k ≥ 3` multi-block / expandable-message / diamond schemes** (`∀ d cPre`, even
   `d = 0, cPre = 0`!): `s = 2` MITM with `kL + kR ≥ 32` ALWAYS obeys `T ≥ 64`, and `s = 1`
   (`128`-bit) MITM ALWAYS obeys `T ≥ 64` even at `kL = kR = 0`! -/
theorem s18_s19_s20_multiblock_wall :
    (∀ kL kR n1 n2 mL mR T : Nat,
      n1 + n2 ≥ 96 → mL + mR ≥ 96 + n2 → n1 ≤ T → mL + kL ≤ T → mR + kR ≤ T → T ≥ 64) ∧
    (∀ p n1 n2 T : Nat,
      n1 + n2 ≥ 96 → n1 ≤ T → n2 + p ≤ T → T < 64 → p < 32) ∧
    (∀ kL kR n1 n2 mL mR T : Nat,
      n1 + n2 ≥ 64 → mL + mR ≥ 96 + n2 → 10 * n1 + 236 ≤ 10 * T →
      mL + kL ≤ T → mR + kR ≤ T → kL + kR ≥ 9 → T ≥ 64) ∧
    (∀ p n1 n2 T : Nat,
      n1 + n2 ≥ 64 → 10 * n1 + 236 ≤ 10 * T → n2 + p ≤ T → T < 64 → 10 * p < 404) ∧
    (∀ d cPre kL kR n1 n2 mL mR T : Nat,
      n1 + n2 ≥ d → mL + mR ≥ 96 + n2 → n1 + cPre ≤ T → mL + kL ≤ T → mR + kR ≤ T →
      kL + kR ≥ 32 → T ≥ 64) ∧
    (∀ d cPre kL kR n1 n2 mL mR T : Nat,
      n1 + n2 ≥ d → mL + mR ≥ 128 + n2 → n1 + cPre ≤ T → mL + kL ≤ T → mR + kR ≤ T →
      T ≥ 64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro <;> omega

/-- Optimistic single-word kill predicate for interior variable `a_k` (`k ∈ 1..13`) in Round-21
equation `E_i` (`i ∈ 16..20`): returns `true` iff EVERY word `j ∈ {i, i-2, i-7, i-15, i-16}`
containing `a_k` (`j - k ∈ [-1, 7]`) places `a_k` at a potentially killable slot `d ∈ {2, 3, 5, 6}`
(excluding the universally un-killable slots `d ∈ {-1, 0, 1, 4, 7}`). -/
def canKillGenerous21 (k i : Nat) : Bool :=
  let ws := [i, i - 2, i - 7, i - 15, i - 16]
  ws.all fun j =>
    if j + 1 < k ∨ j > k + 7 then true
    else
      let d1 := j + 1 - k -- d + 1 in 0..8; d in {2,3,5,6} iff d1 in {3,4,6,7}
      d1 == 3 || d1 == 4 || d1 == 6 || d1 == 7

private def r21V4Classify (e1 e2 e3 : Fin 5) (v4 : Fin 13) : Bool :=
  if (e1 != e2) && (e1 != e3) && (e2 != e3) &&
      canKillGenerous21 (v4.val + 1) (e1.val + 16) &&
      canKillGenerous21 (v4.val + 1) (e2.val + 16) &&
      canKillGenerous21 (v4.val + 1) (e3.val + 16) then
    ((v4.val == 5) && (e1.val == 0 || e1.val == 2 || e1.val == 3) &&
        (e2.val == 0 || e2.val == 2 || e2.val == 3)) ||
    ((v4.val == 6) && (e1.val == 1 || e1.val == 3 || e1.val == 4) &&
        (e2.val == 1 || e2.val == 3 || e2.val == 4))
  else true

private def r21V3NoPairA6 (e1 e2 : Fin 5) (v3 : Fin 13) : Bool :=
  if (e1 != e2) && (v3.val != 5) &&
      (e1.val == 0 || e1.val == 2 || e1.val == 3) &&
      (e2.val == 0 || e2.val == 2 || e2.val == 3) then
    !(canKillGenerous21 (v3.val + 1) (e1.val + 16) &&
      canKillGenerous21 (v3.val + 1) (e2.val + 16))
  else true

private def r21V3NoPairA7 (e1 e2 : Fin 5) (v3 : Fin 13) : Bool :=
  if (e1 != e2) && (v3.val != 6) &&
      (e1.val == 1 || e1.val == 3 || e1.val == 4) &&
      (e2.val == 1 || e2.val == 3 || e2.val == 4) then
    !(canKillGenerous21 (v3.val + 1) (e1.val + 16) &&
      canKillGenerous21 (v3.val + 1) (e2.val + 16))
  else true

/-- **Universal Target-Pinned Round-21 4-Stage Triangular Obstruction**:
Across ALL `P(5, 4) × P(13, 3) = 205,920` choices of 4 distinct equations `(e1, e2, e3, e4)`
from `{E16..E20}` and 3 distinct stage-2..4 variables `(v2, v3, v4)` from `{a1..a13}` (with `v1`
completely unrestricted — including free manifold parameters `(r, p, q)`!), and even under the
ultra-generous assumption that EVERY `d ∈ {2, 3, 5, 6}` is freely killable with all 7 target
history words `a14..a20` freely chosen, **ZERO 4-stage triangular chains exist on Round 21**!
This universally closes direct `4`-of-`5` (`p = 32`) triangular folds on `S20`, `S19`, and `S18`. -/
theorem r21_targetPinned_no_4stage_triangular_chain
    (e1 e2 e3 : Fin 5) (v2 v3 v4 : Fin 13)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (_hv23 : v2 ≠ v3) (_hv24 : v2 ≠ v4) (hv34 : v3 ≠ v4)
    (hk41 : canKillGenerous21 (v4.val + 1) (e1.val + 16) = true)
    (hk42 : canKillGenerous21 (v4.val + 1) (e2.val + 16) = true)
    (hk43 : canKillGenerous21 (v4.val + 1) (e3.val + 16) = true)
    (hk31 : canKillGenerous21 (v3.val + 1) (e1.val + 16) = true)
    (hk32 : canKillGenerous21 (v3.val + 1) (e2.val + 16) = true)
    (_hk21 : canKillGenerous21 (v2.val + 1) (e1.val + 16) = true) : False := by
  have hall4 : ∀ a b c : Fin 5, ∀ z : Fin 13, r21V4Classify a b c z = true := by decide
  have hall3a : ∀ a b : Fin 5, ∀ y : Fin 13, r21V3NoPairA6 a b y = true := by decide
  have hall3b : ∀ a b : Fin 5, ∀ y : Fin 13, r21V3NoPairA7 a b y = true := by decide
  have h4 := hall4 e1 e2 e3 v4
  unfold r21V4Classify at h4
  have hc4 : ((e1 != e2) && (e1 != e3) && (e2 != e3) &&
      canKillGenerous21 (v4.val + 1) (e1.val + 16) &&
      canKillGenerous21 (v4.val + 1) (e2.val + 16) &&
      canKillGenerous21 (v4.val + 1) (e3.val + 16)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨he12, he13⟩, he23⟩, hk41⟩, hk42⟩, hk43⟩
  simp only [hc4, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
  rcases h4 with ⟨⟨hv4_5, he1s⟩, he2s⟩ | ⟨⟨hv4_6, he1s⟩, he2s⟩
  · have hv3_ne5 : v3.val ≠ 5 := fun h => hv34 (Fin.ext (h.trans hv4_5.symm))
    have h3 := hall3a e1 e2 v3
    unfold r21V3NoPairA6 at h3
    have hc3 : ((e1 != e2) && (v3.val != 5) &&
        (e1.val == 0 || e1.val == 2 || e1.val == 3) &&
        (e2.val == 0 || e2.val == 2 || e2.val == 3)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
      exact ⟨⟨⟨he12, hv3_ne5⟩, he1s⟩, he2s⟩
    simp only [hc3, ↓reduceIte, hk31, hk32, Bool.and_true, Bool.not_true] at h3
    cases h3
  · have hv3_ne6 : v3.val ≠ 6 := fun h => hv34 (Fin.ext (h.trans hv4_6.symm))
    have h3 := hall3b e1 e2 v3
    unfold r21V3NoPairA7 at h3
    have hc3 : ((e1 != e2) && (v3.val != 6) &&
        (e1.val == 1 || e1.val == 3 || e1.val == 4) &&
        (e2.val == 1 || e2.val == 3 || e2.val == 4)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
      exact ⟨⟨⟨he12, hv3_ne6⟩, he1s⟩, he2s⟩
    simp only [hc3, ↓reduceIte, hk31, hk32, Bool.and_true, Bool.not_true] at h3
    cases h3

end MultiblockAndTriangularWalls

/-! ## Section 3: Point 3 — Unpinned-`a11` `sigmaDiffShift` Breakthrough (`D_R = 128`) & Universal Left-Right Clash -/

section Point3UnpinnedA11

/-- Shifted `sigmaDiff` operator `bigSigma0 x - bigSigma1 (x + Δ)` arising in `W[11]` of
`R21GenC6(0x55555555)` for COMPLETELY UNPINNED `a11` (`Δ = a11 - temp2 a10Const c6 c6`). -/
def sigmaDiffShift (Δ x : Word) : Word :=
  bigSigma0 x - bigSigma1 (x + Δ)

/-- **Point 3 Positive Breakthrough — Unpinned-`a11` `sigmaDiffShift` Collapse (`D_R = 128 > 96`)**:
In `R21GenC6(0x55555555)` with **ALL FOUR RIGHT variables `(a7, a11, a12, a13)` completely unpinned**
(`D_R = 128 > 96`!):
- `f11 = 0xffffffff` and `g11 = 0#32` hold identically for ALL `(a7, a11)`,
- `choose (a7 + Δ) 0xffffffff 0 = a7 + Δ` cancels `majority a7 c6 (~~~c6) = a7` identically for
  ALL `2^32` values of `a11`,
- `W[11]` and `R18` collapse (ZERO `maj`, ZERO `ch` in `a7`!) to exact `sigmaDiffShift Δ a7`! -/
theorem r21GenC6_c6_55555555_unpinned_a11_collapse (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0x55555555#32⟩
    let Δ : Word := a11 - temp2 s.a10Const s.c6 s.c6
    let L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    s.w L0 a7 a11 a12 a13 11 =
      (a12 - temp2 a11 s.a10Const s.c6 - s.c6 - Δ - coeff 11) + sigmaDiffShift Δ a7 ∧
    s.rightPart 18 a7 a11 a12 a13 =
      s.rightPart 18 0#32 a11 a12 a13 - (sigmaDiffShift Δ a7 - sigmaDiffShift Δ 0#32) := by
  intro s Δ L0
  have hc5 : bigSigma0 s.c6 = ~~~s.c6 := show bigSigma0 0x55555555#32 = ~~~0x55555555#32 by decide
  have hw11_eval : ∀ x : Word,
      s.w L0 x a11 a12 a13 11 =
        (a12 - temp2 a11 s.a10Const s.c6 - s.c6 - Δ - coeff 11) + sigmaDiffShift Δ x := by
    intro x
    have hf11 : s.c6 + (s.a10Const - temp2 s.c6 s.c6 x) = 0xffffffff#32 := s.e10_eq_allOnes x
    have hg11 : bigSigma0 s.c6 + (s.c6 - temp2 s.c6 x s.c6) = 0#32 := s.e9_eq_zero x
    have hh11 : 0#32 + (s.c6 - temp2 x s.c6 (bigSigma0 s.c6)) = s.c6 - bigSigma0 x - x := by
      have hm : majority x s.c6 (~~~s.c6) = x :=
        (majority_eq_left_arg_iff s.c6 (~~~s.c6)).mpr BitVec.not_not.symm x
      rw [hc5, temp2, hm]
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    change a12 - temp2 a11 s.a10Const s.c6 -
        ((0#32 + (s.c6 - temp2 x s.c6 (bigSigma0 s.c6))) +
          (bigSigma1 (x + Δ) +
            choose (x + Δ)
              (s.c6 + (s.a10Const - temp2 s.c6 s.c6 x))
              (bigSigma0 s.c6 + (s.c6 - temp2 s.c6 x s.c6)) + coeff 11)) = _
    rw [hf11, hg11, hh11, choose_allOnes_zero]
    unfold sigmaDiffShift
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a12 + -temp2 a11 s.a10Const s.c6 +
          ((-s.c6 + bigSigma0 x + x) + (-bigSigma1 (x + Δ) + (-x + -Δ) + -coeff 11))
        = (x + -x) + (a12 + -temp2 a11 s.a10Const s.c6 + -s.c6 + -Δ + -coeff 11 +
            (bigSigma0 x + -bigSigma1 (x + Δ))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  refine ⟨hw11_eval a7, ?_⟩
  have hw18 : s.w L0 a7 a11 a12 a13 18 = s.w L0 0#32 a11 a12 a13 18 := rfl
  have hw16 : s.w L0 a7 a11 a12 a13 16 = s.w L0 0#32 a11 a12 a13 16 := rfl
  change s.w L0 a7 a11 a12 a13 18 -
      (smallSigma1 (s.w L0 a7 a11 a12 a13 16) + s.w L0 a7 a11 a12 a13 11) =
    s.w L0 0#32 a11 a12 a13 18 -
      (smallSigma1 (s.w L0 0#32 a11 a12 a13 16) + s.w L0 0#32 a11 a12 a13 11) -
      (sigmaDiffShift Δ a7 - sigmaDiffShift Δ 0#32)
  rw [hw18, hw16, hw11_eval a7, hw11_eval 0#32]
  let C := a12 - temp2 a11 s.a10Const s.c6 - s.c6 - Δ - coeff 11
  let B := s.w L0 0#32 a11 a12 a13 18
  let S := smallSigma1 (s.w L0 0#32 a11 a12 a13 16)
  change B - (S + (C + sigmaDiffShift Δ a7)) =
    B - (S + (C + sigmaDiffShift Δ 0#32)) - (sigmaDiffShift Δ a7 - sigmaDiffShift Δ 0#32)
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc B + (-S + (-C + -sigmaDiffShift Δ a7))
      = (sigmaDiffShift Δ 0#32 + -sigmaDiffShift Δ 0#32) +
          (B + (-S + (-C + -sigmaDiffShift Δ a7))) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := by ac_rfl

/-- When `Δ = 0x80000000` (bit-31 flip of `a11`), `x + Δ = x ^^^ Δ` has zero carries, so
`sigmaDiffShift 0x80000000 x` remains purely `GF(2)`-linear inside both `bigSigma0` and `bigSigma1`. -/
theorem sigmaDiffShift_msb_linear (x : Word) :
    sigmaDiffShift 0x80000000#32 x = bigSigma0 x - (bigSigma1 x ^^^ 0x02100040#32) := by
  unfold sigmaDiffShift
  rw [add_msb_eq_xor_msb, bigSigma1_xor]
  have h1 : bigSigma1 0x80000000#32 = 0x02100040#32 := by decide
  rw [h1]

/-- **Exact `R21GenC6` LEFT `a4`-Kill Characterization**:
`R21GenC6.w10Left` is independent of `a4` (necessary for the `O(1)` LEFT `(L17, L18)` cascade)
**iff** `bigSigma0 c6 = c6`. -/
theorem r21GenC6_w10Left_indep_a4_iff (coeff : Nat → Word) (initial target : State) (c6 : Word) :
    (∀ a1 a2 a3 a4 : Word,
      ({ coeff, initial, target, c6 } : R21GenC6).w10Left ⟨a1, a2, a3, a4⟩ =
        ({ coeff, initial, target, c6 } : R21GenC6).w10Left ⟨a1, a2, a3, 0#32⟩) ↔
      bigSigma0 c6 = c6 := by
  constructor
  · intro h
    have hmaj : ∀ x : Word, majority c6 (bigSigma0 c6) x = majority c6 (bigSigma0 c6) 0#32 := by
      intro x
      have hx := h 0#32 0#32 0#32 x
      unfold R21GenC6.w10Left temp2 at hx
      simp only [BitVec.sub_zero] at hx
      have hsub := congrArg (fun u => u - bigSigma0 c6) hx
      rw [BitVec.add_comm (bigSigma0 c6), BitVec.add_sub_cancel,
        BitVec.add_comm (bigSigma0 c6), BitVec.add_sub_cancel] at hsub
      exact hsub
    exact ((majority_indep_right_iff' c6 (bigSigma0 c6)).mp hmaj).symm
  · intro hfix a1 a2 a3 a4
    unfold R21GenC6.w10Left temp2
    have hm := (majority_indep_right_iff' c6 (bigSigma0 c6)).mpr hfix.symm a4
    rw [hm]

/-- **Exact `R21GenC6` RIGHT `W[11]` `a7`-Cancellation Characterization**:
`majority a7 c6 (bigSigma0 c6) = a7` for all `a7` (necessary to cancel `choose (a7 + Δ) -1 0 = a7 + Δ`
in `W[11]`) **iff** `bigSigma0 c6 = ~~~c6`. -/
theorem r21GenC6_w11_maj_cancels_a7_iff (c6 : Word) :
    (∀ a7 : Word, majority a7 c6 (bigSigma0 c6) = a7) ↔ bigSigma0 c6 = ~~~c6 := by
  rw [majority_eq_left_arg_iff]
  constructor
  · intro h
    have h1 := congrArg (~~~ ·) h
    rw [BitVec.not_not] at h1
    exact h1.symm
  · intro h
    rw [h, BitVec.not_not]

/-- **Universal Point-3 Left-Right Fixed-Point Clash**:
1. **NO `c6 : Word`** simultaneously makes `R21GenC6.w10Left` independent of `a4` (`bigSigma0 c6 = c6`)
   AND cancels `a7` in `W[11]` (`bigSigma0 c6 = ~~~c6`), because `c6 ≠ ~~~c6` on all 32 bits!
2. In particular, at `c6 = 0x55555555`, `R21GenC6.leftPart 17` has exact linear slope `-a4`
   (`L17(a4) = L17(0) - a4`), breaking the `O(1)` LEFT `(L17, L18)` cascade! -/
theorem r21GenC6_left_a4_kill_vs_right_w11_cancel_clash (coeff : Nat → Word)
    (initial target : State) :
    (¬ ∃ c6 : Word,
      (∀ a1 a2 a3 a4 : Word,
        ({ coeff, initial, target, c6 } : R21GenC6).w10Left ⟨a1, a2, a3, a4⟩ =
          ({ coeff, initial, target, c6 } : R21GenC6).w10Left ⟨a1, a2, a3, 0#32⟩) ∧
      (∀ a7 : Word, majority a7 c6 (bigSigma0 c6) = a7)) ∧
    (let s : R21GenC6 := ⟨coeff, initial, target, 0x55555555#32⟩
     ∀ a1 a2 a3 a4 : Word,
       s.leftPart 17 ⟨a1, a2, a3, a4⟩ = s.leftPart 17 ⟨a1, a2, a3, 0#32⟩ - a4) := by
  constructor
  · rintro ⟨c6, hL, hR⟩
    have h1 : bigSigma0 c6 = c6 := (r21GenC6_w10Left_indep_a4_iff coeff initial target c6).mp hL
    have h2 : bigSigma0 c6 = ~~~c6 := (r21GenC6_w11_maj_cancels_a7_iff c6).mp hR
    have heq : c6 = ~~~c6 := h1.symm.trans h2
    have hbit := congrArg (fun w : Word => w.getLsbD 0) heq
    simp only [BitVec.getLsbD_not, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and] at hbit
    cases h0 : c6.getLsbD 0 <;> rw [h0] at hbit <;> cases hbit
  · intro s a1 a2 a3 a4
    have hc5 : bigSigma0 s.c6 = ~~~s.c6 := show bigSigma0 0x55555555#32 = ~~~0x55555555#32 by decide
    have hmaj : majority s.c6 (bigSigma0 s.c6) a4 = a4 := by
      rw [hc5]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
        decide_true, Bool.true_and]
      cases s.c6.getLsbD i <;> cases a4.getLsbD i <;> rfl
    have hmaj0 : majority s.c6 (bigSigma0 s.c6) 0#32 = 0#32 := by
      rw [hc5]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases s.c6.getLsbD i <;> rfl
    have hw2 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 2 =
        s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 2 := rfl
    have hw1 : s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 1 =
        s.w ⟨a1, a2, a3, 0#32⟩ 0#32 0#32 0#32 0#32 1 := rfl
    unfold R21GenC6.leftPart R21GenC6.w10Left temp2
    dsimp only
    rw [hw2, hw1, hmaj, hmaj0, BitVec.add_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Point-3 Capacity Wall under `a12 = ~~~d`**:
In `R21GenC6` (`D_R = 128` across `(a7, a11, a12, a13)`), pinning `a12 = ~~~d` (32 bits) to kill
`a13` out of `R18` drops RIGHT capacity to `D_R = 96`, forcing `mL ≥ 64` (`T ≥ 2^64`) even if `kR = 0`. -/
theorem r21GenC6_a12_pin_capacity_wall (mL mR : Nat)
    (hcap : mR + 64 ≤ 96) (hcoll : mL + mR ≥ 96) : mL ≥ 64 :=
  r21_right_capacity_gt96_required 96 mL mR (Nat.le_refl 96) hcap hcoll

/-- **Universal `W[17](a13)` Obstruction on `R21GenC6` / Target-Pinned Block 2**:
Across ALL `2^256` targets and ALL `(a7, a11, a12)` (including the `a12 = ~~~d` slice where `R18` is
independent of `a13`!), `a13` sits at position `d = 4` in `W[17]`, so:
1. Flipping bit 31 of `a13` leaves bits `0..5` of `W[17]` unchanged and strictly flips bit `6`
   (`¬ lowEq 7`),
2. `a13 ↦ W[17](a13)` is universally `¬ IsConst ∧ ¬ IsModAffine ∧ ¬ IsXorAffine`! -/
theorem targetPinned_w17_a13_universal_wall (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 a11 a12 : Word) :
    let f : Word → Word := fun a13 => s.w L a7 a11 a12 a13 17
    (∀ a13 : Word, ¬ lowEq 7 (f (a13 ^^^ 0x80000000#32)) (f a13)) ∧
    ¬ IsConst f ∧ ¬ IsModAffine f ∧ ¬ IsXorAffine f := by
  let h0 : History :=
    ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6,
     (historyOf s.target).x7, 0#32, a12, a11, s.a10Const⟩
  have hfeq : (fun a13 => s.w L a7 a11 a12 a13 17) =
      sliceX4 (s.coeff 17) h0 (historyOf s.target).x3 := rfl
  rw [hfeq]
  refine ⟨?_, d4_nonConst (s.coeff 17) h0 (historyOf s.target).x3,
    d4_not_modAffine (s.coeff 17) h0 (historyOf s.target).x3,
    d4_not_xorAffine (s.coeff 17) h0 (historyOf s.target).x3⟩
  intro a13 hlow
  have h6 := (d4_msb_flip_bit6 (s.coeff 17) h0 (historyOf s.target).x3 a13).2
  have heq := hlow 6 (by decide)
  rw [h6] at heq
  cases (sliceX4 (s.coeff 17) h0 (historyOf s.target).x3 a13).getLsbD 6 <;> simp at heq

end Point3UnpinnedA11

/-! ## Section 4: Point 1 — `GenC6_0` Unpinned-`a11` Collapse, `R19`/`R20` `a7`-Kills, & Universal Feedback-Loop Closure -/

section Point1GenC6Zero

/-- **Point 1 Positive Identity — Unpinned-`a11` `W[11]` Collapse in `GenC6_0`**:
In `GenC6_0` (`c6 = 0, c5 = 0`, where LEFT DOES solve `(L17, L18)` in `O(1)` and `D_R = 128`!),
`f11 = 0xffffffff` and `g11 = 0#32` STILL hold for ALL `2^32` unpinned `a11`, collapsing `W[11]`
(zero `maj`, zero `ch`!) to `C(a11, a12) + bigSigma0 a7 - bigSigma1 (a7 + Δ) - a7`. -/
theorem genC6_0_unpinned_a11_w11_collapse (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0#32⟩
    let Δ : Word := a11 - temp2 s.a10Const 0#32 0#32
    let L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    s.w L0 a7 a11 a12 a13 11 =
      (a12 - temp2 a11 s.a10Const 0#32 - Δ - coeff 11) +
        (bigSigma0 a7 - bigSigma1 (a7 + Δ) - a7) := by
  intro s Δ L0
  have hf11 : s.c6 + (s.a10Const - temp2 s.c6 s.c6 a7) = 0xffffffff#32 := s.e10_eq_allOnes a7
  have hg11 : bigSigma0 s.c6 + (s.c6 - temp2 s.c6 a7 s.c6) = 0#32 := s.e9_eq_zero a7
  have hh11 : 0#32 + (0#32 - temp2 a7 0#32 0#32) = -bigSigma0 a7 := by
    rw [temp2, majority_zero_right', BitVec.add_zero, BitVec.zero_add, BitVec.zero_sub]
  change a12 - temp2 a11 s.a10Const 0#32 -
      ((0#32 + (0#32 - temp2 a7 0#32 (bigSigma0 0#32))) +
        (bigSigma1 (a7 + Δ) +
          choose (a7 + Δ)
            (0#32 + (s.a10Const - temp2 0#32 0#32 a7))
            (bigSigma0 0#32 + (0#32 - temp2 0#32 a7 0#32)) + coeff 11)) = _
  have hc5' : bigSigma0 0#32 = 0#32 := by decide
  rw [show 0#32 + (s.a10Const - temp2 0#32 0#32 a7) = 0xffffffff#32 from hf11,
      show bigSigma0 0#32 + (0#32 - temp2 0#32 a7 0#32) = 0#32 from hg11,
      hc5', hh11, choose_allOnes_zero]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Point 1 Route (b) Positive Identity (`R19` `a7`-Kill at `e12 = 0`)**:
In `GenC6_0` (`c6 = 0`), setting `a12 = temp2 a11 s.a10Const 0#32` forces `e12 = 0#32`, killing
`a7` 100% identically out of `W[12]` and `R19`! -/
theorem genC6_0_e12_zero_kills_a7_r19 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a13 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0#32⟩
    let a12c : Word := temp2 a11 s.a10Const 0#32
    let L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    s.w L0 a7 a11 a12c a13 12 = s.w L0 0#32 a11 a12c a13 12 ∧
    s.rightPart 19 a7 a11 a12c a13 = s.rightPart 19 0#32 a11 a12c a13 := by
  intro s a12c L0
  have hw12 : ∀ x : Word,
      s.w L0 x a11 a12c a13 12 =
        a13 - temp2 a12c a11 s.a10Const -
          (0#32 + (bigSigma1 0#32 + 0xffffffff#32 + coeff 12)) := by
    intro x
    have he12 : 0#32 + (a12c - temp2 a11 s.a10Const 0#32) = 0#32 := by
      simp only [a12c, BitVec.sub_self, BitVec.zero_add]
    have hg12 : 0#32 + (s.a10Const - temp2 0#32 0#32 x) = 0xffffffff#32 := s.e10_eq_allOnes x
    have hh12 : bigSigma0 0#32 + (0#32 - temp2 0#32 x 0#32) = 0#32 := s.e9_eq_zero x
    change a13 - temp2 a12c a11 s.a10Const -
        ((bigSigma0 0#32 + (0#32 - temp2 0#32 x 0#32)) +
          (bigSigma1 (0#32 + (a12c - temp2 a11 s.a10Const 0#32)) +
            choose (0#32 + (a12c - temp2 a11 s.a10Const 0#32))
              (x + (a11 - temp2 s.a10Const 0#32 0#32))
              (0#32 + (s.a10Const - temp2 0#32 0#32 x)) + coeff 12)) = _
    rw [he12, choose_zero', hg12, hh12]
  have h12 : s.w L0 a7 a11 a12c a13 12 = s.w L0 0#32 a11 a12c a13 12 :=
    (hw12 a7).trans (hw12 0#32).symm
  refine ⟨h12, ?_⟩
  have h19 : s.w L0 a7 a11 a12c a13 19 = s.w L0 0#32 a11 a12c a13 19 := rfl
  have h17 : s.w L0 a7 a11 a12c a13 17 = s.w L0 0#32 a11 a12c a13 17 := rfl
  change s.w L0 a7 a11 a12c a13 19 -
      (smallSigma1 (s.w L0 a7 a11 a12c a13 17) + s.w L0 a7 a11 a12c a13 12) =
    s.w L0 0#32 a11 a12c a13 19 -
      (smallSigma1 (s.w L0 0#32 a11 a12c a13 17) + s.w L0 0#32 a11 a12c a13 12)
  rw [h19, h17, h12]

/-- **Point 1 Route (b) Positive Identity (`R20` `a7`-Kill at `e13 = -1`)**:
In `GenC6_0` (`c6 = 0`), setting `a13 = 0xffffffff + temp2 a12 a11 s.a10Const` forces
`e13 = 0xffffffff`, killing `a7` 100% identically out of `W[13]` and `R20`! -/
theorem genC6_0_e13_allOnes_kills_a7_r20 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0#32⟩
    let a13c : Word := 0xffffffff#32 + temp2 a12 a11 s.a10Const
    let L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    s.w L0 a7 a11 a12 a13c 13 = s.w L0 0#32 a11 a12 a13c 13 ∧
    s.rightPart 20 a7 a11 a12 a13c = s.rightPart 20 0#32 a11 a12 a13c := by
  intro s a13c L0
  have hw13 : ∀ x : Word,
      s.w L0 x a11 a12 a13c 13 =
        (historyOf target).x7 - temp2 a13c a12 a11 -
          (0xffffffff#32 + (bigSigma1 0xffffffff#32 +
            (0#32 + (a12 - temp2 a11 s.a10Const 0#32)) + coeff 13)) := by
    intro x
    have he13 : 0#32 + (a13c - temp2 a12 a11 s.a10Const) = 0xffffffff#32 := by
      simp only [a13c, BitVec.zero_add, BitVec.add_sub_cancel]
    have hh13 : 0#32 + (s.a10Const - temp2 0#32 0#32 x) = 0xffffffff#32 := s.e10_eq_allOnes x
    change (historyOf target).x7 - temp2 a13c a12 a11 -
        ((0#32 + (s.a10Const - temp2 0#32 0#32 x)) +
          (bigSigma1 (0#32 + (a13c - temp2 a12 a11 s.a10Const)) +
            choose (0#32 + (a13c - temp2 a12 a11 s.a10Const))
              (0#32 + (a12 - temp2 a11 s.a10Const 0#32))
              (x + (a11 - temp2 s.a10Const 0#32 0#32)) + coeff 13)) = _
    rw [he13, choose_allOnes', hh13]
  have h13 : s.w L0 a7 a11 a12 a13c 13 = s.w L0 0#32 a11 a12 a13c 13 :=
    (hw13 a7).trans (hw13 0#32).symm
  refine ⟨h13, ?_⟩
  have h20 : s.w L0 a7 a11 a12 a13c 20 = s.w L0 0#32 a11 a12 a13c 20 := rfl
  have h18 : s.w L0 a7 a11 a12 a13c 18 = s.w L0 0#32 a11 a12 a13c 18 := rfl
  change s.w L0 a7 a11 a12 a13c 20 -
      (smallSigma1 (s.w L0 a7 a11 a12 a13c 18) + s.w L0 a7 a11 a12 a13c 13) =
    s.w L0 0#32 a11 a12 a13c 20 -
      (smallSigma1 (s.w L0 0#32 a11 a12 a13c 18) + s.w L0 0#32 a11 a12 a13c 13)
  rw [h20, h18, h13]

/-- **Point 1 Route (b) Universal Closure**:
Switching the 2nd RIGHT equation to `R19` (`e12 = 0`) or `R20` (`e13 = -1`) is closed by THREE walls:
1. Pinning `e12 = 0` or `e13 = -1` inside `GenC6_0` drops RIGHT capacity to `D_R = 96` (`mL ≥ 64`),
2. Unfreezing `a8` (`Step21FullSeparable`) breaks `a7`-independence of `a9` iff `a8 ≠ c6`, AND
3. On LEFT of `GenC6_0`, `a4` sits at `d = 0` in `W[4]` (`L19` and `L20`), so `a4 ↦ W[4](a4)` is
   universally `¬ IsConst ∧ ¬ IsModAffine ∧ ¬ IsXorAffine` across all `2^256` initial states! -/
theorem genC6_0_routeB_capacity_and_left_wall (c : Step21FullSeparable.Config)
    (a1 a2 a3 a8 a11 a12 a13 : Word) :
    (∀ mL mR : Nat, mR + 64 ≤ 96 → mL + mR ≥ 96 → mL ≥ 64) ∧
    ((∀ a7 : Word, Step21FullSeparable.a9 c ⟨a7, a8, a11, a12, a13⟩ =
        Step21FullSeparable.a9 c ⟨0#32, a8, a11, a12, a13⟩) ↔ a8 = c.c6) ∧
    (let s : R21GenC6 := ⟨c.coeff, c.initial, c.target, 0#32⟩
     let f4 : Word → Word := fun a4 => s.w ⟨a1, a2, a3, a4⟩ 0#32 0#32 0#32 0#32 4
     ¬ IsConst f4 ∧ ¬ IsModAffine f4 ∧ ¬ IsXorAffine f4) := by
  refine ⟨fun mL mR h1 h2 => r21_right_capacity_gt96_required 96 mL mR (Nat.le_refl 96) h1 h2,
    a9_indep_a7_iff_a8_eq_c6 c a8 a11 a12 a13, ?_⟩
  intro s f4
  let h4 : History :=
    ⟨0#32, a3, a2, a1, (historyOf c.initial).x0, (historyOf c.initial).x1,
     (historyOf c.initial).x2, (historyOf c.initial).x3⟩
  have hf4 : f4 = sliceX0 (c.coeff 4) h4 (bigSigma0 0#32) := rfl
  rw [hf4]
  exact ⟨d0_nonConst (c.coeff 4) h4 (bigSigma0 0#32),
    d0_not_modAffine (c.coeff 4) h4 (bigSigma0 0#32),
    d0_not_xorAffine (c.coeff 4) h4 (bigSigma0 0#32)⟩

/-- **Point 1 Feedback-Loop Universal Bit-6 Wall (`a7 → W[11] → R18`)**:
In `GenC6_0` (`c6 = 0`) across ALL `2^256` targets and ALL `(a7, a11, a12, a13)`, shifting bit 31
of `a7` (`a7 ↦ a7 ^^^ 0x80000000`, preserving `lowEq 31`) leaves bits `0..5` of `W[11]` identical
and **strictly flips bit 6 of BOTH `W[11]` AND `R18`** (`¬ lowEq 7`)!
Hence solving `R17` for `a7` feeds back into bit 6 (and all higher bits) of `R18`, universally
destroying `s20TargetPinned_partialBit_a12_linear_r18`'s `lowEq (13 - b)` linearity in `a13`! -/
theorem genC6_0_w11_a7_msb_breaks_lowEq7 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0#32⟩
    let L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let a7' := a7 ^^^ 0x80000000#32
    (s.w L0 a7' a11 a12 a13 11).getLsbD 6 = !((s.w L0 a7 a11 a12 a13 11).getLsbD 6) ∧
    (s.rightPart 18 a7' a11 a12 a13).getLsbD 6 = !((s.rightPart 18 a7 a11 a12 a13).getLsbD 6) ∧
    ¬ lowEq 7 (s.rightPart 18 a7' a11 a12 a13) (s.rightPart 18 a7 a11 a12 a13) := by
  intro s L0 a7'
  let h11 : History := ⟨a11, s.a10Const, 0#32, 0#32, 0#32, 0#32, bigSigma0 0#32, 0#32⟩
  have hw11_eq : ∀ x : Word, s.w L0 x a11 a12 a13 11 = sliceX4 (coeff 11) h11 a12 x := fun _ => rfl
  have hd4 := d4_msb_flip_bit6 (coeff 11) h11 a12 a7
  have hw11_low : ∀ i, i < 6 →
      (s.w L0 a7' a11 a12 a13 11).getLsbD i = (s.w L0 a7 a11 a12 a13 11).getLsbD i := hd4.1
  have hw11_6 : (s.w L0 a7' a11 a12 a13 11).getLsbD 6 = !((s.w L0 a7 a11 a12 a13 11).getLsbD 6) :=
    hd4.2
  have hr18_6 :
      (s.rightPart 18 a7' a11 a12 a13).getLsbD 6 = !((s.rightPart 18 a7 a11 a12 a13).getLsbD 6) := by
    have h18 : s.w L0 a7' a11 a12 a13 18 = s.w L0 a7 a11 a12 a13 18 := rfl
    have h16 : s.w L0 a7' a11 a12 a13 16 = s.w L0 a7 a11 a12 a13 16 := rfl
    let A := s.w L0 a7 a11 a12 a13 18 - smallSigma1 (s.w L0 a7 a11 a12 a13 16)
    have hre : ∀ x : Word,
        s.w L0 a7 a11 a12 a13 18 - (smallSigma1 (s.w L0 a7 a11 a12 a13 16) + x) = A - x := by
      intro x; simp only [A, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    change (s.w L0 a7' a11 a12 a13 18 -
        (smallSigma1 (s.w L0 a7' a11 a12 a13 16) + s.w L0 a7' a11 a12 a13 11)).getLsbD 6 =
      !((s.w L0 a7 a11 a12 a13 18 -
        (smallSigma1 (s.w L0 a7 a11 a12 a13 16) + s.w L0 a7 a11 a12 a13 11)).getLsbD 6)
    rw [h18, h16, hre, hre]
    exact sub_add_flip_bit6 A (s.w L0 a7' a11 a12 a13 11) (s.w L0 a7 a11 a12 a13 11)
      hw11_low hw11_6
  refine ⟨hw11_6, hr18_6, ?_⟩
  intro hlow
  have h6 := hlow 6 (by decide)
  rw [hr18_6] at h6
  cases (s.rightPart 18 a7 a11 a12 a13).getLsbD 6 <;> simp at h6

/-- **Point 1 Route (c) Exact Bit-Budget Wall**:
Solving `R18` on `lowEq (13 - b)` (`1 ≤ b ≤ 12`) first at fixed `a7` eliminates only `13 - b ≤ 12`
bits of the 64-bit `{R17, R18}` pair, leaving `64 - (13 - b) = 51 + b ≥ 52 > 32` residual bits —
strictly worse than solving `R17` for `a7` first (`32` residual bits)! -/
theorem r21_partial_r18_first_worse_than_r17_first (b : Nat) (hb1 : 1 ≤ b) (hb12 : b ≤ 12) :
    64 - (13 - b) = 51 + b ∧ 64 - (13 - b) ≥ 52 ∧ 64 - (13 - b) > 32 := by
  omega

end Point1GenC6Zero

/-! ## Section 5: Idea 4C — `StepArxCarryCollapse` Support-Pinning & SHA-256 `K[16..20]` Walls -/

section CarryCollapseWalls

/-- **Exact Carry-Free Addition Support-Pinning Law**:
Directly from `StepArxCarryCollapse.add_commutator_zero_iff`, carry-free addition `x + c = x ^^^ c`
holds **iff** `x` is pinned to `false` at EVERY low bit `i < 31` where `c.getLsbD i = true`! -/
theorem carryFree_add_const_pins_bits (x c : Word) :
    x + c = x ^^^ c ↔ ∀ i, i < 31 → c.getLsbD i = true → x.getLsbD i = false := by
  rw [add_commutator_zero_iff]
  constructor
  · intro h i hi hc
    have hbit := congrArg (fun w : BitVec 31 => w.getLsbD i) h
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and, hc, Bool.and_true] at hbit
    exact hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and]
    cases hc : c.getLsbD i
    · simp
    · rw [h i hi hc]; rfl

/-- **Exact `CarryFree4` Disjoint-Support Exclusion Law**:
In `StepPartialFixing.CarryFree4 a b c d`, at every bit position `i < 32`, at most ONE of the
four summands `(a, b, c, d)` can be `true` (all 6 pairwise intersections are identically empty). -/
theorem carryFree4_at_most_one_bit (a b c d : Word) (h : CarryFree4 a b c d) (i : Nat)
    (hi : i < 32) :
    ¬ (a.getLsbD i = true ∧ b.getLsbD i = true) ∧
    ¬ (a.getLsbD i = true ∧ c.getLsbD i = true) ∧
    ¬ (a.getLsbD i = true ∧ d.getLsbD i = true) ∧
    ¬ (b.getLsbD i = true ∧ c.getLsbD i = true) ∧
    ¬ (b.getLsbD i = true ∧ d.getLsbD i = true) ∧
    ¬ (c.getLsbD i = true ∧ d.getLsbD i = true) := by
  have h1 := congrArg (fun w : Word => w.getLsbD i) h.1
  have h2 := congrArg (fun w : Word => w.getLsbD i) h.2.1
  have h3 := congrArg (fun w : Word => w.getLsbD i) h.2.2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at h1 h2 h3
  have hz : (0 : Word).getLsbD i = false := BitVec.getLsbD_zero
  rw [hz] at h1 h2 h3
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;>
    cases hc : c.getLsbD i <;> cases hd : d.getLsbD i <;> simp_all

/-- Number of low bits (`0..30`) pinned to `0` by forcing carry-free addition `x + c = x ^^^ c`. -/
def low31Popcount (c : Word) : Nat :=
  (List.range 31).countP fun i => c.getLsbD i

/-- **Exact SHA-256 `K[16..20]` Carry-Collapse Pinning Count (`79` Bits)**:
Forcing carry-free addition with SHA-256 round constants `K[16..20]` pins `15 + 19 + 16 + 11 + 18 = 79`
low bits across rounds `16..20` alone! -/
theorem sha256_k16_to_k20_carryFree_pinned_bits :
    low31Popcount 0xe49b69c1#32 = 15 ∧
    low31Popcount 0xefbe4786#32 = 19 ∧
    low31Popcount 0x0fc19dc6#32 = 16 ∧
    low31Popcount 0x240ca1cc#32 = 11 ∧
    low31Popcount 0x2de92c6f#32 = 18 ∧
    low31Popcount 0xe49b69c1#32 + low31Popcount 0xefbe4786#32 +
      low31Popcount 0x0fc19dc6#32 + low31Popcount 0x240ca1cc#32 +
      low31Popcount 0x2de92c6f#32 = 79 := by
  decide

end CarryCollapseWalls

end WordRecurrences.StepLeanFirstR21S18ManifoldBreak
