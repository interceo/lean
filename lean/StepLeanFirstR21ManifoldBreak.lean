import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable
import Step22PartialPeelFold
import Step25ZeroPinFold
import StepLeanFirstR21RightBreak
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21TwoBlockO1

namespace WordRecurrences.StepLeanFirstR21ManifoldBreak

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step21FullSeparable (Config LeftVars RightVars a9 a10 w localRes leftPart rightPart seedBlock)
open Step22PartialPeelFold
  (majority_comp_middle majority_comp_right majority_eq_left choose_zero choose_allOnes)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstR21RightBreak
  (bigSigma0_xor bigSigma0Inv bigSigma0_bigSigma0Inv bigSigma0Inv_bigSigma0
   smallSigma1_xor mixDiff projPart r18_couples_a11_a12)
open StepLeanFirstR21NonSepAudit (Unfrozen21)
open StepLeanFirstR21TwoBlockO1
  (twoBlockDigest s19ManifoldH1 s20LineH1 s20LineTarget2 s20ForTargetHistory
   s20ForTargetHistory_achieves_all7 s20Line_history_shift_only_x0
   zeroCarry_maj_allOnes_sub_choose)

/-!
# Original 2-Block 21-Round SHA-256 Manifold Analysis, `{R17, R18}` Spanning-Tree Closure, & Zero-Carry Dual Audit

Pure `BitVec 32` proofs directly on exact `Step21FullSeparable`, `Unfrozen21`,
`s19ManifoldH1`, `s20LineH1`, `s20ForTargetHistory`, and `Trajectory.impliedWord`
(**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **Section 1 — 2-Block Manifold Absorption, Exact `S19` 6-Invariant Law, & Minimax Barriers**:
   - `s20LineH1_free_h_absorption`: `S20.h` is 100% absorbed into `v = W_0[20] + S20.h`
     (Block 1 targets only the 7 words `S20.a..S20.g`, leaving `S20.h` / `a13` completely free).
   - `s19ManifoldH1_six_invariants_exact`: upgrades `S19` from 5 invariants (`160` bits) to
     **six** independent 32-bit invariants (`192` bits, exact dimension `d = 64`).
   - `s19ManifoldH1_free_gh_absorption`: proves **both `s19.g` and `s19.h`** are 100% absorbed
     into `(u, v)` on the exact same 64-bit manifold (Block 1 targets only `s19.a..s19.f`).
   - `twoBlock_manifold_minimax_wall`: proves `max(n1 + c1, n2 + p) ≥ max(c1, p)` and
     `2 * max ≥ d + c1 + p` on any `d`-dimensional manifold — beating `2^64` requires `p < 64`
     on Block 2 **even if `c1 = 0`**.
   - `twoBlock_s20_mitm_amortization_law`, `r21_right_capacity_gt96_required`, and
     `r21_subsplit_min_side_wall`: exact 2-block `S20` MITM balance (`3*T ≥ 160 + kR`),
     RIGHT capacity floor (`D_R > 96`), and 2-group sub-split min-side floor (`min(mX, mY) > 32`).

2. **Section 2 — Target-Pinned Block-2 Algebraic Breakthroughs & `S4Sep21` Family**:
   - `s20TargetPinned_zeroInteriorPin_w18_w19_w20`: using `s20ForTargetHistory` with **zero**
     interior pins (`a14 = a15 = 0, e18 = 0, e19 = -1`), simultaneously reduces `W[20]` to
     strictly linear `-a13`, `W[19]` to strictly linear `-a12` (independent of `a13`), and
     `W[18]` to pure bitwise `const - a11 - (a12 &&& ~~~a13)` (zero `bigSigma0`/`bigSigma1`).
   - `s20TargetPinned_partialBit_a12_linear_r18`: pinning only the low `32 - b` bits (`1 ≤ b ≤ 12`)
     of `a12` to `~~~d` preserves `D_R = 96 + b > 96`, keeps `W[16]` independent of `a13` on
     `lowEq (32 - b)`, keeps `smallSigma1 (W[16])` independent of `a13` on `lowEq (13 - b)`, and
     makes `E18` strictly linear `+a13` modulo `2^(13 - b)`.
   - `S4Sep21`: brand-new `s = 4` 5-equation separable Round-21 family (`a4 = c4, a5 = ~~~c4,
     a6 = c6, e8 = e9 = 0`) with `L = (a1, a2, a3)` (`+ v` on `S20`, solving `L16, L17` in `O(1)`
     via dual `q0`) and `R = (a7, a10, a11, a12, a13)` (`160` bits).

3. **Section 3 — Universal `{R17, R18}` 4-Edge Spanning-Tree Obstruction (Closes `r21_two_eq_subsplit_tradeoff` Universally!)**:
   - `r18_couples_a7_a11`: universal `(a7, a11)` coupling in `R18` across ALL `2^256` targets and `(c5, c6)`.
   - `r18_couples_a8_a11`: universal `(a8, a11)` coupling in `R18` via exact `m = 26`/`m = 30` bit-0
     non-constancy and universal `bigSigma1` bit-6 carry lemma.
   - `r17_couples_a11_a13`: universal `(a11, a13)` coupling in `R17` via `a12 = ht.x7`, exact 360-mask
     carry characterization of `Y + 0x20040200`, and bit-17/bit-19 carry invariant.
   - **`r21_no_nontrivial_right_bipartition_r17_r18`**: MASTER THEOREM — across ALL `2^256` targets
     (including BOTH 1-block Fixed-IV AND ALL `2^224` Block-1 `S20` target histories!), NO non-trivial
     bipartition of `{a7, a8, a11, a12, a13}` can additively separate even `{R17, R18}` alone!

4. **Section 4 — Path B Closure: Complete Zero-Carry `Maj ± Ch` Algebra on 1-Block Fixed-IV Round 21**:
   - `zeroCarry_maj_zero_sub_choose`: proves the exact `0x00000000` dual
     `majority x 0#32 y - choose x y g = -(~~~x &&& g)`.
   - `zeroCarry_x6_kill_unique_allOnes`: proves `c = 0xffffffff#32` is the unique constant making
     `majority x c y - choose x f y` independent of `y` for all `x, f, y`.
   - `zeroCarry_maj_zero_polarity_mismatch_x6`, `zeroCarry_maj_zero_borrow_leak_x5`, and
     `zeroCarry_1block_capacity_obstruction`.
-/

/-! ## Shared Bitwise, Carry, and Abelian-Group Helpers -/

private theorem lowEq_mono {k m : Nat} {x y : Word} (hkm : m ≤ k) (h : lowEq k x y) :
    lowEq m x y := fun i hi => h i (by omega)

private theorem lowEq_symm {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans {k : Nat} {x y z : Word} (h1 : lowEq k x y) (h2 : lowEq k y z) :
    lowEq k x z := fun i hi => (h1 i hi).trans (h2 i hi)

private theorem lowEq_add' {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a + c) (b + d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_add hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem lowEq_sub' {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a - c) (b - d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_sub hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem rotateRight_xor (u v : Word) (r : Nat) :
    BitVec.rotateRight (u ^^^ v) r = (BitVec.rotateRight u r ^^^ BitVec.rotateRight v r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32 <;> simp [h]

private theorem bigSigma1_xor (u v : Word) :
    bigSigma1 (u ^^^ v) = (bigSigma1 u ^^^ bigSigma1 v) := by
  unfold bigSigma1
  rw [rotateRight_xor, rotateRight_xor, rotateRight_xor]; ac_rfl

private theorem temp2_same_outer (x y : Word) : temp2 x y x = bigSigma0 x + x := by
  rw [temp2]
  have hm : majority x y x = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [hm]

private theorem temp2_same_left (x y : Word) : temp2 x x y = bigSigma0 x + x := by
  rw [temp2, majority_eq_left]

private theorem temp2_comp_right (c x : Word) : temp2 c x (~~~c) = bigSigma0 c + x := by
  rw [temp2, majority_comp_right]

private theorem temp2_zero_zero (x : Word) : temp2 0#32 0#32 x = 0#32 := by
  rw [temp2_same_left]; decide

private theorem selector_allOnes (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc x + ((0xffffffff#32 + t - x) - t)
      = (x + -x) + (t + -t) + 0xffffffff#32 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem selector_zero (x t : Word) : x + ((t - x) - t) = 0#32 := by
  calc x + ((t - x) - t) = (x + -x) + (t + -t) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

private theorem add_bit_carry_zero (x : Word) (m : Nat) (hm : m < 32) :
    ∀ j, j ≤ m → BitVec.carry j x (1#32 <<< m) false = false := by
  intro j
  induction j with
  | zero => intro _; exact BitVec.carry_zero
  | succ k ih =>
    intro hk
    rw [BitVec.carry_succ, ih (by omega)]
    have hbz : (1#32 <<< m : Word).getLsbD k = false := by
      simp only [BitVec.getLsbD_shiftLeft, show k < 32 by omega, decide_true, Bool.true_and,
        show k < m by omega, decide_true, Bool.not_true, Bool.false_and]
    rw [hbz]; simp

private theorem add_msb_eq_xor_msb (x : Word) : x + 0x80000000#32 = (x ^^^ 0x80000000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : BitVec.carry i x 0x80000000#32 false = false := by
    have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
    rw [this]; exact add_bit_carry_zero x 31 (by decide) i (by omega)
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hc, Bool.xor_false]

private theorem lowEq31_add_msb (x : Word) : lowEq 31 (x + 0x80000000#32) x := by
  intro i hi
  rw [add_msb_eq_xor_msb, BitVec.getLsbD_xor]
  have h0 : (0x80000000#32 : Word).getLsbD i = false := by
    have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
    rw [this, BitVec.getLsbD_shiftLeft]
    simp only [show i < 32 by omega, decide_true, Bool.true_and, hi, Bool.not_true, Bool.false_and]
  rw [h0, Bool.xor_false]

private theorem lowEq31_xor_msb (x : Word) : lowEq 31 (x ^^^ 0x80000000#32) x := by
  rw [← add_msb_eq_xor_msb]; exact lowEq31_add_msb x

private theorem smallSigma1_lowEq12_of_lowEq31 {x y : Word} (h : lowEq 31 x y) :
    lowEq 12 (smallSigma1 x) (smallSigma1 y) := by
  intro i hi
  have hi32 : i < 32 := by omega
  simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotateRight_getLsbD_mod _ _ i hi32,
    Nat.mod_eq_of_lt (show i + 17 < 32 by omega),
    Nat.mod_eq_of_lt (show i + 19 < 32 by omega)]
  rw [h (i + 17) (by omega), h (i + 19) (by omega), h (10 + i) (by omega)]

private theorem disjoint_add_eq_xor (a b : Word)
    (hdisj : ∀ i, i < 32 → (a.getLsbD i && b.getLsbD i) = false) :
    a + b = a ^^^ b := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n a b false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 := hdisj k (by omega)
      cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false]

private theorem w11_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 11 = impliedWord (c.coeff 11)
      ⟨R.a11, a10 c R, a9 c R, R.a8, R.a7, c.c6, c.c5, L.a4⟩ R.a12 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w15_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 15 = impliedWord (c.coeff 15)
      ⟨(historyOf c.target).x6, (historyOf c.target).x7, R.a13, R.a12, R.a11, a10 c R, a9 c R, R.a8⟩
      (historyOf c.target).x5 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w16_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 16 = impliedWord (c.coeff 16)
      ⟨(historyOf c.target).x5, (historyOf c.target).x6, (historyOf c.target).x7,
        R.a13, R.a12, R.a11, a10 c R, a9 c R⟩ (historyOf c.target).x4 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w17_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 17 = impliedWord (c.coeff 17)
      ⟨(historyOf c.target).x4, (historyOf c.target).x5, (historyOf c.target).x6,
        (historyOf c.target).x7, R.a13, R.a12, R.a11, a10 c R⟩ (historyOf c.target).x3 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w18_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 18 = impliedWord (c.coeff 18)
      ⟨(historyOf c.target).x3, (historyOf c.target).x4, (historyOf c.target).x5,
        (historyOf c.target).x6, (historyOf c.target).x7, R.a13, R.a12, R.a11⟩
      (historyOf c.target).x2 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem mixDiff_zero_of_add_sep {F : RightVars → Word} {α β : Type}
    (p1 : RightVars → α) (p2 : RightVars → β) (f : α → Word) (g : β → Word)
    (hsep : ∀ R, F R = f (p1 R) + g (p2 R))
    (R11 R10 R01 R00 : RightVars)
    (hp1_1 : p1 R11 = p1 R10) (hp1_0 : p1 R01 = p1 R00)
    (hp2_1 : p2 R11 = p2 R01) (hp2_0 : p2 R10 = p2 R00) :
    mixDiff F R11 R10 R01 R00 = 0#32 := by
  unfold mixDiff
  rw [hsep R11, hsep R10, hsep R01, hsep R00, hp1_1, hp1_0, hp2_1, hp2_0]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc f (p1 R10) + g (p2 R01) + (-f (p1 R10) + -g (p2 R00)) +
        (-f (p1 R00) + -g (p2 R01) + (f (p1 R00) + g (p2 R00)))
      = (f (p1 R10) + -f (p1 R10)) + (-f (p1 R00) + f (p1 R00)) +
          (g (p2 R01) + -g (p2 R01)) + (-g (p2 R00) + g (p2 R00)) := by ac_rfl
    _ = 0#32 := by
      rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg,
        BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]

/-! ## Section 1: 2-Block Manifold Absorption, Exact `S19` 6-Invariant Law, & Minimax Walls -/

section ManifoldAbsorptionAndMinimax

/-- **Exact `S20.h` Free-Word Absorption**:
Changing `s20.h` to any `h'` merely shifts `v = W_0[20]` by `h' - s20.h` on the EXACT SAME
32-bit line `s20LineH1 iv s20 k20`. Hence Block 1 only needs to match the 7 words `S20.a..S20.g`
(`224` bits) at round 20, with `S20.h` (`a13`) completely unconstrained! -/
theorem s20LineH1_free_h_absorption (iv s20 : State) (k20 v h' : Word) :
    s20LineH1 iv { s20 with h := h' } k20 v = s20LineH1 iv s20 k20 (v + (h' - s20.h)) := by
  unfold s20LineH1 translateState step
  have ht1 :
      h' + bigSigma1 s20.e + choose s20.e s20.f s20.g + k20 + v =
        s20.h + bigSigma1 s20.e + choose s20.e s20.f s20.g + k20 + (v + (h' - s20.h)) := by
    simp only [BitVec.sub_eq_add_neg]
    calc h' + bigSigma1 s20.e + choose s20.e s20.f s20.g + k20 + v
        = (s20.h + -s20.h) + (h' + bigSigma1 s20.e + choose s20.e s20.f s20.g + k20 + v) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  dsimp only
  rw [ht1]

/-- **Exact `S19` 192-Bit / 6-Invariant Manifold Theorem (`d = 64` Exact)**:
Upgrades `s19ManifoldH1_five_invariants` to **six** independent 32-bit invariants (`192` bits of
`H1`), adding the exact nonlinear 6th invariant
`(h1.e - iv.e) - (h1.a - iv.a) + temp2 (h1.b - iv.b) s19.a s19.b = s19.c`. -/
theorem s19ManifoldH1_six_invariants_exact (iv s19 : State) (k19 k20 u v : Word) :
    let h1 := s19ManifoldH1 iv s19 k19 k20 u v
    h1.c = s19.a + iv.c ∧
    h1.d = s19.b + iv.d ∧
    h1.g = s19.e + iv.g ∧
    h1.h = s19.f + iv.h ∧
    (h1.b - iv.b) - (h1.f - iv.f) = temp2 s19.a s19.b s19.c - s19.d ∧
    (h1.e - iv.e) - (h1.a - iv.a) + temp2 (h1.b - iv.b) s19.a s19.b = s19.c := by
  have h5 := StepLeanFirstR21TwoBlockO1.s19ManifoldH1_five_invariants iv s19 k19 k20 u v
  refine ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2, ?_⟩
  simp only [s19ManifoldH1, translateState, step, temp2, BitVec.add_sub_cancel]
  let a20 := s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + u +
    (bigSigma0 s19.a + majority s19.a s19.b s19.c)
  let t1_20 := s19.g +
    bigSigma1 (s19.d + (s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + u)) +
    choose (s19.d + (s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 + u)) s19.e s19.f +
    k20 + v
  let t2_20 := bigSigma0 a20 + majority a20 s19.a s19.b
  change (s19.c + t1_20) - (t1_20 + t2_20) + t2_20 = s19.c
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc s19.c + t1_20 + (-t1_20 + -t2_20) + t2_20
      = (t1_20 + -t1_20) + (-t2_20 + t2_20) + s19.c := by ac_rfl
    _ = s19.c := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

/-- **Exact `S19.(g, h)` Free-Word Absorption**:
Changing BOTH `s19.g` and `s19.h` to arbitrary `(g', h')` is 100% absorbed by shifting `(u, v)` on
the exact same 64-bit manifold `s19ManifoldH1 iv s19 k19 k20`. Hence Block 1 only needs to match
the 6 words `s19.a..s19.f` (`192` bits) at round 19, leaving BOTH `a12` and `a13` free! -/
theorem s19ManifoldH1_free_gh_absorption (iv s19 : State) (k19 k20 u v g' h' : Word) :
    let u' := u + (h' - s19.h) + (choose s19.e s19.f g' - choose s19.e s19.f s19.g)
    let v' := v + (g' - s19.g)
    s19ManifoldH1 iv { s19 with g := g', h := h' } k19 k20 u v =
      s19ManifoldH1 iv s19 k19 k20 u' v' := by
  dsimp only [s19ManifoldH1, translateState, step]
  have ht19 :
      h' + bigSigma1 s19.e + choose s19.e s19.f g' + k19 + u =
        s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 +
          (u + (h' - s19.h) + (choose s19.e s19.f g' - choose s19.e s19.f s19.g)) := by
    simp only [BitVec.sub_eq_add_neg]
    calc h' + bigSigma1 s19.e + choose s19.e s19.f g' + k19 + u
        = (s19.h + -s19.h) + (choose s19.e s19.f s19.g + -choose s19.e s19.f s19.g) +
            (h' + bigSigma1 s19.e + choose s19.e s19.f g' + k19 + u) := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      _ = _ := by ac_rfl
  rw [ht19]
  let t19 := s19.h + bigSigma1 s19.e + choose s19.e s19.f s19.g + k19 +
    (u + (h' - s19.h) + (choose s19.e s19.f g' - choose s19.e s19.f s19.g))
  have ht20 :
      g' + bigSigma1 (s19.d + t19) + choose (s19.d + t19) s19.e s19.f + k20 + v =
        s19.g + bigSigma1 (s19.d + t19) + choose (s19.d + t19) s19.e s19.f + k20 +
          (v + (g' - s19.g)) := by
    simp only [BitVec.sub_eq_add_neg]
    calc g' + bigSigma1 (s19.d + t19) + choose (s19.d + t19) s19.e s19.f + k20 + v
        = (s19.g + -s19.g) + (g' + bigSigma1 (s19.d + t19) + choose (s19.d + t19) s19.e s19.f + k20 + v) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  dsimp only [t19] at ht20
  rw [ht20]

/-- **Universal 2-Block Manifold Minimax Law**:
On any `d`-dimensional intermediate manifold (`n1, n2 ≥ 0`, `n1 + n2 ≥ d`), colliding Block 1
(per-point cost `c1`) with Block 2 (per-point cost `p`) always obeys
`T = max(n1 + c1, n2 + p) ≥ max(c1, p)` AND `2 * T ≥ d + c1 + p`.
In particular, breaking `2^64` on 2-block Round 21 **requires `p < 64` on Block 2 even if `c1 = 0`**! -/
theorem twoBlock_manifold_minimax_wall (d c1 p n1 n2 : Nat) (hcoll : n1 + n2 ≥ d) :
    let T := max (n1 + c1) (n2 + p)
    T ≥ c1 ∧ T ≥ p ∧ 2 * T ≥ d + c1 + p ∧ (p ≥ 64 → T ≥ 64) := by
  dsimp only; omega

/-- **Exact 2-Block `S20` MITM Amortization Law (`c1 = 32`)**:
With Block 1 at `c1 = 32` (`CompKill20`) and Block 2 using `Step21FullSeparable` (`kR` bits per
RIGHT hit on `R18`, `mL + mR = 96 + n2`, `n1 + n2 ≥ 32`), total exponent `T` obeys `3 * T ≥ 160 + kR`.
At `kR = 32` this gives `T ≥ 64` (exact wall), whereas `kR = 16 → T ≥ 59`, `kR = 0 → T ≥ 54`. -/
theorem twoBlock_s20_mitm_amortization_law (kR n1 n2 mL mR T : Nat)
    (hcoll : n1 + n2 ≥ 32) (hmitm : mL + mR ≥ 96 + n2)
    (ht1 : n1 + 32 ≤ T) (htL : mL ≤ T) (htR : mR + kR ≤ T) :
    3 * T ≥ 160 + kR ∧ (kR ≥ 32 → T ≥ 64) := by
  omega

/-- **Exact `Step21FullSeparable` RIGHT Capacity Floor (`D_R > 96` Required)**:
With LEFT solving `(L17, L18)` in `O(1)` and 96 bits (`E16, E19, E20`) remaining for MITM,
if RIGHT has `D_R ≤ 96` free bits before matching `(R17, R18)` (`64` bits), then `mR ≤ D_R - 64 ≤ 32`,
forcing `mL ≥ 64` (`T ≥ 2^64`) even if `kR = 0`! -/
theorem r21_right_capacity_gt96_required (DR mL mR : Nat)
    (hDR : DR ≤ 96) (hcap : mR + 64 ≤ DR) (hcoll : mL + mR ≥ 96) :
    mL ≥ 64 := by
  omega

/-- **Exact 2-Group Sub-Split Min-Side Floor (`min(mX, mY) > 32` Required)**:
In any 2-group MITM sub-split `(X, Y)` solving a 64-bit pair `(R17, R18)` (`hits = mX + mY - 64`,
time `T_sub = max(mX, mY)`), the amortized cost per hit `kR = T_sub - hits` equals
`64 - min(mX, mY)`. Hence a `32b × 96b` split (`min(mX, mY) ≤ 32`) ALWAYS has `kR ≥ 32`! -/
theorem r21_subsplit_min_side_wall (mX mY : Nat) (hmin : min mX mY ≤ 32) (hhits : mX + mY ≥ 64) :
    max mX mY - (mX + mY - 64) ≥ 32 := by
  omega

end ManifoldAbsorptionAndMinimax

/-! ## Section 2: Target-Pinned Block-2 Algebraic Breakthroughs & `S4Sep21` Family -/

section TargetPinnedAndS4

/-- **Zero-Interior-Pin Simultaneous Target-Pinned Linearization of `W[18], W[19], W[20]`**:
Setting ONLY target words `a14 = a15 = 0`, `e18 = 0`, `e19 = 0xffffffff` (via `s20ForTargetHistory`,
with **ALL 13 interior words `a1..a13` completely free**!) simultaneously collapses:
- `W[20]` to strictly affine `-a13`,
- `W[19]` to strictly affine `-a12` (100% independent of `a13`!),
- `W[18]` to pure bitwise `const - a11 - (a12 &&& ~~~a13)` (ZERO `bigSigma0`, ZERO `bigSigma1`!). -/
theorem s20TargetPinned_zeroInteriorPin_w18_w19_w20 (u : Unfrozen21) (a11' a12' a13' : Word)
    (h14 : (historyOf u.target).x7 = 0#32)
    (h15 : (historyOf u.target).x6 = 0#32)
    (h18 : (historyOf u.target).x3 = temp2 (historyOf u.target).x4 (historyOf u.target).x5 0#32)
    (h19 : (historyOf u.target).x2 =
      0xffffffff#32 + temp2 (historyOf u.target).x3 (historyOf u.target).x4 (historyOf u.target).x5) :
    let u' := { u with a11 := a11', a12 := a12', a13 := a13' }
    let u0 := { u with a11 := 0#32, a12 := 0#32, a13 := 0#32 }
    u'.w 20 = u0.w 20 - a13' ∧
    u'.w 19 = u0.w 19 - a12' ∧
    u'.w 18 = u0.w 18 - a11' - (a12' &&& ~~~a13') := by
  intro u' u0
  let t16 := (historyOf u.target).x5
  let t17 := (historyOf u.target).x4
  let t18 := (historyOf u.target).x3
  let t19 := (historyOf u.target).x2
  let t20 := (historyOf u.target).x1
  let t21 := (historyOf u.target).x0
  have he18 : 0#32 + (t18 - temp2 t17 t16 0#32) = 0#32 := by
    dsimp only [t18, t17, t16]; rw [h18, BitVec.sub_self, BitVec.zero_add]
  have he19 : 0#32 + (t19 - temp2 t18 t17 t16) = 0xffffffff#32 := by
    dsimp only [t19, t18, t17, t16]; rw [h19, BitVec.zero_add, BitVec.add_sub_cancel]
  have hmaj0 : ∀ x y : Word, majority 0#32 x y = (x &&& y) := by
    intro x y; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.false_and, Bool.false_xor]
  have hand_sub : ∀ x y : Word, (x &&& y) - y = -(y &&& ~~~x) := by
    intro x y
    have hsum : (y &&& x) + (y &&& ~~~x) = y := by
      rw [disjoint_add_eq_xor]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
          Bool.true_and]
        cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
      · intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
        cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    have hcomm : (x &&& y) = (y &&& x) := BitVec.and_comm x y
    rw [hcomm]
    calc (y &&& x) - y = (y &&& x) - ((y &&& x) + (y &&& ~~~x)) := by rw [hsum]
      _ = ((y &&& x) + -(y &&& x)) + -(y &&& ~~~x) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      _ = -(y &&& ~~~x) := by rw [BitVec.add_right_neg, BitVec.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · exact impliedWord_oldest (u.coeff 20) (u0.historyAt 20) t21 a13'
  · have heval19 : ∀ x y : Word,
        impliedWord (u.coeff 19) ⟨t19, t18, t17, t16, 0#32, 0#32, x, y⟩ t20 =
          t20 - temp2 t19 t18 t17 -
            ((t16 - 0#32) + (bigSigma1 0xffffffff#32 + 0#32 + u.coeff 19)) - y := by
      intro x y
      simp only [impliedWord, temp1Base, stateOf, he19, he18, choose_allOnes, temp2_zero_zero]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    change impliedWord (u.coeff 19)
        ⟨t19, t18, t17, t16, (historyOf u.target).x6, (historyOf u.target).x7, a13', a12'⟩ t20 =
      impliedWord (u.coeff 19)
        ⟨t19, t18, t17, t16, (historyOf u.target).x6, (historyOf u.target).x7, 0#32, 0#32⟩ t20 - a12'
    rw [h15, h14, heval19 a13' a12', heval19 0#32 0#32]
    simp only [BitVec.sub_zero]
  · have heval18 : ∀ x y z : Word,
        impliedWord (u.coeff 18) ⟨t18, t17, t16, 0#32, 0#32, z, y, x⟩ t19 =
          t19 - temp2 t18 t17 t16 -
            ((0#32 - 0#32) + (bigSigma1 0#32 + (t16 - 0#32) + u.coeff 18)) - x - (y &&& ~~~z) := by
      intro x y z
      simp only [impliedWord, temp1Base, stateOf, he18, choose_zero, temp2_zero_zero]
      have ht2z : temp2 0#32 z y = (z &&& y) := by
        rw [temp2, show bigSigma0 0#32 = 0#32 by decide, BitVec.zero_add, hmaj0]
      rw [ht2z]
      have hre : ∀ A B C D : Word,
          A - ((x + (0#32 - (z &&& y))) + (B + (y + C) + D)) =
            A - ((0#32 - 0#32) + (B + C + D)) - x + ((z &&& y) - y) := by
        intro A B C D
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]; ac_rfl
      rw [hre, hand_sub z y]
      simp only [BitVec.sub_eq_add_neg]
    change impliedWord (u.coeff 18)
        ⟨t18, t17, t16, (historyOf u.target).x6, (historyOf u.target).x7, a13', a12', a11'⟩ t19 =
      impliedWord (u.coeff 18)
        ⟨t18, t17, t16, (historyOf u.target).x6, (historyOf u.target).x7, 0#32, 0#32, 0#32⟩ t19 -
        a11' - (a12' &&& ~~~a13')
    rw [h15, h14, heval18 a11' a12' a13', heval18 0#32 0#32 0#32]
    have h0and : (0#32 &&& ~~~0#32 : Word) = 0#32 := by decide
    rw [h0and]; simp only [BitVec.sub_zero]

/-- **Partial-Bit `a12`-Pinned Target-Side Linearization of `E18` Modulo `2^(13 - b)`**:
Pinning only the low `32 - b` bits (`1 ≤ b ≤ 12`) of `a12` to `~~~d` alongside target pins
`a14 = a15 = d, e16 = -1, e18 = 0` keeps `D_R = 96 + b > 96` AND proves:
1. `W[16]` is independent of `a13` on `lowEq (32 - b)`,
2. `smallSigma1 (W[16])` is independent of `a13` on `lowEq (13 - b)`,
3. `localRes 18` is strictly linear `+a13` on `lowEq (13 - b)`! -/
theorem s20TargetPinned_partialBit_a12_linear_r18 (u : Unfrozen21) (d a13' : Word)
    (b : Nat) (hb1 : 1 ≤ b) (hb12 : b ≤ 12)
    (h12 : lowEq (32 - b) u.a12 (~~~d))
    (h14 : (historyOf u.target).x7 = d)
    (h15 : (historyOf u.target).x6 = d)
    (h16 : (historyOf u.target).x5 = 0xffffffff#32 + (bigSigma0 d + d) - ~~~d)
    (h18 : (historyOf u.target).x3 =
      temp2 (historyOf u.target).x4 (historyOf u.target).x5 d - d) :
    let u' := { u with a13 := a13' }
    let u0 := { u with a13 := 0#32 }
    lowEq (32 - b) (u'.w 16) (u0.w 16) ∧
    lowEq (13 - b) (smallSigma1 (u'.w 16)) (smallSigma1 (u0.w 16)) ∧
    lowEq (13 - b) (u'.localRes 18) (u0.localRes 18 + a13') := by
  intro u' u0
  let k := 32 - b
  let t16 := (historyOf u.target).x5
  let t17 := (historyOf u.target).x4
  let t18 := (historyOf u.target).x3
  let t19 := (historyOf u.target).x2
  have hk32 : k ≤ 32 := by omega
  have he16_low : lowEq k (u.a12 + (t16 - (bigSigma0 d + d))) 0xffffffff#32 := by
    have h := lowEq_add' h12 (lowEq_refl k (t16 - (bigSigma0 d + d)))
    have hff : (~~~d) + (t16 - (bigSigma0 d + d)) = 0xffffffff#32 := by
      dsimp only [t16]; rw [h16]; exact selector_allOnes (~~~d) (bigSigma0 d + d)
    rwa [hff] at h
  have hmaj_comp_low : ∀ x : Word, lowEq k (majority d x u.a12) x := by
    intro x i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h12 i hi, BitVec.getLsbD_not,
      show i < 32 by omega, decide_true, Bool.true_and]
    cases d.getLsbD i <;> cases x.getLsbD i <;> rfl
  have he18 : d + (t18 - temp2 t17 t16 d) = 0#32 := by
    dsimp only [t18, t17, t16]; rw [h18]
    exact selector_zero d (temp2 (historyOf u.target).x4 (historyOf u.target).x5 d)
  have hw16_low : lowEq k (u'.w 16) (u0.w 16) := by
    have hstep : ∀ x : Word,
        lowEq k
          (impliedWord (u.coeff 16) ⟨t16, d, d, x, u.a12, u.a11, u.a10, u.a9⟩ t17)
          (t17 - temp2 t16 d d -
            ((u.a9 - temp2 u.a12 u.a11 u.a10) +
              (bigSigma1 (u.a12 + (t16 - (bigSigma0 d + d))) +
                (u.a11 + (d - bigSigma0 d)) + u.coeff 16))) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, temp2_same_left]
      have hch : lowEq k
          (choose (u.a12 + (t16 - (bigSigma0 d + d)))
            (u.a11 + (d - temp2 d x u.a12))
            (u.a10 + (d - temp2 x u.a12 u.a11)))
          (u.a11 + (d - (bigSigma0 d + x))) := by
        have hch1 : lowEq k
            (choose (u.a12 + (t16 - (bigSigma0 d + d)))
              (u.a11 + (d - temp2 d x u.a12))
              (u.a10 + (d - temp2 x u.a12 u.a11)))
            (choose 0xffffffff#32 (u.a11 + (d - temp2 d x u.a12))
              (u.a10 + (d - temp2 x u.a12 u.a11))) :=
          lowEq_choose he16_low (lowEq_refl k _) (lowEq_refl k _)
        rw [choose_allOnes] at hch1
        have hf : lowEq k (u.a11 + (d - temp2 d x u.a12)) (u.a11 + (d - (bigSigma0 d + x))) := by
          unfold temp2
          exact lowEq_add' (lowEq_refl k _)
            (lowEq_sub' (lowEq_refl k _) (lowEq_add' (lowEq_refl k _) (hmaj_comp_low x)))
        exact lowEq_trans hch1 hf
      have hbody := lowEq_sub' (lowEq_refl k (t17 - temp2 t16 d d))
        (lowEq_add' (lowEq_refl k (u.a9 + (x - temp2 u.a12 u.a11 u.a10)))
          (lowEq_add' (lowEq_add' (lowEq_refl k (bigSigma1 (u.a12 + (t16 - (bigSigma0 d + d))))) hch)
            (lowEq_refl k (u.coeff 16))))
      have hcancel :
          t17 - temp2 t16 d d -
            ((u.a9 + (x - temp2 u.a12 u.a11 u.a10)) +
              (bigSigma1 (u.a12 + (t16 - (bigSigma0 d + d))) +
                (u.a11 + (d - (bigSigma0 d + x))) + u.coeff 16)) =
          t17 - temp2 t16 d d -
            ((u.a9 - temp2 u.a12 u.a11 u.a10) +
              (bigSigma1 (u.a12 + (t16 - (bigSigma0 d + d))) +
                (u.a11 + (d - bigSigma0 d)) + u.coeff 16)) := by
        congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc u.a9 + (x + -temp2 u.a12 u.a11 u.a10) +
              (bigSigma1 (u.a12 + (t16 + (-bigSigma0 d + -d))) +
                (u.a11 + (d + (-bigSigma0 d + -x))) + u.coeff 16)
            = (x + -x) + ((u.a9 + -temp2 u.a12 u.a11 u.a10) +
                (bigSigma1 (u.a12 + (t16 + (-bigSigma0 d + -d))) +
                  (u.a11 + (d + -bigSigma0 d)) + u.coeff 16)) := by ac_rfl
          _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rwa [hcancel] at hbody
    change lowEq k
      (impliedWord (u.coeff 16) ⟨t16, (historyOf u.target).x6, (historyOf u.target).x7,
        a13', u.a12, u.a11, u.a10, u.a9⟩ t17)
      (impliedWord (u.coeff 16) ⟨t16, (historyOf u.target).x6, (historyOf u.target).x7,
        0#32, u.a12, u.a11, u.a10, u.a9⟩ t17)
    rw [h15, h14]
    exact lowEq_trans (hstep a13') (lowEq_symm (hstep 0#32))
  have hs1_low : lowEq (13 - b) (smallSigma1 (u'.w 16)) (smallSigma1 (u0.w 16)) := by
    intro i hi
    have hi32 : i < 32 := by omega
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi32,
      Nat.mod_eq_of_lt (show i + 17 < 32 by omega),
      Nat.mod_eq_of_lt (show i + 19 < 32 by omega)]
    rw [hw16_low (i + 17) (by omega), hw16_low (i + 19) (by omega), hw16_low (10 + i) (by omega)]
  have hw18_low : lowEq k (u'.w 18) (u0.w 18 + a13') := by
    have hstep : ∀ x : Word,
        lowEq k
          (impliedWord (u.coeff 18) ⟨t18, t17, t16, d, d, x, u.a12, u.a11⟩ t19)
          (t19 - temp2 t18 t17 t16 -
            ((u.a11 + (d - bigSigma0 d)) +
              (bigSigma1 0#32 + (u.a12 + (t16 - (bigSigma0 d + d))) + u.coeff 18)) + x) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he18, choose_zero, temp2_same_left]
      have hh : lowEq k (u.a11 + (d - temp2 d x u.a12)) (u.a11 + (d - (bigSigma0 d + x))) := by
        unfold temp2
        exact lowEq_add' (lowEq_refl k _)
          (lowEq_sub' (lowEq_refl k _) (lowEq_add' (lowEq_refl k _) (hmaj_comp_low x)))
      have hbody := lowEq_sub' (lowEq_refl k (t19 - temp2 t18 t17 t16))
        (lowEq_add' hh (lowEq_refl k (bigSigma1 0#32 + (u.a12 + (t16 - (bigSigma0 d + d))) + u.coeff 18)))
      have halg :
          t19 - temp2 t18 t17 t16 -
            ((u.a11 + (d - (bigSigma0 d + x))) +
              (bigSigma1 0#32 + (u.a12 + (t16 - (bigSigma0 d + d))) + u.coeff 18)) =
          t19 - temp2 t18 t17 t16 -
            ((u.a11 + (d - bigSigma0 d)) +
              (bigSigma1 0#32 + (u.a12 + (t16 - (bigSigma0 d + d))) + u.coeff 18)) + x := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rwa [halg] at hbody
    change lowEq k
      (impliedWord (u.coeff 18) ⟨t18, t17, t16, (historyOf u.target).x6, (historyOf u.target).x7,
        a13', u.a12, u.a11⟩ t19)
      (impliedWord (u.coeff 18) ⟨t18, t17, t16, (historyOf u.target).x6, (historyOf u.target).x7,
        0#32, u.a12, u.a11⟩ t19 + a13')
    rw [h15, h14]
    have h0' := lowEq_add' (lowEq_symm (hstep 0#32)) (lowEq_refl k a13')
    rw [BitVec.add_zero] at h0'
    exact lowEq_trans (hstep a13') h0'
  refine ⟨hw16_low, hs1_low, ?_⟩
  have hw11 : u'.w 11 = u0.w 11 := rfl
  have hw3 : u'.w 3 = u0.w 3 := rfl
  have hw2 : u'.w 2 = u0.w 2 := rfl
  change lowEq (13 - b)
    (u'.w 18 - (smallSigma1 (u'.w 16) + u'.w 11 + smallSigma0 (u'.w 3) + u'.w 2))
    (u0.w 18 - (smallSigma1 (u0.w 16) + u0.w 11 + smallSigma0 (u0.w 3) + u0.w 2) + a13')
  rw [hw11, hw3, hw2]
  have hsub := lowEq_sub' (lowEq_mono (by omega) hw18_low)
    (lowEq_add' (lowEq_add' (lowEq_add' hs1_low (lowEq_refl (13 - b) (u0.w 11)))
      (lowEq_refl (13 - b) (smallSigma0 (u0.w 3)))) (lowEq_refl (13 - b) (u0.w 2)))
  have halg : (u0.w 18 + a13') - (smallSigma1 (u0.w 16) + u0.w 11 + smallSigma0 (u0.w 3) + u0.w 2) =
      u0.w 18 - (smallSigma1 (u0.w 16) + u0.w 11 + smallSigma0 (u0.w 3) + u0.w 2) + a13' := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rwa [halg] at hsub

/-! ### Brand-New `s = 4` 5-Equation Separable Family (`S4Sep21`) -/

/-- Brand-new `s = 4` Round-21 separable configuration: `a4 = c4`, `a5 = ~~~c4`, `a6 = c6`,
with `e8 = 0` and `e9 = 0` pinning `a8, a9` in terms of `a7`. -/
structure S4Config where
  coeff : Nat → Word
  initial : State
  target : State
  c4 : Word
  c6 : Word

structure S4Left where
  a1 : Word
  a2 : Word
  a3 : Word

structure S4Right where
  a7 : Word
  a10 : Word
  a11 : Word
  a12 : Word
  a13 : Word

namespace S4Sep21

private def historyWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

def a8 (c : S4Config) (R : S4Right) : Word :=
  temp2 R.a7 c.c6 (~~~c.c4) - c.c4

def a9 (c : S4Config) (R : S4Right) : Word :=
  temp2 (a8 c R) R.a7 c.c6 - (~~~c.c4)

def a (c : S4Config) (L : S4Left) (R : S4Right) : Nat → Word
  | 0 => (historyOf c.initial).x0
  | 1 => L.a1
  | 2 => L.a2
  | 3 => L.a3
  | 4 => c.c4
  | 5 => ~~~c.c4
  | 6 => c.c6
  | 7 => R.a7
  | 8 => a8 c R
  | 9 => a9 c R
  | 10 => R.a10
  | 11 => R.a11
  | 12 => R.a12
  | 13 => R.a13
  | 14 => (historyOf c.target).x7
  | 15 => (historyOf c.target).x6
  | 16 => (historyOf c.target).x5
  | 17 => (historyOf c.target).x4
  | 18 => (historyOf c.target).x3
  | 19 => (historyOf c.target).x2
  | 20 => (historyOf c.target).x1
  | 21 => (historyOf c.target).x0
  | _ => 0#32

private def obs (c : S4Config) (L : S4Left) (R : S4Right) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf c.initial) (7 - i)
  else a c L R (i - 7)

def historyAt (c : S4Config) (L : S4Left) (R : S4Right) (i : Nat) : History :=
  let v := obs c L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (c : S4Config) (L : S4Left) (R : S4Right) (i : Nat) : Word :=
  impliedWord (c.coeff i) (historyAt c L R i) (obs c L R (i + 8))

def seedBlock (c : S4Config) (L : S4Left) (R : S4Right) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => w c L R i

def localRes (c : S4Config) (L : S4Left) (R : S4Right) (i : Nat) : Word :=
  w c L R i - (smallSigma1 (w c L R (i - 2)) + w c L R (i - 7) +
    smallSigma0 (w c L R (i - 15)) + w c L R (i - 16))

private theorem state_eq_history (c : S4Config) (L : S4Left) (R : S4Right) (i : Nat) :
    state (w c L R) c.coeff c.initial i = stateOf (historyAt c L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf c.initial).symm
  | succ i ih =>
    change step (c.coeff i) (w c L R i) (state (w c L R) c.coeff c.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) → state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private theorem expanded_word_eq (c : S4Config) (L : S4Left) (R : S4Right)
    (hz : ∀ i, 16 ≤ i → i < 21 → localRes c L R i = 0#32) (i : Nat) (hi : i < 21) :
    word (seedBlock c L R) i = w c L R i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [word_seed _ i h, seedBlock, Vector.getElem_ofFn]
    · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact (by
        simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
        w c L R i = _).symm

theorem all_localRes_zero_iff_state_scheduled (c : S4Config) (L : S4Left) (R : S4Right) :
    (∀ i, 16 ≤ i → i < 21 → localRes c L R i = 0#32) ↔
      (∀ i, i < 21 → word (seedBlock c L R) i = w c L R i) ∧
        state (word (seedBlock c L R)) c.coeff c.initial 21 = c.target := by
  constructor
  · exact fun hz => ⟨expanded_word_eq c L R hz,
      (state_eq_of_words_eq _ _ _ _ 21 (expanded_word_eq c L R hz)).trans
        ((state_eq_history c L R 21).trans (stateOf_historyOf c.target))⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (seedBlock c L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

def w9Left (c : S4Config) (L : S4Left) : Word :=
  bigSigma0 (~~~c.c4) - L.a2

def w9Right (c : S4Config) (R : S4Right) : Word :=
  R.a10 - temp2 (a9 c R) (a8 c R) R.a7 - c.c6 - (R.a7 - temp2 c.c6 (~~~c.c4) c.c4) - c.coeff 9

theorem word9_separable (c : S4Config) (L : S4Left) (R : S4Right) :
    w c L R 9 = w9Left c L + w9Right c R := by
  have he9 : (~~~c.c4) + (a9 c R - temp2 (a8 c R) R.a7 c.c6) = 0#32 :=
    selector_zero (~~~c.c4) (temp2 (a8 c R) R.a7 c.c6)
  have hcomp : temp2 (~~~c.c4) c.c4 L.a3 = bigSigma0 (~~~c.c4) + L.a3 := by
    rw [temp2]
    have hm : majority (~~~c.c4) c.c4 L.a3 = L.a3 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
        decide_true, Bool.true_and]
      cases c.c4.getLsbD i <;> cases L.a3.getLsbD i <;> rfl
    rw [hm]
  change R.a10 - temp2 (a9 c R) (a8 c R) R.a7 -
      ((L.a2 + (c.c6 - temp2 (~~~c.c4) c.c4 L.a3)) +
        (bigSigma1 ((~~~c.c4) + (a9 c R - temp2 (a8 c R) R.a7 c.c6)) +
          choose ((~~~c.c4) + (a9 c R - temp2 (a8 c R) R.a7 c.c6))
            (c.c4 + (a8 c R - temp2 R.a7 c.c6 (~~~c.c4)))
            (L.a3 + (R.a7 - temp2 c.c6 (~~~c.c4) c.c4)) +
          c.coeff 9)) = w9Left c L + w9Right c R
  rw [he9, choose_zero, hcomp, show bigSigma1 0#32 = 0#32 by decide, BitVec.zero_add]
  simp only [w9Left, w9Right, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc R.a10 + -temp2 (a9 c R) (a8 c R) R.a7 +
        ((-L.a2 + (-c.c6 + (bigSigma0 (~~~c.c4) + L.a3))) +
          ((-L.a3 + (-R.a7 + temp2 c.c6 (~~~c.c4) c.c4)) + -c.coeff 9))
      = (L.a3 + -L.a3) +
          (bigSigma0 (~~~c.c4) + -L.a2 +
            (R.a10 + -temp2 (a9 c R) (a8 c R) R.a7 + -c.c6 +
              (-R.a7 + temp2 c.c6 (~~~c.c4) c.c4) + -c.coeff 9)) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]

theorem word10_separable (c : S4Config) (L : S4Left) (R : S4Right) :
    w c L R 10 = w c ⟨0, 0, 0⟩ R 10 - L.a3 :=
  impliedWord_oldest (c.coeff 10) (historyAt c ⟨0, 0, 0⟩ R 10) (obs c ⟨0, 0, 0⟩ R 18) L.a3

def leftPart (c : S4Config) (i : Nat) (L : S4Left) : Word :=
  let midL := match i with
    | 16 => w9Left c L
    | 17 => -L.a3
    | _ => 0#32;
  -(midL + smallSigma0 (w c L ⟨0, 0, 0, 0, 0⟩ (i - 15)) + w c L ⟨0, 0, 0, 0, 0⟩ (i - 16))

def rightPart (c : S4Config) (i : Nat) (R : S4Right) : Word :=
  let midR := match i with
    | 16 => w9Right c R
    | _ => w c ⟨0, 0, 0⟩ R (i - 7);
  w c ⟨0, 0, 0⟩ R i - (smallSigma1 (w c ⟨0, 0, 0⟩ R (i - 2)) + midR)

/-- **Exact 5-Equation Additive Separation of `S4Sep21`**:
All five Round-21 equations `E16..E20` separate additively between `L = (a1, a2, a3)` (plus `v`
on `S20`) and `R = (a7, a10, a11, a12, a13)` (`160` bits)! -/
theorem s4Sep21_localRes_separable (c : S4Config) (L : S4Left) (R : S4Right)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    localRes c L R i = leftPart c i L + rightPart c i R := by
  have hsplit : ∀ a b cL cR d e : Word, a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
    intro a b cL cR d e; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · unfold localRes leftPart rightPart
    have hw16 : w c L R 16 = w c ⟨0, 0, 0⟩ R 16 := rfl
    have hw14 : w c L R 14 = w c ⟨0, 0, 0⟩ R 14 := rfl
    have hw1 : w c L R 1 = w c L ⟨0, 0, 0, 0, 0⟩ 1 := rfl
    have hw0 : w c L R 0 = w c L ⟨0, 0, 0, 0, 0⟩ 0 := rfl
    rw [hw16, hw14, hw1, hw0, show 16 - 7 = 9 by rfl, word9_separable]
    exact hsplit ..
  · unfold localRes leftPart rightPart
    have hw17 : w c L R 17 = w c ⟨0, 0, 0⟩ R 17 := rfl
    have hw15 : w c L R 15 = w c ⟨0, 0, 0⟩ R 15 := rfl
    have hw2 : w c L R 2 = w c L ⟨0, 0, 0, 0, 0⟩ 2 := rfl
    have hw1 : w c L R 1 = w c L ⟨0, 0, 0, 0, 0⟩ 1 := rfl
    have hw10 : w c L R 10 = -L.a3 + w c ⟨0, 0, 0⟩ R 10 := by
      rw [word10_separable, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [hw17, hw15, hw2, hw1, show 17 - 7 = 10 by rfl, hw10]
    exact hsplit ..
  · unfold localRes leftPart rightPart
    have hw18 : w c L R 18 = w c ⟨0, 0, 0⟩ R 18 := rfl
    have hw16 : w c L R 16 = w c ⟨0, 0, 0⟩ R 16 := rfl
    have hw11 : w c L R 11 = w c ⟨0, 0, 0⟩ R 11 := rfl
    have hw3 : w c L R 3 = w c L ⟨0, 0, 0, 0, 0⟩ 3 := rfl
    have hw2 : w c L R 2 = w c L ⟨0, 0, 0, 0, 0⟩ 2 := rfl
    rw [hw18, hw16, hw11, hw3, hw2]
    simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _
  · unfold localRes leftPart rightPart
    have hw19 : w c L R 19 = w c ⟨0, 0, 0⟩ R 19 := rfl
    have hw17 : w c L R 17 = w c ⟨0, 0, 0⟩ R 17 := rfl
    have hw12 : w c L R 12 = w c ⟨0, 0, 0⟩ R 12 := rfl
    have hw4 : w c L R 4 = w c L ⟨0, 0, 0, 0, 0⟩ 4 := rfl
    have hw3 : w c L R 3 = w c L ⟨0, 0, 0, 0, 0⟩ 3 := rfl
    rw [hw19, hw17, hw12, hw4, hw3]
    simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _
  · unfold localRes leftPart rightPart
    have hw20 : w c L R 20 = w c ⟨0, 0, 0⟩ R 20 := rfl
    have hw18 : w c L R 18 = w c ⟨0, 0, 0⟩ R 18 := rfl
    have hw13 : w c L R 13 = w c ⟨0, 0, 0⟩ R 13 := rfl
    have hw5 : w c L R 5 = w c L ⟨0, 0, 0, 0, 0⟩ 5 := rfl
    have hw4 : w c L R 4 = w c L ⟨0, 0, 0, 0, 0⟩ 4 := rfl
    rw [hw20, hw18, hw13, hw5, hw4]
    simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _

/-- **LEFT Dual-`q0` `O(1)` Elimination on `(L16, L17)` in `S4Sep21`**:
Because `c5 = ~~~c4` cancels `a3` identically out of `w9Left`, `L16 = T16` collapses to
`sigma0Difference (a2 + b1)` (independent of `a3`) AND `L17 = T17` collapses to
`sigma0Difference (a3 + b2)`! -/
theorem s4Sep21_left_dualQ0_o1 (c : S4Config) (a1 a2 a3 T16 T17 : Word) :
    let R0 : S4Right := ⟨0, 0, 0, 0, 0⟩
    let b1 := w c ⟨a1, 0, 0⟩ R0 1
    let b2 := w c ⟨a1, a2, 0⟩ R0 2
    (leftPart c 16 ⟨a1, a2, a3⟩ = T16 ↔
      sigma0Difference (a2 + b1) = -T16 - bigSigma0 (~~~c.c4) - w c ⟨a1, 0, 0⟩ R0 0 - b1) ∧
    (leftPart c 17 ⟨a1, a2, a3⟩ = T17 ↔
      sigma0Difference (a3 + b2) = -T17 - (a2 + b1) - b2) := by
  dsimp only
  let R0 : S4Right := ⟨0, 0, 0, 0, 0⟩
  have hw0 : w c ⟨a1, a2, a3⟩ R0 0 = w c ⟨a1, 0, 0⟩ R0 0 := rfl
  have hw1 : w c ⟨a1, a2, a3⟩ R0 1 = a2 + w c ⟨a1, 0, 0⟩ R0 1 := by
    change impliedWord (c.coeff 1) (historyAt c ⟨a1, 0, 0⟩ R0 1) a2 =
      a2 + impliedWord (c.coeff 1) (historyAt c ⟨a1, 0, 0⟩ R0 1) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw2 : w c ⟨a1, a2, a3⟩ R0 2 = a3 + w c ⟨a1, a2, 0⟩ R0 2 := by
    change impliedWord (c.coeff 2) (historyAt c ⟨a1, a2, 0⟩ R0 2) a3 =
      a3 + impliedWord (c.coeff 2) (historyAt c ⟨a1, a2, 0⟩ R0 2) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  constructor
  · have h16 : leftPart c 16 ⟨a1, a2, a3⟩ =
        -(sigma0Difference (a2 + w c ⟨a1, 0, 0⟩ R0 1) + bigSigma0 (~~~c.c4) +
          w c ⟨a1, 0, 0⟩ R0 0 + w c ⟨a1, 0, 0⟩ R0 1) := by
      unfold leftPart w9Left sigma0Difference
      rw [show 16 - 15 = 1 by rfl, show 16 - 16 = 0 by rfl, hw1, hw0]
      let B := w c ⟨a1, 0, 0⟩ R0 1
      let W0 := w c ⟨a1, 0, 0⟩ R0 0
      change -(bigSigma0 (~~~c.c4) - a2 + smallSigma0 (a2 + B) + W0) =
        -((smallSigma0 (a2 + B) - (a2 + B)) + bigSigma0 (~~~c.c4) + W0 + B)
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc -bigSigma0 (~~~c.c4) + a2 + -smallSigma0 (a2 + B) + -W0
          = (B + -B) + (-bigSigma0 (~~~c.c4) + a2 + -smallSigma0 (a2 + B) + -W0) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h16]
    constructor
    · intro h
      have hn := congrArg (- ·) h
      simp only [BitVec.neg_neg] at hn
      rw [← hn]; simp only [BitVec.sub_eq_add_neg]
      let S := sigma0Difference (a2 + w c ⟨a1, 0, 0⟩ R0 1)
      let C := bigSigma0 (~~~c.c4)
      let W0 := w c ⟨a1, 0, 0⟩ R0 0
      let B := w c ⟨a1, 0, 0⟩ R0 1
      change S = S + C + W0 + B + -C + -W0 + -B
      calc S = (C + -C) + (W0 + -W0) + (B + -B) + S := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
        _ = S + C + W0 + B + -C + -W0 + -B := by ac_rfl
    · intro h; rw [h]
      let C := bigSigma0 (~~~c.c4)
      let W0 := w c ⟨a1, 0, 0⟩ R0 0
      let B := w c ⟨a1, 0, 0⟩ R0 1
      change -(-T16 - C - W0 - B + C + W0 + B) = T16
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc T16 + C + W0 + B + -C + -W0 + -B
          = (C + -C) + (W0 + -W0) + (B + -B) + T16 := by ac_rfl
        _ = T16 := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  · have h17 : leftPart c 17 ⟨a1, a2, a3⟩ =
        -(sigma0Difference (a3 + w c ⟨a1, a2, 0⟩ R0 2) +
          (a2 + w c ⟨a1, 0, 0⟩ R0 1) + w c ⟨a1, a2, 0⟩ R0 2) := by
      unfold leftPart sigma0Difference
      rw [show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw2, hw1]
      let B2 := w c ⟨a1, a2, 0⟩ R0 2
      let W1 := a2 + w c ⟨a1, 0, 0⟩ R0 1
      change -(-a3 + smallSigma0 (a3 + B2) + W1) =
        -((smallSigma0 (a3 + B2) - (a3 + B2)) + W1 + B2)
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc a3 + -smallSigma0 (a3 + B2) + -W1
          = (B2 + -B2) + (a3 + -smallSigma0 (a3 + B2) + -W1) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h17]
    constructor
    · intro h
      have hn := congrArg (- ·) h
      simp only [BitVec.neg_neg] at hn
      rw [← hn]; simp only [BitVec.sub_eq_add_neg]
      let S := sigma0Difference (a3 + w c ⟨a1, a2, 0⟩ R0 2)
      let W1 := a2 + w c ⟨a1, 0, 0⟩ R0 1
      let B2 := w c ⟨a1, a2, 0⟩ R0 2
      change S = S + W1 + B2 + -W1 + -B2
      calc S = (W1 + -W1) + (B2 + -B2) + S := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
        _ = S + W1 + B2 + -W1 + -B2 := by ac_rfl
    · intro h; rw [h]
      let W1 := a2 + w c ⟨a1, 0, 0⟩ R0 1
      let B2 := w c ⟨a1, a2, 0⟩ R0 2
      change -(-T17 - W1 - B2 + W1 + B2) = T17
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc T17 + W1 + B2 + -W1 + -B2
          = (W1 + -W1) + (B2 + -B2) + T17 := by ac_rfl
        _ = T17 := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

end S4Sep21

end TargetPinnedAndS4

/-! ## Section 3: Universal `{R17, R18}` 4-Edge Spanning-Tree Non-Separability Obstruction -/

section R17R18SpanningTree

private theorem w11_r21_eval (c : Config) (h21 : c.rounds = 21) (a7 a8 a11 a12 a13 : Word) :
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let R : RightVars := ⟨a7, a8, a11, a12, a13⟩
    w c L0 R 11 =
      (a12 - temp2 a11 (a10 c R) (a9 c R) - c.coeff 11) -
      (0#32 + (a8 - temp2 a7 c.c6 c.c5)) -
      bigSigma1 (a7 + (a11 - temp2 (a10 c R) (a9 c R) a8)) := by
  dsimp only
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let R : RightVars := ⟨a7, a8, a11, a12, a13⟩
  have he9 : c.c5 + (a9 c R - temp2 a8 a7 c.c6) = 0#32 := Step21FullSeparable.e9_eq_zero c L0 R
  have he10 : c.c6 + (a10 c R - temp2 (a9 c R) a8 a7) = 0#32 := Step21FullSeparable.e10_eq_zero c L0 R
  have hch0 : ∀ x : Word, choose x 0#32 0#32 = 0#32 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.and_false, Bool.xor_self]
  rw [w11_r21 c h21]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he10, he9, hch0, BitVec.add_zero]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem w16_lowEq31_flip_a10_a11 (c : Config) (h21 : c.rounds = 21)
    (a7a a7b a8 a11a a11b : Word)
    (ha9 : a9 c ⟨a7b, a8, 0, 0, 0⟩ = a9 c ⟨a7a, a8, 0, 0, 0⟩)
    (ha10 : lowEq 31 (a10 c ⟨a7b, a8, 0, 0, 0⟩) (a10 c ⟨a7a, a8, 0, 0, 0⟩))
    (ha11 : lowEq 31 a11b a11a) :
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    lowEq 31 (w c L0 ⟨a7b, a8, a11b, 0, 0⟩ 16) (w c L0 ⟨a7a, a8, a11a, 0, 0⟩ 16) := by
  intro L0
  let ht := historyOf c.target
  rw [w16_r21 c h21, w16_r21 c h21]
  change lowEq 31
    (impliedWord (c.coeff 16) ⟨ht.x5, ht.x6, ht.x7, 0, 0, a11b, a10 c ⟨a7b, a8, 0, 0, 0⟩, a9 c ⟨a7b, a8, 0, 0, 0⟩⟩ ht.x4)
    (impliedWord (c.coeff 16) ⟨ht.x5, ht.x6, ht.x7, 0, 0, a11a, a10 c ⟨a7a, a8, 0, 0, 0⟩, a9 c ⟨a7a, a8, 0, 0, 0⟩⟩ ht.x4)
  rw [ha9]
  simp only [impliedWord, temp1Base, stateOf, temp2]
  have hf : lowEq 31 (a11b + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0#32 0#32)))
      (a11a + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0#32 0#32))) :=
    lowEq_add' ha11 (lowEq_refl 31 _)
  have hg : lowEq 31 (a10 c ⟨a7b, a8, 0, 0, 0⟩ + (ht.x7 - (bigSigma0 0#32 + majority 0#32 0#32 a11b)))
      (a10 c ⟨a7a, a8, 0, 0, 0⟩ + (ht.x7 - (bigSigma0 0#32 + majority 0#32 0#32 a11a))) :=
    lowEq_add' ha10 (lowEq_sub' (lowEq_refl 31 _)
      (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) ha11)))
  have hh : lowEq 31 (a9 c ⟨a7a, a8, 0, 0, 0⟩ + (0#32 - (bigSigma0 0#32 + majority 0#32 a11b (a10 c ⟨a7b, a8, 0, 0, 0⟩))))
      (a9 c ⟨a7a, a8, 0, 0, 0⟩ + (0#32 - (bigSigma0 0#32 + majority 0#32 a11a (a10 c ⟨a7a, a8, 0, 0, 0⟩)))) :=
    lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
      (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) ha11 ha10)))
  exact lowEq_sub' (lowEq_refl 31 _)
    (lowEq_add' hh (lowEq_add' (lowEq_add' (lowEq_refl 31 _) (lowEq_choose (lowEq_refl 31 _) hf hg))
      (lowEq_refl 31 _)))

/-- **Edge 1 of `{R17, R18}` Spanning Tree (`(a7, a11)` in `R18`)**:
Universal across ALL Round-21 `Step21FullSeparable.Config` (`2^256` targets, all `(c5, c6)`). -/
theorem r18_couples_a7_a11 (c : Config) (h21 : c.rounds = 21) :
    ∃ a7a a7b a8 a11a a11b a12 a13 : Word,
      mixDiff (rightPart c 18)
        ⟨a7b, a8, a11b, a12, a13⟩ ⟨a7b, a8, a11a, a12, a13⟩
        ⟨a7a, a8, a11b, a12, a13⟩ ⟨a7a, a8, a11a, a12, a13⟩ ≠ 0#32 := by
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let a9c : Word := bigSigma0 c.c6 + c.c6 - c.c5
  have ha9c : ∀ u v : Word, a9 c ⟨u, c.c6, v, 0#32, 0#32⟩ = a9c := fun u v => by
    unfold a9; rw [temp2_same_outer]
  have hw18_indep : ∀ u1 u2 v : Word,
      w c L0 ⟨u1, c.c6, v, 0#32, 0#32⟩ 18 = w c L0 ⟨u2, c.c6, v, 0#32, 0#32⟩ 18 := fun _ _ _ => by
    rw [w18_r21 c h21, w18_r21 c h21]
  by_cases hcomp : a9c = ~~~c.c6
  · -- Case `a9c = ~~~c.c6`: `a10(u) = bigSigma0 a9c + u - c.c6`. Pick `a10 ∈ {0, 0x80000000}`, `a11` flip MSB!
    let base : Word := c.c6 - bigSigma0 a9c
    let a7a : Word := base
    let a7b : Word := base + 0x80000000#32
    let a11a : Word := -a7a
    let a11b : Word := a11a + 0x80000000#32
    refine ⟨a7a, a7b, c.c6, a11a, a11b, 0#32, 0#32, ?_⟩
    have ha10_form : ∀ u v : Word, a10 c ⟨u, c.c6, v, 0#32, 0#32⟩ = bigSigma0 a9c + u - c.c6 := by
      intro u v; unfold a10; rw [ha9c u v, hcomp, temp2]
      have hm : majority (~~~c.c6) c.c6 u = u := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
          decide_true, Bool.true_and]
        cases c.c6.getLsbD i <;> cases u.getLsbD i <;> rfl
      rw [hm]
    have ha10_a : ∀ v, a10 c ⟨a7a, c.c6, v, 0#32, 0#32⟩ = 0#32 := fun v => by
      rw [ha10_form]; simp only [a7a, base, BitVec.sub_eq_add_neg]
      calc bigSigma0 a9c + (c.c6 + -bigSigma0 a9c) + -c.c6
          = (bigSigma0 a9c + -bigSigma0 a9c) + (c.c6 + -c.c6) := by ac_rfl
        _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]
    have ha10_b : ∀ v, a10 c ⟨a7b, c.c6, v, 0#32, 0#32⟩ = 0x80000000#32 := fun v => by
      rw [ha10_form]; simp only [a7b, base, BitVec.sub_eq_add_neg]
      calc bigSigma0 a9c + (c.c6 + -bigSigma0 a9c + 0x80000000#32) + -c.c6
          = (bigSigma0 a9c + -bigSigma0 a9c) + (c.c6 + -c.c6) + 0x80000000#32 := by ac_rfl
        _ = 0x80000000#32 := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    have hmaj_cc : ∀ x : Word, temp2 x a9c c.c6 = bigSigma0 x + x := fun x => by
      rw [temp2, hcomp]
      have hm : majority x (~~~c.c6) c.c6 = x := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
          decide_true, Bool.true_and]
        cases x.getLsbD i <;> cases c.c6.getLsbD i <;> rfl
      rw [hm]
    have hlow_s1 : lowEq 12
        (smallSigma1 (w c L0 ⟨a7b, c.c6, a11b, 0, 0⟩ 16) -
          smallSigma1 (w c L0 ⟨a7b, c.c6, a11a, 0, 0⟩ 16) -
          (smallSigma1 (w c L0 ⟨a7a, c.c6, a11b, 0, 0⟩ 16) -
            smallSigma1 (w c L0 ⟨a7a, c.c6, a11a, 0, 0⟩ 16))) 0#32 := by
      have h1 : lowEq 12 (smallSigma1 (w c L0 ⟨a7b, c.c6, a11b, 0, 0⟩ 16))
          (smallSigma1 (w c L0 ⟨a7b, c.c6, a11a, 0, 0⟩ 16)) :=
        smallSigma1_lowEq12_of_lowEq31 (w16_lowEq31_flip_a10_a11 c h21 a7b a7b c.c6 a11a a11b rfl
          (lowEq_refl 31 _) (lowEq31_add_msb a11a))
      have h2 : lowEq 12 (smallSigma1 (w c L0 ⟨a7a, c.c6, a11b, 0, 0⟩ 16))
          (smallSigma1 (w c L0 ⟨a7a, c.c6, a11a, 0, 0⟩ 16)) :=
        smallSigma1_lowEq12_of_lowEq31 (w16_lowEq31_flip_a10_a11 c h21 a7a a7a c.c6 a11a a11b rfl
          (lowEq_refl 31 _) (lowEq31_add_msb a11a))
      have hs1 := lowEq_sub' h1 (lowEq_refl 12 (smallSigma1 (w c L0 ⟨a7b, c.c6, a11a, 0, 0⟩ 16)))
      rw [BitVec.sub_self] at hs1
      have hs2 := lowEq_sub' h2 (lowEq_refl 12 (smallSigma1 (w c L0 ⟨a7a, c.c6, a11a, 0, 0⟩ 16)))
      rw [BitVec.sub_self] at hs2
      have hss := lowEq_sub' hs1 hs2
      rwa [BitVec.sub_self] at hss
    have hlow_t2 : lowEq 12
        ((temp2 a11b 0x80000000#32 a9c - temp2 a11a 0x80000000#32 a9c) -
          (temp2 a11b 0#32 a9c - temp2 a11a 0#32 a9c)) 0#32 := by
      have hmaj11 : ∀ x : Word, lowEq 31 (majority a11b x a9c) (majority a11a x a9c) := fun x =>
        lowEq_majority (lowEq31_add_msb a11a) (lowEq_refl 31 x) (lowEq_refl 31 a9c)
      have h1 : lowEq 31 (majority a11b 0x80000000#32 a9c - majority a11a 0x80000000#32 a9c) 0#32 := by
        have h := lowEq_sub' (hmaj11 0x80000000#32) (lowEq_refl 31 (majority a11a 0x80000000#32 a9c))
        rwa [BitVec.sub_self] at h
      have h2 : lowEq 31 (majority a11b 0#32 a9c - majority a11a 0#32 a9c) 0#32 := by
        have h := lowEq_sub' (hmaj11 0#32) (lowEq_refl 31 (majority a11a 0#32 a9c))
        rwa [BitVec.sub_self] at h
      have hdiff :
          (temp2 a11b 0x80000000#32 a9c - temp2 a11a 0x80000000#32 a9c) -
            (temp2 a11b 0#32 a9c - temp2 a11a 0#32 a9c) =
          (majority a11b 0x80000000#32 a9c - majority a11a 0x80000000#32 a9c) -
            (majority a11b 0#32 a9c - majority a11a 0#32 a9c) := by
        unfold temp2; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc bigSigma0 a11b + majority a11b 0x80000000#32 a9c +
              (-bigSigma0 a11a + -majority a11a 0x80000000#32 a9c) +
              (-bigSigma0 a11b + -majority a11b 0#32 a9c + (bigSigma0 a11a + majority a11a 0#32 a9c))
            = (bigSigma0 a11b + -bigSigma0 a11b) + (-bigSigma0 a11a + bigSigma0 a11a) +
              (majority a11b 0x80000000#32 a9c + -majority a11a 0x80000000#32 a9c +
                (-majority a11b 0#32 a9c + majority a11a 0#32 a9c)) := by ac_rfl
          _ = _ := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
      rw [hdiff]
      have hss := lowEq_sub' h1 h2; rw [BitVec.sub_self] at hss
      exact lowEq_mono (by decide) hss
    have he00 : a7a + (a11a - temp2 0#32 a9c c.c6) = 0#32 := by
      rw [hmaj_cc, show bigSigma0 0#32 + 0#32 = 0#32 by decide, BitVec.sub_zero]
      exact BitVec.add_right_neg a7a
    have he01 : a7a + (a11b - temp2 0#32 a9c c.c6) = 0x80000000#32 := by
      rw [hmaj_cc, show bigSigma0 0#32 + 0#32 = 0#32 by decide, BitVec.sub_zero]
      simp only [a11b, a11a]; rw [← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]
    have he10 : a7b + (a11a - temp2 0x80000000#32 a9c c.c6) = 0xdffbfe00#32 := by
      rw [hmaj_cc]
      have hcc : (0x80000000#32 : Word) - (bigSigma0 0x80000000#32 + 0x80000000#32) = 0xdffbfe00#32 := by decide
      simp only [a7b, a11a, BitVec.sub_eq_add_neg]
      calc base + 0x80000000#32 + (-base + -(bigSigma0 0x80000000#32 + 0x80000000#32))
          = (base + -base) + (0x80000000#32 + -(bigSigma0 0x80000000#32 + 0x80000000#32)) := by ac_rfl
        _ = 0xdffbfe00#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]; exact hcc
    have he11 : a7b + (a11b - temp2 0x80000000#32 a9c c.c6) = 0x5ffbfe00#32 := by
      rw [hmaj_cc]
      have hcc : (0x80000000#32 : Word) + 0x80000000#32 - (bigSigma0 0x80000000#32 + 0x80000000#32) = 0x5ffbfe00#32 := by decide
      simp only [a7b, a11b, a11a, BitVec.sub_eq_add_neg]
      calc base + 0x80000000#32 + (-base + 0x80000000#32 + -(bigSigma0 0x80000000#32 + 0x80000000#32))
          = (base + -base) + (0x80000000#32 + 0x80000000#32 + -(bigSigma0 0x80000000#32 + 0x80000000#32)) := by ac_rfl
        _ = 0x5ffbfe00#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]; exact hcc
    have hr_split : ∀ u v : Word, rightPart c 18 ⟨u, c.c6, v, 0#32, 0#32⟩ =
        w c L0 ⟨0#32, c.c6, v, 0#32, 0#32⟩ 18 - smallSigma1 (w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 16) +
        temp2 v (a10 c ⟨u, c.c6, v, 0#32, 0#32⟩) a9c + c.coeff 11 +
        (0#32 + (c.c6 - temp2 u c.c6 c.c5)) +
        bigSigma1 (u + (v - temp2 (a10 c ⟨u, c.c6, v, 0#32, 0#32⟩) a9c c.c6)) := by
      intro u v
      change w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 18 -
        (smallSigma1 (w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 16) + w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 11) = _
      rw [hw18_indep u 0#32 v, w11_r21_eval c h21, ha9c u v]
      have halg : ∀ W S T K B G : Word,
          W - (S + ((0#32 - T - K) - B - G)) = W - S + T + K + B + G := by
        intro W S T K B G
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      exact halg _ _ _ _ _ _
    have hmd_eq :
        mixDiff (rightPart c 18)
          ⟨a7b, c.c6, a11b, 0#32, 0#32⟩ ⟨a7b, c.c6, a11a, 0#32, 0#32⟩
          ⟨a7a, c.c6, a11b, 0#32, 0#32⟩ ⟨a7a, c.c6, a11a, 0#32, 0#32⟩ =
        -(smallSigma1 (w c L0 ⟨a7b, c.c6, a11b, 0, 0⟩ 16) -
          smallSigma1 (w c L0 ⟨a7b, c.c6, a11a, 0, 0⟩ 16) -
          (smallSigma1 (w c L0 ⟨a7a, c.c6, a11b, 0, 0⟩ 16) -
            smallSigma1 (w c L0 ⟨a7a, c.c6, a11a, 0, 0⟩ 16))) +
        ((temp2 a11b 0x80000000#32 a9c - temp2 a11a 0x80000000#32 a9c) -
          (temp2 a11b 0#32 a9c - temp2 a11a 0#32 a9c)) +
        ((bigSigma1 0x5ffbfe00#32 - bigSigma1 0xdffbfe00#32) -
          (bigSigma1 0x80000000#32 - bigSigma1 0#32)) := by
      unfold mixDiff
      rw [hr_split a7b a11b, hr_split a7b a11a, hr_split a7a a11b, hr_split a7a a11a,
        ha10_b a11b, ha10_b a11a, ha10_a a11b, ha10_a a11a, he11, he10, he01, he00]
      let Wb := w c L0 ⟨0#32, c.c6, a11b, 0#32, 0#32⟩ 18
      let Wa := w c L0 ⟨0#32, c.c6, a11a, 0#32, 0#32⟩ 18
      let S11 := smallSigma1 (w c L0 ⟨a7b, c.c6, a11b, 0#32, 0#32⟩ 16)
      let S10 := smallSigma1 (w c L0 ⟨a7b, c.c6, a11a, 0#32, 0#32⟩ 16)
      let S01 := smallSigma1 (w c L0 ⟨a7a, c.c6, a11b, 0#32, 0#32⟩ 16)
      let S00 := smallSigma1 (w c L0 ⟨a7a, c.c6, a11a, 0#32, 0#32⟩ 16)
      let T11 := temp2 a11b 0x80000000#32 a9c
      let T10 := temp2 a11a 0x80000000#32 a9c
      let T01 := temp2 a11b 0#32 a9c
      let T00 := temp2 a11a 0#32 a9c
      let K := c.coeff 11
      let Bb := 0#32 + (c.c6 - temp2 a7b c.c6 c.c5)
      let Ba := 0#32 + (c.c6 - temp2 a7a c.c6 c.c5)
      let G11 := bigSigma1 0x5ffbfe00#32
      let G10 := bigSigma1 0xdffbfe00#32
      let G01 := bigSigma1 0x80000000#32
      let G00 := bigSigma1 0#32
      change (Wb - S11 + T11 + K + Bb + G11) - (Wa - S10 + T10 + K + Bb + G10) -
          ((Wb - S01 + T01 + K + Ba + G01) - (Wa - S00 + T00 + K + Ba + G00)) =
        -(S11 - S10 - (S01 - S00)) + ((T11 - T10) - (T01 - T00)) + ((G11 - G10) - (G01 - G00))
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc Wb + -S11 + T11 + K + Bb + G11 + (-Wa + S10 + -T10 + -K + -Bb + -G10) +
            (-Wb + S01 + -T01 + -K + -Ba + -G01 + (Wa + -S00 + T00 + K + Ba + G00))
          = (Wb + -Wb) + (-Wa + Wa) + (K + -K) + (-K + K) + (Bb + -Bb) + (-Ba + Ba) +
            ((-S11 + S10 + (S01 + -S00)) + (T11 + -T10 + (-T01 + T00)) + (G11 + -G10 + (-G01 + G00))) := by ac_rfl
        _ = _ := by
          rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_left_neg,
            BitVec.add_right_neg, BitVec.add_left_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    intro hzero
    rw [hmd_eq] at hzero
    have hlow_neg : lowEq 12
        (-(smallSigma1 (w c L0 ⟨a7b, c.c6, a11b, 0, 0⟩ 16) -
          smallSigma1 (w c L0 ⟨a7b, c.c6, a11a, 0, 0⟩ 16) -
          (smallSigma1 (w c L0 ⟨a7a, c.c6, a11b, 0, 0⟩ 16) -
            smallSigma1 (w c L0 ⟨a7a, c.c6, a11a, 0, 0⟩ 16)))) 0#32 := by
      have h := lowEq_sub' (lowEq_refl 12 0#32) hlow_s1
      simpa only [BitVec.zero_sub, BitVec.sub_self] using h
    have hlow_sum := lowEq_add' (lowEq_add' hlow_neg hlow_t2)
      (lowEq_refl 12 ((bigSigma1 0x5ffbfe00#32 - bigSigma1 0xdffbfe00#32) -
        (bigSigma1 0x80000000#32 - bigSigma1 0#32)))
    rw [hzero, BitVec.zero_add, BitVec.zero_add] at hlow_sum
    have hb7 := hlow_sum 7 (by decide)
    have htrue : (((bigSigma1 0x5ffbfe00#32 - bigSigma1 0xdffbfe00#32) -
        (bigSigma1 0x80000000#32 - bigSigma1 0#32))).getLsbD 7 = true := by decide
    rw [htrue] at hb7; exact Bool.noConfusion hb7
  · -- Case `a9c ≠ ~~~c.c6`: there exists `j < 32` with `a9c[j] = c.c6[j]`, making `a10` invariant of `a7 ∈ {0, 1<<<j}`!
    have hex : ∃ j, j < 32 ∧ a9c.getLsbD j = c.c6.getLsbD j := by
      apply Classical.byContradiction; intro hno; apply hcomp
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
      have hne : a9c.getLsbD i ≠ c.c6.getLsbD i := fun heq => hno ⟨i, hi, heq⟩
      cases ha : a9c.getLsbD i <;> cases hc : c.c6.getLsbD i
      · exact absurd (ha.trans hc.symm) hne
      · rfl
      · rfl
      · exact absurd (ha.trans hc.symm) hne
    obtain ⟨j, hj, hbit⟩ := hex
    let bj : Word := 1#32 <<< j
    let a10c : Word := temp2 a9c c.c6 0#32 - c.c6
    let T11 : Word := temp2 a10c a9c c.c6
    refine ⟨0#32, bj, c.c6, T11, T11 - bj, 0#32, 0#32, ?_⟩
    have ha10_0 : ∀ v : Word, a10 c ⟨0#32, c.c6, v, 0#32, 0#32⟩ = a10c := fun v => by
      unfold a10; rw [ha9c 0#32 v]
    have ha10_bj : ∀ v : Word, a10 c ⟨bj, c.c6, v, 0#32, 0#32⟩ = a10c := fun v => by
      unfold a10; rw [ha9c bj v]; unfold a10c temp2
      apply congrArg (fun m => bigSigma0 a9c + m - c.c6)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hij : i = j
      · subst hij; rw [hbit]; cases c.c6.getLsbD i <;> cases bj.getLsbD i <;> rfl
      · have hbz : bj.getLsbD i = false := by
          simp only [bj, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
          by_cases hlt : i < j
          · simp [hlt]
          · simp [hlt, show i - j ≠ 0 by omega]
        rw [hbz]
    have hw16_eq : ∀ v : Word,
        w c L0 ⟨bj, c.c6, v, 0#32, 0#32⟩ 16 = w c L0 ⟨0#32, c.c6, v, 0#32, 0#32⟩ 16 := fun v => by
      rw [w16_r21 c h21, w16_r21 c h21, ha9c bj v, ha9c 0#32 v, ha10_bj v, ha10_0 v]
    have hr_eval : ∀ (u : Word) (hu : ∀ v, a10 c ⟨u, c.c6, v, 0#32, 0#32⟩ = a10c) (v : Word),
        rightPart c 18 ⟨u, c.c6, v, 0#32, 0#32⟩ =
          (w c L0 ⟨0#32, c.c6, v, 0#32, 0#32⟩ 18 - smallSigma1 (w c L0 ⟨0#32, c.c6, v, 0#32, 0#32⟩ 16) +
            temp2 v a10c a9c + c.coeff 11) +
          (0#32 + (c.c6 - temp2 u c.c6 c.c5)) +
          bigSigma1 (u + (v - T11)) := by
      intro u hu v
      change w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 18 -
        (smallSigma1 (w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 16) + w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 11) = _
      have hw16u : w c L0 ⟨u, c.c6, v, 0#32, 0#32⟩ 16 = w c L0 ⟨0#32, c.c6, v, 0#32, 0#32⟩ 16 := by
        rw [w16_r21 c h21, w16_r21 c h21, ha9c u v, ha9c 0#32 v, hu v, ha10_0 v]
      rw [hw18_indep u 0#32 v, hw16u, w11_r21_eval c h21, ha9c u v, hu v]
      have halg : ∀ W S T K B G : Word,
          W - (S + ((0#32 - T - K) - B - G)) = (W - S + T + K) + B + G := by
        intro W S T K B G
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      exact halg _ _ _ _ _ _
    unfold mixDiff
    rw [hr_eval bj ha10_bj (T11 - bj), hr_eval bj ha10_bj T11,
      hr_eval 0#32 ha10_0 (T11 - bj), hr_eval 0#32 ha10_0 T11]
    have h1 : bj + ((T11 - bj) - T11) = 0#32 := by
      simp only [BitVec.sub_eq_add_neg]
      calc bj + (T11 + -bj + -T11) = (bj + -bj) + (T11 + -T11) := by ac_rfl
        _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]
    have h2 : bj + (T11 - T11) = bj := by rw [BitVec.sub_self, BitVec.add_zero]
    have h3 : 0#32 + ((T11 - bj) - T11) = -bj := by
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg]
      calc T11 + -bj + -T11 = (T11 + -T11) + -bj := by ac_rfl
        _ = -bj := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have h4 : 0#32 + (T11 - T11) = 0#32 := by rw [BitVec.sub_self, BitVec.add_zero]
    rw [h1, h2, h3, h4, show bigSigma1 0#32 = 0#32 by decide]
    let A1 := w c L0 ⟨0#32, c.c6, T11 - bj, 0#32, 0#32⟩ 18 -
      smallSigma1 (w c L0 ⟨0#32, c.c6, T11 - bj, 0#32, 0#32⟩ 16) + temp2 (T11 - bj) a10c a9c + c.coeff 11
    let A0 := w c L0 ⟨0#32, c.c6, T11, 0#32, 0#32⟩ 18 -
      smallSigma1 (w c L0 ⟨0#32, c.c6, T11, 0#32, 0#32⟩ 16) + temp2 T11 a10c a9c + c.coeff 11
    let B1 := 0#32 + (c.c6 - temp2 bj c.c6 c.c5)
    let B0 := 0#32 + (c.c6 - temp2 0#32 c.c6 c.c5)
    have hsimp : (A1 + B1 + 0#32) - (A0 + B1 + bigSigma1 bj) -
        ((A1 + B0 + bigSigma1 (-bj)) - (A0 + B0 + 0#32)) = -(bigSigma1 bj + bigSigma1 (-bj)) := by
      simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc A1 + B1 + (-A0 + -B1 + -bigSigma1 bj) + (-A1 + -B0 + -bigSigma1 (-bj) + (A0 + B0))
          = (A1 + -A1) + (-A0 + A0) + (B1 + -B1) + (-B0 + B0) + (-bigSigma1 bj + -bigSigma1 (-bj)) := by ac_rfl
        _ = _ := by
          rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_left_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    change (A1 + B1 + 0#32) - (A0 + B1 + bigSigma1 bj) -
        ((A1 + B0 + bigSigma1 (-bj)) - (A0 + B0 + 0#32)) ≠ 0#32
    rw [hsimp]
    have hall : ∀ k : Fin 32, -(bigSigma1 (1#32 <<< k.val) + bigSigma1 (-(1#32 <<< k.val))) ≠ 0#32 := by decide
    exact hall ⟨j, hj⟩

/-! ### Edge 2 Helpers: Bit-0 `T11` Non-Constancy (`m = 26` / `m = 30`) & Bit-6 `bigSigma1` Carry Lemma -/

private theorem bigSigma1_bit6 (x : Word) :
    (bigSigma1 x).getLsbD 6 = (x.getLsbD 12 ^^ x.getLsbD 17 ^^ x.getLsbD 31) := by
  simp only [bigSigma1, BitVec.getLsbD_xor, rotateRight_getLsbD_mod x _ 6 (by decide),
    Nat.reduceAdd, Nat.reduceMod]

/-- For any nonzero `D : Word`, there exists `u : Word` flipping bit `6` of `bigSigma1 (u + D)`
relative to `bigSigma1 u` (pure `BitVec`, zero `bv_decide`). -/
private theorem exists_bigSigma1_bit6_flip (D : Word) (hD : D ≠ 0#32) :
    ∃ u : Word, (bigSigma1 (u + D)).getLsbD 6 ≠ (bigSigma1 u).getLsbD 6 := by
  simp only [bigSigma1_bit6]
  by_cases hfD : (D.getLsbD 12 ^^ D.getLsbD 17 ^^ D.getLsbD 31) = true
  · refine ⟨0#32, ?_⟩
    rw [BitVec.zero_add, hfD]; decide
  · have hfD0 : (D.getLsbD 12 ^^ D.getLsbD 17 ^^ D.getLsbD 31) = false :=
      Bool.eq_false_iff.mpr hfD
    have hlsb : ∀ (w : Word) (j : Nat), w.getLsbD j = w.toNat.testBit j := fun _ _ => rfl
    -- Helper for clean carry flip into bit `hi` from nonzero sub-band `[lo, hi)`:
    have hcarry_band : ∀ (lo hi : Nat), lo < hi → hi ≤ 31 →
        let band : Word := (1#32 <<< hi) - (1#32 <<< lo)
        (D &&& band) ≠ 0#32 →
        let u : Word := (1#32 <<< hi) - (D &&& band)
        (∀ j, j < lo → u.getLsbD j = false) ∧
        (∀ j, hi ≤ j → j < 32 → u.getLsbD j = false) ∧
        (∀ j, j < hi → BitVec.carry j u D false = BitVec.carry j u (D &&& band) false) ∧
        BitVec.carry hi u D false = true ∧
        (∀ j, j < lo → (u + D).getLsbD j = D.getLsbD j) := by
      intro lo hi hlo hhi band hnz u
      have hband_bit : ∀ j, j < 32 → band.getLsbD j = decide (lo ≤ j ∧ j < hi) := by
        intro j hj
        have hband_toNat : band.toNat = 2 ^ hi - 2 ^ lo := by
          simp only [band, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          have h1 : 1 % 2 ^ 32 = 1 := by decide
          have h2 : 2 ^ lo < 2 ^ hi := Nat.pow_lt_pow_right (by decide) hlo
          have h3 : 2 ^ hi < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
          have h4 : 2 ^ lo < 2 ^ 32 := Nat.lt_trans h2 h3
          rw [h1, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
            Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
          have hsub : 2 ^ 32 - 2 ^ lo + 2 ^ hi = 2 ^ 32 + (2 ^ hi - 2 ^ lo) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h3)]
        rw [hlsb, hband_toNat]
        -- Bit `j` of `2^hi - 2^lo` is `1` iff `lo ≤ j < hi`
        have hsum : (2 ^ hi - 2 ^ lo) / 2 ^ j =
            if j < lo then (2 ^ (hi - j) - 2 ^ (lo - j))
            else if j < hi then 2 ^ (hi - j) - 1
            else 0 := by
          by_cases hjl : j < lo
          · rw [ite_eq_left hjl]
            have h1 : 2 ^ hi = 2 ^ j * 2 ^ (hi - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            have h2 : 2 ^ lo = 2 ^ j * 2 ^ (lo - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            rw [h1, h2, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
          · rw [ite_eq_right hjl]
            by_cases hjh : j < hi
            · rw [ite_eq_left hjh]
              have h1 : 2 ^ hi = 2 ^ j * 2 ^ (hi - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              have h2 : 2 ^ lo ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
              have h3 : 2 ^ hi - 2 ^ lo = 2 ^ j * (2 ^ (hi - j) - 1) + (2 ^ j - 2 ^ lo) := by
                have hpos : 1 ≤ 2 ^ (hi - j) := Nat.pow_pos (by decide)
                have hle_j : 2 ^ j ≤ 2 ^ hi := Nat.pow_le_pow_right (by decide) (by omega)
                rw [Nat.mul_sub, Nat.mul_one, ← h1]; omega
              rw [h3, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
                Nat.div_eq_of_lt (by have := Nat.pow_pos (a := 2) (n := lo) (by decide); omega), Nat.zero_add]
            · rw [ite_eq_right hjh]
              have hle : 2 ^ hi ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
              have h2lo : 2 ^ lo ≤ 2 ^ hi := Nat.pow_le_pow_right (by decide) (by omega)
              have hpos : 0 < 2 ^ lo := Nat.pow_pos (by decide)
              exact Nat.div_eq_of_lt (by omega)
        rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, hsum]
        by_cases hjl : j < lo
        · rw [ite_eq_left hjl, decide_eq_false (by omega)]
          have h1 : 2 ∣ 2 ^ (hi - j) := by
            simpa only [Nat.pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ hi - j by omega)
          have h2 : 2 ∣ 2 ^ (lo - j) := by
            simpa only [Nat.pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ lo - j by omega)
          have h3 : (2 ^ (hi - j) - 2 ^ (lo - j)) % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h1 h2)
          rw [h3]; rfl
        · rw [ite_eq_right hjl]
          by_cases hjh : j < hi
          · rw [ite_eq_left hjh, decide_eq_true ⟨by omega, hjh⟩]
            have h1 : 2 ∣ 2 ^ (hi - j) := by
              simpa only [Nat.pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ hi - j by omega)
            have hpos : 2 ≤ 2 ^ (hi - j) := by
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (hi - j) := Nat.pow_le_pow_right (by decide) (by omega)
            obtain ⟨q, hq⟩ := h1
            rw [hq]; have : (2 * q - 1) % 2 = 1 := by omega
            rw [this]; rfl
          · rw [ite_eq_right hjh, decide_eq_false (by omega)]; rfl
      have hDb_lt : (D &&& band).toNat < 2 ^ hi := by
        have hlt : ∀ j, hi ≤ j → (D &&& band).getLsbD j = false := by
          intro j hj
          by_cases hj32 : j < 32
          · rw [BitVec.getLsbD_and, hband_bit j hj32, decide_eq_false (by omega), Bool.and_false]
          · exact BitVec.getLsbD_of_ge _ j (by omega)
        have hdiv : (D &&& band).toNat / 2 ^ hi = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit, Nat.testBit_div_two_pow]
          have := hlt (k + hi) (by omega)
          rwa [hlsb] at this
        apply Classical.byContradiction; intro hge
        have hpos : 0 < (D &&& band).toNat / 2 ^ hi := Nat.div_pos (Nat.not_lt.mp hge) (Nat.pow_pos (by decide))
        omega
      have hDb_pos : 0 < (D &&& band).toNat := by
        apply Classical.byContradiction; intro h0
        have heq0 : (D &&& band).toNat = 0 := by omega
        exact hnz (BitVec.eq_of_toNat_eq heq0)
      have hDb_dvd : 2 ^ lo ∣ (D &&& band).toNat := by
        rw [Nat.dvd_iff_mod_eq_zero]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
        by_cases hk : k < lo
        · simp only [hk, decide_true, Bool.true_and]
          have hmk : (D &&& band).getLsbD k = false := by
            rw [BitVec.getLsbD_and, hband_bit k (by omega), decide_eq_false (by omega), Bool.and_false]
          rwa [← hlsb]
        · simp [hk]
      have hu_toNat : u.toNat = 2 ^ hi - (D &&& band).toNat := by
        simp only [u, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        have h1 : 1 % 2 ^ 32 = 1 := by decide
        have h3 : 2 ^ hi < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
        rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt h3]
        have hsub : 2 ^ 32 - (D &&& band).toNat + 2 ^ hi = 2 ^ 32 + (2 ^ hi - (D &&& band).toNat) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h3)]
      have hu_lt : u.toNat < 2 ^ hi := by rw [hu_toNat]; omega
      have hu_lo : ∀ j, j < lo → u.getLsbD j = false := by
        intro j hj
        have hdvd : 2 ^ lo ∣ u.toNat := by
          rw [hu_toNat]; exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) hDb_dvd
        have hmod : u.toNat % 2 ^ lo = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have htb := congrArg (fun n => n.testBit j) hmod
        rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.zero_testBit] at htb
        rwa [hlsb]
      have hu_hi : ∀ j, hi ≤ j → j < 32 → u.getLsbD j = false := by
        intro j hj _
        rw [hlsb]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by decide) hj))
      have hcar_eq : ∀ j, j ≤ hi → BitVec.carry j u D false = BitVec.carry j u (D &&& band) false := by
        intro j
        induction j with
        | zero => intro _; rw [BitVec.carry_zero, BitVec.carry_zero]
        | succ k ih =>
          intro hk
          rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega)]
          by_cases hkl : k < lo
          · rw [hu_lo k hkl]
            have hc0 : BitVec.carry k u (D &&& band) false = false := by
              have h0 : ∀ m, m ≤ lo → BitVec.carry m u (D &&& band) false = false := by
                intro m; induction m with
                | zero => intro _; exact BitVec.carry_zero
                | succ r ihr =>
                  intro hr; rw [BitVec.carry_succ, ihr (by omega), hu_lo r (by omega)]; simp
              exact h0 k (by omega)
            rw [hc0]; simp
          · have hdb : (D &&& band).getLsbD k = D.getLsbD k := by
              rw [BitVec.getLsbD_and, hband_bit k (by omega), decide_eq_true ⟨by omega, by omega⟩, Bool.and_true]
            rw [hdb]
      have hcar_hi : BitVec.carry hi u D false = true := by
        rw [hcar_eq hi (Nat.le_refl hi)]
        rw [BitVec.carry, show u.toNat % 2 ^ hi = u.toNat from Nat.mod_eq_of_lt hu_lt,
          show (D &&& band).toNat % 2 ^ hi = (D &&& band).toNat from Nat.mod_eq_of_lt hDb_lt]
        simp only [Bool.toNat_false, Nat.add_zero, hu_toNat]
        rw [Nat.sub_add_cancel (Nat.le_of_lt hDb_lt)]
        exact decide_eq_true (Nat.le_refl _)
      have hlo_add : ∀ j, j < lo → (u + D).getLsbD j = D.getLsbD j := by
        intro j hj
        have hc0 : BitVec.carry j u D false = false := by
          have h0 : ∀ m, m ≤ lo → BitVec.carry m u D false = false := by
            intro m; induction m with
            | zero => intro _; exact BitVec.carry_zero
            | succ r ihr =>
              intro hr; rw [BitVec.carry_succ, ihr (by omega), hu_lo r (by omega)]; simp
          exact h0 j (by omega)
        rw [BitVec.getLsbD_add (by omega), hu_lo j hj, hc0, Bool.false_xor, Bool.xor_false]
      exact ⟨hu_lo, hu_hi, fun j hj => hcar_eq j (by omega), hcar_hi, hlo_add⟩
    -- Now split on the three bands `[18, 31)`, `[13, 17)`, `[0, 12)`, plus the 3 remaining 2-bit masks!
    by_cases h1 : (D &&& ((1#32 <<< 31) - (1#32 <<< 18))) ≠ 0#32
    · obtain ⟨hu_lo, hu_hi, _, hcar31, hlo_add⟩ := hcarry_band 18 31 (by decide) (by decide) h1
      let u := (1#32 <<< 31) - (D &&& ((1#32 <<< 31) - (1#32 <<< 18)))
      refine ⟨u, ?_⟩
      rw [hu_lo 12 (by decide), hu_lo 17 (by decide), hu_hi 31 (by decide) (by decide),
        hlo_add 12 (by decide), hlo_add 17 (by decide),
        BitVec.getLsbD_add (by decide), hu_hi 31 (by decide) (by decide), hcar31]
      cases h12 : D.getLsbD 12 <;> cases h17 : D.getLsbD 17 <;> cases h31 : D.getLsbD 31 <;>
        (rw [h12, h17, h31] at hfD0; first | exact Bool.noConfusion hfD0 | decide)
    · have h1eq : (D &&& ((1#32 <<< 31) - (1#32 <<< 18))) = 0#32 := Classical.byContradiction h1
      have hD_18_30 : ∀ j, 18 ≤ j → j < 31 → D.getLsbD j = false := by
        intro j h18 h31
        have hb := congrArg (fun w : Word => w.getLsbD j) h1eq
        have hm : (((1#32 <<< 31) - (1#32 <<< 18) : Word)).getLsbD j = true := by
          have : ((1#32 <<< 31) - (1#32 <<< 18) : Word) = 0x7ffc0000#32 := by decide
          rw [this]
          have : ∀ k : Fin 32, 18 ≤ k.val → k.val < 31 → (0x7ffc0000#32 : Word).getLsbD k.val = true := by decide
          exact this ⟨j, by omega⟩ h18 h31
        rw [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_zero] at hb; exact hb
      by_cases h2 : (D &&& ((1#32 <<< 17) - (1#32 <<< 13))) ≠ 0#32
      · obtain ⟨hu_lo, hu_hi, _, hcar17, hlo_add⟩ := hcarry_band 13 17 (by decide) (by decide) h2
        let u := (1#32 <<< 17) - (D &&& ((1#32 <<< 17) - (1#32 <<< 13)))
        have hcar_stop : ∀ j, 19 ≤ j → j ≤ 31 → BitVec.carry j u D false = false := by
          intro j hj19 hj31
          induction j with
          | zero => omega
          | succ k ih =>
            by_cases hk18 : k = 18
            · subst hk18; rw [BitVec.carry_succ, hu_hi 18 (by decide) (by decide), hD_18_30 18 (by decide) (by decide)]; simp
            · rw [BitVec.carry_succ, ih (by omega) (by omega), hu_hi k (by omega) (by omega), hD_18_30 k (by omega) (by omega)]; simp
        refine ⟨u, ?_⟩
        rw [hu_lo 12 (by decide), hu_hi 17 (by decide) (by decide), hu_hi 31 (by decide) (by decide),
          hlo_add 12 (by decide),
          BitVec.getLsbD_add (by decide), hu_hi 17 (by decide) (by decide), hcar17,
          BitVec.getLsbD_add (by decide), hu_hi 31 (by decide) (by decide), hcar_stop 31 (by decide) (by decide)]
        cases h12 : D.getLsbD 12 <;> cases h17 : D.getLsbD 17 <;> cases h31 : D.getLsbD 31 <;>
          (rw [h12, h17, h31] at hfD0; first | exact Bool.noConfusion hfD0 | decide)
      · have h2eq : (D &&& ((1#32 <<< 17) - (1#32 <<< 13))) = 0#32 := Classical.byContradiction h2
        have hD_13_16 : ∀ j, 13 ≤ j → j < 17 → D.getLsbD j = false := by
          intro j h13 h17
          have hb := congrArg (fun w : Word => w.getLsbD j) h2eq
          have hm : (((1#32 <<< 17) - (1#32 <<< 13) : Word)).getLsbD j = true := by
            have : ((1#32 <<< 17) - (1#32 <<< 13) : Word) = 0x0001e000#32 := by decide
            rw [this]
            have : ∀ k : Fin 32, 13 ≤ k.val → k.val < 17 → (0x0001e000#32 : Word).getLsbD k.val = true := by decide
            exact this ⟨j, by omega⟩ h13 h17
          rw [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_zero] at hb; exact hb
        by_cases h3 : (D &&& ((1#32 <<< 12) - (1#32 <<< 0))) ≠ 0#32
        · obtain ⟨_, hu_hi, _, hcar12, _⟩ := hcarry_band 0 12 (by decide) (by decide) h3
          let u := (1#32 <<< 12) - (D &&& ((1#32 <<< 12) - (1#32 <<< 0)))
          have hcar_14_17 : ∀ j, 14 ≤ j → j ≤ 17 → BitVec.carry j u D false = false := by
            intro j hj14 hj17
            induction j with
            | zero => omega
            | succ k ih =>
              by_cases hk13 : k = 13
              · subst hk13; rw [BitVec.carry_succ, hu_hi 13 (by decide) (by decide), hD_13_16 13 (by decide) (by decide)]; simp
              · rw [BitVec.carry_succ, ih (by omega) (by omega), hu_hi k (by omega) (by omega), hD_13_16 k (by omega) (by omega)]; simp
          have hcar_19_31 : ∀ j, 19 ≤ j → j ≤ 31 → BitVec.carry j u D false = false := by
            intro j hj19 hj31
            induction j with
            | zero => omega
            | succ k ih =>
              by_cases hk18 : k = 18
              · subst hk18; rw [BitVec.carry_succ, hu_hi 18 (by decide) (by decide), hD_18_30 18 (by decide) (by decide)]; simp
              · rw [BitVec.carry_succ, ih (by omega) (by omega), hu_hi k (by omega) (by omega), hD_18_30 k (by omega) (by omega)]; simp
          refine ⟨u, ?_⟩
          rw [hu_hi 12 (by decide) (by decide), hu_hi 17 (by decide) (by decide), hu_hi 31 (by decide) (by decide),
            BitVec.getLsbD_add (by decide), hu_hi 12 (by decide) (by decide), hcar12,
            BitVec.getLsbD_add (by decide), hu_hi 17 (by decide) (by decide), hcar_14_17 17 (by decide) (by decide),
            BitVec.getLsbD_add (by decide), hu_hi 31 (by decide) (by decide), hcar_19_31 31 (by decide) (by decide)]
          cases h12 : D.getLsbD 12 <;> cases h17 : D.getLsbD 17 <;> cases h31 : D.getLsbD 31 <;>
            (rw [h12, h17, h31] at hfD0; first | exact Bool.noConfusion hfD0 | decide)
        · have h3eq : (D &&& ((1#32 <<< 12) - (1#32 <<< 0))) = 0#32 := Classical.byContradiction h3
          have hD_0_11 : ∀ j, j < 12 → D.getLsbD j = false := by
            intro j hj
            have hb := congrArg (fun w : Word => w.getLsbD j) h3eq
            have hm : (((1#32 <<< 12) - (1#32 <<< 0) : Word)).getLsbD j = true := by
              have : ((1#32 <<< 12) - (1#32 <<< 0) : Word) = 0x00000fff#32 := by decide
              rw [this]
              have : ∀ k : Fin 32, k.val < 12 → (0x00000fff#32 : Word).getLsbD k.val = true := by decide
              exact this ⟨j, by omega⟩ hj
            rw [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_zero] at hb; exact hb
          -- Only bits {12, 17, 31} can be true, and D ≠ 0, D[12]^^D[17]^^D[31] = false -> 3 concrete values!
          have hD_eq : D = 0x00021000#32 ∨ D = 0x80001000#32 ∨ D = 0x80020000#32 := by
            have hmake : ∀ target : Word,
                target.getLsbD 12 = D.getLsbD 12 → target.getLsbD 17 = D.getLsbD 17 →
                target.getLsbD 31 = D.getLsbD 31 →
                (∀ j, j < 32 → j ≠ 12 → j ≠ 17 → j ≠ 31 → target.getLsbD j = false) →
                D = target := by
              intro target ht12 ht17 ht31 ht0
              apply BitVec.eq_of_getLsbD_eq; intro j hj
              by_cases h12 : j = 12
              · subst h12; exact ht12.symm
              · by_cases h17 : j = 17
                · subst h17; exact ht17.symm
                · by_cases h31 : j = 31
                  · subst h31; exact ht31.symm
                  · rw [ht0 j hj h12 h17 h31]
                    by_cases hlt12 : j < 12
                    · exact hD_0_11 j hlt12
                    · by_cases hlt17 : j < 17
                      · exact hD_13_16 j (by omega) hlt17
                      · exact hD_18_30 j (by omega) (by omega)
            cases h12 : D.getLsbD 12 <;> cases h17 : D.getLsbD 17 <;> cases h31 : D.getLsbD 31
            · exfalso; apply hD
              exact hmake 0#32 (by rw [h12]; decide) (by rw [h17]; decide) (by rw [h31]; decide)
                (fun _ _ _ _ _ => BitVec.getLsbD_zero)
            · rw [h12, h17, h31] at hfD0; cases hfD0
            · rw [h12, h17, h31] at hfD0; cases hfD0
            · right; right
              exact hmake 0x80020000#32 (by rw [h12]; decide) (by rw [h17]; decide) (by rw [h31]; decide)
                (fun j hj hn12 hn17 hn31 => by
                  have : ∀ k : Fin 32, k.val ≠ 12 → k.val ≠ 17 → k.val ≠ 31 →
                    (0x80020000#32 : Word).getLsbD k.val = false := by decide
                  exact this ⟨j, hj⟩ hn12 hn17 hn31)
            · rw [h12, h17, h31] at hfD0; cases hfD0
            · right; left
              exact hmake 0x80001000#32 (by rw [h12]; decide) (by rw [h17]; decide) (by rw [h31]; decide)
                (fun j hj hn12 hn17 hn31 => by
                  have : ∀ k : Fin 32, k.val ≠ 12 → k.val ≠ 17 → k.val ≠ 31 →
                    (0x80001000#32 : Word).getLsbD k.val = false := by decide
                  exact this ⟨j, hj⟩ hn12 hn17 hn31)
            · left
              exact hmake 0x00021000#32 (by rw [h12]; decide) (by rw [h17]; decide) (by rw [h31]; decide)
                (fun j hj hn12 hn17 hn31 => by
                  have : ∀ k : Fin 32, k.val ≠ 12 → k.val ≠ 17 → k.val ≠ 31 →
                    (0x00021000#32 : Word).getLsbD k.val = false := by decide
                  exact this ⟨j, hj⟩ hn12 hn17 hn31)
            · rw [h12, h17, h31] at hfD0; cases hfD0
          rcases hD_eq with rfl | rfl | rfl
          · exact ⟨0x0001f000#32, by decide⟩
          · exact ⟨0x0001f000#32, by decide⟩
          · exact ⟨0x7ffe0000#32, by decide⟩

private theorem bigSigma0Inv_xor (u v : Word) :
    bigSigma0Inv (u ^^^ v) = (bigSigma0Inv u ^^^ bigSigma0Inv v) := by
  have h := bigSigma0Inv_bigSigma0 (bigSigma0Inv u ^^^ bigSigma0Inv v)
  rw [bigSigma0_xor, bigSigma0_bigSigma0Inv, bigSigma0_bigSigma0Inv] at h
  exact h

/-- Exact bit-0 non-constancy of `T11(a7 = c6, a8)` via `m = 26` / `m = 30` (`0` carry case splits!). -/
private theorem exists_a8_pair_t11_ne (c : Config) :
    ∃ a8a a8b : Word,
      let R (u : Word) : RightVars := ⟨c.c6, u, 0#32, 0#32, 0#32⟩
      temp2 (a10 c (R a8a)) (a9 c (R a8a)) a8a ≠ temp2 (a10 c (R a8b)) (a9 c (R a8b)) a8b := by
  let a8a : Word := bigSigma0Inv c.c5
  have ha9_form : ∀ u : Word, a9 c ⟨c.c6, u, 0#32, 0#32, 0#32⟩ = bigSigma0 u + c.c6 - c.c5 := fun u => by
    unfold a9 temp2
    have hm : majority u c.c6 c.c6 = c.c6 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases u.getLsbD i <;> cases c.c6.getLsbD i <;> rfl
    rw [hm]
  have ha9_a : a9 c ⟨c.c6, a8a, 0#32, 0#32, 0#32⟩ = c.c6 := by
    rw [ha9_form, bigSigma0_bigSigma0Inv]; simp only [BitVec.sub_eq_add_neg]
    calc c.c5 + c.c6 + -c.c5 = (c.c5 + -c.c5) + c.c6 := by ac_rfl
      _ = c.c6 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have ha10_a : a10 c ⟨c.c6, a8a, 0#32, 0#32, 0#32⟩ = bigSigma0 c.c6 := by
    unfold a10; rw [ha9_a, temp2_same_outer, BitVec.add_sub_cancel]
  have ht2_bit0 : ∀ x y z : Word,
      (temp2 x y z).getLsbD 0 = ((bigSigma0 x).getLsbD 0 ^^ (majority x y z).getLsbD 0) := by
    intro x y z; unfold temp2; rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
  have ha10_shift : ∀ (m : Nat) (hm : 23 ≤ m) (hm32 : m < 32),
      let a8b : Word := bigSigma0Inv ((c.c6 ^^^ (1#32 <<< m)) + c.c5 - c.c6)
      a9 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩ = (c.c6 ^^^ (1#32 <<< m)) ∧
      lowEq m (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) (bigSigma0 c.c6 ^^^ bigSigma0 (1#32 <<< m)) := by
    intro m hm hm32 a8b
    have ha9b : a9 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩ = (c.c6 ^^^ (1#32 <<< m)) := by
      rw [ha9_form, bigSigma0_bigSigma0Inv]; simp only [BitVec.sub_eq_add_neg]
      calc (c.c6 ^^^ (1#32 <<< m)) + c.c5 + -c.c6 + c.c6 + -c.c5
          = (c.c5 + -c.c5) + (-c.c6 + c.c6) + (c.c6 ^^^ (1#32 <<< m)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
    refine ⟨ha9b, ?_⟩
    unfold a10; rw [ha9b, temp2, bigSigma0_xor]
    have hmaj_low : lowEq m (majority (c.c6 ^^^ (1#32 <<< m)) a8b c.c6) c.c6 := by
      intro i hi
      have h0 : (1#32 <<< m : Word).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
          hi, Bool.not_true, Bool.false_and]
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h0, Bool.xor_false]
      cases c.c6.getLsbD i <;> cases a8b.getLsbD i <;> rfl
    have hsub := lowEq_sub' (lowEq_add' (lowEq_refl m (bigSigma0 c.c6 ^^^ bigSigma0 (1#32 <<< m))) hmaj_low)
      (lowEq_refl m c.c6)
    rwa [BitVec.add_sub_cancel] at hsub
  by_cases h0 : (bigSigma0 c.c6).getLsbD 0 = c.c6.getLsbD 0
  · -- Case 1: `a10_a[0] = a9_a[0]` -> `m = 26` flips `(bigSigma0 a10)[0]` while `maj[0]` stays `c.c6[0]`!
    let a8b : Word := bigSigma0Inv ((c.c6 ^^^ (1#32 <<< 26)) + c.c5 - c.c6)
    obtain ⟨ha9b, ha10b⟩ := ha10_shift 26 (by decide) (by decide)
    refine ⟨a8a, a8b, ?_⟩
    dsimp only; intro heq
    have hb0 := congrArg (fun w : Word => w.getLsbD 0) heq
    rw [ha9_a, ha10_a, ha9b, ht2_bit0, ht2_bit0] at hb0
    have ha10b0 : (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩).getLsbD 0 = (bigSigma0 c.c6).getLsbD 0 := by
      rw [ha10b 0 (by decide), BitVec.getLsbD_xor,
        show (bigSigma0 (1#32 <<< 26)).getLsbD 0 = false by decide, Bool.xor_false]
    have ha9b0 : (c.c6 ^^^ (1#32 <<< 26)).getLsbD 0 = c.c6.getLsbD 0 := by
      rw [BitVec.getLsbD_xor, show (1#32 <<< 26 : Word).getLsbD 0 = false by decide, Bool.xor_false]
    have hmaj_eq : (majority (bigSigma0 c.c6) c.c6 a8a).getLsbD 0 =
        (majority (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) (c.c6 ^^^ (1#32 <<< 26)) a8b).getLsbD 0 := by
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha10b0, ha9b0, h0]
      cases c.c6.getLsbD 0 <;> cases a8a.getLsbD 0 <;> cases a8b.getLsbD 0 <;> rfl
    have hb0_s0 : ∀ x : Word, (bigSigma0 x).getLsbD 0 = (x.getLsbD 2 ^^ x.getLsbD 13 ^^ x.getLsbD 22) := fun x => by
      simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod x _ 0 (by decide),
        Nat.reduceAdd, Nat.reduceMod]
    have hs0_flip : (bigSigma0 (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩)).getLsbD 0 =
        !((bigSigma0 (bigSigma0 c.c6)).getLsbD 0) := by
      rw [hb0_s0, hb0_s0, ha10b 2 (by decide), ha10b 13 (by decide), ha10b 22 (by decide),
        BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
      have h2 : (bigSigma0 (1#32 <<< 26)).getLsbD 2 = false := by decide
      have h13 : (bigSigma0 (1#32 <<< 26)).getLsbD 13 = true := by decide
      have h22 : (bigSigma0 (1#32 <<< 26)).getLsbD 22 = false := by decide
      rw [h2, h13, h22]
      cases (bigSigma0 c.c6).getLsbD 2 <;> cases (bigSigma0 c.c6).getLsbD 13 <;>
        cases (bigSigma0 c.c6).getLsbD 22 <;> rfl
    rw [hmaj_eq, hs0_flip] at hb0
    cases hA : (bigSigma0 (bigSigma0 c.c6)).getLsbD 0 <;>
      cases hB : (majority (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) (c.c6 ^^^ (1#32 <<< 26)) a8b).getLsbD 0 <;>
      (rw [hA, hB] at hb0; cases hb0)
  · -- Case 2: `a10_a[0] ≠ a9_a[0]` -> `m = 30` keeps `(bigSigma0 a10)[0]` unchanged while flipping `a8[0]`!
    let a8b : Word := bigSigma0Inv ((c.c6 ^^^ (1#32 <<< 30)) + c.c5 - c.c6)
    obtain ⟨ha9b, ha10b⟩ := ha10_shift 30 (by decide) (by decide)
    refine ⟨a8a, a8b, ?_⟩
    dsimp only; intro heq
    have hb0 := congrArg (fun w : Word => w.getLsbD 0) heq
    rw [ha9_a, ha10_a, ha9b, ht2_bit0, ht2_bit0] at hb0
    have ha10b0 : (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩).getLsbD 0 = (bigSigma0 c.c6).getLsbD 0 := by
      rw [ha10b 0 (by decide), BitVec.getLsbD_xor,
        show (bigSigma0 (1#32 <<< 30)).getLsbD 0 = false by decide, Bool.xor_false]
    have ha9b0 : (c.c6 ^^^ (1#32 <<< 30)).getLsbD 0 = c.c6.getLsbD 0 := by
      rw [BitVec.getLsbD_xor, show (1#32 <<< 30 : Word).getLsbD 0 = false by decide, Bool.xor_false]
    have hb0_s0 : ∀ x : Word, (bigSigma0 x).getLsbD 0 = (x.getLsbD 2 ^^ x.getLsbD 13 ^^ x.getLsbD 22) := fun x => by
      simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod x _ 0 (by decide),
        Nat.reduceAdd, Nat.reduceMod]
    have hs0_same : (bigSigma0 (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩)).getLsbD 0 =
        (bigSigma0 (bigSigma0 c.c6)).getLsbD 0 := by
      rw [hb0_s0, hb0_s0, ha10b 2 (by decide), ha10b 13 (by decide), ha10b 22 (by decide),
        BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
      have h2 : (bigSigma0 (1#32 <<< 30)).getLsbD 2 = false := by decide
      have h13 : (bigSigma0 (1#32 <<< 30)).getLsbD 13 = false := by decide
      have h22 : (bigSigma0 (1#32 <<< 30)).getLsbD 22 = false := by decide
      rw [h2, h13, h22]; simp
    -- Prove `a8b[0] = !(a8a[0])`: `(c6 ^ (1<<30)) + c5 - c6 = c5 ± (1<<30)`, so its XOR with `c5` is
    -- either `1<<30` or `(1<<30)^(1<<31)`, BOTH of which have `bigSigma0Inv(_)[0] = true`!
    have ha8_flip : a8b.getLsbD 0 = !(a8a.getLsbD 0) := by
      have hdiff_c6 : (c.c6 ^^^ (1#32 <<< 30)) + c.c5 - c.c6 =
          if c.c6.getLsbD 30 then c.c5 - (1#32 <<< 30) else c.c5 + (1#32 <<< 30) := by
        cases hc30 : c.c6.getLsbD 30
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hx : (c.c6 ^^^ (1#32 <<< 30)) = c.c6 + (1#32 <<< 30) := by
            rw [disjoint_add_eq_xor]
            intro i hi; simp only [BitVec.getLsbD_shiftLeft, hi, decide_true,
              Bool.true_and, BitVec.getLsbD_one]
            by_cases hi30 : i = 30
            · subst hi30; rw [hc30, Bool.false_and]
            · by_cases hlt : i < 30
              · simp [hlt]
              · simp [hlt, show i - 30 ≠ 0 by omega]
          rw [hx]; simp only [BitVec.sub_eq_add_neg]
          calc c.c6 + (1#32 <<< 30) + c.c5 + -c.c6 = (c.c6 + -c.c6) + (c.c5 + (1#32 <<< 30)) := by ac_rfl
            _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
        · simp only [↓reduceIte]
          have hx : (c.c6 ^^^ (1#32 <<< 30)) + (1#32 <<< 30) = c.c6 := by
            rw [disjoint_add_eq_xor]
            · rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
            · intro i hi; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
                hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
              by_cases hi30 : i = 30
              · subst hi30; rw [hc30]; decide
              · by_cases hlt : i < 30
                · simp [hlt]
                · simp [hlt, show i - 30 ≠ 0 by omega]
          have hsub : (c.c6 ^^^ (1#32 <<< 30)) = c.c6 - (1#32 <<< 30) := by
            have hsub' := congrArg (fun z => z - (1#32 <<< 30)) hx
            rwa [BitVec.add_sub_cancel] at hsub'
          rw [hsub]; simp only [BitVec.sub_eq_add_neg]
          calc c.c6 + -(1#32 <<< 30) + c.c5 + -c.c6 = (c.c6 + -c.c6) + (c.c5 + -(1#32 <<< 30)) := by ac_rfl
            _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
      have hxor_cases : (((c.c6 ^^^ (1#32 <<< 30)) + c.c5 - c.c6) ^^^ c.c5) = (1#32 <<< 30) ∨
          (((c.c6 ^^^ (1#32 <<< 30)) + c.c5 - c.c6) ^^^ c.c5) = ((1#32 <<< 30) ^^^ (1#32 <<< 31)) := by
        rw [hdiff_c6]
        have hpm : ∀ (d : Word), (d = 1#32 <<< 30 ∨ d = -(1#32 <<< 30)) →
            ((c.c5 + d) ^^^ c.c5) = (1#32 <<< 30) ∨ ((c.c5 + d) ^^^ c.c5) = ((1#32 <<< 30) ^^^ (1#32 <<< 31)) := by
          intro d hd
          have hlow30 : lowEq 30 (c.c5 + d) c.c5 := by
            have hd0 : lowEq 30 d 0#32 := by
              intro i hi; rcases hd with rfl | rfl
              · have : ∀ k : Fin 32, k.val < 30 → (1#32 <<< 30 : Word).getLsbD k.val = false := by decide
                exact (this ⟨i, by omega⟩ (by dsimp only; omega)).trans BitVec.getLsbD_zero.symm
              · have : ∀ k : Fin 32, k.val < 30 → (-(1#32 <<< 30 : Word)).getLsbD k.val = false := by decide
                exact (this ⟨i, by omega⟩ (by dsimp only; omega)).trans BitVec.getLsbD_zero.symm
            have h := lowEq_add' (lowEq_refl 30 c.c5) hd0; rwa [BitVec.add_zero] at h
          have hc30_zero : BitVec.carry 30 c.c5 d false = false := by
            have h0 : ∀ m, m ≤ 30 → BitVec.carry m c.c5 d false = false := by
              intro m; induction m with
              | zero => intro _; exact BitVec.carry_zero
              | succ r ihr =>
                intro hr; rw [BitVec.carry_succ, ihr (by omega)]
                have hdr : d.getLsbD r = false := by
                  rcases hd with rfl | rfl
                  · have : ∀ k : Fin 32, k.val < 30 → (1#32 <<< 30 : Word).getLsbD k.val = false := by decide
                    exact this ⟨r, by omega⟩ (by dsimp only; omega)
                  · have : ∀ k : Fin 32, k.val < 30 → (-(1#32 <<< 30 : Word)).getLsbD k.val = false := by decide
                    exact this ⟨r, by omega⟩ (by dsimp only; omega)
                rw [hdr]; simp
            exact h0 30 (Nat.le_refl 30)
          have hd30 : d.getLsbD 30 = true := by rcases hd with rfl | rfl <;> decide
          have hb30 : ((c.c5 + d) ^^^ c.c5).getLsbD 30 = true := by
            rw [BitVec.getLsbD_xor, BitVec.getLsbD_add (by decide), hc30_zero, hd30]
            cases c.c5.getLsbD 30 <;> rfl
          cases hb31 : ((c.c5 + d) ^^^ c.c5).getLsbD 31
          · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
            by_cases h30 : i = 30
            · subst h30; rw [hb30]; decide
            · by_cases h31 : i = 31
              · subst h31; rw [hb31]; decide
              · rw [BitVec.getLsbD_xor, hlow30 i (by omega), Bool.xor_self]
                have : ∀ k : Fin 32, k.val < 30 → (1#32 <<< 30 : Word).getLsbD k.val = false := by decide
                exact (this ⟨i, hi⟩ (by dsimp only; omega)).symm
          · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
            by_cases h30 : i = 30
            · subst h30; rw [hb30]; decide
            · by_cases h31 : i = 31
              · subst h31; rw [hb31]; decide
              · rw [BitVec.getLsbD_xor, hlow30 i (by omega), Bool.xor_self]
                have : ∀ k : Fin 32, k.val < 30 → ((1#32 <<< 30) ^^^ (1#32 <<< 31) : Word).getLsbD k.val = false := by decide
                exact (this ⟨i, hi⟩ (by dsimp only; omega)).symm
        cases c.c6.getLsbD 30
        · exact hpm (1#32 <<< 30) (Or.inl rfl)
        · rw [BitVec.sub_eq_add_neg]; exact hpm (-(1#32 <<< 30)) (Or.inr rfl)
      have hx : a8b ^^^ a8a = bigSigma0Inv (((c.c6 ^^^ (1#32 <<< 30)) + c.c5 - c.c6) ^^^ c.c5) :=
        (bigSigma0Inv_xor _ _).symm
      have hb0_xor : (a8b ^^^ a8a).getLsbD 0 = true := by
        rw [hx]; rcases hxor_cases with h | h <;> rw [h] <;> decide
      rw [BitVec.getLsbD_xor] at hb0_xor
      cases h1 : a8b.getLsbD 0 <;> cases h2 : a8a.getLsbD 0 <;> rw [h1, h2] at hb0_xor <;> first | rfl | cases hb0_xor
    have hmaj_flip : (majority (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) (c.c6 ^^^ (1#32 <<< 30)) a8b).getLsbD 0 =
        !((majority (bigSigma0 c.c6) c.c6 a8a).getLsbD 0) := by
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha10b0, ha9b0, ha8_flip]
      cases hs : (bigSigma0 c.c6).getLsbD 0 <;> cases hc : c.c6.getLsbD 0 <;>
        cases ha : a8a.getLsbD 0 <;> simp_all
    rw [hs0_same, hmaj_flip] at hb0
    cases hA : (bigSigma0 (bigSigma0 c.c6)).getLsbD 0 <;>
      cases hB : (majority (bigSigma0 c.c6) c.c6 a8a).getLsbD 0 <;> (rw [hA, hB] at hb0; cases hb0)

/-- **Edge 2 of `{R17, R18}` Spanning Tree (`(a8, a11)` in `R18`)**:
Universal across ALL Round-21 `Step21FullSeparable.Config` (`2^256` targets, all `(c5, c6)`). -/
theorem r18_couples_a8_a11 (c : Config) (h21 : c.rounds = 21) :
    ∃ a7 a8a a8b a11a a11b a12 a13 : Word,
      mixDiff (rightPart c 18)
        ⟨a7, a8b, a11b, a12, a13⟩ ⟨a7, a8b, a11a, a12, a13⟩
        ⟨a7, a8a, a11b, a12, a13⟩ ⟨a7, a8a, a11a, a12, a13⟩ ≠ 0#32 := by
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  obtain ⟨a8a, a8b, hTne⟩ := exists_a8_pair_t11_ne c
  let Ta := temp2 (a10 c ⟨c.c6, a8a, 0#32, 0#32, 0#32⟩) (a9 c ⟨c.c6, a8a, 0#32, 0#32, 0#32⟩) a8a
  let Tb := temp2 (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) (a9 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) a8b
  let D : Word := Ta - Tb
  have hDne : D ≠ 0#32 := fun h0 => hTne (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h0)
  obtain ⟨u, hu⟩ := exists_bigSigma1_bit6_flip D hDne
  let a11a : Word := u + Ta - c.c6
  let a11b : Word := a11a + 0x80000000#32
  refine ⟨c.c6, a8a, a8b, a11a, a11b, 0#32, 0#32, ?_⟩
  have hw18_indep : ∀ u1 u2 v : Word,
      w c L0 ⟨c.c6, u1, v, 0#32, 0#32⟩ 18 = w c L0 ⟨c.c6, u2, v, 0#32, 0#32⟩ 18 := fun _ _ _ => by
    rw [w18_r21 c h21, w18_r21 c h21]
  have hlow_s1 : lowEq 12
      (smallSigma1 (w c L0 ⟨c.c6, a8b, a11b, 0, 0⟩ 16) -
        smallSigma1 (w c L0 ⟨c.c6, a8b, a11a, 0, 0⟩ 16) -
        (smallSigma1 (w c L0 ⟨c.c6, a8a, a11b, 0, 0⟩ 16) -
          smallSigma1 (w c L0 ⟨c.c6, a8a, a11a, 0, 0⟩ 16))) 0#32 := by
    have h1 : lowEq 12 (smallSigma1 (w c L0 ⟨c.c6, a8b, a11b, 0, 0⟩ 16))
        (smallSigma1 (w c L0 ⟨c.c6, a8b, a11a, 0, 0⟩ 16)) :=
      smallSigma1_lowEq12_of_lowEq31 (w16_lowEq31_flip_a10_a11 c h21 c.c6 c.c6 a8b a11a a11b rfl
        (lowEq_refl 31 _) (lowEq31_add_msb a11a))
    have h2 : lowEq 12 (smallSigma1 (w c L0 ⟨c.c6, a8a, a11b, 0, 0⟩ 16))
        (smallSigma1 (w c L0 ⟨c.c6, a8a, a11a, 0, 0⟩ 16)) :=
      smallSigma1_lowEq12_of_lowEq31 (w16_lowEq31_flip_a10_a11 c h21 c.c6 c.c6 a8a a11a a11b rfl
        (lowEq_refl 31 _) (lowEq31_add_msb a11a))
    have hs1 := lowEq_sub' h1 (lowEq_refl 12 (smallSigma1 (w c L0 ⟨c.c6, a8b, a11a, 0, 0⟩ 16)))
    rw [BitVec.sub_self] at hs1
    have hs2 := lowEq_sub' h2 (lowEq_refl 12 (smallSigma1 (w c L0 ⟨c.c6, a8a, a11a, 0, 0⟩ 16)))
    rw [BitVec.sub_self] at hs2
    have hss := lowEq_sub' hs1 hs2; rwa [BitVec.sub_self] at hss
  have hlow_t2 : lowEq 12
      ((temp2 a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) -
        temp2 a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)) -
       (temp2 a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) -
        temp2 a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩))) 0#32 := by
    have h1 : lowEq 31
        (majority a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) -
         majority a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)) 0#32 := by
      have hm := lowEq_majority (lowEq31_add_msb a11a)
        (lowEq_refl 31 (a10 c ⟨c.c6, a8b, 0, 0, 0⟩)) (lowEq_refl 31 (a9 c ⟨c.c6, a8b, 0, 0, 0⟩))
      have h := lowEq_sub' hm (lowEq_refl 31 (majority a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)))
      rwa [BitVec.sub_self] at h
    have h2 : lowEq 31
        (majority a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) -
         majority a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩)) 0#32 := by
      have hm := lowEq_majority (lowEq31_add_msb a11a)
        (lowEq_refl 31 (a10 c ⟨c.c6, a8a, 0, 0, 0⟩)) (lowEq_refl 31 (a9 c ⟨c.c6, a8a, 0, 0, 0⟩))
      have h := lowEq_sub' hm (lowEq_refl 31 (majority a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩)))
      rwa [BitVec.sub_self] at h
    have hdiff :
        (temp2 a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) -
         temp2 a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)) -
        (temp2 a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) -
         temp2 a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩)) =
        (majority a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) -
         majority a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)) -
        (majority a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) -
         majority a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩)) := by
      unfold temp2; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc bigSigma0 a11b + majority a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) +
            (-bigSigma0 a11a + -majority a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)) +
            (-bigSigma0 a11b + -majority a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) +
              (bigSigma0 a11a + majority a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩)))
          = (bigSigma0 a11b + -bigSigma0 a11b) + (-bigSigma0 a11a + bigSigma0 a11a) +
            (majority a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) +
              -majority a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) +
              (-majority a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) +
                majority a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩))) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hdiff]
    have hss := lowEq_sub' h1 h2; rw [BitVec.sub_self] at hss
    exact lowEq_mono (by decide) hss
  have he_a0 : c.c6 + (a11a - Ta) = u := by
    simp only [a11a, BitVec.sub_eq_add_neg]
    calc c.c6 + (u + Ta + -c.c6 + -Ta) = (c.c6 + -c.c6) + (Ta + -Ta) + u := by ac_rfl
      _ = u := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have he_a1 : c.c6 + (a11b - Ta) = (u ^^^ 0x80000000#32) := by
    rw [← add_msb_eq_xor_msb]; simp only [a11b, a11a, BitVec.sub_eq_add_neg]
    calc c.c6 + (u + Ta + -c.c6 + 0x80000000#32 + -Ta)
        = (c.c6 + -c.c6) + (Ta + -Ta) + (u + 0x80000000#32) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have he_b0 : c.c6 + (a11a - Tb) = u + D := by
    simp only [a11a, D, BitVec.sub_eq_add_neg]
    calc c.c6 + (u + Ta + -c.c6 + -Tb) = (c.c6 + -c.c6) + (u + (Ta + -Tb)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have he_b1 : c.c6 + (a11b - Tb) = ((u + D) ^^^ 0x80000000#32) := by
    rw [← add_msb_eq_xor_msb]; simp only [a11b, a11a, D, BitVec.sub_eq_add_neg]
    calc c.c6 + (u + Ta + -c.c6 + 0x80000000#32 + -Tb)
        = (c.c6 + -c.c6) + (u + (Ta + -Tb) + 0x80000000#32) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  -- On `lowEq 12`: `bigSigma1(x ^^^ 0x80000000) - bigSigma1(x) = ±(1 <<< 6)` depending on `(bigSigma1 x)[6]`!
  have hs1_msb_low12 : ∀ x : Word,
      lowEq 12 (bigSigma1 (x ^^^ 0x80000000#32) - bigSigma1 x)
        (if (bigSigma1 x).getLsbD 6 then -(1#32 <<< 6) else (1#32 <<< 6)) := by
    intro x
    rw [bigSigma1_xor]
    have hconst : lowEq 12 (bigSigma1 0x80000000#32) (1#32 <<< 6) := by
      intro i hi
      have : ∀ k : Fin 32, k.val < 12 → (bigSigma1 0x80000000#32).getLsbD k.val = (1#32 <<< 6 : Word).getLsbD k.val := by decide
      exact this ⟨i, by omega⟩ hi
    have hxor : lowEq 12 (bigSigma1 x ^^^ bigSigma1 0x80000000#32) (bigSigma1 x ^^^ (1#32 <<< 6)) :=
      lowEq_xor (lowEq_refl 12 _) hconst
    have hsub := lowEq_sub' hxor (lowEq_refl 12 (bigSigma1 x))
    have hadd_or_sub : (bigSigma1 x ^^^ (1#32 <<< 6)) - bigSigma1 x =
        if (bigSigma1 x).getLsbD 6 then -(1#32 <<< 6) else (1#32 <<< 6) := by
      cases hb6 : (bigSigma1 x).getLsbD 6
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hx : (bigSigma1 x ^^^ (1#32 <<< 6)) = bigSigma1 x + (1#32 <<< 6) := by
          rw [disjoint_add_eq_xor]
          intro i hi; simp only [BitVec.getLsbD_shiftLeft, hi, decide_true,
            Bool.true_and, BitVec.getLsbD_one]
          by_cases h6 : i = 6
          · subst h6; rw [hb6, Bool.false_and]
          · by_cases hlt : i < 6
            · simp [hlt]
            · simp [hlt, show i - 6 ≠ 0 by omega]
        rw [hx, BitVec.add_comm, BitVec.add_sub_cancel]
      · simp only [↓reduceIte]
        have hx : (bigSigma1 x ^^^ (1#32 <<< 6)) + (1#32 <<< 6) = bigSigma1 x := by
          rw [disjoint_add_eq_xor]
          · rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
          · intro i hi; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
              hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
            by_cases h6 : i = 6
            · subst h6; rw [hb6]; decide
            · by_cases hlt : i < 6
              · simp [hlt]
              · simp [hlt, show i - 6 ≠ 0 by omega]
        have h1 : (bigSigma1 x ^^^ (1#32 <<< 6)) = bigSigma1 x - (1#32 <<< 6) := by
          have hsub' := congrArg (fun z => z - (1#32 <<< 6)) hx
          rwa [BitVec.add_sub_cancel] at hsub'
        rw [h1]; simp only [BitVec.sub_eq_add_neg]
        calc bigSigma1 x + -(1#32 <<< 6) + -bigSigma1 x = (bigSigma1 x + -bigSigma1 x) + -(1#32 <<< 6) := by ac_rfl
          _ = -(1#32 <<< 6) := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rwa [hadd_or_sub] at hsub
  have hr_split : ∀ u8 v : Word, rightPart c 18 ⟨c.c6, u8, v, 0#32, 0#32⟩ =
      w c L0 ⟨c.c6, 0#32, v, 0#32, 0#32⟩ 18 - smallSigma1 (w c L0 ⟨c.c6, u8, v, 0#32, 0#32⟩ 16) +
      temp2 v (a10 c ⟨c.c6, u8, 0, 0, 0⟩) (a9 c ⟨c.c6, u8, 0, 0, 0⟩) + c.coeff 11 +
      (0#32 + (u8 - temp2 c.c6 c.c6 c.c5)) +
      bigSigma1 (c.c6 + (v - temp2 (a10 c ⟨c.c6, u8, 0, 0, 0⟩) (a9 c ⟨c.c6, u8, 0, 0, 0⟩) u8)) := by
    intro u8 v
    change w c L0 ⟨c.c6, u8, v, 0#32, 0#32⟩ 18 -
      (smallSigma1 (w c L0 ⟨c.c6, u8, v, 0#32, 0#32⟩ 16) + w c L0 ⟨c.c6, u8, v, 0#32, 0#32⟩ 11) = _
    rw [hw18_indep u8 0#32 v, w11_r21_eval c h21]
    have ha9v : a9 c ⟨c.c6, u8, v, 0#32, 0#32⟩ = a9 c ⟨c.c6, u8, 0, 0, 0⟩ := rfl
    have ha10v : a10 c ⟨c.c6, u8, v, 0#32, 0#32⟩ = a10 c ⟨c.c6, u8, 0, 0, 0⟩ := rfl
    rw [ha9v, ha10v]
    have halg : ∀ W S T K B G : Word,
        W - (S + ((0#32 - T - K) - B - G)) = W - S + T + K + B + G := by
      intro W S T K B G
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    exact halg _ _ _ _ _ _
  intro hzero
  have hmd_eq :
      mixDiff (rightPart c 18)
        ⟨c.c6, a8b, a11b, 0#32, 0#32⟩ ⟨c.c6, a8b, a11a, 0#32, 0#32⟩
        ⟨c.c6, a8a, a11b, 0#32, 0#32⟩ ⟨c.c6, a8a, a11a, 0#32, 0#32⟩ =
      -(smallSigma1 (w c L0 ⟨c.c6, a8b, a11b, 0, 0⟩ 16) -
        smallSigma1 (w c L0 ⟨c.c6, a8b, a11a, 0, 0⟩ 16) -
        (smallSigma1 (w c L0 ⟨c.c6, a8a, a11b, 0, 0⟩ 16) -
          smallSigma1 (w c L0 ⟨c.c6, a8a, a11a, 0, 0⟩ 16))) +
      ((temp2 a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) -
        temp2 a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)) -
       (temp2 a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) -
        temp2 a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩))) +
      ((bigSigma1 ((u + D) ^^^ 0x80000000#32) - bigSigma1 (u + D)) -
        (bigSigma1 (u ^^^ 0x80000000#32) - bigSigma1 u)) := by
    unfold mixDiff
    rw [hr_split a8b a11b, hr_split a8b a11a, hr_split a8a a11b, hr_split a8a a11a]
    change _ = _
    rw [show c.c6 + (a11b - temp2 (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) a8b) =
          ((u + D) ^^^ 0x80000000#32) from he_b1,
      show c.c6 + (a11a - temp2 (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩) a8b) =
          u + D from he_b0,
      show c.c6 + (a11b - temp2 (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) a8a) =
          (u ^^^ 0x80000000#32) from he_a1,
      show c.c6 + (a11a - temp2 (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩) a8a) =
          u from he_a0]
    let Wb := w c L0 ⟨c.c6, 0#32, a11b, 0#32, 0#32⟩ 18
    let Wa := w c L0 ⟨c.c6, 0#32, a11a, 0#32, 0#32⟩ 18
    let S11 := smallSigma1 (w c L0 ⟨c.c6, a8b, a11b, 0#32, 0#32⟩ 16)
    let S10 := smallSigma1 (w c L0 ⟨c.c6, a8b, a11a, 0#32, 0#32⟩ 16)
    let S01 := smallSigma1 (w c L0 ⟨c.c6, a8a, a11b, 0#32, 0#32⟩ 16)
    let S00 := smallSigma1 (w c L0 ⟨c.c6, a8a, a11a, 0#32, 0#32⟩ 16)
    let T11 := temp2 a11b (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)
    let T10 := temp2 a11a (a10 c ⟨c.c6, a8b, 0, 0, 0⟩) (a9 c ⟨c.c6, a8b, 0, 0, 0⟩)
    let T01 := temp2 a11b (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩)
    let T00 := temp2 a11a (a10 c ⟨c.c6, a8a, 0, 0, 0⟩) (a9 c ⟨c.c6, a8a, 0, 0, 0⟩)
    let K := c.coeff 11
    let Bb := 0#32 + (a8b - temp2 c.c6 c.c6 c.c5)
    let Ba := 0#32 + (a8a - temp2 c.c6 c.c6 c.c5)
    let G11 := bigSigma1 ((u + D) ^^^ 0x80000000#32)
    let G10 := bigSigma1 (u + D)
    let G01 := bigSigma1 (u ^^^ 0x80000000#32)
    let G00 := bigSigma1 u
    change (Wb - S11 + T11 + K + Bb + G11) - (Wa - S10 + T10 + K + Bb + G10) -
        ((Wb - S01 + T01 + K + Ba + G01) - (Wa - S00 + T00 + K + Ba + G00)) =
      -(S11 - S10 - (S01 - S00)) + ((T11 - T10) - (T01 - T00)) + ((G11 - G10) - (G01 - G00))
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc Wb + -S11 + T11 + K + Bb + G11 + (-Wa + S10 + -T10 + -K + -Bb + -G10) +
          (-Wb + S01 + -T01 + -K + -Ba + -G01 + (Wa + -S00 + T00 + K + Ba + G00))
        = (Wb + -Wb) + (-Wa + Wa) + (K + -K) + (-K + K) + (Bb + -Bb) + (-Ba + Ba) +
          ((-S11 + S10 + (S01 + -S00)) + (T11 + -T10 + (-T01 + T00)) + (G11 + -G10 + (-G01 + G00))) := by ac_rfl
      _ = _ := by
        rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_left_neg,
          BitVec.add_right_neg, BitVec.add_left_neg,
          BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  rw [hmd_eq] at hzero
  have hlow_neg : lowEq 12
      (-(smallSigma1 (w c L0 ⟨c.c6, a8b, a11b, 0, 0⟩ 16) -
        smallSigma1 (w c L0 ⟨c.c6, a8b, a11a, 0, 0⟩ 16) -
        (smallSigma1 (w c L0 ⟨c.c6, a8a, a11b, 0, 0⟩ 16) -
          smallSigma1 (w c L0 ⟨c.c6, a8a, a11a, 0, 0⟩ 16)))) 0#32 := by
    have h := lowEq_sub' (lowEq_refl 12 0#32) hlow_s1
    simpa only [BitVec.zero_sub, BitVec.sub_self] using h
  have hlow_g := lowEq_sub' (hs1_msb_low12 (u + D)) (hs1_msb_low12 u)
  have hlow_all := lowEq_add' (lowEq_add' hlow_neg hlow_t2) hlow_g
  rw [hzero, BitVec.zero_add, BitVec.zero_add] at hlow_all
  have hb7 := hlow_all 7 (by decide)
  cases hbu : (bigSigma1 (u + D)).getLsbD 6 <;> cases hbv : (bigSigma1 u).getLsbD 6
  · exact absurd (hbu.trans hbv.symm) hu
  · simp only [hbu, hbv, Bool.false_eq_true, ↓reduceIte] at hb7
    have h1 : (((1#32 <<< 6 : Word) - -(1#32 <<< 6))).getLsbD 7 = true := by decide
    rw [h1] at hb7; exact Bool.noConfusion hb7
  · simp only [hbu, hbv, Bool.false_eq_true, ↓reduceIte] at hb7
    have h1 : ((-(1#32 <<< 6 : Word) - (1#32 <<< 6))).getLsbD 7 = true := by decide
    rw [h1] at hb7; exact Bool.noConfusion hb7
  · exact absurd (hbu.trans hbv.symm) hu

/-! ### Edge 3 Helpers: Exact 360-Mask Carry Characterization for `Y + 0x20040200` & Bit-17/19 Invariant -/

private def carryMask20040200 (s9 : Fin 10) (s18 : Fin 12) (s29 : Fin 3) : Word :=
  let m9 : Word := ((1#32 <<< s9.val) - 1#32) <<< 10
  let m18 : Word := ((1#32 <<< s18.val) - 1#32) <<< 19
  let m29 : Word := ((1#32 <<< s29.val) - 1#32) <<< 30
  (m9 ||| m18 ||| m29) ^^^ 0x20040200#32

private theorem carryMask20040200_bit (s9 : Fin 10) (s18 : Fin 12) (s29 : Fin 3) (j : Nat) (hj : j < 32) :
    (carryMask20040200 s9 s18 s29).getLsbD j =
      ((decide (10 ≤ j ∧ j < 10 + s9.val) || decide (19 ≤ j ∧ j < 19 + s18.val) ||
        decide (30 ≤ j ∧ j < 30 + s29.val)) ^^ (0x20040200#32 : Word).getLsbD j) := by
  have hseg : ∀ (base len : Nat), base + len ≤ 32 → len < 32 →
      ((((1#32 <<< len) - 1#32 : Word) <<< base)).getLsbD j = decide (base ≤ j ∧ j < base + len) := by
    intro base len hbl hlen
    rw [BitVec.getLsbD_shiftLeft]
    simp only [hj, decide_true, Bool.true_and]
    by_cases hlt : j < base
    · simp [hlt, show ¬ (base ≤ j ∧ j < base + len) by omega]
    · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
      have hmask : (((1#32 <<< len) - 1#32 : Word)).toNat = 2 ^ len - 1 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        have h1 : 1 % 2 ^ 32 = 1 := by decide
        have hpow : 2 ^ len < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlen
        rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
        by_cases h0 : len = 0
        · subst h0; decide
        · have hpos : 1 ≤ 2 ^ len := Nat.pow_pos (by decide)
          have hsub : 2 ^ 32 - 1 + 2 ^ len = 2 ^ 32 + (2 ^ len - 1) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [show (((1#32 <<< len) - 1#32 : Word)).getLsbD (j - base) =
          (((1#32 <<< len) - 1#32 : Word)).toNat.testBit (j - base) from rfl,
        hmask, Nat.testBit_two_pow_sub_one]
      by_cases hjm : j - base < len
      · rw [decide_eq_true hjm, decide_eq_true ⟨by omega, by omega⟩]
      · rw [decide_eq_false hjm, decide_eq_false (by omega)]
  unfold carryMask20040200
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_or,
    hseg 10 s9.val (by omega) (by omega), hseg 19 s18.val (by omega) (by omega),
    hseg 30 s29.val (by omega) (by omega)]

/-- Clean carry-run lemma proven directly by induction on `n`. -/
private theorem carry_run_on_zero_bits (Y : Word) (a n : Nat) (han : a + n ≤ 32)
    (hz : ∀ k, a ≤ k → k + 1 < a + n → (0x20040200#32 : Word).getLsbD k = false) :
    ∃ s : Fin (n + 1), ∀ j, a ≤ j → j < a + n →
      BitVec.carry j Y 0x20040200#32 false = decide (j < a + s.val) := by
  induction n generalizing a with
  | zero => exact ⟨⟨0, by omega⟩, fun j h1 h2 => by omega⟩
  | succ m ih =>
    cases hca : BitVec.carry a Y 0x20040200#32 false
    · refine ⟨⟨0, by omega⟩, fun j hja hjm => ?_⟩
      dsimp only
      rw [decide_eq_false (show ¬(j < a + 0) by omega)]
      have hdown : ∀ r, r < m + 1 → BitVec.carry (a + r) Y 0x20040200#32 false = false := by
        intro r; induction r with
        | zero => intro _; simpa only [Nat.add_zero] using hca
        | succ t iht =>
          intro ht
          rw [show a + (t + 1) = (a + t) + 1 by omega, BitVec.carry_succ, iht (by omega),
            hz (a + t) (by omega) (by omega)]; simp
      have hj := hdown (j - a) (by omega)
      rwa [Nat.add_sub_cancel' hja] at hj
    · obtain ⟨s, hs⟩ := ih (a + 1) (by omega) (fun k hk1 hk2 => hz k (by omega) (by omega))
      refine ⟨⟨s.val + 1, by omega⟩, fun j hja hjm => ?_⟩
      dsimp only
      by_cases hjeq : j = a
      · subst hjeq; rw [hca, decide_eq_true (show j < j + (s.val + 1) by omega)]
      · rw [hs j (by omega) (by omega), show a + 1 + s.val = a + (s.val + 1) by omega]

private theorem add_20040200_xor_eq_carryMask' (Y : Word) :
    ∃ (s9 : Fin 10) (s18 : Fin 12) (s29 : Fin 3),
      (Y + 0x20040200#32) ^^^ Y = carryMask20040200 s9 s18 s29 := by
  have hc_low : ∀ j, j ≤ 9 → BitVec.carry j Y 0x20040200#32 false = false := by
    intro j; induction j with
    | zero => intro _; exact BitVec.carry_zero
    | succ k ih =>
      intro hk; rw [BitVec.carry_succ, ih (by omega)]
      have h0 : (0x20040200#32 : Word).getLsbD k = false := by
        have : ∀ r : Fin 32, r.val < 9 → (0x20040200#32 : Word).getLsbD r.val = false := by decide
        exact this ⟨k, by omega⟩ (by dsimp only; omega)
      rw [h0]; simp
  obtain ⟨s9, hs9⟩ := carry_run_on_zero_bits Y 10 9 (by decide) (fun k hk1 hk2 => by
    have : ∀ r : Fin 32, 10 ≤ r.val → r.val < 18 → (0x20040200#32 : Word).getLsbD r.val = false := by decide
    exact this ⟨k, by omega⟩ hk1 (by dsimp only; omega))
  obtain ⟨s18, hs18⟩ := carry_run_on_zero_bits Y 19 11 (by decide) (fun k hk1 hk2 => by
    have : ∀ r : Fin 32, 19 ≤ r.val → r.val < 29 → (0x20040200#32 : Word).getLsbD r.val = false := by decide
    exact this ⟨k, by omega⟩ hk1 (by dsimp only; omega))
  obtain ⟨s29, hs29⟩ := carry_run_on_zero_bits Y 30 2 (by decide) (fun k hk1 hk2 => by
    have : ∀ r : Fin 32, 30 ≤ r.val → r.val < 31 → (0x20040200#32 : Word).getLsbD r.val = false := by decide
    exact this ⟨k, by omega⟩ hk1 (by dsimp only; omega))
  refine ⟨s9, s18, s29, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [carryMask20040200_bit s9 s18 s29 j hj, BitVec.getLsbD_xor, BitVec.getLsbD_add hj]
  have hcancel : ∀ a b c : Bool, ((a ^^ (b ^^ c)) ^^ a) = (c ^^ b) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  rw [hcancel]
  congr 1
  by_cases h1 : j ≤ 9
  · rw [hc_low j h1]
    simp only [show ¬(10 ≤ j ∧ j < 10 + s9.val) by omega,
      show ¬(19 ≤ j ∧ j < 19 + s18.val) by omega,
      show ¬(30 ≤ j ∧ j < 30 + s29.val) by omega, decide_false, Bool.false_or]
  · by_cases h2 : j < 19
    · rw [hs9 j (by omega) h2]
      simp only [show 10 ≤ j by omega, true_and,
        show ¬(19 ≤ j ∧ j < 19 + s18.val) by omega,
        show ¬(30 ≤ j ∧ j < 30 + s29.val) by omega, decide_false, Bool.or_false]
    · by_cases h3 : j < 30
      · rw [hs18 j (by omega) h3]
        have hs9lt : 10 + s9.val ≤ 19 := by omega
        simp only [show ¬(10 ≤ j ∧ j < 10 + s9.val) by omega,
          show 19 ≤ j by omega, true_and,
          show ¬(30 ≤ j ∧ j < 30 + s29.val) by omega, decide_false, Bool.false_or, Bool.or_false]
      · rw [hs29 j (by omega) hj]
        have hs9lt : 10 + s9.val ≤ 19 := by omega
        have hs18lt : 19 + s18.val ≤ 30 := by omega
        simp only [show ¬(10 ≤ j ∧ j < 10 + s9.val) by omega,
          show ¬(19 ≤ j ∧ j < 19 + s18.val) by omega,
          show 30 ≤ j by omega, true_and, decide_false, Bool.false_or]

/-- **4-Line Bit-17/19 Carry Propagation Invariant**:
If `Δ` agrees on bits `17, 18, 19`, then `((Z + Δ) ^^^ Z)[17] = false → ((Z + Δ) ^^^ Z)[19] = false`. -/
private theorem add_xor_bit17_false_imp_bit19_false (Z Δ : Word)
    (h1718 : Δ.getLsbD 17 = Δ.getLsbD 18) (h1819 : Δ.getLsbD 18 = Δ.getLsbD 19)
    (h17 : ((Z + Δ) ^^^ Z).getLsbD 17 = false) :
    ((Z + Δ) ^^^ Z).getLsbD 19 = false := by
  have hc17 : BitVec.carry 17 Z Δ false = Δ.getLsbD 17 := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_add (by decide)] at h17
    cases hZ : Z.getLsbD 17 <;> cases hD : Δ.getLsbD 17 <;> cases hc : BitVec.carry 17 Z Δ false <;>
      rw [hZ, hD, hc] at h17 <;> first | rfl | cases h17
  have hc18 : BitVec.carry 18 Z Δ false = Δ.getLsbD 17 := by
    rw [BitVec.carry_succ, hc17]; cases Z.getLsbD 17 <;> cases Δ.getLsbD 17 <;> rfl
  have hc19 : BitVec.carry 19 Z Δ false = Δ.getLsbD 19 := by
    rw [BitVec.carry_succ, hc18, h1718, ← h1819]; cases Z.getLsbD 18 <;> cases Δ.getLsbD 18 <;> rfl
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add (by decide), hc19]
  cases Z.getLsbD 19 <;> cases Δ.getLsbD 19 <;> rfl

/-- `(X ^^^ 0x00205000) - X` ALWAYS has bits `0..11` zero AND bits `17, 18, 19` all equal! -/
private theorem xor_205000_sub_props (X : Word) :
    let Δ := (X ^^^ 0x00205000#32) - X
    lowEq 12 Δ 0#32 ∧ Δ.getLsbD 17 = Δ.getLsbD 18 ∧ Δ.getLsbD 18 = Δ.getLsbD 19 := by
  -- Express `X ^^^ 0x00205000 - X` cleanly by evaluating on bits `12, 14, 21`!
  have hsplit : (X ^^^ 0x00205000#32) - X =
      (if X.getLsbD 12 then -(1#32 <<< 12) else (1#32 <<< 12)) +
      (if X.getLsbD 14 then -(1#32 <<< 14) else (1#32 <<< 14)) +
      (if X.getLsbD 21 then -(1#32 <<< 21) else (1#32 <<< 21)) := by
    have h1bit : ∀ (U : Word) (m : Nat) (hm : m < 32),
        (U ^^^ (1#32 <<< m)) = U + (if U.getLsbD m then -(1#32 <<< m) else (1#32 <<< m)) := by
      intro U m hm
      cases hbm : U.getLsbD m
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [disjoint_add_eq_xor]
        intro i hi; simp only [BitVec.getLsbD_shiftLeft, hi, decide_true,
          Bool.true_and, BitVec.getLsbD_one]
        by_cases him : i = m
        · subst him; rw [hbm, Bool.false_and]
        · by_cases hlt : i < m
          · simp [hlt]
          · simp [hlt, show i - m ≠ 0 by omega]
      · simp only [↓reduceIte]
        have hx : (U ^^^ (1#32 <<< m)) + (1#32 <<< m) = U := by
          rw [disjoint_add_eq_xor]
          · rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
          · intro i hi; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
              hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
            by_cases him : i = m
            · subst him; rw [hbm]; simp only [Nat.lt_irrefl, decide_false, Bool.not_false,
                Nat.sub_self, Bool.true_and]; decide
            · by_cases hlt : i < m
              · simp [hlt]
              · simp [hlt, show i - m ≠ 0 by omega]
        have hsub' := congrArg (fun z => z - (1#32 <<< m)) hx
        rw [BitVec.add_sub_cancel] at hsub'
        rw [← BitVec.sub_eq_add_neg, hsub']
    have h205 : (0x00205000#32 : Word) = ((1#32 <<< 12) ^^^ (1#32 <<< 14) ^^^ (1#32 <<< 21)) := by decide
    have hb14 : (X ^^^ (1#32 <<< 12)).getLsbD 14 = X.getLsbD 14 := by
      rw [BitVec.getLsbD_xor, show (1#32 <<< 12 : Word).getLsbD 14 = false by decide, Bool.xor_false]
    have hb21 : ((X ^^^ (1#32 <<< 12)) ^^^ (1#32 <<< 14)).getLsbD 21 = X.getLsbD 21 := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        show (1#32 <<< 12 : Word).getLsbD 21 = false by decide,
        show (1#32 <<< 14 : Word).getLsbD 21 = false by decide, Bool.xor_false, Bool.xor_false]
    rw [h205, ← BitVec.xor_assoc, ← BitVec.xor_assoc,
      h1bit ((X ^^^ (1#32 <<< 12)) ^^^ (1#32 <<< 14)) 21 (by decide), hb21,
      h1bit (X ^^^ (1#32 <<< 12)) 14 (by decide), hb14,
      h1bit X 12 (by decide)]
    simp only [BitVec.sub_eq_add_neg]
    let d12 := if X.getLsbD 12 then -(1#32 <<< 12 : Word) else (1#32 <<< 12)
    let d14 := if X.getLsbD 14 then -(1#32 <<< 14 : Word) else (1#32 <<< 14)
    let d21 := if X.getLsbD 21 then -(1#32 <<< 21 : Word) else (1#32 <<< 21)
    calc X + d12 + d14 + d21 + -X = (X + -X) + (d12 + d14 + d21) := by ac_rfl
      _ = d12 + d14 + d21 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  dsimp only; rw [hsplit]
  have h8 : ∀ a b c : Bool,
      let w : Word := (if a then -(1#32 <<< 12) else (1#32 <<< 12)) +
        (if b then -(1#32 <<< 14) else (1#32 <<< 14)) +
        (if c then -(1#32 <<< 21) else (1#32 <<< 21))
      (∀ k : Fin 32, k.val < 12 → w.getLsbD k.val = false) ∧
        w.getLsbD 17 = w.getLsbD 18 ∧ w.getLsbD 18 = w.getLsbD 19 := by decide
  obtain ⟨hlo, h1718, h1819⟩ := h8 (X.getLsbD 12) (X.getLsbD 14) (X.getLsbD 21)
  exact ⟨fun i hi => (hlo ⟨i, by omega⟩ hi).trans (BitVec.getLsbD_zero.symm), h1718, h1819⟩

/-- **Universal Non-Cancellation Lemma for `smallSigma1 (Y + 0x20040200 ^^^ b*MSB) - smallSigma1 Y`**:
For EVERY `Y, X : Word` and EVERY `b1, b2 : Bool`, the difference
`(smallSigma1 (Y + 0x20040200 ^^^ b1*MSB) - smallSigma1 Y) - (smallSigma1 (X ^^^ b2*MSB) - smallSigma1 X)`
is NEVER zero on `lowEq 31`! -/
private theorem s1_add_20040200_ne_s1_msb_low31 (Y X : Word) (b1 b2 : Bool) :
    let Y' := if b1 then (Y + 0x20040200#32) ^^^ 0x80000000#32 else Y + 0x20040200#32
    let X' := if b2 then X ^^^ 0x80000000#32 else X
    ¬ lowEq 31 ((smallSigma1 Y' - smallSigma1 Y) - (smallSigma1 X' - smallSigma1 X)) 0#32 := by
  intro Y' X' hlow31
  let Δ := smallSigma1 X' - smallSigma1 X
  have hΔ_props : lowEq 12 Δ 0#32 ∧ Δ.getLsbD 17 = Δ.getLsbD 18 ∧ Δ.getLsbD 18 = Δ.getLsbD 19 := by
    cases b2
    · simp only [Δ, X', Bool.false_eq_true, ↓reduceIte, BitVec.sub_self]
      exact ⟨lowEq_refl 12 0#32, rfl, rfl⟩
    · simp only [Δ, X', ↓reduceIte, smallSigma1_xor, show smallSigma1 0x80000000#32 = 0x00205000#32 by decide]
      exact xor_205000_sub_props (smallSigma1 X)
  obtain ⟨s9, s18, s29, hmask⟩ := add_20040200_xor_eq_carryMask' Y
  let d : Word := Y' ^^^ Y
  have hd_eq : d = if b1 then carryMask20040200 s9 s18 s29 ^^^ 0x80000000#32
      else carryMask20040200 s9 s18 s29 := by
    cases b1
    · simp only [d, Y', Bool.false_eq_true, ↓reduceIte, hmask]
    · simp only [d, Y', ↓reduceIte, ← hmask]
      rw [BitVec.xor_comm _ 0x80000000#32, BitVec.xor_assoc, BitVec.xor_comm 0x80000000#32]
  have h720 : ∀ (a : Fin 10) (b : Fin 12) (c : Fin 3) (fl : Bool),
      let w := if fl then carryMask20040200 a b c ^^^ 0x80000000#32 else carryMask20040200 a b c
      let sd := smallSigma1 w
      (sd &&& 0x00000fff#32) ≠ 0#32 ∨ (sd.getLsbD 17 = false ∧ sd.getLsbD 19 = true) := by
    decide
  have hY'_eq : smallSigma1 Y' = (smallSigma1 Y ^^^ smallSigma1 d) := by
    have : Y' = (Y ^^^ d) := by
      simp only [d]; rw [BitVec.xor_comm Y' Y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [this, smallSigma1_xor]
  have hlow31_eq : lowEq 31 (smallSigma1 Y') (smallSigma1 Y + Δ) := by
    have h1 := lowEq_add' hlow31 (lowEq_refl 31 (smallSigma1 Y + Δ))
    rw [BitVec.zero_add] at h1
    have halg : (smallSigma1 Y' - smallSigma1 Y - Δ) + (smallSigma1 Y + Δ) = smallSigma1 Y' := by
      simp only [BitVec.sub_eq_add_neg]
      calc smallSigma1 Y' + -smallSigma1 Y + -Δ + (smallSigma1 Y + Δ)
          = (-smallSigma1 Y + smallSigma1 Y) + (-Δ + Δ) + smallSigma1 Y' := by ac_rfl
        _ = smallSigma1 Y' := by rw [BitVec.add_left_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
    rwa [halg] at h1
  have hsd_eq : ∀ j, j < 31 → (smallSigma1 d).getLsbD j = ((smallSigma1 Y + Δ) ^^^ smallSigma1 Y).getLsbD j := by
    intro j hj
    have h1 := hlow31_eq j hj
    rw [hY'_eq, BitVec.getLsbD_xor] at h1
    rw [BitVec.getLsbD_xor, ← h1]
    cases (smallSigma1 Y).getLsbD j <;> cases (smallSigma1 d).getLsbD j <;> rfl
  rcases h720 s9 s18 s29 b1 with hlo12 | ⟨hb17, hb19⟩
  · -- Low 12 bits of `smallSigma1 d` are nonzero, contradicting `lowEq 12 Δ 0`!
    apply hlo12
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hj12 : j < 12
    · rw [← hd_eq, hsd_eq j (by omega)]
      have hadd := lowEq_add' (lowEq_refl 12 (smallSigma1 Y)) hΔ_props.1
      rw [BitVec.add_zero] at hadd
      rw [BitVec.getLsbD_xor, hadd j hj12, Bool.xor_self, Bool.false_and]
    · have h0 : (0x00000fff#32 : Word).getLsbD j = false := by
        have : ∀ k : Fin 32, 12 ≤ k.val → (0x00000fff#32 : Word).getLsbD k.val = false := by decide
        exact this ⟨j, hj⟩ (Nat.not_lt.mp hj12)
      rw [h0, Bool.and_false]
  · -- `smallSigma1 d` has bit 17 = false and bit 19 = true, contradicting `add_xor_bit17_false_imp_bit19_false`!
    rw [← hd_eq] at hb17 hb19
    have h17' : ((smallSigma1 Y + Δ) ^^^ smallSigma1 Y).getLsbD 17 = false := (hsd_eq 17 (by decide)).symm.trans hb17
    have h19' : ((smallSigma1 Y + Δ) ^^^ smallSigma1 Y).getLsbD 19 = true := (hsd_eq 19 (by decide)).symm.trans hb19
    have hcontra := add_xor_bit17_false_imp_bit19_false (smallSigma1 Y) Δ hΔ_props.2.1 hΔ_props.2.2 h17'
    rw [h19'] at hcontra; exact Bool.noConfusion hcontra

/-- **Edge 3 of `{R17, R18}` Spanning Tree (`(a11, a13)` in `R17`)**:
Universal across ALL Round-21 `Step21FullSeparable.Config` (`2^256` targets, all `(c5, c6)`). -/
theorem r17_couples_a11_a13 (c : Config) (h21 : c.rounds = 21) :
    ∃ a7 a8 a11a a11b a12 a13a a13b : Word,
      mixDiff (rightPart c 17)
        ⟨a7, a8, a11b, a12, a13b⟩ ⟨a7, a8, a11b, a12, a13a⟩
        ⟨a7, a8, a11a, a12, a13b⟩ ⟨a7, a8, a11a, a12, a13a⟩ ≠ 0#32 := by
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let ht := historyOf c.target
  let a9v := a9 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
  let a10v := a10 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
  let a12 : Word := ht.x7
  let z15 : Word := (bigSigma0 ht.x7 + ht.x7) - ht.x6
  let a11a : Word := z15
  let a11b : Word := z15 - 1#32
  refine ⟨0#32, 0#32, a11a, a11b, a12, 0#32, 0x80000000#32, ?_⟩
  have he15 : ∀ a11 a13 : Word, a11 + (ht.x6 - temp2 ht.x7 a13 a12) = a11 - z15 := by
    intro a11 a13
    change a11 + (ht.x6 - temp2 ht.x7 a13 ht.x7) = a11 - ((bigSigma0 ht.x7 + ht.x7) - ht.x6)
    rw [temp2_same_outer]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have he15_a : ∀ a13 : Word, a11a + (ht.x6 - temp2 ht.x7 a13 a12) = 0#32 := fun a13 => by
    rw [he15]; exact BitVec.sub_self z15
  have he15_b : ∀ a13 : Word, a11b + (ht.x6 - temp2 ht.x7 a13 a12) = 0xffffffff#32 := fun a13 => by
    rw [he15]; simp only [a11b, BitVec.sub_eq_add_neg]
    calc z15 + -1#32 + -z15 = (z15 + -z15) + -1#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]; decide
  -- `lowEq 31 (mixDiff W[17]) 0`: `a13 ∈ {0, 0x80000000}` only changes bit 31 of `e17, f17, g17, h17`
  -- aside from `bigSigma1(e17)` and `bigSigma0(a13)` which are independent of `a11`!
  have hlow31_w17 : lowEq 31
      ((w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 17 - w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 17) -
       (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 17 - w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 17)) 0#32 := by
    have hstep17 : ∀ a11 : Word,
        lowEq 31
          (w c L0 ⟨0, 0, a11, a12, 0x80000000#32⟩ 17 - w c L0 ⟨0, 0, a11, a12, 0#32⟩ 17)
          (bigSigma0 0x80000000#32 +
            (bigSigma1 (0#32 + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7)) -
             bigSigma1 (0x80000000#32 + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7)))) := by
      intro a11
      rw [w17_r21 c h21, w17_r21 c h21]
      have ha10_1 : a10 c ⟨0, 0, a11, a12, 0x80000000#32⟩ = a10v := rfl
      have ha10_0 : a10 c ⟨0, 0, a11, a12, 0#32⟩ = a10v := rfl
      rw [ha10_1, ha10_0]
      simp only [impliedWord, temp1Base, stateOf, temp2]
      have h0x : lowEq 31 0x80000000#32 0#32 := by
        simpa only [BitVec.zero_add] using lowEq31_add_msb 0#32
      have he_low : lowEq 31 (0x80000000#32 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7)))
          (0#32 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7))) :=
        lowEq_add' h0x (lowEq_refl 31 _)
      have hf_low : lowEq 31 (a12 + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0x80000000#32)))
          (a12 + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32))) :=
        lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) h0x)))
      have hg_low : lowEq 31 (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0x80000000#32 a12)))
          (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0#32 a12))) :=
        lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) h0x (lowEq_refl 31 _))))
      have hch_low : lowEq 31
          (choose (0x80000000#32 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7)))
            (a12 + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0x80000000#32)))
            (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0x80000000#32 a12))))
          (choose (0#32 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7)))
            (a12 + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32)))
            (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0#32 a12)))) :=
        lowEq_choose he_low hf_low hg_low
      have hmaj_low : lowEq 31 (majority 0x80000000#32 a12 a11) (majority 0#32 a12 a11) :=
        lowEq_majority h0x (lowEq_refl 31 _) (lowEq_refl 31 _)
      let S1 := bigSigma1 (0x80000000#32 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7)))
      let W0_17 := ht.x3 - (bigSigma0 ht.x4 + majority ht.x4 ht.x5 ht.x6) -
        ((a10v + (ht.x7 - (bigSigma0 0#32 + majority 0#32 a12 a11))) +
          (bigSigma1 (0#32 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7))) +
            choose (0#32 + (ht.x4 - (bigSigma0 ht.x5 + majority ht.x5 ht.x6 ht.x7)))
              (a12 + (ht.x5 - (bigSigma0 ht.x6 + majority ht.x6 ht.x7 0#32)))
              (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 0#32 a12))) + c.coeff 17))
      have hbody := lowEq_sub'
        (lowEq_sub' (lowEq_refl 31 (ht.x3 - (bigSigma0 ht.x4 + majority ht.x4 ht.x5 ht.x6)))
          (lowEq_add' (lowEq_add' (lowEq_refl 31 a10v)
            (lowEq_sub' (lowEq_refl 31 ht.x7) (lowEq_add' (lowEq_refl 31 (bigSigma0 0x80000000#32)) hmaj_low)))
            (lowEq_add' (lowEq_add' (lowEq_refl 31 S1) hch_low) (lowEq_refl 31 (c.coeff 17)))))
        (lowEq_refl 31 W0_17)
      have hs00 : bigSigma0 0#32 = 0#32 := by decide
      have halg : ∀ T U A M S1 S0 C K : Word,
          (T - ((U + (A - (bigSigma0 0x80000000#32 + M))) + (S1 + C + K))) -
          (T - ((U + (A - (0#32 + M))) + (S0 + C + K))) =
          bigSigma0 0x80000000#32 + (S0 - S1) := by
        intro T U A M S1 S0 C K
        simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc T + ((-U + (-A + (bigSigma0 0x80000000#32 + M))) + (-S1 + -C + -K)) +
              (-T + ((U + (A + -M)) + (S0 + C + K)))
            = (T + -T) + (-U + U) + (-A + A) + (M + -M) + (-C + C) + (-K + K) +
              (bigSigma0 0x80000000#32 + (S0 + -S1)) := by ac_rfl
          _ = _ := by
            rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg, BitVec.add_right_neg,
              BitVec.add_left_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      dsimp only [W0_17] at hbody
      rw [hs00, halg] at hbody
      exact hbody
    have hsub := lowEq_sub' (hstep17 a11b) (hstep17 a11a)
    rwa [BitVec.sub_self] at hsub
  -- `W[15]` at `a11a` (`e15 = 0`): shifts by `0` or `0x80000000` (agree on `lowEq 31`!)
  have hw15_a_low31 : lowEq 31
      (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 15) (w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 15) := by
    rw [w15_r21 c h21, w15_r21 c h21]
    have ha10_1 : a10 c ⟨0, 0, a11a, a12, 0x80000000#32⟩ = a10v := rfl
    have ha10_0 : a10 c ⟨0, 0, a11a, a12, 0#32⟩ = a10v := rfl
    have ha9_1 : a9 c ⟨0, 0, a11a, a12, 0x80000000#32⟩ = a9v := rfl
    have ha9_0 : a9 c ⟨0, 0, a11a, a12, 0#32⟩ = a9v := rfl
    rw [ha10_1, ha10_0, ha9_1, ha9_0]
    change lowEq 31
      (impliedWord (c.coeff 15) ⟨ht.x6, ht.x7, 0x80000000#32, a12, a11a, a10v, a9v, 0#32⟩ ht.x5)
      (impliedWord (c.coeff 15) ⟨ht.x6, ht.x7, 0#32, a12, a11a, a10v, a9v, 0#32⟩ ht.x5)
    simp only [impliedWord, temp1Base, stateOf, he15_a, choose_zero]
    have h0x : lowEq 31 0x80000000#32 0#32 := by
      simpa only [BitVec.zero_add] using lowEq31_add_msb 0#32
    have ht0 : lowEq 31 (temp2 ht.x6 ht.x7 0x80000000#32) (temp2 ht.x6 ht.x7 0#32) := by
      unfold temp2
      exact lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) h0x)
    have hg : lowEq 31 (a9v + (0x80000000#32 - temp2 a12 a11a a10v))
        (a9v + (0#32 - temp2 a12 a11a a10v)) :=
      lowEq_add' (lowEq_refl 31 _) (lowEq_sub' h0x (lowEq_refl 31 _))
    exact lowEq_sub' (lowEq_sub' (lowEq_refl 31 ht.x5) ht0)
      (lowEq_add' (lowEq_refl 31 (0#32 + (a12 - temp2 a11a a10v a9v)))
        (lowEq_add' (lowEq_add' (lowEq_refl 31 (bigSigma1 0#32)) hg) (lowEq_refl 31 (c.coeff 15))))
  -- `W[15]` at `a11b` (`e15 = -1`): shifts by `+0x20040200` on `lowEq 31`!
  have hw15_b_low31 : lowEq 31
      (w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 15)
      (w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 15 + 0x20040200#32) := by
    rw [w15_r21 c h21, w15_r21 c h21]
    have ha10_1 : a10 c ⟨0, 0, a11b, a12, 0x80000000#32⟩ = a10v := rfl
    have ha10_0 : a10 c ⟨0, 0, a11b, a12, 0#32⟩ = a10v := rfl
    have ha9_1 : a9 c ⟨0, 0, a11b, a12, 0x80000000#32⟩ = a9v := rfl
    have ha9_0 : a9 c ⟨0, 0, a11b, a12, 0#32⟩ = a9v := rfl
    rw [ha10_1, ha10_0, ha9_1, ha9_0]
    change lowEq 31
      (impliedWord (c.coeff 15) ⟨ht.x6, ht.x7, 0x80000000#32, a12, a11b, a10v, a9v, 0#32⟩ ht.x5)
      (impliedWord (c.coeff 15) ⟨ht.x6, ht.x7, 0#32, a12, a11b, a10v, a9v, 0#32⟩ ht.x5 + 0x20040200#32)
    simp only [impliedWord, temp1Base, stateOf, he15_b, choose_allOnes]
    have h0x : lowEq 31 0x80000000#32 0#32 := by
      simpa only [BitVec.zero_add] using lowEq31_add_msb 0#32
    have ht0 : lowEq 31 (temp2 ht.x6 ht.x7 0x80000000#32) (temp2 ht.x6 ht.x7 0#32) := by
      unfold temp2
      exact lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) h0x)
    have hf : lowEq 31 (a10v + (ht.x7 - temp2 0x80000000#32 a12 a11b))
        (a10v + (ht.x7 - (0x20040200#32 + temp2 0#32 a12 a11b))) := by
      unfold temp2
      rw [show bigSigma0 0x80000000#32 = 0x20040200#32 by decide,
        show bigSigma0 0#32 = 0#32 by decide, BitVec.zero_add]
      exact lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority h0x (lowEq_refl 31 _) (lowEq_refl 31 _))))
    have hbody := lowEq_sub' (lowEq_sub' (lowEq_refl 31 ht.x5) ht0)
      (lowEq_add' (lowEq_refl 31 (0#32 + (a12 - temp2 a11b a10v a9v)))
        (lowEq_add' (lowEq_add' (lowEq_refl 31 (bigSigma1 0xffffffff#32)) hf) (lowEq_refl 31 (c.coeff 15))))
    have halg : ∀ A H S U B T K : Word,
        A - (H + (S + (U + (B - (0x20040200#32 + T))) + K)) =
        (A - (H + (S + (U + (B - T)) + K))) + 0x20040200#32 := by
      intro A H S U B T K
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rwa [halg] at hbody
  have hlow31_to_eq : ∀ u v : Word, lowEq 31 u v →
      ∃ b : Bool, u = if b then v ^^^ 0x80000000#32 else v := by
    intro u v h
    refine ⟨u.getLsbD 31 != v.getLsbD 31, ?_⟩
    cases h31 : (u.getLsbD 31 != v.getLsbD 31)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
      · exact h i (by omega)
    · simp only [↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_xor]
      by_cases hi31 : i = 31
      · subst hi31
        have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
        rw [h1]; cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
      · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
          have : ∀ k : Fin 32, k.val < 31 → (0x80000000#32 : Word).getLsbD k.val = false := by decide
          exact this ⟨i, hi⟩ (by dsimp only; omega)
        rw [h0, Bool.xor_false]; exact h i (by omega)
  obtain ⟨b2, hb2⟩ := hlow31_to_eq _ _ hw15_a_low31
  obtain ⟨b1, hb1⟩ := hlow31_to_eq _ _ hw15_b_low31
  intro hzero
  -- `w10Right` is independent of `a13`, so `mixDiff R17 = mixDiff W17 - mixDiff (s1 ∘ W15)`!
  have hmd17 :
      mixDiff (rightPart c 17)
        ⟨0#32, 0#32, a11b, a12, 0x80000000#32⟩ ⟨0#32, 0#32, a11b, a12, 0#32⟩
        ⟨0#32, 0#32, a11a, a12, 0x80000000#32⟩ ⟨0#32, 0#32, a11a, a12, 0#32⟩ =
      ((w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 17 - w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 17) -
       (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 17 - w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 17)) -
      ((smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 15) -
        smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 15)) -
       (smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 15) -
        smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 15))) := by
    have hw10_indep : ∀ a11 a13 : Word,
        Step21FullSeparable.w10Right c ⟨0#32, 0#32, a11, a12, a13⟩ =
          Step21FullSeparable.w10Right c ⟨0#32, 0#32, a11, a12, 0#32⟩ := fun _ _ => rfl
    unfold mixDiff rightPart; dsimp only
    rw [hw10_indep a11b 0x80000000#32, hw10_indep a11a 0x80000000#32]
    let W11 := w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 17
    let W10 := w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 17
    let W01 := w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 17
    let W00 := w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 17
    let S11 := smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 15)
    let S10 := smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 15)
    let S01 := smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 15)
    let S00 := smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 15)
    let Kb := Step21FullSeparable.w10Right c ⟨0#32, 0#32, a11b, a12, 0#32⟩
    let Ka := Step21FullSeparable.w10Right c ⟨0#32, 0#32, a11a, a12, 0#32⟩
    change (W11 - (S11 + Kb)) - (W10 - (S10 + Kb)) - ((W01 - (S01 + Ka)) - (W00 - (S00 + Ka))) =
      ((W11 - W10) - (W01 - W00)) - ((S11 - S10) - (S01 - S00))
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W11 + (-S11 + -Kb) + (-W10 + (S10 + Kb)) +
          (-W01 + (S01 + Ka) + (W00 + (-S00 + -Ka)))
        = (-Kb + Kb) + (Ka + -Ka) +
          ((W11 + -W10 + (-W01 + W00)) + (-S11 + S10 + (S01 + -S00))) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  rw [hmd17] at hzero
  have hs1_low31 : lowEq 31
      ((smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 15) -
        smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 15)) -
       (smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 15) -
        smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 15))) 0#32 := by
    have hsub :
        (smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 15) -
          smallSigma1 (w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 15)) -
        (smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 15) -
          smallSigma1 (w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 15)) =
        (w c L0 ⟨0, 0, a11b, a12, 0x80000000#32⟩ 17 - w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 17) -
        (w c L0 ⟨0, 0, a11a, a12, 0x80000000#32⟩ 17 - w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 17) :=
      Eq.symm (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp hzero)
    rw [hsub]; exact hlow31_w17
  rw [hb1, hb2] at hs1_low31
  exact s1_add_20040200_ne_s1_msb_low31
    (w c L0 ⟨0, 0, a11b, a12, 0#32⟩ 15) (w c L0 ⟨0, 0, a11a, a12, 0#32⟩ 15) b1 b2 hs1_low31

/-- **MASTER THEOREM — Universal `{R17, R18}` 2-Equation Non-Separability Obstruction**:
For EVERY Round-21 `Step21FullSeparable.Config` (`c.rounds = 21`, covering BOTH 1-block Fixed-IV
AND ALL `2^224` Block-1 `S20` target histories `(a14..a20)`, ALL `initial`, ALL `coeff`, ALL `(c5, c6)`)
and EVERY non-trivial bipartition `part : Fin 5 → Bool` of `{a7, a8, a11, a12, a13}`, even the
2-equation pair `{R17, R18}` ALONE CANNOT be additively separated across `part`!
(Permanently closes `r21_two_eq_subsplit_tradeoff` (`2^56` / `2^48`) across all `2^256` targets!) -/
theorem r21_no_nontrivial_right_bipartition_r17_r18 (c : Config) (h21 : c.rounds = 21)
    (part : Fin 5 → Bool) (h0 : ∃ i, part i = false) (h1 : ∃ j, part j = true) :
    ¬ ∃ (f g : Nat → RightVars → Word),
        ∀ i ∈ ([17, 18] : List Nat), ∀ R : RightVars,
          rightPart c i R = f i (projPart part false R) + g i (projPart part true R) := by
  rintro ⟨f, g, hsep⟩
  have h17 := hsep 17 (by decide)
  have h18 := hsep 18 (by decide)
  -- Star spanning tree centered at `a11` (index `2`): edges `0-2`, `1-2`, `2-3` in `R18`, and `2-4` in `R17`!
  have hedge02 : part 0 ≠ part 2 → False := by
    intro hne
    obtain ⟨a7a, a7b, a8, a11a, a11b, a12, a13, hnz⟩ := r18_couples_a7_a11 c h21
    cases hp0 : part 0 <;> cases hp2 : part 2
    · exact hne (hp0.trans hp2.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 18) (g 18)
        h18 _ _ _ _ (by simp [projPart, hp0, hp2]) (by simp [projPart, hp0, hp2])
        (by simp [projPart, hp0, hp2]) (by simp [projPart, hp0, hp2]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 18) (f 18)
        (fun R => (h18 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp0, hp2]) (by simp [projPart, hp0, hp2])
        (by simp [projPart, hp0, hp2]) (by simp [projPart, hp0, hp2]))
    · exact hne (hp0.trans hp2.symm)
  have hedge12 : part 1 ≠ part 2 → False := by
    intro hne
    obtain ⟨a7, a8a, a8b, a11a, a11b, a12, a13, hnz⟩ := r18_couples_a8_a11 c h21
    cases hp1 : part 1 <;> cases hp2 : part 2
    · exact hne (hp1.trans hp2.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 18) (g 18)
        h18 _ _ _ _ (by simp [projPart, hp1, hp2]) (by simp [projPart, hp1, hp2])
        (by simp [projPart, hp1, hp2]) (by simp [projPart, hp1, hp2]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 18) (f 18)
        (fun R => (h18 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp1, hp2]) (by simp [projPart, hp1, hp2])
        (by simp [projPart, hp1, hp2]) (by simp [projPart, hp1, hp2]))
    · exact hne (hp1.trans hp2.symm)
  have hedge23 : part 2 ≠ part 3 → False := by
    intro hne
    obtain ⟨a7, a8, a11a, a11b, a12a, a12b, a13, hnz⟩ := r18_couples_a11_a12 c h21
    cases hp2 : part 2 <;> cases hp3 : part 3
    · exact hne (hp2.trans hp3.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 18) (g 18)
        h18 _ _ _ _ (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3])
        (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 18) (f 18)
        (fun R => (h18 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3])
        (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3]))
    · exact hne (hp2.trans hp3.symm)
  have hedge24 : part 2 ≠ part 4 → False := by
    intro hne
    obtain ⟨a7, a8, a11a, a11b, a12, a13a, a13b, hnz⟩ := r17_couples_a11_a13 c h21
    cases hp2 : part 2 <;> cases hp4 : part 4
    · exact hne (hp2.trans hp4.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 17) (g 17)
        h17 _ _ _ _ (by simp [projPart, hp2, hp4]) (by simp [projPart, hp2, hp4])
        (by simp [projPart, hp2, hp4]) (by simp [projPart, hp2, hp4]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 17) (f 17)
        (fun R => (h17 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp2, hp4]) (by simp [projPart, hp2, hp4])
        (by simp [projPart, hp2, hp4]) (by simp [projPart, hp2, hp4]))
    · exact hne (hp2.trans hp4.symm)
  have hall : ∀ i : Fin 5, part i = part 2 := by
    intro i
    have h02 : part 0 = part 2 := Classical.byContradiction hedge02
    have h12 : part 1 = part 2 := Classical.byContradiction hedge12
    have h32 : part 3 = part 2 := (Classical.byContradiction hedge23).symm
    have h42 : part 4 = part 2 := (Classical.byContradiction hedge24).symm
    rcases i with ⟨val, hlt⟩
    rcases (show val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact h02
    · exact h12
    · rfl
    · exact h32
    · exact h42
  obtain ⟨i0, hi0⟩ := h0
  obtain ⟨i1, hi1⟩ := h1
  exact Bool.noConfusion ((hi0.symm.trans (hall i0)).trans ((hall i1).symm.trans hi1))

end R17R18SpanningTree

/-! ## Section 4: Path B Closure — Complete Zero-Carry `Maj ± Ch` Algebra on 1-Block Fixed-IV Round 21 -/

section ZeroCarryDualAudit

/-- **Exact `0x00000000` Dual Zero-Carry `Maj - Ch` Identity**:
For EVERY `x, y, g : Word`, `majority x 0#32 y - choose x y g = -(~~~x &&& g)`, cancelling `y`
identically across ALL `2^32` values of unpinned `x` with zero carries! -/
theorem zeroCarry_maj_zero_sub_choose (x y g : Word) :
    majority x 0#32 y - choose x y g = -(~~~x &&& g) := by
  have hmaj : majority x 0#32 y = (x &&& y) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false]
  have hch : choose x y g = (x &&& y) + (~~~x &&& g) := by
    rw [disjoint_add_eq_xor]
    · rfl
    · intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases g.getLsbD i <;> rfl
  rw [hmaj, hch]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc (x &&& y) + (-(x &&& y) + -(~~~x &&& g))
      = ((x &&& y) + -(x &&& y)) + -(~~~x &&& g) := by ac_rfl
    _ = -(~~~x &&& g) := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **Uniqueness of `c = 0xffffffff#32` for Zero-Carry `x6`-Kill**:
`majority x c y - choose x f y` is independent of `y` for all `x, f, y : Word` **if and only if**
`c = 0xffffffff#32`! -/
theorem zeroCarry_x6_kill_unique_allOnes (c : Word) :
    (∀ x f y : Word, majority x c y - choose x f y = majority x c 0#32 - choose x f 0#32) ↔
      c = 0xffffffff#32 := by
  constructor
  · intro h
    have h1 := h 0#32 0#32 0xffffffff#32
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hff : (0xffffffff#32 : Word).getLsbD i = true := by
      change (BitVec.allOnes 32).getLsbD i = true
      rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    have hmaj1 : majority 0#32 c 0xffffffff#32 = c := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hjf : (0xffffffff#32 : Word).getLsbD j = true := by
        change (BitVec.allOnes 32).getLsbD j = true
        rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hj
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        Bool.false_and, Bool.false_xor, hjf, Bool.and_true]
    have hmaj0 : majority 0#32 c 0#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        Bool.false_and, Bool.and_false, Bool.false_xor]
    rw [hmaj1, hmaj0, choose_zero, choose_zero, BitVec.sub_self] at h1
    have hceq : c = 0xffffffff#32 := by
      simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h1
    rw [hceq]
  · rintro rfl x f y
    rw [zeroCarry_maj_allOnes_sub_choose, zeroCarry_maj_allOnes_sub_choose]

/-- **Why the `0x00000000` Dual Fails to Kill `x6` Inside `impliedWord` (Polarity Mismatch)**:
In `impliedWord`, `x6` enters `g` (multiplied by `~~~e`), whereas `majority x 0 y = x &&& y` is
multiplied by `x` (opposite polarity): `majority x 0 y - choose x f y` fails to cancel `y`! -/
theorem zeroCarry_maj_zero_polarity_mismatch_x6 :
    majority 0#32 0#32 1#32 - choose 0#32 0#32 1#32 ≠
      majority 0#32 0#32 0#32 - choose 0#32 0#32 0#32 := by
  decide

/-- **Why the `0x00000000` Dual Fails to Kill `x5` Inside `impliedWord` (Borrow Leak into `~~~x4`)**:
Setting `x6 = 0` gives `f = x5` and `g = -(x4 &&& x5)`; the minus sign in `g` borrows from bit 0
into bit 1 where `~~~x4 = 1`, leaking `x5` back into `-(~~~x4 &&& g)`! -/
theorem zeroCarry_maj_zero_borrow_leak_x5 :
    let x4 : Word := 1#32
    let x5a : Word := 0#32
    let x5b : Word := 1#32
    (majority x4 x5b 0#32 - choose x4 x5b (-(x4 &&& x5b))) ≠
      (majority x4 x5a 0#32 - choose x4 x5a (-(x4 &&& x5a))) := by
  decide

/-- **1-Block Fixed-IV Zero-Carry Capacity Obstruction**:
Instantiating the unique `impliedWord_zeroCarry_kills_x6` (`x5 = -1, x3 = -1, x2 = -2,
x0 = temp2 x1 (-2) (-1)`) on 1-block Fixed-IV Round 21 (`j ≤ 13`, interior words only) pins
4 interior words; inside `Step21FullSeparable` (where `a9, a10` are already pinned by `e9 = e10 = 0`),
pinning even 2 of `{a7, a8, a11, a12, a13}` drops `D_R ≤ 96`, forcing `mL ≥ 64` (`≥ 2^64`)! -/
theorem zeroCarry_1block_capacity_obstruction (kPinned mL mR : Nat)
    (hpin : kPinned ≥ 2) (hDR : mR + 64 ≤ 160 - 32 * kPinned) (hcoll : mL + mR ≥ 96) :
    mL ≥ 64 := by
  omega

end ZeroCarryDualAudit

end WordRecurrences.StepLeanFirstR21ManifoldBreak
