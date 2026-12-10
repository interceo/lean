import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstImpliedWord
import StepLeanFirstR20HigherCurves
import StepLeanFirstR20SubwordAnd3Way
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR20ZeroCarryAndNonAdd
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21ManifoldBreak

namespace WordRecurrences.StepLeanFirstR21NonContigClaw

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstImpliedWord (IsConst sliceX0 sliceX1 sliceX4 d0_nonConst d1_nonConst d4_nonConst)
open StepLeanFirstR20SubwordAnd3Way
  (impliedWord_mixedDiff2_d6_d0_ne_zero impliedWord_mixedDiff2_d5_d0_ne_zero
   impliedWord_mixedDiff2_d5_d6_bit0_ne_zero impliedWord_mixedDiff2_d4_d3_ne_zero)
open StepLeanFirstR20Curve236Audit
  (magicC0 magicC0_spec impliedWord_kill_d6_linear_d3_neg
   impliedWord_linear_d5_neg_indep_d2 impliedWord_kill_d3_linear_d5_neg)
open StepLeanFirstR20ZeroCarryAndNonAdd (impliedWord_zeroCarry_kills_x6_allFour j9F9)
open StepLeanFirstR21NonSepAudit
  (Unfrozen21 mixedDiff2 mixedDiff2_eq_zero_of_add_sep msb_bigSigma1_choose_mixed_ne_zero)

/-!
# Fixed-IV Round-21 Non-Contiguous Partitions, Representation-Technique / Wagner Claws,
# `S4Sep21` RIGHT Audit, and Higher-Dimensional `Unfrozen21` Curves

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `Unfrozen21`,
`Bridge3_E17_20`, and `S4Sep21` (**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**,
**zero `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Universal Single-Word `BitVec 32` Coupling Engines (All `2^256` Backgrounds)**:
   - `sigma_shift_mixedDiff2_ne_zero`: 5-line universal non-affineness for ANY `f : Word → Word`
     with `f 0 = 0` and `2 * f msb ≠ 0`, instantiating `smallSigma0_shift_mixedDiff2_ne_zero` and
     `smallSigma1_shift_mixedDiff2_ne_zero`.
   - Five new universal `impliedWord` mixed-difference engines: `(d4, d0)`, `(d4, d1)`, `(d4, d2)`,
     `(d3, d2)`, `(d3, d1)`, plus `s1_impliedWord_mixedDiff2_d6_d4_x5_zero_ne_zero`.
2. **Section 2 — Idea 3A: 42-Edge Universal Coupling Graph `G_21` (+ Active-`a12` Edge `(a11, a13)`),
   Non-Contiguous Uniqueness of `Step21FullSeparable`, & Complete 3-Way / 4-Way Wagner Closure**:
   - Proves `adj42_sound` (all 42 universal coupling edges on `Unfrozen21` across all `2^256` IVs
     & targets, zero pins) plus `coupled_a11_a13_of_a12_zero`.
   - Proves `r21_g42_3connected` (no 0/1/2-pin non-contiguous bipartition),
     `r21_3pin_max_min_side_64` (any 3-pin cut has `min(|L|,|R|) ≤ 64b` ⇒ `≥ 2^96`),
     `r21_noncontig_unique_128_cut` (across ALL `2^13` non-contiguous / interleaved bipartitions,
     `min(|L|, |R|) ≥ 128b` holds ONLY for `L = {a1..a4}`, `pins ⊇ {a5,a6,a9,a10}`, i.e.
     `Step21FullSeparable` and its strict sub-slices!), `r21_wagner_3way_wall` (every 3-way
     partition has `min(|A|,|B|,|C|) ≤ 32b` ⇒ `T ≥ 64`), and `r21_wagner_4way_wall` (every 4-way
     partition has ≥ 6 pins and at least two `≤ 32b` parts ⇒ `T ≥ 64`).
3. **Section 3 — Idea 3A Positive Discovery (`Bridge3_E17_20`) & Idea 3B Complexity Laws**:
   - **New 3-pin 4-equation separable bridge `Bridge3_E17_20`** (`a5 = c, a6 = ~~~c, e10 = 0`,
     `128b L × 192b R`, beating `Bridge3_21`'s `96b × 224b` by `+32` bits on the small side!):
     separates ALL FOUR `{E17..E20}` (`bridge3_e17_20_four_eq_sep`), solves `(L17, L18)` in `O(1)`
     via dual-`q0` with 64 free LEFT bits (`bridge3_e17_20_left_dualQ0_o1`), obeys exact
     sub-`2^64` tradeoff `2 * T ≥ 96 + k_R` (`bridge3_e17_20_sub64_tradeoff`: `k_R < 32 ⇒ T < 64`),
     while `E16` is universally non-separable (`bridge3_e17_20_e16_not_add_sep`).
   - Exact Wagner / representation-technique walls: `wagner_3list_r21_one_word_wall`,
     `wagner_4list_r21_two_one_word_wall`, `four_eq_sep_small_side_wall`.
4. **Section 4 — High-Priority Point 2 (`S4Sep21` RIGHT `(R16, R17)` Deep Audit + Universal `{R17}`
   4-Edge Spanning Tree)**:
   - Positive identities: `s4Sep21_w10_zero_choose` (`choose = 0` identically in `W[10]`),
     `s4Sep21_w17_linear_a10`, `s4Sep21_w9Right_linear_a10`, and positive sub-word decoupling
     `s4Sep21_r17_lowEq_a10` (`lowEq (32 - b)` on `a10` preserves `lowEq (7 - b)` on `R17` for
     `1 ≤ b ≤ 6`).
   - Universal 4-edge spanning tree on `R17` alone across ALL `2^256` targets (including ALL `2^224`
     Block-1 `S20` targets!) and ALL `(c4, c6)`: `s4Sep21_r17_couples_a10_a11`,
     `s4Sep21_r17_couples_a10_a12`, `s4Sep21_r17_couples_a10_a13`, `s4Sep21_r17_couples_a7_a12`,
     yielding MASTER THEOREM `s4Sep21_no_nontrivial_right_bipartition_r17`.
5. **Section 5 — Idea 3C: New `Unfrozen21` Zero-Target-Pin Curves (`curve710_21`, `curve246_21`,
   `curve357_21`, `r21ZeroCarryJ9`) & Universal Backwards Cycle-Conservation Obstruction**:
   - `curve710_21_solves_e19_and_e20`: brand-new `magicC0` zero-target-pin curve `(a7, a10)`
     solving `(E19, E20)` identically with 5 free LEFT words (`160` bits) and constant `W[18..20]`.
   - `curve246_21_solves_e16_and_e19` & `curve357_21_solves_e17_and_e20` (5 free words = `160` bits).
   - `r21ZeroCarryJ9_kills_a3_a5_and_separates` + exact capacity wall `r21ZeroCarryJ9_capacity_wall`.
   - `unfrozen21_backwards_e14_e15_cycle_conservation`: exact clash blocking simultaneous `W[14]`
     and `W[15]` backwards kills.
-/

/-! ## Shared Local BitVec & Abelian-Group Helpers -/

private def msb : Word := 0x80000000#32

private theorem lowEq_mono_n {k m : Nat} (hkm : m ≤ k) {x y : Word} (h : lowEq k x y) :
    lowEq m x y := fun i hi => h i (by omega)

private theorem lowEq_symm_n {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans_n {k : Nat} {x y z : Word}
    (h1 : lowEq k x y) (h2 : lowEq k y z) : lowEq k x z :=
  fun i hi => (h1 i hi).trans (h2 i hi)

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

private theorem lowEq_neg' {k : Nat} {a b : Word} (h : lowEq k a b) : lowEq k (-a) (-b) := by
  simpa only [BitVec.zero_sub] using lowEq_sub' (lowEq_refl k 0#32) h

private theorem mixedDiff2_add_n (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub_n (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only_n (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩ ..

private theorem mixedDiff2_right_only_n (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩ ..

private theorem mixedDiff2_const_n (c u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ _ => c) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_left_only_n (fun _ => c) ..

private theorem mixedDiff2_five_only_C {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hB : mixedDiff2 B x0 x1 y0 y1 = 0#32)
    (hD : mixedDiff2 D x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 C x0 x1 y0 y1 := by
  rw [mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_add_n, mixedDiff2_add_n, hA, hB, hD, hE]
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]

private theorem mixedDiff2_five_only_B {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hC : mixedDiff2 C x0 x1 y0 y1 = 0#32)
    (hD : mixedDiff2 D x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 B x0 x1 y0 y1 := by
  rw [mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_add_n, mixedDiff2_add_n, hA, hC, hD, hE]
  simp only [BitVec.add_zero, BitVec.zero_sub]

private theorem mixedDiff2_five_only_D {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hB : mixedDiff2 B x0 x1 y0 y1 = 0#32)
    (hC : mixedDiff2 C x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 D x0 x1 y0 y1 := by
  rw [mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_add_n, mixedDiff2_add_n, hA, hB, hC, hE]
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]

private theorem neg_ne_zero_n {w : Word} (h : w ≠ 0#32) : -w ≠ 0#32 := by
  intro hn; apply h
  have := congrArg Neg.neg hn; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this

private theorem add_msb_eq_xor_msb_n (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : msb.getLsbD k = false := by
        have hk : k < 31 := by omega
        have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        exact hall ⟨k, by omega⟩ hk
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem lowEq31_xor_msb_n (x : Word) : lowEq 31 (x ^^^ msb) x := by
  intro i hi
  have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
  rw [BitVec.getLsbD_xor, hall ⟨i, by omega⟩ hi, Bool.xor_false]

private theorem lowEq31_add_msb_n (x : Word) : lowEq 31 (x + msb) x := by
  rw [add_msb_eq_xor_msb_n]; exact lowEq31_xor_msb_n x

private theorem lowEq_mixedDiff2_zero_of_row_eq {k : Nat} {F : Word → Word → Word}
    {u0 u1 v0 v1 : Word}
    (h1 : lowEq k (F u1 v1) (F u0 v1)) (h0 : lowEq k (F u1 v0) (F u0 v0)) :
    lowEq k (mixedDiff2 F u0 u1 v0 v1) 0#32 := by
  have hre : mixedDiff2 F u0 u1 v0 v1 = (F u1 v1 - F u0 v1) - (F u1 v0 - F u0 v0) := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hre]
  have ha : lowEq k (F u1 v1 - F u0 v1) 0#32 := by
    have := lowEq_sub' h1 (lowEq_refl k (F u0 v1)); rwa [BitVec.sub_self] at this
  have hb : lowEq k (F u1 v0 - F u0 v0) 0#32 := by
    have := lowEq_sub' h0 (lowEq_refl k (F u0 v0)); rwa [BitVec.sub_self] at this
  have hs := lowEq_sub' ha hb; rwa [BitVec.sub_self] at hs

private theorem lowEq_mixedDiff2_zero_of_col_eq {k : Nat} {F : Word → Word → Word}
    {u0 u1 v0 v1 : Word}
    (h1 : lowEq k (F u1 v1) (F u1 v0)) (h0 : lowEq k (F u0 v1) (F u0 v0)) :
    lowEq k (mixedDiff2 F u0 u1 v0 v1) 0#32 := by
  have hre : mixedDiff2 F u0 u1 v0 v1 = (F u1 v1 - F u1 v0) - (F u0 v1 - F u0 v0) := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hre]
  have ha : lowEq k (F u1 v1 - F u1 v0) 0#32 := by
    have := lowEq_sub' h1 (lowEq_refl k (F u1 v0)); rwa [BitVec.sub_self] at this
  have hb : lowEq k (F u0 v1 - F u0 v0) 0#32 := by
    have := lowEq_sub' h0 (lowEq_refl k (F u0 v0)); rwa [BitVec.sub_self] at this
  have hs := lowEq_sub' ha hb; rwa [BitVec.sub_self] at hs

private theorem rotateRight_getLsbD_mod_n (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem smallSigma1_lowEq12_of_lowEq31_n {x y : Word} (h : lowEq 31 x y) :
    lowEq 12 (smallSigma1 x) (smallSigma1 y) := by
  intro i hi
  have hi32 : i < 32 := by omega
  simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotateRight_getLsbD_mod_n _ _ i hi32,
    Nat.mod_eq_of_lt (show i + 17 < 32 by omega),
    Nat.mod_eq_of_lt (show i + 19 < 32 by omega)]
  rw [h (i + 17) (by omega), h (i + 19) (by omega), h (10 + i) (by omega)]

private theorem rotateRight_xor_n (u v : Word) (r : Nat) :
    BitVec.rotateRight (u ^^^ v) r = (BitVec.rotateRight u r ^^^ BitVec.rotateRight v r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32 <;> simp [h]

private theorem bigSigma0_xor_n (u v : Word) : bigSigma0 (u ^^^ v) = (bigSigma0 u ^^^ bigSigma0 v) := by
  unfold bigSigma0; rw [rotateRight_xor_n, rotateRight_xor_n, rotateRight_xor_n]; ac_rfl

private theorem bigSigma1_xor_n (u v : Word) : bigSigma1 (u ^^^ v) = (bigSigma1 u ^^^ bigSigma1 v) := by
  unfold bigSigma1; rw [rotateRight_xor_n, rotateRight_xor_n, rotateRight_xor_n]; ac_rfl

private theorem choose_zero_n (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false, Bool.true_and]

private theorem choose_allOnes_n (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false]

private theorem majority_same_left_n (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_outer_n (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left_n (x y : Word) : majority x (~~~x) y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left'_n (x y : Word) : majority (~~~x) x y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_right_n (x y : Word) : majority x y (~~~x) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_n (x y : Word) : majority x (~~~y) y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem temp2_same_left_n (x y : Word) : temp2 x x y = bigSigma0 x + x := by
  simp only [temp2, majority_same_left_n]

private theorem temp2_same_outer_n (x y : Word) : temp2 x y x = bigSigma0 x + x := by
  simp only [temp2, majority_same_outer_n]

private theorem temp2_comp_left_n (x y : Word) : temp2 x (~~~x) y = bigSigma0 x + y := by
  simp only [temp2, majority_comp_left_n]

private theorem temp2_comp_left'_n (x y : Word) : temp2 (~~~x) x y = bigSigma0 (~~~x) + y := by
  simp only [temp2, majority_comp_left'_n]

private theorem temp2_comp_right_n (x y : Word) : temp2 x y (~~~x) = bigSigma0 x + y := by
  simp only [temp2, majority_comp_right_n]

private theorem temp2_comp_outer_n (x y : Word) : temp2 x (~~~y) y = bigSigma0 x + x := by
  simp only [temp2, majority_comp_outer_n]

private theorem impliedWord_next_add_n (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

private theorem impliedWord_oldest_n (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]; ac_rfl

private theorem disjoint_add_eq_xor_n (a b : Word)
    (hdisj : ∀ i, i < 32 → (a.getLsbD i && b.getLsbD i) = false) : a + b = a ^^^ b := by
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

private theorem majority_split_n (a b y : Word) :
    majority a b y = (a &&& b) + ((a ^^^ b) &&& y) := by
  rw [disjoint_add_eq_xor_n]
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl
  · intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem neg_add_majority_n (a b y : Word) :
    -y + majority a b y = (a &&& b) - (y &&& ~~~(a ^^^ b)) := by
  have hdecomp : y = (y &&& (a ^^^ b)) + (y &&& ~~~(a ^^^ b)) := by
    rw [disjoint_add_eq_xor_n]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl
    · intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl
  have halg : ∀ u v w : Word, -(u + v) + (w + u) = w - v := fun u v w => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc -u + -v + (w + u) = (-u + u) + (w + -v) := by ac_rfl
      _ = w + -v := by rw [BitVec.add_left_neg, BitVec.zero_add]
  rw [majority_split_n, BitVec.and_comm (a ^^^ b) y]
  conv => lhs; arg 1; rw [hdecomp]
  exact halg (y &&& (a ^^^ b)) (y &&& ~~~(a ^^^ b)) (a &&& b)

/-! ## Section 1: Universal Single-Word `BitVec 32` Coupling Engines -/

section UniversalEngines

private theorem exists_pow2_mul_eq_msb (δ : Word) (hδ : δ ≠ 0#32) :
    ∃ n : Nat, BitVec.ofNat 32 n * δ = msb := by
  have hpos : 0 < δ.toNat := by
    cases Nat.eq_zero_or_pos δ.toNat with
    | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hδ
    | inr hp => exact hp
  have hlt : δ.toNat < 2 ^ 32 := δ.isLt
  have hlsb : ∃ j : Nat, j < 32 ∧ δ.toNat % 2 ^ j = 0 ∧ (δ.toNat / 2 ^ j) % 2 = 1 := by
    suffices ∀ m (hm : m ≤ 32), (∀ i, i < m → δ.toNat.testBit i = false) →
        ∃ j : Nat, j < 32 ∧ δ.toNat % 2 ^ j = 0 ∧ (δ.toNat / 2 ^ j) % 2 = 1 by
      exact this 0 (by omega) (fun i hi => by omega)
    intro m hm
    induction hrem : 32 - m generalizing m with
    | zero =>
      intro hall
      have h0 : δ = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_zero]; exact hall i (by omega)
      exact absurd h0 hδ
    | succ r ih =>
      intro hall
      by_cases hb : δ.toNat.testBit m = true
      · refine ⟨m, by omega, ?_, ?_⟩
        · have hmod : ∀ k, k ≤ m → δ.toNat % 2 ^ k = 0 := by
            intro k hk
            induction k with
            | zero => simp [Nat.mod_one]
            | succ k ihk =>
              have hprev := ihk (by omega)
              have htb : δ.toNat.testBit k = false := hall k (by omega)
              rw [Nat.testBit_eq_decide_div_mod_eq] at htb
              have hdiv0 : (δ.toNat / 2 ^ k) % 2 = 0 := by
                have hne : (δ.toNat / 2 ^ k) % 2 ≠ 1 := fun h1 => by simp [h1] at htb
                omega
              have hq : δ.toNat = 2 ^ k * (δ.toNat / 2 ^ k) := by
                have := Nat.div_add_mod δ.toNat (2 ^ k); omega
              have hq2 : δ.toNat / 2 ^ k = 2 * ((δ.toNat / 2 ^ k) / 2) := by omega
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
              have hmul : δ.toNat = 2 * 2 ^ k * ((δ.toNat / 2 ^ k) / 2) := by
                calc δ.toNat = 2 ^ k * (2 * ((δ.toNat / 2 ^ k) / 2)) := by rw [← hq2]; exact hq
                  _ = 2 * 2 ^ k * ((δ.toNat / 2 ^ k) / 2) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
              rw [hmul, Nat.mul_mod_right]
          exact hmod m (Nat.le_refl m)
        · rw [Nat.testBit_eq_decide_div_mod_eq] at hb
          exact of_decide_eq_true hb
      · have hbf : δ.toNat.testBit m = false := by cases h : δ.toNat.testBit m <;> simp_all
        exact ih (m + 1) (by omega) (by omega) (fun i hi => by
          by_cases him : i = m
          · subst him; exact hbf
          · exact hall i (by omega))
  rcases hlsb with ⟨j, hj, hmod, hodd⟩
  refine ⟨2 ^ (31 - j), ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hpow_lt : 2 ^ (31 - j) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt hpow_lt]
  have hq : δ.toNat = 2 ^ j * (δ.toNat / 2 ^ j) := by
    have := Nat.div_add_mod δ.toNat (2 ^ j); omega
  have hq_odd : δ.toNat / 2 ^ j = 2 * ((δ.toNat / 2 ^ j) / 2) + 1 := by omega
  have hmul : 2 ^ (31 - j) * δ.toNat = 2 ^ 32 * ((δ.toNat / 2 ^ j) / 2) + 2 ^ 31 := by
    have hp31 : 2 ^ (31 - j) * 2 ^ j = 2 ^ 31 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    calc 2 ^ (31 - j) * δ.toNat
        = (2 ^ (31 - j) * 2 ^ j) * (δ.toNat / 2 ^ j) := by rw [Nat.mul_assoc, ← hq]
      _ = 2 ^ 31 * (δ.toNat / 2 ^ j) := by rw [hp31]
      _ = 2 ^ 31 * (2 * ((δ.toNat / 2 ^ j) / 2) + 1) := by conv => lhs; rw [hq_odd]
      _ = 2 ^ 32 * ((δ.toNat / 2 ^ j) / 2) + 2 ^ 31 := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, show 2 ^ 31 * 2 = 2 ^ 32 by decide]
  rw [hmul, Nat.mul_add_mod]
  decide

/-- **Universal 5-Line Non-Affineness Engine for `σ`-Functions**:
For ANY `f : Word → Word` with `f 0#32 = 0#32` and `f msb + f msb ≠ 0#32` (covering `smallSigma0`,
`smallSigma1`, `bigSigma0`, `bigSigma1`), and EVERY `δ ≠ 0#32`, `u ↦ f (u + δ) - f u` is NOT
constant. -/
theorem sigma_shift_mixedDiff2_ne_zero (f : Word → Word) (hf0 : f 0#32 = 0#32)
    (hfmsb : f msb + f msb ≠ 0#32) (δ : Word) (hδ : δ ≠ 0#32) :
    ∃ u0 u1 : Word, f (u1 + δ) - f u1 - f (u0 + δ) + f u0 ≠ 0#32 := by
  apply Classical.byContradiction; intro hall
  have hconst : ∀ u : Word, f (u + δ) = f u + f δ := by
    intro u
    have h0 : f (u + δ) - f u - f (0#32 + δ) + f 0#32 = 0#32 :=
      Classical.byContradiction fun hne => hall ⟨0#32, u, hne⟩
    rw [BitVec.zero_add, hf0, BitVec.add_zero] at h0
    have h1 := BitVec.sub_eq_iff_eq_add.mp h0
    rw [BitVec.zero_add] at h1
    have h2 := BitVec.sub_eq_iff_eq_add.mp h1
    rw [BitVec.add_comm (f δ) (f u)] at h2; exact h2
  have hmul : ∀ n : Nat, f (BitVec.ofNat 32 n * δ) = BitVec.ofNat 32 n * f δ := by
    intro n
    induction n with
    | zero => simpa using hf0
    | succ k ih =>
      have hof : BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
      rw [hof, BitVec.add_mul, BitVec.one_mul, hconst, ih, BitVec.add_mul, BitVec.one_mul]
  rcases exists_pow2_mul_eq_msb δ hδ with ⟨n, hn⟩
  have h2n : BitVec.ofNat 32 (2 * n) * δ = 0#32 := by
    have hof : BitVec.ofNat 32 (2 * n) = BitVec.ofNat 32 n + BitVec.ofNat 32 n := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.two_mul, Nat.add_mod]
    rw [hof, BitVec.add_mul, hn]; decide
  have hmsb_eq : f msb = BitVec.ofNat 32 n * f δ := by rw [← hn, hmul n]
  have hzero : f msb + f msb = 0#32 := by
    have h2eq : BitVec.ofNat 32 (2 * n) * f δ = f msb + f msb := by
      have hof : BitVec.ofNat 32 (2 * n) = BitVec.ofNat 32 n + BitVec.ofNat 32 n := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.two_mul, Nat.add_mod]
      rw [hof, BitVec.add_mul, hmsb_eq]
    rw [← h2eq, ← hmul (2 * n), h2n, hf0]
  exact hfmsb hzero

theorem smallSigma0_shift_mixedDiff2_ne_zero (δ : Word) (hδ : δ ≠ 0#32) :
    ∃ u0 u1 : Word,
      smallSigma0 (u1 + δ) - smallSigma0 u1 - smallSigma0 (u0 + δ) + smallSigma0 u0 ≠ 0#32 :=
  sigma_shift_mixedDiff2_ne_zero smallSigma0 (by decide) (by decide) δ hδ

theorem smallSigma1_shift_mixedDiff2_ne_zero (δ : Word) (hδ : δ ≠ 0#32) :
    ∃ u0 u1 : Word,
      smallSigma1 (u1 + δ) - smallSigma1 u1 - smallSigma1 (u0 + δ) + smallSigma1 u0 ≠ 0#32 :=
  sigma_shift_mixedDiff2_ne_zero smallSigma1 (by decide) (by decide) δ hδ

private theorem smallSigma0_add_shift_ne_zero (c0 c1 : Word) (hne : c1 ≠ c0) :
    ∃ y0 y1 : Word,
      mixedDiff2 (fun x y => smallSigma0 (y + x)) c0 c1 y0 y1 ≠ 0#32 := by
  have hδ : c1 - c0 ≠ 0#32 := fun h => hne (by
    have := BitVec.sub_eq_iff_eq_add.mp h; rwa [BitVec.zero_add] at this)
  rcases smallSigma0_shift_mixedDiff2_ne_zero (c1 - c0) hδ with ⟨u0, u1, h⟩
  refine ⟨u0 - c0, u1 - c0, ?_⟩
  have heq : ∀ u : Word, (u - c0) + c1 = u + (c1 - c0) ∧ (u - c0) + c0 = u := fun u => by
    constructor
    · simp only [BitVec.sub_eq_add_neg]; ac_rfl
    · exact BitVec.sub_add_cancel u c0
  simp only [mixedDiff2, (heq u1).1, (heq u1).2, (heq u0).1, (heq u0).2]
  have hre : ∀ a b c d : Word, a - b - c + d = a - c - b + d := fun a b c d => by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hre]; exact h

private theorem smallSigma1_sub_shift_ne_zero (c0 c1 : Word) (hne : c1 ≠ c0) :
    ∃ y0 y1 : Word,
      mixedDiff2 (fun x y => smallSigma1 (y - x)) c0 c1 y0 y1 ≠ 0#32 := by
  have hδ : c0 - c1 ≠ 0#32 := fun h => hne (by
    have := BitVec.sub_eq_iff_eq_add.mp h; rw [BitVec.zero_add] at this; exact this.symm)
  rcases smallSigma1_shift_mixedDiff2_ne_zero (c0 - c1) hδ with ⟨u0, u1, h⟩
  refine ⟨u0 + c0, u1 + c0, ?_⟩
  have heq : ∀ u : Word, (u + c0) - c1 = u + (c0 - c1) ∧ (u + c0) - c0 = u := fun u => by
    constructor
    · simp only [BitVec.sub_eq_add_neg]; ac_rfl
    · exact BitVec.add_sub_cancel u c0
  simp only [mixedDiff2, (heq u1).1, (heq u1).2, (heq u0).1, (heq u0).2]
  have hre : ∀ a b c d : Word, a - b - c + d = a - c - b + d := fun a b c d => by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hre]; exact h

/-- **Universal `(d4, d0)` Coupling Engine on `impliedWord`**:
For EVERY `(k, h, nxt)`, `(x4, x0)` has nonzero `mixedDiff2` via `msb_bigSigma1_choose_mixed_ne_zero`. -/
theorem impliedWord_mixedDiff2_d4_d0_ne_zero (k : Word) (h : History) (nxt : Word) :
    let x4_0 : Word := 0#32
    let x4_1 : Word := msb
    let x0_0 : Word := temp2 h.x1 h.x2 h.x3
    let x0_1 : Word := x0_0 + msb
    mixedDiff2 (fun x y => impliedWord k { h with x4 := x, x0 := y } nxt) x4_0 x4_1 x0_0 x0_1 ≠ 0#32 := by
  intro x4_0 x4_1 x0_0 x0_1
  let eFn (x y : Word) := x + (y - temp2 h.x1 h.x2 h.x3)
  let fFn (x : Word) := h.x5 + (h.x1 - temp2 h.x2 h.x3 x)
  let gFn (x : Word) := h.x6 + (h.x2 - temp2 h.x3 x h.x5)
  have hdecomp : (fun x y => impliedWord k { h with x4 := x, x0 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - h.x3 + temp2 x h.x5 h.x6 - k) + (-temp2 y h.x1 h.x2)) -
        (bigSigma1 (eFn x y) + choose (eFn x y) (fFn x) (gFn x)) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  rw [hdecomp, mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_left_only_n, mixedDiff2_right_only_n,
    BitVec.add_zero, BitVec.zero_sub]
  have he00 : eFn x4_0 x0_0 = 0#32 := by simp [eFn, x4_0, x0_0]
  have he10 : eFn x4_1 x0_0 = msb := by simp [eFn, x4_1, x0_0]
  have he01 : eFn x4_0 x0_1 = msb := by
    simp only [eFn, x4_0, x0_1, x0_0, BitVec.zero_add, BitVec.add_comm (temp2 h.x1 h.x2 h.x3),
      BitVec.add_sub_cancel]
  have he11 : eFn x4_1 x0_1 = 0#32 := by
    simp only [eFn, x4_1, x0_1, x0_0, BitVec.add_comm (temp2 h.x1 h.x2 h.x3), BitVec.add_sub_cancel]
    decide
  apply neg_ne_zero_n
  simp only [mixedDiff2, he00, he10, he01, he11]
  exact msb_bigSigma1_choose_mixed_ne_zero (fFn x4_0) (gFn x4_0) (fFn x4_1) (gFn x4_1)

private theorem maj_one_sub_zero (a b : Word) :
    majority 1#32 a b - majority 0#32 a b = 0#32 ∨ majority 1#32 a b - majority 0#32 a b = 1#32 := by
  have hcomm : ∀ x : Word, majority x a b = majority a b x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  have hhi : ∀ i : Nat, 1 ≤ i → i < 32 → (majority 1#32 a b).getLsbD i = (majority 0#32 a b).getLsbD i := by
    intro i hi hlt
    have hall : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = (0#32 : Word).getLsbD j.val := by decide
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hall ⟨i, hlt⟩ hi]
  cases ha : a.getLsbD 0 <;> cases hb : b.getLsbD 0
  · left
    have heq : majority 1#32 a b = majority 0#32 a b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      · exact hhi i (by omega) hi
    rw [heq, BitVec.sub_self]
  · right
    have heq : majority 1#32 a b = majority 0#32 a b + 1#32 := by
      have hm0 : (majority 0#32 a b).getLsbD 0 = false := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hm1 : (majority 1#32 a b).getLsbD 0 = true := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hcarry : ∀ n, n < 32 → BitVec.carry n (majority 0#32 a b) 1#32 false = false := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          by_cases hk : k = 0
          · subst hk
            have h0' : (majority 0#32 a b)[0] = false := hm0
            simp [h0']
          · have h10 : (1#32 : Word).getLsbD k = false := by
              have hall : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = false := by decide
              exact hall ⟨k, by omega⟩ (show 1 ≤ k by omega)
            simp [h10]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, Bool.xor_false]
      by_cases h0 : i = 0
      · subst h0; rw [hm1, hm0]; decide
      · have h10 : (1#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩ (show 1 ≤ i by omega)
        rw [h10, Bool.xor_false]; exact hhi i (by omega) hi
    rw [heq, BitVec.add_comm, BitVec.add_sub_cancel]
  · right
    have heq : majority 1#32 a b = majority 0#32 a b + 1#32 := by
      have hm0 : (majority 0#32 a b).getLsbD 0 = false := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hm1 : (majority 1#32 a b).getLsbD 0 = true := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hcarry : ∀ n, n < 32 → BitVec.carry n (majority 0#32 a b) 1#32 false = false := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          by_cases hk : k = 0
          · subst hk
            have h0' : (majority 0#32 a b)[0] = false := hm0
            simp [h0']
          · have h10 : (1#32 : Word).getLsbD k = false := by
              have hall : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = false := by decide
              exact hall ⟨k, by omega⟩ (show 1 ≤ k by omega)
            simp [h10]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, Bool.xor_false]
      by_cases h0 : i = 0
      · subst h0; rw [hm1, hm0]; decide
      · have h10 : (1#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, hi⟩ (show 1 ≤ i by omega)
        rw [h10, Bool.xor_false]; exact hhi i (by omega) hi
    rw [heq, BitVec.add_comm, BitVec.add_sub_cancel]
  · left
    have heq : majority 1#32 a b = majority 0#32 a b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      · exact hhi i (by omega) hi
    rw [heq, BitVec.sub_self]

/-- **Universal `(d4, d1)` Coupling Engine on `impliedWord`**:
For EVERY `(k, h, nxt)`, `(x4, x1)` has nonzero `mixedDiff2` at bit 7 (`x1 ∈ {0, 1}`, `x4` MSB-flip). -/
theorem impliedWord_mixedDiff2_d4_d1_ne_zero (k : Word) (h : History) (nxt : Word) :
    let x4_0 : Word := temp2 0#32 h.x2 h.x3 - h.x0
    let x4_1 : Word := x4_0 ^^^ msb
    mixedDiff2 (fun x y => impliedWord k { h with x4 := x, x1 := y } nxt) x4_0 x4_1 0#32 1#32 ≠ 0#32 := by
  intro x4_0 x4_1
  let eFn (x y : Word) := x + (h.x0 - temp2 y h.x2 h.x3)
  let fFn (x y : Word) := h.x5 + (y - temp2 h.x2 h.x3 x)
  let gFn (x : Word) := h.x6 + (h.x2 - temp2 h.x3 x h.x5)
  have hdecomp : (fun x y => impliedWord k { h with x4 := x, x1 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - h.x3 + temp2 x h.x5 h.x6 - k) + (-temp2 h.x0 y h.x2)) -
        (bigSigma1 (eFn x y) + choose (eFn x y) (fFn x y) (gFn x)) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  rw [hdecomp, mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_left_only_n, mixedDiff2_right_only_n,
    BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add_n]
  apply neg_ne_zero_n
  have hx4_31 : lowEq 31 x4_1 x4_0 := lowEq31_xor_msb_n x4_0
  have hch_row : ∀ y : Word,
      lowEq 31 (choose (eFn x4_1 y) (fFn x4_1 y) (gFn x4_1))
        (choose (eFn x4_0 y) (fFn x4_0 y) (gFn x4_0)) := fun y =>
    lowEq_choose
      (lowEq_add' hx4_31 (lowEq_refl 31 _))
      (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) hx4_31))))
      (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) hx4_31 (lowEq_refl 31 _)))))
  have hch_zero : lowEq 31
      (mixedDiff2 (fun x y => choose (eFn x y) (fFn x y) (gFn x)) x4_0 x4_1 0#32 1#32) 0#32 :=
    lowEq_mixedDiff2_zero_of_row_eq (hch_row 1#32) (hch_row 0#32)
  have he00 : eFn x4_0 0#32 = 0#32 := by
    simp only [eFn, x4_0, BitVec.sub_eq_add_neg]
    calc temp2 0#32 h.x2 h.x3 + -h.x0 + (h.x0 + -temp2 0#32 h.x2 h.x3)
        = (temp2 0#32 h.x2 h.x3 + -temp2 0#32 h.x2 h.x3) + (-h.x0 + h.x0) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero]
  have he10 : eFn x4_1 0#32 = msb := by
    simp only [eFn, x4_1, ← add_msb_eq_xor_msb_n]
    calc x4_0 + msb + (h.x0 - temp2 0#32 h.x2 h.x3)
        = eFn x4_0 0#32 + msb := by simp only [eFn]; ac_rfl
      _ = msb := by rw [he00, BitVec.zero_add]
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have hdt2 : temp2 1#32 h.x2 h.x3 - temp2 0#32 h.x2 h.x3 =
      bigSigma0 1#32 + (majority 1#32 h.x2 h.x3 - majority 0#32 h.x2 h.x3) := by
    simp only [temp2, hS0_0, BitVec.zero_add, BitVec.sub_eq_add_neg]; ac_rfl
  have he01_eq : eFn x4_0 1#32 = -(temp2 1#32 h.x2 h.x3 - temp2 0#32 h.x2 h.x3) := by
    simp only [eFn, x4_0, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc temp2 0#32 h.x2 h.x3 + -h.x0 + (h.x0 + -temp2 1#32 h.x2 h.x3)
        = (-h.x0 + h.x0) + (-temp2 1#32 h.x2 h.x3 + temp2 0#32 h.x2 h.x3) := by ac_rfl
      _ = -temp2 1#32 h.x2 h.x3 + temp2 0#32 h.x2 h.x3 := by rw [BitVec.add_left_neg, BitVec.zero_add]
  have he11_eq : eFn x4_1 1#32 = eFn x4_0 1#32 + msb := by
    simp only [eFn, x4_1, ← add_msb_eq_xor_msb_n]; ac_rfl
  have hS1_bit7 : (mixedDiff2 (fun x y => bigSigma1 (eFn x y)) x4_0 x4_1 0#32 1#32).getLsbD 7 = true := by
    simp only [mixedDiff2, he00, he10, he11_eq, he01_eq, hdt2]
    rcases maj_one_sub_zero h.x2 h.x3 with hm | hm <;> rw [hm] <;> decide
  intro hzero
  have hlow := lowEq_add' (lowEq_refl 31 (mixedDiff2 (fun x y => bigSigma1 (eFn x y)) x4_0 x4_1 0#32 1#32)) hch_zero
  rw [hzero, BitVec.add_zero] at hlow
  have hb7 := hlow 7 (by decide)
  rw [hS1_bit7] at hb7
  exact Bool.noConfusion hb7

/-- **Universal `(d4, d2)` Coupling Engine on `impliedWord`**:
For EVERY `(k, h, nxt)`, there exist `x4_0, x4_1` such that `(x4, x2)` has nonzero `mixedDiff2`. -/
theorem impliedWord_mixedDiff2_d4_d2_ne_zero (k : Word) (h : History) (nxt : Word) :
    ∃ x4_0 x4_1 : Word,
      mixedDiff2 (fun x y => impliedWord k { h with x4 := x, x2 := y } nxt) x4_0 x4_1 0#32 1#32 ≠ 0#32 := by
  let eFn (x y : Word) := x + (h.x0 - temp2 h.x1 y h.x3)
  let fFn (x y : Word) := h.x5 + (h.x1 - temp2 y h.x3 x)
  let gFn (x y : Word) := h.x6 + (y - temp2 h.x3 x h.x5)
  have hdecomp : (fun x y => impliedWord k { h with x4 := x, x2 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - h.x3 + temp2 x h.x5 h.x6 - k) + (-temp2 h.x0 h.x1 y)) -
        (bigSigma1 (eFn x y) + choose (eFn x y) (fFn x y) (gFn x y)) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  have hm_comm : ∀ y : Word, majority h.x1 y h.x3 = majority y h.x1 h.x3 := fun y => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases h.x1.getLsbD i <;> cases y.getLsbD i <;> cases h.x3.getLsbD i <;> rfl
  let x4_0 : Word := temp2 h.x1 0#32 h.x3 - h.x0
  have he00 : eFn x4_0 0#32 = 0#32 := by
    simp only [eFn, x4_0, BitVec.sub_eq_add_neg]
    calc temp2 h.x1 0#32 h.x3 + -h.x0 + (h.x0 + -temp2 h.x1 0#32 h.x3)
        = (temp2 h.x1 0#32 h.x3 + -temp2 h.x1 0#32 h.x3) + (-h.x0 + h.x0) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero]
  rcases maj_one_sub_zero h.x1 h.x3 with hm0 | hm1
  · -- Case `maj 1 x1 x3 = maj 0 x1 x3`: `e` is identical at `x2 ∈ {0, 1}`! Switch `e` from `0` to `-1`.
    let x4_1 : Word := 0xffffffff#32 + x4_0
    refine ⟨x4_0, x4_1, ?_⟩
    have hmeq : majority h.x1 1#32 h.x3 = majority h.x1 0#32 h.x3 := by
      rw [hm_comm 1#32, hm_comm 0#32]
      have := BitVec.sub_eq_iff_eq_add.mp hm0; rwa [BitVec.zero_add] at this
    have he_indep : ∀ x : Word, eFn x 1#32 = eFn x 0#32 := fun x => by
      simp only [eFn, temp2, hmeq]
    have he10 : eFn x4_1 0#32 = 0xffffffff#32 := by
      simp only [eFn, x4_1]
      calc 0xffffffff#32 + x4_0 + (h.x0 - temp2 h.x1 0#32 h.x3)
          = 0xffffffff#32 + eFn x4_0 0#32 := by simp only [eFn]; ac_rfl
        _ = 0xffffffff#32 := by rw [he00, BitVec.add_zero]
    rw [hdecomp, mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_left_only_n, mixedDiff2_right_only_n,
      BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add_n]
    apply neg_ne_zero_n
    have hS1z : mixedDiff2 (fun x y => bigSigma1 (eFn x y)) x4_0 x4_1 0#32 1#32 = 0#32 := by
      simp only [mixedDiff2, he_indep, BitVec.sub_self, BitVec.zero_sub, BitVec.add_left_neg]
    rw [hS1z, BitVec.zero_add]
    simp only [mixedDiff2, he_indep, he00, he10, choose_allOnes_n, choose_zero_n]
    have hfdiff : fFn x4_1 1#32 - fFn x4_1 0#32 =
        -(bigSigma0 1#32 + (majority 1#32 h.x3 x4_1 - majority 0#32 h.x3 x4_1)) := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      simp only [fFn, temp2, hS0, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc h.x5 + (h.x1 + (-bigSigma0 1#32 + -majority 1#32 h.x3 x4_1)) +
            (-h.x5 + (-h.x1 + majority 0#32 h.x3 x4_1))
          = (h.x5 + -h.x5) + (h.x1 + -h.x1) +
              (-bigSigma0 1#32 + (-majority 1#32 h.x3 x4_1 + majority 0#32 h.x3 x4_1)) := by ac_rfl
        _ = -bigSigma0 1#32 + (-majority 1#32 h.x3 x4_1 + majority 0#32 h.x3 x4_1) := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    have hgdiff : gFn x4_0 1#32 - gFn x4_0 0#32 = 1#32 := by
      simp only [gFn, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
      calc h.x6 + (1#32 + -temp2 h.x3 x4_0 h.x5) + (-h.x6 + temp2 h.x3 x4_0 h.x5)
          = (h.x6 + -h.x6) + (-temp2 h.x3 x4_0 h.x5 + temp2 h.x3 x4_0 h.x5) + 1#32 := by ac_rfl
        _ = 1#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
    have hre : fFn x4_1 1#32 - fFn x4_1 0#32 - gFn x4_0 1#32 + gFn x4_0 0#32 =
        (fFn x4_1 1#32 - fFn x4_1 0#32) - (gFn x4_0 1#32 - gFn x4_0 0#32) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hre, hfdiff, hgdiff]
    rcases maj_one_sub_zero h.x3 x4_1 with hmf | hmf <;> rw [hmf] <;> decide
  · -- Case `maj 1 x1 x3 - maj 0 x1 x3 = 1`: `e` shifts by `-1`, MSB-flip `x4_1 = x4_0 ^^^ msb` hits bit 7!
    let x4_1 : Word := x4_0 ^^^ msb
    refine ⟨x4_0, x4_1, ?_⟩
    rw [hdecomp, mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_left_only_n, mixedDiff2_right_only_n,
      BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add_n]
    apply neg_ne_zero_n
    have hx4_31 : lowEq 31 x4_1 x4_0 := lowEq31_xor_msb_n x4_0
    have hch_row : ∀ y : Word,
        lowEq 31 (choose (eFn x4_1 y) (fFn x4_1 y) (gFn x4_1 y))
          (choose (eFn x4_0 y) (fFn x4_0 y) (gFn x4_0 y)) := fun y =>
      lowEq_choose
        (lowEq_add' hx4_31 (lowEq_refl 31 _))
        (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) hx4_31))))
        (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) hx4_31 (lowEq_refl 31 _)))))
    have hch_zero : lowEq 31
        (mixedDiff2 (fun x y => choose (eFn x y) (fFn x y) (gFn x y)) x4_0 x4_1 0#32 1#32) 0#32 :=
      lowEq_mixedDiff2_zero_of_row_eq (hch_row 1#32) (hch_row 0#32)
    have he10 : eFn x4_1 0#32 = msb := by
      simp only [eFn, x4_1, ← add_msb_eq_xor_msb_n]
      calc x4_0 + msb + (h.x0 - temp2 h.x1 0#32 h.x3)
          = eFn x4_0 0#32 + msb := by simp only [eFn]; ac_rfl
        _ = msb := by rw [he00, BitVec.zero_add]
    have hdt2 : temp2 h.x1 1#32 h.x3 - temp2 h.x1 0#32 h.x3 = 1#32 := by
      simp only [temp2, hm_comm 1#32, hm_comm 0#32]
      calc bigSigma0 h.x1 + majority 1#32 h.x1 h.x3 - (bigSigma0 h.x1 + majority 0#32 h.x1 h.x3)
          = (bigSigma0 h.x1 - bigSigma0 h.x1) + (majority 1#32 h.x1 h.x3 - majority 0#32 h.x1 h.x3) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        _ = 1#32 := by rw [BitVec.sub_self, BitVec.zero_add, hm1]
    have he01 : eFn x4_0 1#32 = 0xffffffff#32 := by
      have h1 : eFn x4_0 1#32 = -(temp2 h.x1 1#32 h.x3 - temp2 h.x1 0#32 h.x3) := by
        simp only [eFn, x4_0, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc temp2 h.x1 0#32 h.x3 + -h.x0 + (h.x0 + -temp2 h.x1 1#32 h.x3)
            = (-h.x0 + h.x0) + (-temp2 h.x1 1#32 h.x3 + temp2 h.x1 0#32 h.x3) := by ac_rfl
          _ = -temp2 h.x1 1#32 h.x3 + temp2 h.x1 0#32 h.x3 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      rw [h1, hdt2]; decide
    have he11 : eFn x4_1 1#32 = 0x7fffffff#32 := by
      have h1 : eFn x4_1 1#32 = eFn x4_0 1#32 + msb := by
        simp only [eFn, x4_1, ← add_msb_eq_xor_msb_n]; ac_rfl
      rw [h1, he01]; decide
    have hS1_bit7 : (mixedDiff2 (fun x y => bigSigma1 (eFn x y)) x4_0 x4_1 0#32 1#32).getLsbD 7 = true := by
      simp only [mixedDiff2, he00, he10, he01, he11]; decide
    intro hzero
    have hlow := lowEq_add' (lowEq_refl 31 (mixedDiff2 (fun x y => bigSigma1 (eFn x y)) x4_0 x4_1 0#32 1#32)) hch_zero
    rw [hzero, BitVec.add_zero] at hlow
    have hb7 := hlow 7 (by decide)
    rw [hS1_bit7] at hb7
    exact Bool.noConfusion hb7

private theorem bigSigma1_xor_msb_bit6 (e : Word) :
    lowEq 6 (bigSigma1 (e ^^^ msb) - bigSigma1 e) 0#32 ∧
    (bigSigma1 (e ^^^ msb) - bigSigma1 e).getLsbD 6 = true := by
  have h1 : bigSigma1 (e ^^^ msb) = bigSigma1 e ^^^ bigSigma1 msb := bigSigma1_xor_n e msb
  have hlow6 : lowEq 6 (bigSigma1 msb) 0#32 := by
    intro i hi
    have hall : ∀ j : Fin 32, j.val < 6 → (bigSigma1 msb).getLsbD j.val = false := by decide
    rw [BitVec.getLsbD_zero]; exact hall ⟨i, by omega⟩ hi
  have hbit6 : (bigSigma1 msb).getLsbD 6 = true := by decide
  have hagree : lowEq 6 (bigSigma1 (e ^^^ msb)) (bigSigma1 e) := by
    intro i hi
    rw [h1, BitVec.getLsbD_xor, hlow6 i hi, BitVec.getLsbD_zero, Bool.xor_false]
  have hsub6 : lowEq 6 (bigSigma1 (e ^^^ msb) - bigSigma1 e) 0#32 := by
    have := lowEq_sub' hagree (lowEq_refl 6 (bigSigma1 e)); rwa [BitVec.sub_self] at this
  refine ⟨hsub6, ?_⟩
  have hcarry : ∀ n, n ≤ 6 → BitVec.carry n (bigSigma1 (e ^^^ msb) - bigSigma1 e) (bigSigma1 e) false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega), hsub6 k (by omega)]; simp
  have hadd := congrArg (fun w : Word => w.getLsbD 6)
    (BitVec.sub_add_cancel (bigSigma1 (e ^^^ msb)) (bigSigma1 e))
  rw [BitVec.getLsbD_add (by decide), hcarry 6 (Nat.le_refl 6), Bool.xor_false, h1,
    BitVec.getLsbD_xor, hbit6] at hadd
  cases hx : (bigSigma1 (e ^^^ msb) - bigSigma1 e).getLsbD 6 <;>
    cases he : (bigSigma1 e).getLsbD 6 <;> simp_all

/-- **Universal `(d3, d2)` Coupling Engine on `impliedWord`**:
For EVERY `(k, h, nxt)`, `(x3, x2)` has nonzero `mixedDiff2` at bit 6 (`x2 ∈ {x1, ~~~x1}`, `x3 ∈ {0, msb}`). -/
theorem impliedWord_mixedDiff2_d3_d2_ne_zero (k : Word) (h : History) (nxt : Word) :
    mixedDiff2 (fun x y => impliedWord k { h with x3 := x, x2 := y } nxt) 0#32 msb h.x1 (~~~h.x1) ≠ 0#32 := by
  let eFn (x y : Word) := h.x4 + (h.x0 - temp2 h.x1 y x)
  let fFn (x y : Word) := h.x5 + (h.x1 - temp2 y x h.x4)
  let gFn (x y : Word) := h.x6 + (y - temp2 x h.x4 h.x5)
  have hdecomp : (fun x y => impliedWord k { h with x3 := x, x2 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - x + temp2 h.x4 h.x5 h.x6 - k) + (-temp2 h.x0 h.x1 y)) -
        (bigSigma1 (eFn x y) + choose (eFn x y) (fFn x y) (gFn x y)) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  rw [hdecomp, mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_left_only_n, mixedDiff2_right_only_n,
    BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add_n]
  apply neg_ne_zero_n
  have hx3_31 : lowEq 31 msb 0#32 := lowEq31_xor_msb_n 0#32
  have hg_low7 : ∀ y : Word, lowEq 7 (gFn msb y) (gFn 0#32 y) := fun y => by
    have hS0 : lowEq 7 (bigSigma0 msb) (bigSigma0 0#32) := by
      intro i hi
      have hall : ∀ j : Fin 32, j.val < 7 → (bigSigma0 msb).getLsbD j.val = (bigSigma0 0#32).getLsbD j.val := by decide
      exact hall ⟨i, by omega⟩ hi
    exact lowEq_add' (lowEq_refl 7 _) (lowEq_sub' (lowEq_refl 7 _)
      (lowEq_add' hS0 (lowEq_mono_n (by decide) (lowEq_majority hx3_31 (lowEq_refl 31 _) (lowEq_refl 31 _)))))
  have hch_row : ∀ y : Word,
      lowEq 7 (choose (eFn msb y) (fFn msb y) (gFn msb y))
        (choose (eFn 0#32 y) (fFn 0#32 y) (gFn 0#32 y)) := fun y =>
    lowEq_choose
      (lowEq_mono_n (by decide) (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) hx3_31)))))
      (lowEq_mono_n (by decide) (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) hx3_31 (lowEq_refl 31 _))))))
      (hg_low7 y)
  have hch_zero : lowEq 7
      (mixedDiff2 (fun x y => choose (eFn x y) (fFn x y) (gFn x y)) 0#32 msb h.x1 (~~~h.x1)) 0#32 :=
    lowEq_mixedDiff2_zero_of_row_eq (hch_row (~~~h.x1)) (hch_row h.x1)
  have he_same : eFn msb h.x1 = eFn 0#32 h.x1 := by
    simp only [eFn, temp2_same_left_n]
  have he_flip : eFn msb (~~~h.x1) = eFn 0#32 (~~~h.x1) ^^^ msb := by
    simp only [eFn, temp2_comp_left_n, BitVec.add_zero]
    rw [← add_msb_eq_xor_msb_n]
    have hneg : -msb = msb := by decide
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
  have hS1_eq : mixedDiff2 (fun x y => bigSigma1 (eFn x y)) 0#32 msb h.x1 (~~~h.x1) =
      bigSigma1 (eFn 0#32 (~~~h.x1) ^^^ msb) - bigSigma1 (eFn 0#32 (~~~h.x1)) := by
    simp only [mixedDiff2, he_same, he_flip]
    simp only [BitVec.sub_eq_add_neg]
    calc bigSigma1 (eFn 0#32 (~~~h.x1) ^^^ msb) + -bigSigma1 (eFn 0#32 h.x1) +
          -bigSigma1 (eFn 0#32 (~~~h.x1)) + bigSigma1 (eFn 0#32 h.x1)
        = (-bigSigma1 (eFn 0#32 h.x1) + bigSigma1 (eFn 0#32 h.x1)) +
            (bigSigma1 (eFn 0#32 (~~~h.x1) ^^^ msb) + -bigSigma1 (eFn 0#32 (~~~h.x1))) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
  intro hzero
  have hlow := lowEq_add' (lowEq_refl 7 (mixedDiff2 (fun x y => bigSigma1 (eFn x y)) 0#32 msb h.x1 (~~~h.x1))) hch_zero
  rw [hzero, BitVec.add_zero, hS1_eq] at hlow
  have hb6 := hlow 6 (by decide)
  rw [(bigSigma1_xor_msb_bit6 (eFn 0#32 (~~~h.x1))).2] at hb6
  exact Bool.noConfusion hb6

/-- **Universal `(d3, d1)` Coupling Engine on `impliedWord`**:
For EVERY `(k, h, nxt)`, `(x3, x1)` has nonzero `mixedDiff2` at bit 6 (`x1 ∈ {x2, ~~~x2}`, `x3 ∈ {0, msb}`). -/
theorem impliedWord_mixedDiff2_d3_d1_ne_zero (k : Word) (h : History) (nxt : Word) :
    mixedDiff2 (fun x y => impliedWord k { h with x3 := x, x1 := y } nxt) 0#32 msb h.x2 (~~~h.x2) ≠ 0#32 := by
  let eFn (x y : Word) := h.x4 + (h.x0 - temp2 y h.x2 x)
  let fFn (x y : Word) := h.x5 + (y - temp2 h.x2 x h.x4)
  let gFn (x : Word) := h.x6 + (h.x2 - temp2 x h.x4 h.x5)
  have hdecomp : (fun x y => impliedWord k { h with x3 := x, x1 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - x + temp2 h.x4 h.x5 h.x6 - k) + (-temp2 h.x0 y h.x2)) -
        (bigSigma1 (eFn x y) + choose (eFn x y) (fFn x y) (gFn x)) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_comm, hlc, BitVec.add_assoc]
  rw [hdecomp, mixedDiff2_sub_n, mixedDiff2_add_n, mixedDiff2_left_only_n, mixedDiff2_right_only_n,
    BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add_n]
  apply neg_ne_zero_n
  have hx3_31 : lowEq 31 msb 0#32 := lowEq31_xor_msb_n 0#32
  have hg_low7 : lowEq 7 (gFn msb) (gFn 0#32) := by
    have hS0 : lowEq 7 (bigSigma0 msb) (bigSigma0 0#32) := by
      intro i hi
      have hall : ∀ j : Fin 32, j.val < 7 → (bigSigma0 msb).getLsbD j.val = (bigSigma0 0#32).getLsbD j.val := by decide
      exact hall ⟨i, by omega⟩ hi
    exact lowEq_add' (lowEq_refl 7 _) (lowEq_sub' (lowEq_refl 7 _)
      (lowEq_add' hS0 (lowEq_mono_n (by decide) (lowEq_majority hx3_31 (lowEq_refl 31 _) (lowEq_refl 31 _)))))
  have hch_row : ∀ y : Word,
      lowEq 7 (choose (eFn msb y) (fFn msb y) (gFn msb))
        (choose (eFn 0#32 y) (fFn 0#32 y) (gFn 0#32)) := fun y =>
    lowEq_choose
      (lowEq_mono_n (by decide) (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) hx3_31)))))
      (lowEq_mono_n (by decide) (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) hx3_31 (lowEq_refl 31 _))))))
      hg_low7
  have hch_zero : lowEq 7
      (mixedDiff2 (fun x y => choose (eFn x y) (fFn x y) (gFn x)) 0#32 msb h.x2 (~~~h.x2)) 0#32 :=
    lowEq_mixedDiff2_zero_of_row_eq (hch_row (~~~h.x2)) (hch_row h.x2)
  have he_same : eFn msb h.x2 = eFn 0#32 h.x2 := by
    simp only [eFn, temp2_same_left_n]
  have he_flip : eFn msb (~~~h.x2) = eFn 0#32 (~~~h.x2) ^^^ msb := by
    simp only [eFn, temp2_comp_left'_n, BitVec.add_zero]
    rw [← add_msb_eq_xor_msb_n]
    have hneg : -msb = msb := by decide
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
  have hS1_eq : mixedDiff2 (fun x y => bigSigma1 (eFn x y)) 0#32 msb h.x2 (~~~h.x2) =
      bigSigma1 (eFn 0#32 (~~~h.x2) ^^^ msb) - bigSigma1 (eFn 0#32 (~~~h.x2)) := by
    simp only [mixedDiff2, he_same, he_flip]
    simp only [BitVec.sub_eq_add_neg]
    calc bigSigma1 (eFn 0#32 (~~~h.x2) ^^^ msb) + -bigSigma1 (eFn 0#32 h.x2) +
          -bigSigma1 (eFn 0#32 (~~~h.x2)) + bigSigma1 (eFn 0#32 h.x2)
        = (-bigSigma1 (eFn 0#32 h.x2) + bigSigma1 (eFn 0#32 h.x2)) +
            (bigSigma1 (eFn 0#32 (~~~h.x2) ^^^ msb) + -bigSigma1 (eFn 0#32 (~~~h.x2))) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
  intro hzero
  have hlow := lowEq_add' (lowEq_refl 7 (mixedDiff2 (fun x y => bigSigma1 (eFn x y)) 0#32 msb h.x2 (~~~h.x2))) hch_zero
  rw [hzero, BitVec.add_zero, hS1_eq] at hlow
  have hb6 := hlow 6 (by decide)
  rw [(bigSigma1_xor_msb_bit6 (eFn 0#32 (~~~h.x2))).2] at hb6
  exact Bool.noConfusion hb6

private theorem xor_single_bit_eq_add_or_sub (x : Word) (k : Nat) (hk : k < 32) :
    x ^^^ (1#32 <<< k) = if x.getLsbD k then x - (1#32 <<< k) else x + (1#32 <<< k) := by
  have hbit : ∀ i, i < 32 → (1#32 <<< k : Word).getLsbD i = decide (i = k) := by
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
    by_cases hlt : i < k
    · simp [hlt, show i ≠ k by omega]
    · by_cases heq : i = k
      · subst heq; simp
      · simp [hlt, heq, show i - k ≠ 0 by omega]
  cases hxk : x.getLsbD k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    apply disjoint_add_eq_xor_n
    intro i hi
    rw [hbit i hi]
    by_cases heq : i = k
    · subst heq; simp [hxk]
    · simp [heq]
  · simp only [↓reduceIte]
    have hdisj : (x ^^^ (1#32 <<< k)) + (1#32 <<< k) = (x ^^^ (1#32 <<< k)) ^^^ (1#32 <<< k) := by
      apply disjoint_add_eq_xor_n
      intro i hi
      rw [BitVec.getLsbD_xor, hbit i hi]
      by_cases heq : i = k
      · subst heq; simp [hxk]
      · simp [heq]
    have hadd : (x ^^^ (1#32 <<< k)) + (1#32 <<< k) = x := by
      rw [hdisj, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    conv => rhs; rw [← hadd]
    rw [BitVec.add_sub_cancel]

private theorem xor_const_bit_eq_add (x c : Word) (k : Nat) (hk : k < 32) (hc : c = 1#32 <<< k) :
    x ^^^ c = x + (if x.getLsbD k then -c else c) := by
  subst hc
  rw [xor_single_bit_eq_add_or_sub x k hk]
  cases x.getLsbD k <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.sub_eq_add_neg]

private theorem bigSigma0_xor_msb_cases (x : Word) :
    ∃ s9 s18 s29 : Bool,
      bigSigma0 (x ^^^ msb) - bigSigma0 x =
        (if s9 then -(0x00000200#32 : Word) else 0x00000200#32) +
        (if s18 then -(0x00040000#32 : Word) else 0x00040000#32) +
        (if s29 then -(0x20000000#32 : Word) else 0x20000000#32) := by
  have hm : bigSigma0 msb = (0x00000200#32 : Word) ^^^ 0x00040000#32 ^^^ 0x20000000#32 := by decide
  rw [bigSigma0_xor_n, hm]
  generalize bigSigma0 x = y0
  let y1 := y0 ^^^ 0x00000200#32
  let y2 := y1 ^^^ 0x00040000#32
  refine ⟨y0.getLsbD 9, y1.getLsbD 18, y2.getLsbD 29, ?_⟩
  have h1 : y1 = y0 + (if y0.getLsbD 9 then -(0x00000200#32 : Word) else 0x00000200#32) :=
    xor_const_bit_eq_add y0 0x00000200#32 9 (by decide) (by decide)
  have h2 : y2 = y1 + (if y1.getLsbD 18 then -(0x00040000#32 : Word) else 0x00040000#32) :=
    xor_const_bit_eq_add y1 0x00040000#32 18 (by decide) (by decide)
  have h3 : y2 ^^^ 0x20000000#32 = y2 + (if y2.getLsbD 29 then -(0x20000000#32 : Word) else 0x20000000#32) :=
    xor_const_bit_eq_add y2 0x20000000#32 29 (by decide) (by decide)
  have hgoal : y0 ^^^ (0x00000200#32 ^^^ 0x00040000#32 ^^^ 0x20000000#32) = y2 ^^^ 0x20000000#32 := by
    simp only [y2, y1, BitVec.xor_assoc]
  rw [hgoal, h3, h2, h1]
  have halg : ∀ a d1 d2 d3 : Word, (a + d1 + d2 + d3) - a = d1 + d2 + d3 := fun a d1 d2 d3 => by
    simp only [BitVec.sub_eq_add_neg]
    calc a + d1 + d2 + d3 + -a = (a + -a) + (d1 + d2 + d3) := by ac_rfl
      _ = d1 + d2 + d3 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  exact halg y0 _ _ _

private theorem s1_8deltas_low12_ne (s9 s18 s29 : Bool) :
    let Δ : Word :=
      0x02100040#32 +
      (if s9 then -(0x00000200#32 : Word) else 0x00000200#32) +
      (if s18 then -(0x00040000#32 : Word) else 0x00040000#32) +
      (if s29 then -(0x20000000#32 : Word) else 0x20000000#32)
    ¬ lowEq 12 (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
      (smallSigma1 Δ - smallSigma1 0#32)) 0#32 := by
  intro Δ h
  cases s9 <;> cases s18 <;> cases s29
  · exact absurd (h 7 (by decide)) (by decide)
  · exact absurd (h 7 (by decide)) (by decide)
  · exact absurd (h 7 (by decide)) (by decide)
  · exact absurd (h 7 (by decide)) (by decide)
  · exact absurd (h 0 (by decide)) (by decide)
  · exact absurd (h 0 (by decide)) (by decide)
  · exact absurd (h 0 (by decide)) (by decide)
  · exact absurd (h 0 (by decide)) (by decide)

private theorem s1_delta_d12_low12_ne :
    let Δ : Word := -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32)
    ¬ lowEq 12 (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
      (smallSigma1 Δ - smallSigma1 0#32)) 0#32 := by
  intro Δ h
  have h7 := h 7 (by decide)
  revert h7; decide

/-- **Universal `(d6, d4)` Coupling in `smallSigma1 (impliedWord ...)` at `x5 = 0#32`**:
For EVERY `(k, h, nxt)` with `h.x5 = 0#32`, `(x6, x4)` is NEVER additively separable in
`smallSigma1 (impliedWord k { h with x6 := x, x4 := y } nxt)`. -/
theorem s1_impliedWord_mixedDiff2_d6_d4_x5_zero_ne_zero (k : Word) (h : History) (nxt : Word)
    (hx5 : h.x5 = 0#32) :
    ∃ x0 x1 y0 y1 : Word,
      mixedDiff2 (fun x y => smallSigma1 (impliedWord k { h with x6 := x, x4 := y } nxt))
        x0 x1 y0 y1 ≠ 0#32 := by
  let C : Word := h.x0 - temp2 h.x1 h.x2 h.x3
  let y1 : Word := 0xffffffff#32 - C
  let y0 : Word := 0#32 - C
  have hy0_eq : y0 = y1 + 1#32 := by
    simp only [y0, y1, BitVec.sub_eq_add_neg]
    calc 0#32 + -C = (0xffffffff#32 + 1#32) + -C := by rw [show (0xffffffff#32 : Word) + 1#32 = 0#32 by decide]
      _ = 0xffffffff#32 + -C + 1#32 := by ac_rfl
  have he1 : y1 + C = 0xffffffff#32 := BitVec.sub_add_cancel 0xffffffff#32 C
  have he0 : y0 + C = 0#32 := BitVec.sub_add_cancel 0#32 C
  have hmaj_zero : ∀ a x : Word, majority a 0#32 x = (a &&& x) := fun a x => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases a.getLsbD i <;> cases x.getLsbD i <;> rfl
  have hw_y1 : ∀ x : Word,
      impliedWord k { h with x6 := x, x4 := y1 } nxt =
        impliedWord k { h with x6 := 0#32, x4 := y1 } nxt + (y1 &&& x) := by
    intro x
    simp only [impliedWord, temp1Base, stateOf, hx5]
    change nxt - temp2 h.x0 h.x1 h.x2 -
        (h.x7 + (h.x3 - temp2 y1 0#32 x) +
          (bigSigma1 (y1 + C) + choose (y1 + C) (0#32 + (h.x1 - temp2 h.x2 h.x3 y1))
            (x + (h.x2 - temp2 h.x3 y1 0#32)) + k)) =
      nxt - temp2 h.x0 h.x1 h.x2 -
        (h.x7 + (h.x3 - temp2 y1 0#32 0#32) +
          (bigSigma1 (y1 + C) + choose (y1 + C) (0#32 + (h.x1 - temp2 h.x2 h.x3 y1))
            (0#32 + (h.x2 - temp2 h.x3 y1 0#32)) + k)) + (y1 &&& x)
    rw [he1, choose_allOnes_n, choose_allOnes_n]
    simp only [temp2, hmaj_zero, BitVec.and_zero, BitVec.add_zero]
    have hre0 : ∀ top h7 x3 s0 m rest : Word,
        top - (h7 + (x3 - (s0 + m)) + rest) = top - (h7 + (x3 - s0) + rest) + m := by
      intro top h7 x3 s0 m rest
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    exact hre0 ..
  have hw_y0 : ∀ x : Word,
      impliedWord k { h with x6 := x, x4 := y0 } nxt =
        impliedWord k { h with x6 := 0#32, x4 := y0 } nxt - (x &&& ~~~y0) := by
    intro x
    have hsplit : -x + (y0 &&& x) = -(x &&& ~~~y0) := by
      have h := neg_add_majority_n y0 0#32 x
      rw [hmaj_zero, BitVec.and_zero, BitVec.xor_zero, BitVec.zero_sub] at h
      exact h
    simp only [impliedWord, temp1Base, stateOf, hx5]
    change nxt - temp2 h.x0 h.x1 h.x2 -
        (h.x7 + (h.x3 - temp2 y0 0#32 x) +
          (bigSigma1 (y0 + C) + choose (y0 + C) (0#32 + (h.x1 - temp2 h.x2 h.x3 y0))
            (x + (h.x2 - temp2 h.x3 y0 0#32)) + k)) =
      nxt - temp2 h.x0 h.x1 h.x2 -
        (h.x7 + (h.x3 - temp2 y0 0#32 0#32) +
          (bigSigma1 (y0 + C) + choose (y0 + C) (0#32 + (h.x1 - temp2 h.x2 h.x3 y0))
            (0#32 + (h.x2 - temp2 h.x3 y0 0#32)) + k)) - (x &&& ~~~y0)
    rw [he0, choose_zero_n, choose_zero_n]
    simp only [temp2, hmaj_zero, BitVec.and_zero, BitVec.add_zero, BitVec.zero_add]
    have hre1 : ∀ top h7 x3 s0 m s1 x2 t3 k : Word,
        top - (h7 + (x3 - (s0 + m)) + (s1 + (x + (x2 - t3)) + k)) =
          top - (h7 + (x3 - s0) + (s1 + (x2 - t3) + k)) + (-x + m) := by
      intro top h7 x3 s0 m s1 x2 t3 k
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hre1, hsplit]; exact (BitVec.sub_eq_add_neg ..).symm
  by_cases hall : y1.getLsbD 31 = y0.getLsbD 31 ∨ ∃ i : Nat, i < 31 ∧ y1.getLsbD i = y0.getLsbD i
  · -- Case 1: there exists `i < 32` with `y1[i] = y0[i]` → at `x = 1 <<< i`, one of `W(y1), W(y0)` is constant, the other shifts by `±(1 <<< i) ≠ 0`!
    have hex : ∃ i : Nat, i < 32 ∧ y1.getLsbD i = y0.getLsbD i := by
      rcases hall with h31 | ⟨i, hi, heq⟩
      · exact ⟨31, by decide, h31⟩
      · exact ⟨i, by omega, heq⟩
    rcases hex with ⟨i, hi, hy_eq⟩
    let bit : Word := 1#32 <<< i
    have hbit_ne : bit ≠ 0#32 := by
      intro h0
      have hb := congrArg (fun w : Word => w.getLsbD i) h0
      simp only [bit, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
        Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self, BitVec.getLsbD_one,
        BitVec.getLsbD_zero] at hb
      exact Bool.noConfusion hb
    have hand_bit : ∀ a : Word, (a &&& bit) = if a.getLsbD i then bit else 0#32 := fun a => by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hbj : bit.getLsbD j = decide (j = i) := by
        simp only [bit, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, BitVec.getLsbD_one]
        by_cases hlt : j < i
        · simp [hlt, show j ≠ i by omega]
        · by_cases heq : j = i
          · subst heq; simp
          · simp [hlt, heq, show j - i ≠ 0 by omega]
      cases hai : a.getLsbD i
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, hbj, BitVec.getLsbD_zero]
        by_cases heq : j = i
        · subst heq; simp [hai]
        · simp [heq]
      · simp only [↓reduceIte, BitVec.getLsbD_and, hbj]
        by_cases heq : j = i
        · subst heq; simp [hai]
        · simp [heq]
    refine ⟨0#32, bit, y0, y1, ?_⟩
    unfold mixedDiff2; dsimp only
    rw [hw_y1 bit, hw_y1 0#32, hw_y0 bit, hw_y0 0#32,
      BitVec.and_zero, BitVec.zero_and, BitVec.add_zero, BitVec.sub_zero,
      BitVec.and_comm bit (~~~y0), hand_bit y1, hand_bit (~~~y0)]
    cases hy1i : y1.getLsbD i
    · have hy0i : (~~~y0).getLsbD i = true := by
        rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, ← hy_eq, hy1i]; rfl
      simp only [hy0i, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      intro hzero
      have hsub : smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y0 } nxt - bit) =
          smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y0 } nxt) := by
        have h1 : smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y0 } nxt - bit) -
            smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y0 } nxt) = 0#32 := by
          have halg : ∀ a b c : Word, a - b - a + c = 0#32 → b - c = 0#32 := fun a b c h => by
            have h1 := congrArg Neg.neg h
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero] at h1
            calc b - c = (-a + a) + (b + -c) := by rw [BitVec.add_left_neg, BitVec.zero_add, BitVec.sub_eq_add_neg]
              _ = -a + b + a + -c := by ac_rfl
              _ = 0#32 := h1
          exact halg _ _ _ hzero
        have h2 := BitVec.sub_eq_iff_eq_add.mp h1; rwa [BitVec.zero_add] at h2
      have hinj := congrArg smallSigma1Inv hsub
      rw [inv_smallSigma1, inv_smallSigma1] at hinj
      have hbit0 : bit = 0#32 := by
        have h1 := congrArg (fun w => impliedWord k { h with x6 := 0#32, x4 := y0 } nxt - w) hinj
        simp only [BitVec.sub_self, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg] at h1
        have h2 : impliedWord k { h with x6 := 0#32, x4 := y0 } nxt +
            (-impliedWord k { h with x6 := 0#32, x4 := y0 } nxt + bit) = bit := by
          rw [← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]
        rw [h2] at h1; exact h1
      exact hbit_ne hbit0
    · have hy0i : (~~~y0).getLsbD i = false := by
        rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, ← hy_eq, hy1i]; rfl
      simp only [hy0i, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
      intro hzero
      have h1 : smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y1 } nxt + bit) =
          smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y1 } nxt) := by
        have h2 : smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y1 } nxt + bit) -
            smallSigma1 (impliedWord k { h with x6 := 0#32, x4 := y1 } nxt) = 0#32 := by
          have halg : ∀ a b c : Word, a - b - c + b = 0#32 → a - c = 0#32 := fun a b c h => by
            calc a - c = (-b + b) + (a + -c) := by rw [BitVec.add_left_neg, BitVec.zero_add, BitVec.sub_eq_add_neg]
              _ = a - b - c + b := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
              _ = 0#32 := h
          exact halg _ _ _ hzero
        have h3 := BitVec.sub_eq_iff_eq_add.mp h2; rwa [BitVec.zero_add] at h3
      have hinj := congrArg smallSigma1Inv h1
      rw [inv_smallSigma1, inv_smallSigma1] at hinj
      have hbit0 : bit = 0#32 := by
        have h2 := congrArg (fun w => w - impliedWord k { h with x6 := 0#32, x4 := y1 } nxt) hinj
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at h2; exact h2
      exact hbit_ne hbit0
  · -- Case 2: `y1[i] ≠ y0[i]` for ALL `i < 32`, hence `lowEq 31 y1 0xffffffff#32` (`y1 ∈ {0x7fffffff, 0xffffffff}`)!
    have hne31 : y1.getLsbD 31 ≠ y0.getLsbD 31 := fun h => hall (Or.inl h)
    have hne_lt : ∀ i, i < 31 → y1.getLsbD i ≠ y0.getLsbD i := fun i hi heq => hall (Or.inr ⟨i, hi, heq⟩)
    have hy1_low31 : lowEq 31 y1 0xffffffff#32 := by
      intro i hi
      have h1all : (0xffffffff#32 : Word).getLsbD i = true := by
        have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
        rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)
      rw [h1all]
      cases hy1i : y1.getLsbD i
      · exfalso
        have hci1 : BitVec.carry (i + 1) y1 1#32 false = false := by
          rw [BitVec.carry_succ, hy1i]
          cases i with
          | zero => simp
          | succ s =>
            have hall1 : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = false := by decide
            simp [hall1 ⟨s + 1, by omega⟩ (show 1 ≤ s + 1 by omega)]
        have hy0_next : y0.getLsbD (i + 1) = y1.getLsbD (i + 1) := by
          rw [hy0_eq, BitVec.getLsbD_add (by omega), hci1]
          have hall1 : ∀ j : Fin 32, 1 ≤ j.val → (1#32 : Word).getLsbD j.val = false := by decide
          rw [hall1 ⟨i + 1, by omega⟩ (show 1 ≤ i + 1 by omega)]; simp
        by_cases hnext31 : i + 1 = 31
        · rw [hnext31] at hy0_next; exact hne31 hy0_next.symm
        · exact hne_lt (i + 1) (by omega) hy0_next.symm
      · rfl
    -- Now use `y2 = y1 ^^^ msb` (`e = 0x7fffffff`) and `x` controlling all bits `0..30` of `W(y1, x)`!
    let y2 : Word := y1 ^^^ msb
    let C1 : Word := impliedWord k { h with x6 := 0#32, x4 := y1 } nxt
    let x0 : Word := -C1
    let x1 : Word := 0x00010000#32 - C1
    have he2 : y2 + C = 0x7fffffff#32 := by
      change (y1 ^^^ msb) + C = 0x7fffffff#32
      rw [← add_msb_eq_xor_msb_n]
      have hrc : y1 + msb + C = (y1 + C) + msb := by
        rw [BitVec.add_assoc, BitVec.add_comm msb C, ← BitVec.add_assoc]
      rw [hrc, he1]; decide
    have hy2_low31 : lowEq 31 y2 y1 := lowEq31_xor_msb_n y1
    have hw_y1_low31 : ∀ x : Word, lowEq 31 (impliedWord k { h with x6 := x, x4 := y1 } nxt) (C1 + x) := fun x => by
      rw [hw_y1 x]
      have hand : lowEq 31 (y1 &&& x) x := by
        intro i hi
        rw [BitVec.getLsbD_and, hy1_low31 i hi]
        have h1all : (0xffffffff#32 : Word).getLsbD i = true := by
          have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
          rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)
        rw [h1all, Bool.true_and]
      exact lowEq_add' (lowEq_refl 31 C1) hand
    -- On bits `0..30`, `W(y2, x) - W(y1, x)` equals `(bigSigma0 y2 - bigSigma0 y1) - (bigSigma1 0x7fffffff - bigSigma1 0xffffffff)`!
    let Δ : Word := (bigSigma0 y2 - bigSigma0 y1) - (bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32)
    have hw_y2_low31 : ∀ x : Word, lowEq 31 (impliedWord k { h with x6 := x, x4 := y2 } nxt) (C1 + x + Δ) := by
      intro x
      have hdiff : lowEq 31 (impliedWord k { h with x6 := x, x4 := y2 } nxt -
          impliedWord k { h with x6 := x, x4 := y1 } nxt) Δ := by
        -- Compare every term of `W(y2, x)` and `W(y1, x)` on `lowEq 31`!
        have he_l31 : lowEq 31 (0x7fffffff#32 : Word) 0xffffffff#32 := by
          intro i hi
          have hall : ∀ j : Fin 32, j.val < 31 → (0x7fffffff#32 : Word).getLsbD j.val = (0xffffffff#32 : Word).getLsbD j.val := by decide
          exact hall ⟨i, by omega⟩ hi
        have hf_l31 : lowEq 31 (0#32 + (h.x1 - temp2 h.x2 h.x3 y2)) (0#32 + (h.x1 - temp2 h.x2 h.x3 y1)) :=
          lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
            (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) hy2_low31)))
        have hg_l31 : lowEq 31 (x + (h.x2 - temp2 h.x3 y2 0#32)) (x + (h.x2 - temp2 h.x3 y1 0#32)) :=
          lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
            (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) hy2_low31 (lowEq_refl 31 _))))
        have hch_l31 : lowEq 31
            (choose 0x7fffffff#32 (0#32 + (h.x1 - temp2 h.x2 h.x3 y2)) (x + (h.x2 - temp2 h.x3 y2 0#32)))
            (choose 0xffffffff#32 (0#32 + (h.x1 - temp2 h.x2 h.x3 y1)) (x + (h.x2 - temp2 h.x3 y1 0#32))) :=
          lowEq_choose he_l31 hf_l31 hg_l31
        have hmaj_l31 : lowEq 31 (majority y2 0#32 x) (majority y1 0#32 x) :=
          lowEq_majority hy2_low31 (lowEq_refl 31 _) (lowEq_refl 31 _)
        have hsub_eq : impliedWord k { h with x6 := x, x4 := y2 } nxt -
            impliedWord k { h with x6 := x, x4 := y1 } nxt =
            Δ + (majority y2 0#32 x - majority y1 0#32 x) -
              (choose 0x7fffffff#32 (0#32 + (h.x1 - temp2 h.x2 h.x3 y2)) (x + (h.x2 - temp2 h.x3 y2 0#32)) -
               choose 0xffffffff#32 (0#32 + (h.x1 - temp2 h.x2 h.x3 y1)) (x + (h.x2 - temp2 h.x3 y1 0#32))) := by
          simp only [impliedWord, temp1Base, stateOf, hx5, temp2, Δ]
          change (nxt - (bigSigma0 h.x0 + majority h.x0 h.x1 h.x2) -
              (h.x7 + (h.x3 - (bigSigma0 y2 + majority y2 0#32 x)) +
                (bigSigma1 (y2 + C) + choose (y2 + C) (0#32 + (h.x1 - (bigSigma0 h.x2 + majority h.x2 h.x3 y2)))
                  (x + (h.x2 - (bigSigma0 h.x3 + majority h.x3 y2 0#32))) + k))) -
            (nxt - (bigSigma0 h.x0 + majority h.x0 h.x1 h.x2) -
              (h.x7 + (h.x3 - (bigSigma0 y1 + majority y1 0#32 x)) +
                (bigSigma1 (y1 + C) + choose (y1 + C) (0#32 + (h.x1 - (bigSigma0 h.x2 + majority h.x2 h.x3 y1)))
                  (x + (h.x2 - (bigSigma0 h.x3 + majority h.x3 y1 0#32))) + k))) = _
          rw [he2, he1]
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc nxt + (-bigSigma0 h.x0 + -majority h.x0 h.x1 h.x2) +
                (-h.x7 + (-h.x3 + (bigSigma0 y2 + majority y2 0#32 x)) +
                  (-bigSigma1 0x7fffffff#32 + -choose 0x7fffffff#32 (0#32 + (h.x1 + (-bigSigma0 h.x2 + -majority h.x2 h.x3 y2)))
                    (x + (h.x2 + (-bigSigma0 h.x3 + -majority h.x3 y2 0#32))) + -k)) +
                (-nxt + (bigSigma0 h.x0 + majority h.x0 h.x1 h.x2) +
                  (h.x7 + (h.x3 + (-bigSigma0 y1 + -majority y1 0#32 x)) +
                    (bigSigma1 0xffffffff#32 + choose 0xffffffff#32 (0#32 + (h.x1 + (-bigSigma0 h.x2 + -majority h.x2 h.x3 y1)))
                      (x + (h.x2 + (-bigSigma0 h.x3 + -majority h.x3 y1 0#32))) + k)))
              = (nxt + -nxt) + (-bigSigma0 h.x0 + bigSigma0 h.x0) +
                (-majority h.x0 h.x1 h.x2 + majority h.x0 h.x1 h.x2) +
                (-h.x7 + h.x7) + (-h.x3 + h.x3) + (-k + k) +
                (bigSigma0 y2 + -bigSigma0 y1 + (-bigSigma1 0x7fffffff#32 + bigSigma1 0xffffffff#32) +
                  (majority y2 0#32 x + -majority y1 0#32 x) +
                  (-choose 0x7fffffff#32 (0#32 + (h.x1 + (-bigSigma0 h.x2 + -majority h.x2 h.x3 y2)))
                      (x + (h.x2 + (-bigSigma0 h.x3 + -majority h.x3 y2 0#32))) +
                    choose 0xffffffff#32 (0#32 + (h.x1 + (-bigSigma0 h.x2 + -majority h.x2 h.x3 y1)))
                      (x + (h.x2 + (-bigSigma0 h.x3 + -majority h.x3 y1 0#32))))) := by ac_rfl
            _ = _ := by
                rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg,
                  BitVec.add_left_neg, BitVec.add_left_neg, BitVec.add_left_neg,
                  BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add,
                  BitVec.zero_add, BitVec.zero_add]
        rw [hsub_eq]
        have hm0 : lowEq 31 (majority y2 0#32 x - majority y1 0#32 x) 0#32 := by
          have := lowEq_sub' hmaj_l31 (lowEq_refl 31 (majority y1 0#32 x)); rwa [BitVec.sub_self] at this
        have hc0 : lowEq 31
            (choose 0x7fffffff#32 (0#32 + (h.x1 - temp2 h.x2 h.x3 y2)) (x + (h.x2 - temp2 h.x3 y2 0#32)) -
             choose 0xffffffff#32 (0#32 + (h.x1 - temp2 h.x2 h.x3 y1)) (x + (h.x2 - temp2 h.x3 y1 0#32))) 0#32 := by
          have := lowEq_sub' hch_l31
            (lowEq_refl 31 (choose 0xffffffff#32 (0#32 + (h.x1 - temp2 h.x2 h.x3 y1)) (x + (h.x2 - temp2 h.x3 y1 0#32))))
          rwa [BitVec.sub_self] at this
        have hstep := lowEq_sub' (lowEq_add' (lowEq_refl 31 Δ) hm0) hc0
        simpa only [BitVec.add_zero, BitVec.sub_zero] using hstep
      have hadd := lowEq_add' (hw_y1_low31 x) hdiff
      have hcancel : impliedWord k { h with x6 := x, x4 := y1 } nxt +
          (impliedWord k { h with x6 := x, x4 := y2 } nxt -
           impliedWord k { h with x6 := x, x4 := y1 } nxt) =
          impliedWord k { h with x6 := x, x4 := y2 } nxt := by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      rwa [hcancel] at hadd
    refine ⟨x0, x1, y1, y2, ?_⟩
    have hc1x0 : C1 + x0 = 0#32 := BitVec.add_right_neg C1
    have hc1x1 : C1 + x1 = 0x00010000#32 := by
      simp only [x1, BitVec.sub_eq_add_neg]
      calc C1 + (0x00010000#32 + -C1) = (C1 + -C1) + 0x00010000#32 := by ac_rfl
        _ = 0x00010000#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hs1_11 := smallSigma1_lowEq12_of_lowEq31_n (hw_y2_low31 x1)
    have hs1_10 := smallSigma1_lowEq12_of_lowEq31_n (hw_y1_low31 x1)
    have hs1_01 := smallSigma1_lowEq12_of_lowEq31_n (hw_y2_low31 x0)
    have hs1_00 := smallSigma1_lowEq12_of_lowEq31_n (hw_y1_low31 x0)
    rw [hc1x1] at hs1_11 hs1_10
    rw [hc1x0, BitVec.zero_add] at hs1_01
    rw [hc1x0] at hs1_00
    intro hzero
    have hlow12 : lowEq 12 (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
        (smallSigma1 Δ - smallSigma1 0#32)) 0#32 := by
      have hmd : lowEq 12
          (mixedDiff2 (fun x y => smallSigma1 (impliedWord k { h with x6 := x, x4 := y } nxt)) x0 x1 y1 y2)
          (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
            (smallSigma1 Δ - smallSigma1 0#32)) := by
        have hre : smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
            (smallSigma1 Δ - smallSigma1 0#32) =
            smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
              smallSigma1 Δ + smallSigma1 0#32 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
        rw [hre]; unfold mixedDiff2
        exact lowEq_add' (lowEq_sub' (lowEq_sub' hs1_11 hs1_10) hs1_01) hs1_00
      rw [hzero] at hmd
      exact lowEq_symm_n hmd
    rcases bigSigma0_xor_msb_cases y1 with ⟨s9, s18, s29, hS0⟩
    have hcS1 : -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32) = 0x02100040#32 := by decide
    have hΔeq : Δ = 0x02100040#32 +
        (if s9 then -(0x00000200#32 : Word) else 0x00000200#32) +
        (if s18 then -(0x00040000#32 : Word) else 0x00040000#32) +
        (if s29 then -(0x20000000#32 : Word) else 0x20000000#32) := by
      simp only [Δ, y2, hS0, BitVec.sub_eq_add_neg] at *
      have h1 : -(bigSigma1 0x7fffffff#32 + -bigSigma1 0xffffffff#32) = 0x02100040#32 := hcS1
      rw [h1]; ac_rfl
    rw [hΔeq] at hlow12
    exact s1_8deltas_low12_ne s9 s18 s29 hlow12

end UniversalEngines

/-! ## Section 2: Idea 3A — 42-Edge Universal Coupling Graph `G_21` on `Unfrozen21`,
Non-Contiguous Uniqueness of `Step21FullSeparable`, & Complete 3-Way / 4-Way Wagner Closure -/

section GraphG21

/-- Update a single interior word `a_{p+1}` (`p : Fin 13`) of `Unfrozen21`. -/
def setVar1 (u : Unfrozen21) (p : Fin 13) (x : Word) : Unfrozen21 :=
  match p.val with
  | 0 => { u with a1 := x } | 1 => { u with a2 := x } | 2 => { u with a3 := x }
  | 3 => { u with a4 := x } | 4 => { u with a5 := x } | 5 => { u with a6 := x }
  | 6 => { u with a7 := x } | 7 => { u with a8 := x } | 8 => { u with a9 := x }
  | 9 => { u with a10 := x } | 10 => { u with a11 := x } | 11 => { u with a12 := x }
  | _ => { u with a13 := x }

/-- Update two interior words `(a_{p+1}, a_{q+1})` (`p, q : Fin 13`) of `Unfrozen21`. -/
def setVar2 (u : Unfrozen21) (p q : Fin 13) (x y : Word) : Unfrozen21 :=
  setVar1 (setVar1 u p x) q y

/-- Exact 5-equation additive separability predicate on `Unfrozen21` for pair `(p, q)`:
all 5 Round-21 schedule residuals `E16..E20` have identically zero `mixedDiff2`. -/
def AddSep5 (u : Unfrozen21) (p q : Fin 13) : Prop :=
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 16) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 17) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 18) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 19) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 20) x0 x1 y0 y1 = 0#32)

private theorem addSep5_symm {u : Unfrozen21} {p q : Fin 13}
    (hcomm : ∀ x y, setVar2 u p q x y = setVar2 u q p y x) (h : AddSep5 u p q) :
    AddSep5 u q p := by
  have swap (F : Word → Word → Word) (x0 x1 y0 y1 : Word) :
      mixedDiff2 (fun y x => F x y) y0 y1 x0 x1 = mixedDiff2 F x0 x1 y0 y1 := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x0 x1 y0 y1; have h1 := h.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 16) =
      (fun y x => (setVar2 u q p y x).localRes 16) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 17) =
      (fun y x => (setVar2 u q p y x).localRes 17) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 18) =
      (fun y x => (setVar2 u q p y x).localRes 18) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.2.1 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 19) =
      (fun y x => (setVar2 u q p y x).localRes 19) from funext fun _ => funext fun _ => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1; have h1 := h.2.2.2.2 y0 y1 x0 x1
    rwa [← swap, show (fun y x => (setVar2 u p q x y).localRes 20) =
      (fun y x => (setVar2 u q p y x).localRes 20) from funext fun _ => funext fun _ => by rw [hcomm]] at h1

private theorem exists_ne_of_not_isConst {f : Word → Word} (h : ¬ IsConst f) :
    ∃ x0 x1 : Word, f x1 ≠ f x0 := by
  apply Classical.byContradiction; intro hall
  apply h; intro x y
  have hx : f x = f 0#32 := Classical.byContradiction fun hne => hall ⟨0#32, x, hne⟩
  have hy : f y = f 0#32 := Classical.byContradiction fun hne => hall ⟨0#32, y, hne⟩
  exact hx.trans hy.symm

private theorem mixedDiff2_s0_lin_add {g : Word → Word} (hg : ¬ IsConst g) :
    ∃ x0 x1 y0 y1 : Word, mixedDiff2 (fun x y => smallSigma0 (y + g x)) x0 x1 y0 y1 ≠ 0#32 := by
  rcases exists_ne_of_not_isConst hg with ⟨x0, x1, hne⟩
  rcases smallSigma0_add_shift_ne_zero (g x0) (g x1) hne with ⟨y0, y1, h⟩
  exact ⟨x0, x1, y0, y1, h⟩

private theorem mixedDiff2_s1_lin_sub {g : Word → Word} (hg : ¬ IsConst g) :
    ∃ x0 x1 y0 y1 : Word, mixedDiff2 (fun x y => smallSigma1 (g y - x)) x0 x1 y0 y1 ≠ 0#32 := by
  rcases exists_ne_of_not_isConst hg with ⟨y0, y1, hne⟩
  have hδ : g y1 - g y0 ≠ 0#32 := fun h0 => hne (by
    have := BitVec.sub_eq_iff_eq_add.mp h0; rwa [BitVec.zero_add] at this)
  rcases smallSigma1_shift_mixedDiff2_ne_zero (g y1 - g y0) hδ with ⟨u0, u1, hne'⟩
  refine ⟨g y0 - u0, g y0 - u1, y0, y1, ?_⟩
  have h1 : ∀ u : Word, g y1 - (g y0 - u) = u + (g y1 - g y0) ∧ g y0 - (g y0 - u) = u := fun u => by
    constructor
    · simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    · simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc g y0 + (-g y0 + u) = (g y0 + -g y0) + u := by ac_rfl
        _ = u := by rw [BitVec.add_right_neg, BitVec.zero_add]
  simp only [mixedDiff2, (h1 u1).1, (h1 u1).2, (h1 u0).1, (h1 u0).2]
  exact hne'

/-! ### 2A: All 10 Low-Side Universal Edges (`s0(W[1..5])` in `E16..E20`) -/

private theorem coupled_r21_a1_a2 (u : Unfrozen21) : ¬ AddSep5 u ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro hsep
  have hnc := d0_nonConst (u.coeff 1) (u.historyAt 1) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).localRes 16) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX0 (u.coeff 1) (u.historyAt 1) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).localRes 16) =
        fun x y => u.w 16 - (smallSigma1 (u.w 14) + ((setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ 0#32 0#32).w 9 - y) +
          smallSigma0 (y + sliceX0 (u.coeff 1) (u.historyAt 1) 0#32 x) +
          (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x 0#32).w 0) := by
      funext x y; unfold Unfrozen21.localRes
      have hw16 : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).w 16 = u.w 16 := rfl
      have hw14 : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).w 14 = u.w 14 := rfl
      have hw0 : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).w 0 = (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x 0#32).w 0 := rfl
      have hw9 : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).w 9 =
          (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ 0#32 0#32).w 9 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).historyAt 9 =
            { (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ 0#32 0#32).historyAt 9 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw1 : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).w 1 =
          y + sliceX0 (u.coeff 1) (u.historyAt 1) 0#32 x := by
        unfold Unfrozen21.w sliceX0
        have hh : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).historyAt 1 = { u.historyAt 1 with x0 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw16, hw14, hw0, hw9, hw1]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a1_a3 (u : Unfrozen21) : ¬ AddSep5 u ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  intro hsep
  have hnc := d1_nonConst (u.coeff 2) (u.historyAt 2) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).localRes 17) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX1 (u.coeff 2) (u.historyAt 2) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).localRes 17) =
        fun x y => u.w 17 - (smallSigma1 (u.w 15) + ((setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ 0#32 0#32).w 10 - y) +
          smallSigma0 (y + sliceX1 (u.coeff 2) (u.historyAt 2) 0#32 x) +
          (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1) := by
      funext x y; unfold Unfrozen21.localRes
      have hw17 : (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).w 17 = u.w 17 := rfl
      have hw15 : (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).w 15 = u.w 15 := rfl
      have hw1 : (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).w 1 = (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1 := rfl
      have hw10 : (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).w 10 =
          (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ 0#32 0#32).w 10 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).historyAt 10 =
            { (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ 0#32 0#32).historyAt 10 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw2 : (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).w 2 =
          y + sliceX1 (u.coeff 2) (u.historyAt 2) 0#32 x := by
        unfold Unfrozen21.w sliceX1
        have hh : (setVar2 u ⟨0, by decide⟩ ⟨2, by decide⟩ x y).historyAt 2 = { u.historyAt 2 with x1 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw17, hw15, hw1, hw10, hw2]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a2_a3 (u : Unfrozen21) : ¬ AddSep5 u ⟨1, by decide⟩ ⟨2, by decide⟩ := by
  intro hsep
  have hnc := d0_nonConst (u.coeff 2) (u.historyAt 2) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).localRes 17) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX0 (u.coeff 2) (u.historyAt 2) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).localRes 17) =
        fun x y => u.w 17 - (smallSigma1 (u.w 15) + ((setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ 0#32 0#32).w 10 - y) +
          smallSigma0 (y + sliceX0 (u.coeff 2) (u.historyAt 2) 0#32 x) +
          (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1) := by
      funext x y; unfold Unfrozen21.localRes
      have hw17 : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).w 17 = u.w 17 := rfl
      have hw15 : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).w 15 = u.w 15 := rfl
      have hw1 : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).w 1 = (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1 := rfl
      have hw10 : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).w 10 =
          (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ 0#32 0#32).w 10 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).historyAt 10 =
            { (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ 0#32 0#32).historyAt 10 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw2 : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).w 2 =
          y + sliceX0 (u.coeff 2) (u.historyAt 2) 0#32 x := by
        unfold Unfrozen21.w sliceX0
        have hh : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).historyAt 2 = { u.historyAt 2 with x0 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw17, hw15, hw1, hw10, hw2]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a2_a4 (u : Unfrozen21) : ¬ AddSep5 u ⟨1, by decide⟩ ⟨3, by decide⟩ := by
  intro hsep
  have hnc := d1_nonConst (u.coeff 3) (u.historyAt 3) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).localRes 18) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX1 (u.coeff 3) (u.historyAt 3) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).localRes 18) =
        fun x y => u.w 18 - (smallSigma1 (u.w 16) + ((setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ 0#32 0#32).w 11 - y) +
          smallSigma0 (y + sliceX1 (u.coeff 3) (u.historyAt 3) 0#32 x) +
          (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2) := by
      funext x y; unfold Unfrozen21.localRes
      have hw18 : (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).w 18 = u.w 18 := rfl
      have hw16 : (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).w 16 = u.w 16 := rfl
      have hw2 : (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).w 2 = (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2 := rfl
      have hw11 : (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).w 11 =
          (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ 0#32 0#32).w 11 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).historyAt 11 =
            { (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ 0#32 0#32).historyAt 11 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw3 : (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).w 3 =
          y + sliceX1 (u.coeff 3) (u.historyAt 3) 0#32 x := by
        unfold Unfrozen21.w sliceX1
        have hh : (setVar2 u ⟨1, by decide⟩ ⟨3, by decide⟩ x y).historyAt 3 = { u.historyAt 3 with x1 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw18, hw16, hw2, hw11, hw3]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a3_a4 (u : Unfrozen21) : ¬ AddSep5 u ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  intro hsep
  have hnc := d0_nonConst (u.coeff 3) (u.historyAt 3) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).localRes 18) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX0 (u.coeff 3) (u.historyAt 3) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).localRes 18) =
        fun x y => u.w 18 - (smallSigma1 (u.w 16) + ((setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ 0#32 0#32).w 11 - y) +
          smallSigma0 (y + sliceX0 (u.coeff 3) (u.historyAt 3) 0#32 x) +
          (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2) := by
      funext x y; unfold Unfrozen21.localRes
      have hw18 : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).w 18 = u.w 18 := rfl
      have hw16 : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).w 16 = u.w 16 := rfl
      have hw2 : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).w 2 = (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2 := rfl
      have hw11 : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).w 11 =
          (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ 0#32 0#32).w 11 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).historyAt 11 =
            { (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ 0#32 0#32).historyAt 11 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw3 : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).w 3 =
          y + sliceX0 (u.coeff 3) (u.historyAt 3) 0#32 x := by
        unfold Unfrozen21.w sliceX0
        have hh : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).historyAt 3 = { u.historyAt 3 with x0 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw18, hw16, hw2, hw11, hw3]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a3_a5 (u : Unfrozen21) : ¬ AddSep5 u ⟨2, by decide⟩ ⟨4, by decide⟩ := by
  intro hsep
  have hnc := d1_nonConst (u.coeff 4) (u.historyAt 4) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).localRes 19) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX1 (u.coeff 4) (u.historyAt 4) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).localRes 19) =
        fun x y => u.w 19 - (smallSigma1 (u.w 17) + ((setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ 0#32 0#32).w 12 - y) +
          smallSigma0 (y + sliceX1 (u.coeff 4) (u.historyAt 4) 0#32 x) +
          (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) := by
      funext x y; unfold Unfrozen21.localRes
      have hw19 : (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).w 19 = u.w 19 := rfl
      have hw17 : (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).w 17 = u.w 17 := rfl
      have hw3 : (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).w 3 = (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3 := rfl
      have hw12 : (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).w 12 =
          (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ 0#32 0#32).w 12 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).historyAt 12 =
            { (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ 0#32 0#32).historyAt 12 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw4 : (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).w 4 =
          y + sliceX1 (u.coeff 4) (u.historyAt 4) 0#32 x := by
        unfold Unfrozen21.w sliceX1
        have hh : (setVar2 u ⟨2, by decide⟩ ⟨4, by decide⟩ x y).historyAt 4 = { u.historyAt 4 with x1 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw19, hw17, hw3, hw12, hw4]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a4_a5 (u : Unfrozen21) : ¬ AddSep5 u ⟨3, by decide⟩ ⟨4, by decide⟩ := by
  intro hsep
  have hnc := d0_nonConst (u.coeff 4) (u.historyAt 4) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).localRes 19) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX0 (u.coeff 4) (u.historyAt 4) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).localRes 19) =
        fun x y => u.w 19 - (smallSigma1 (u.w 17) + ((setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ 0#32 0#32).w 12 - y) +
          smallSigma0 (y + sliceX0 (u.coeff 4) (u.historyAt 4) 0#32 x) +
          (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) := by
      funext x y; unfold Unfrozen21.localRes
      have hw19 : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).w 19 = u.w 19 := rfl
      have hw17 : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).w 17 = u.w 17 := rfl
      have hw3 : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).w 3 = (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3 := rfl
      have hw12 : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).w 12 =
          (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ 0#32 0#32).w 12 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).historyAt 12 =
            { (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ 0#32 0#32).historyAt 12 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw4 : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).w 4 =
          y + sliceX0 (u.coeff 4) (u.historyAt 4) 0#32 x := by
        unfold Unfrozen21.w sliceX0
        have hh : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).historyAt 4 = { u.historyAt 4 with x0 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw19, hw17, hw3, hw12, hw4]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a1_a6 (u : Unfrozen21) : ¬ AddSep5 u ⟨0, by decide⟩ ⟨5, by decide⟩ := by
  intro hsep
  have hnc := d4_nonConst (u.coeff 5) (u.historyAt 5) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.2.2 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).localRes 20) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX4 (u.coeff 5) (u.historyAt 5) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).localRes 20) =
        fun x y => u.w 20 - (smallSigma1 (u.w 18) + ((setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).w 13 - y) +
          smallSigma0 (y + sliceX4 (u.coeff 5) (u.historyAt 5) 0#32 x) +
          (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4) := by
      funext x y; unfold Unfrozen21.localRes
      have hw20 : (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).w 20 = u.w 20 := rfl
      have hw18 : (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).w 18 = u.w 18 := rfl
      have hw4 : (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).w 4 = (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4 := rfl
      have hw13 : (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).w 13 =
          (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).w 13 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).historyAt 13 =
            { (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).historyAt 13 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw5 : (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).w 5 =
          y + sliceX4 (u.coeff 5) (u.historyAt 5) 0#32 x := by
        unfold Unfrozen21.w sliceX4
        have hh : (setVar2 u ⟨0, by decide⟩ ⟨5, by decide⟩ x y).historyAt 5 = { u.historyAt 5 with x4 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw20, hw18, hw4, hw13, hw5]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a4_a6 (u : Unfrozen21) : ¬ AddSep5 u ⟨3, by decide⟩ ⟨5, by decide⟩ := by
  intro hsep
  have hnc := d1_nonConst (u.coeff 5) (u.historyAt 5) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.2.2 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).localRes 20) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX1 (u.coeff 5) (u.historyAt 5) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).localRes 20) =
        fun x y => u.w 20 - (smallSigma1 (u.w 18) + ((setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).w 13 - y) +
          smallSigma0 (y + sliceX1 (u.coeff 5) (u.historyAt 5) 0#32 x) +
          (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4) := by
      funext x y; unfold Unfrozen21.localRes
      have hw20 : (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).w 20 = u.w 20 := rfl
      have hw18 : (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).w 18 = u.w 18 := rfl
      have hw4 : (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).w 4 = (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4 := rfl
      have hw13 : (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).w 13 =
          (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).w 13 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).historyAt 13 =
            { (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).historyAt 13 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw5 : (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).w 5 =
          y + sliceX1 (u.coeff 5) (u.historyAt 5) 0#32 x := by
        unfold Unfrozen21.w sliceX1
        have hh : (setVar2 u ⟨3, by decide⟩ ⟨5, by decide⟩ x y).historyAt 5 = { u.historyAt 5 with x1 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw20, hw18, hw4, hw13, hw5]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a5_a6 (u : Unfrozen21) : ¬ AddSep5 u ⟨4, by decide⟩ ⟨5, by decide⟩ := by
  intro hsep
  have hnc := d0_nonConst (u.coeff 5) (u.historyAt 5) 0#32
  rcases mixedDiff2_s0_lin_add hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.2.2 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).localRes 20) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + sliceX0 (u.coeff 5) (u.historyAt 5) 0#32 x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).localRes 20) =
        fun x y => u.w 20 - (smallSigma1 (u.w 18) + ((setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).w 13 - y) +
          smallSigma0 (y + sliceX0 (u.coeff 5) (u.historyAt 5) 0#32 x) +
          (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4) := by
      funext x y; unfold Unfrozen21.localRes
      have hw20 : (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).w 20 = u.w 20 := rfl
      have hw18 : (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).w 18 = u.w 18 := rfl
      have hw4 : (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).w 4 = (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x 0#32).w 4 := rfl
      have hw13 : (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).w 13 =
          (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).w 13 - y := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).historyAt 13 =
            { (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ 0#32 0#32).historyAt 13 with x7 := y } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ y
      have hw5 : (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).w 5 =
          y + sliceX0 (u.coeff 5) (u.historyAt 5) 0#32 x := by
        unfold Unfrozen21.w sliceX0
        have hh : (setVar2 u ⟨4, by decide⟩ ⟨5, by decide⟩ x y).historyAt 5 = { u.historyAt 5 with x0 := x } := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw20, hw18, hw4, hw13, hw5]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

/-! ### 2B: All 5 High-Side Universal Edges (`s1(W[14..17])` in `E16..E19`) + Conditional `(a11, a13)` -/

private theorem coupled_r21_a7_a10 (u : Unfrozen21) : ¬ AddSep5 u ⟨6, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep
  have hnc := d4_nonConst (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6
  rcases mixedDiff2_s1_lin_sub hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).localRes 16) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (sliceX4 (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6 y - x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).localRes 16) =
        fun x y => (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 16 -
          (smallSigma1 (sliceX4 (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6 y - x) +
           (y + (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x 0#32).w 9) +
           smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; unfold Unfrozen21.localRes
      have hw16 : (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).w 16 = (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 16 := rfl
      have hw1 : (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).w 1 = u.w 1 := rfl
      have hw0 : (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).w 0 = u.w 0 := rfl
      have hw14 : (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).w 14 =
          sliceX4 (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6 y - x := by
        unfold Unfrozen21.w sliceX4
        have hh : (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).historyAt 14 =
            { { (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ 0#32 0#32).historyAt 14 with x4 := y } with x7 := x } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ x
      have hw9 : (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).w 9 =
          y + (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x 0#32).w 9 := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x y).historyAt 9 =
            (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x 0#32).historyAt 9 := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw16, hw1, hw0, hw14, hw9]
    rw [hfun]
    have hC : mixedDiff2 (fun x y => y + (setVar2 u ⟨6, by decide⟩ ⟨9, by decide⟩ x 0#32).w 9) x0 x1 y0 y1 = 0#32 := by
      rw [mixedDiff2_add_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.add_zero]
    exact mixedDiff2_five_only_B (mixedDiff2_right_only_n ..) hC (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a7_a13 (u : Unfrozen21) : ¬ AddSep5 u ⟨6, by decide⟩ ⟨12, by decide⟩ := by
  intro hsep
  have hnc := d1_nonConst (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6
  rcases mixedDiff2_s1_lin_sub hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).localRes 16) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (sliceX1 (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6 y - x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).localRes 16) =
        fun x y => (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 16 -
          (smallSigma1 (sliceX1 (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6 y - x) +
           (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x 0#32).w 9 +
           smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; unfold Unfrozen21.localRes
      have hw16 : (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).w 16 = (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 16 := rfl
      have hw9 : (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).w 9 = (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x 0#32).w 9 := rfl
      have hw1 : (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).w 1 = u.w 1 := rfl
      have hw0 : (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).w 0 = u.w 0 := rfl
      have hw14 : (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).w 14 =
          sliceX1 (u.coeff 14) ((setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 14) (historyOf u.target).x6 y - x := by
        unfold Unfrozen21.w sliceX1
        have hh : (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ x y).historyAt 14 =
            { { (setVar2 u ⟨6, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 14 with x1 := y } with x7 := x } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ x
      rw [hw16, hw9, hw1, hw0, hw14]
    rw [hfun]
    exact mixedDiff2_five_only_B (mixedDiff2_right_only_n ..) (mixedDiff2_left_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a8_a11 (u : Unfrozen21) : ¬ AddSep5 u ⟨7, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep
  have hnc := d4_nonConst (u.coeff 15) ((setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 0#32).historyAt 15) (historyOf u.target).x5
  rcases mixedDiff2_s1_lin_sub hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).localRes 17) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (sliceX4 (u.coeff 15) ((setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 0#32).historyAt 15) (historyOf u.target).x5 y - x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).localRes 17) =
        fun x y => (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 17 -
          (smallSigma1 (sliceX4 (u.coeff 15) ((setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 0#32).historyAt 15) (historyOf u.target).x5 y - x) +
           (y + (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x 0#32).w 10) +
           smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; unfold Unfrozen21.localRes
      have hw17 : (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).w 17 = (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 17 := rfl
      have hw2 : (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).w 2 = u.w 2 := rfl
      have hw1 : (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).w 1 = u.w 1 := rfl
      have hw15 : (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).w 15 =
          sliceX4 (u.coeff 15) ((setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 0#32).historyAt 15) (historyOf u.target).x5 y - x := by
        unfold Unfrozen21.w sliceX4
        have hh : (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).historyAt 15 =
            { { (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ 0#32 0#32).historyAt 15 with x4 := y } with x7 := x } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ x
      have hw10 : (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).w 10 =
          y + (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x 0#32).w 10 := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x y).historyAt 10 =
            (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x 0#32).historyAt 10 := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw17, hw2, hw1, hw15, hw10]
    rw [hfun]
    have hC : mixedDiff2 (fun x y => y + (setVar2 u ⟨7, by decide⟩ ⟨10, by decide⟩ x 0#32).w 10) x0 x1 y0 y1 = 0#32 := by
      rw [mixedDiff2_add_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.add_zero]
    exact mixedDiff2_five_only_B (mixedDiff2_right_only_n ..) hC (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a9_a12 (u : Unfrozen21) : ¬ AddSep5 u ⟨8, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep
  have hnc := d4_nonConst (u.coeff 16) ((setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 0#32).historyAt 16) (historyOf u.target).x4
  rcases mixedDiff2_s1_lin_sub hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).localRes 18) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (sliceX4 (u.coeff 16) ((setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 0#32).historyAt 16) (historyOf u.target).x4 y - x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).localRes 18) =
        fun x y => (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 18 -
          (smallSigma1 (sliceX4 (u.coeff 16) ((setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 0#32).historyAt 16) (historyOf u.target).x4 y - x) +
           (y + (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x 0#32).w 11) +
           smallSigma0 (u.w 3) + u.w 2) := by
      funext x y; unfold Unfrozen21.localRes
      have hw18 : (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).w 18 = (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 18 := rfl
      have hw3 : (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).w 3 = u.w 3 := rfl
      have hw2 : (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).w 2 = u.w 2 := rfl
      have hw16 : (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).w 16 =
          sliceX4 (u.coeff 16) ((setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 0#32).historyAt 16) (historyOf u.target).x4 y - x := by
        unfold Unfrozen21.w sliceX4
        have hh : (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).historyAt 16 =
            { { (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ 0#32 0#32).historyAt 16 with x4 := y } with x7 := x } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ x
      have hw11 : (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).w 11 =
          y + (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x 0#32).w 11 := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x y).historyAt 11 =
            (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x 0#32).historyAt 11 := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw18, hw3, hw2, hw16, hw11]
    rw [hfun]
    have hC : mixedDiff2 (fun x y => y + (setVar2 u ⟨8, by decide⟩ ⟨11, by decide⟩ x 0#32).w 11) x0 x1 y0 y1 = 0#32 := by
      rw [mixedDiff2_add_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.add_zero]
    exact mixedDiff2_five_only_B (mixedDiff2_right_only_n ..) hC (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a10_a13 (u : Unfrozen21) : ¬ AddSep5 u ⟨9, by decide⟩ ⟨12, by decide⟩ := by
  intro hsep
  have hnc := d4_nonConst (u.coeff 17) ((setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 17) (historyOf u.target).x3
  rcases mixedDiff2_s1_lin_sub hnc with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).localRes 19) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (sliceX4 (u.coeff 17) ((setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 17) (historyOf u.target).x3 y - x)) x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).localRes 19) =
        fun x y => (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 19 -
          (smallSigma1 (sliceX4 (u.coeff 17) ((setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 17) (historyOf u.target).x3 y - x) +
           (y + (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x 0#32).w 12) +
           smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; unfold Unfrozen21.localRes
      have hw19 : (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).w 19 = (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 19 := rfl
      have hw4 : (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).w 4 = u.w 4 := rfl
      have hw3 : (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).w 3 = u.w 3 := rfl
      have hw17 : (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).w 17 =
          sliceX4 (u.coeff 17) ((setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 17) (historyOf u.target).x3 y - x := by
        unfold Unfrozen21.w sliceX4
        have hh : (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).historyAt 17 =
            { { (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ 0#32 0#32).historyAt 17 with x4 := y } with x7 := x } := rfl
        rw [hh]; exact impliedWord_oldest_n _ _ _ x
      have hw12 : (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).w 12 =
          y + (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x 0#32).w 12 := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x y).historyAt 12 =
            (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x 0#32).historyAt 12 := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw19, hw4, hw3, hw17, hw12]
    rw [hfun]
    have hC : mixedDiff2 (fun x y => y + (setVar2 u ⟨9, by decide⟩ ⟨12, by decide⟩ x 0#32).w 12) x0 x1 y0 y1 = 0#32 := by
      rw [mixedDiff2_add_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.add_zero]
    exact mixedDiff2_five_only_B (mixedDiff2_right_only_n ..) hC (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

/-- **Conditional Edge `(a11, a13)` at `a12 = 0#32`**: whenever `u.a12 = 0#32`, `(a11, a13)` is
universally coupled in `E19` (`s1(W[17])`) across ALL `2^256` IVs & targets. -/
theorem coupled_r21_a11_a13_of_a12_zero (u : Unfrozen21) (ha12 : u.a12 = 0#32) :
    ¬ AddSep5 u ⟨10, by decide⟩ ⟨12, by decide⟩ := by
  intro hsep
  let h17 := u.historyAt 17
  have hx5 : h17.x5 = 0#32 := ha12
  rcases s1_impliedWord_mixedDiff2_d6_d4_x5_zero_ne_zero (u.coeff 17) h17 (historyOf u.target).x3 hx5
    with ⟨x0, x1, y0, y1, hne⟩
  have h0 := hsep.2.2.2.1 x0 x1 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).localRes 19) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (impliedWord (u.coeff 17) { h17 with x6 := x, x4 := y } (historyOf u.target).x3))
        x0 x1 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).localRes 19) =
        fun x y => (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 19 -
          (smallSigma1 (impliedWord (u.coeff 17) { h17 with x6 := x, x4 := y } (historyOf u.target).x3) +
           (y + (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x 0#32).w 12) +
           smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; unfold Unfrozen21.localRes
      have hw19 : (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).w 19 = (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 19 := rfl
      have hw4 : (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).w 4 = u.w 4 := rfl
      have hw3 : (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).w 3 = u.w 3 := rfl
      have hw17 : (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).w 17 =
          impliedWord (u.coeff 17) { h17 with x6 := x, x4 := y } (historyOf u.target).x3 := rfl
      have hw12 : (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).w 12 =
          y + (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x 0#32).w 12 := by
        unfold Unfrozen21.w
        have hh : (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x y).historyAt 12 =
            (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x 0#32).historyAt 12 := rfl
        rw [hh]; exact impliedWord_next_add_n _ _ y
      rw [hw19, hw4, hw3, hw17, hw12]
    rw [hfun]
    have hC : mixedDiff2 (fun x y => y + (setVar2 u ⟨10, by decide⟩ ⟨12, by decide⟩ x 0#32).w 12) x0 x1 y0 y1 = 0#32 := by
      rw [mixedDiff2_add_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.add_zero]
    exact mixedDiff2_five_only_B (mixedDiff2_right_only_n ..) hC (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

/-! ### 2C: All Remaining 27 Middle-Word Universal Edges (`W[9..13]` in `E16..E20`) -/

private theorem coupled_r21_a3_a9 (u : Unfrozen21) : ¬ AddSep5 u ⟨2, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep; let h9 := u.historyAt 9
  let y0 := temp2 h9.x1 h9.x2 h9.x3 - h9.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x6 := x, x0 := y } u.a10) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) =
        fun x y => (setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16 -
          (smallSigma1 ((setVar2 u ⟨2, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14) +
           impliedWord (u.coeff 9) { h9 with x6 := x, x0 := y } u.a10 + smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 9) h9 u.a10) h0

private theorem coupled_r21_a4_a10 (u : Unfrozen21) : ¬ AddSep5 u ⟨3, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep; let h10 := u.historyAt 10
  let y0 := temp2 h10.x1 h10.x2 h10.x3 - h10.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x6 := x, x0 := y } u.a11) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) =
        fun x y => (setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17 -
          (smallSigma1 ((setVar2 u ⟨3, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15) +
           impliedWord (u.coeff 10) { h10 with x6 := x, x0 := y } u.a11 + smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 10) h10 u.a11) h0

private theorem coupled_r21_a5_a11 (u : Unfrozen21) : ¬ AddSep5 u ⟨4, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep; let h11 := u.historyAt 11
  let y0 := temp2 h11.x1 h11.x2 h11.x3 - h11.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x6 := x, x0 := y } u.a12) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) =
        fun x y => (setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18 -
          (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16) +
           impliedWord (u.coeff 11) { h11 with x6 := x, x0 := y } u.a12 + smallSigma0 (u.w 3) + u.w 2) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 11) h11 u.a12) h0

private theorem coupled_r21_a6_a12 (u : Unfrozen21) : ¬ AddSep5 u ⟨5, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep; let h12 := u.historyAt 12
  let y0 := temp2 h12.x1 h12.x2 h12.x3 - h12.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x6 := x, x0 := y } u.a13) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) =
        fun x y => (setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19 -
          (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17) +
           impliedWord (u.coeff 12) { h12 with x6 := x, x0 := y } u.a13 + smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d6_d0_ne_zero (u.coeff 12) h12 u.a13) h0

private theorem coupled_r21_a4_a9 (u : Unfrozen21) : ¬ AddSep5 u ⟨3, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep; let h9 := u.historyAt 9
  let y0 := temp2 h9.x1 h9.x2 h9.x3 - h9.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x5 := x, x0 := y } u.a10) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) =
        fun x y => (setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16 -
          (smallSigma1 ((setVar2 u ⟨3, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14) +
           impliedWord (u.coeff 9) { h9 with x5 := x, x0 := y } u.a10 + smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 9) h9 u.a10) h0

private theorem coupled_r21_a5_a10 (u : Unfrozen21) : ¬ AddSep5 u ⟨4, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep; let h10 := u.historyAt 10
  let y0 := temp2 h10.x1 h10.x2 h10.x3 - h10.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x5 := x, x0 := y } u.a11) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) =
        fun x y => (setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17 -
          (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15) +
           impliedWord (u.coeff 10) { h10 with x5 := x, x0 := y } u.a11 + smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 10) h10 u.a11) h0

private theorem coupled_r21_a6_a11 (u : Unfrozen21) : ¬ AddSep5 u ⟨5, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep; let h11 := u.historyAt 11
  let y0 := temp2 h11.x1 h11.x2 h11.x3 - h11.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x5 := x, x0 := y } u.a12) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) =
        fun x y => (setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18 -
          (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16) +
           impliedWord (u.coeff 11) { h11 with x5 := x, x0 := y } u.a12 + smallSigma0 (u.w 3) + u.w 2) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 11) h11 u.a12) h0

private theorem coupled_r21_a7_a12 (u : Unfrozen21) : ¬ AddSep5 u ⟨6, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep; let h12 := u.historyAt 12
  let y0 := temp2 h12.x1 h12.x2 h12.x3 - h12.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.2.1 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x5 := x, x0 := y } u.a13) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) =
        fun x y => (setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19 -
          (smallSigma1 ((setVar2 u ⟨6, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17) +
           impliedWord (u.coeff 12) { h12 with x5 := x, x0 := y } u.a13 + smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 12) h12 u.a13) h0

private theorem coupled_r21_a8_a13 (u : Unfrozen21) : ¬ AddSep5 u ⟨7, by decide⟩ ⟨12, by decide⟩ := by
  intro hsep; let h13 := u.historyAt 13
  let y0 := temp2 h13.x1 h13.x2 h13.x3 - h13.x4; let y1 := 0xffffffff#32 + y0
  have h0 := hsep.2.2.2.2 0#32 1#32 y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨12, by decide⟩ x y).localRes 20) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x5 := x, x0 := y } (historyOf u.target).x7) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨12, by decide⟩ x y).localRes 20) =
        fun x y => (setVar2 u ⟨7, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 20 -
          (smallSigma1 ((setVar2 u ⟨7, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 18) +
           impliedWord (u.coeff 13) { h13 with x5 := x, x0 := y } (historyOf u.target).x7 + smallSigma0 (u.w 5) + u.w 4) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d5_d0_ne_zero (u.coeff 13) h13 (historyOf u.target).x7) h0

private theorem coupled_r21_a5_a9 (u : Unfrozen21) : ¬ AddSep5 u ⟨4, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep; let h9 := u.historyAt 9
  let y0 := temp2 h9.x1 h9.x2 h9.x3; let y1 := y0 + msb
  have h0 := hsep.1 0#32 msb y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) 0#32 msb y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x4 := x, x0 := y } u.a10) 0#32 msb y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) =
        fun x y => (setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16 -
          (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14) +
           impliedWord (u.coeff 9) { h9 with x4 := x, x0 := y } u.a10 + smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 9) h9 u.a10) h0

private theorem coupled_r21_a6_a10 (u : Unfrozen21) : ¬ AddSep5 u ⟨5, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep; let h10 := u.historyAt 10
  let y0 := temp2 h10.x1 h10.x2 h10.x3; let y1 := y0 + msb
  have h0 := hsep.2.1 0#32 msb y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) 0#32 msb y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x4 := x, x0 := y } u.a11) 0#32 msb y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) =
        fun x y => (setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17 -
          (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15) +
           impliedWord (u.coeff 10) { h10 with x4 := x, x0 := y } u.a11 + smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 10) h10 u.a11) h0

private theorem coupled_r21_a7_a11 (u : Unfrozen21) : ¬ AddSep5 u ⟨6, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep; let h11 := u.historyAt 11
  let y0 := temp2 h11.x1 h11.x2 h11.x3; let y1 := y0 + msb
  have h0 := hsep.2.2.1 0#32 msb y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) 0#32 msb y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x4 := x, x0 := y } u.a12) 0#32 msb y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) =
        fun x y => (setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18 -
          (smallSigma1 ((setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16) +
           impliedWord (u.coeff 11) { h11 with x4 := x, x0 := y } u.a12 + smallSigma0 (u.w 3) + u.w 2) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 11) h11 u.a12) h0

private theorem coupled_r21_a8_a12 (u : Unfrozen21) : ¬ AddSep5 u ⟨7, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep; let h12 := u.historyAt 12
  let y0 := temp2 h12.x1 h12.x2 h12.x3; let y1 := y0 + msb
  have h0 := hsep.2.2.2.1 0#32 msb y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) 0#32 msb y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x4 := x, x0 := y } u.a13) 0#32 msb y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) =
        fun x y => (setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19 -
          (smallSigma1 ((setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17) +
           impliedWord (u.coeff 12) { h12 with x4 := x, x0 := y } u.a13 + smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 12) h12 u.a13) h0

private theorem coupled_r21_a9_a13 (u : Unfrozen21) : ¬ AddSep5 u ⟨8, by decide⟩ ⟨12, by decide⟩ := by
  intro hsep; let h13 := u.historyAt 13
  let y0 := temp2 h13.x1 h13.x2 h13.x3; let y1 := y0 + msb
  have h0 := hsep.2.2.2.2 0#32 msb y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨12, by decide⟩ x y).localRes 20) 0#32 msb y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x4 := x, x0 := y } (historyOf u.target).x7) 0#32 msb y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨12, by decide⟩ x y).localRes 20) =
        fun x y => (setVar2 u ⟨8, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 20 -
          (smallSigma1 ((setVar2 u ⟨8, by decide⟩ ⟨12, by decide⟩ 0#32 y).w 18) +
           impliedWord (u.coeff 13) { h13 with x4 := x, x0 := y } (historyOf u.target).x7 + smallSigma0 (u.w 5) + u.w 4) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 13) h13 (historyOf u.target).x7) h0

private theorem coupled_r21_a5_a8 (u : Unfrozen21) : ¬ AddSep5 u ⟨4, by decide⟩ ⟨7, by decide⟩ := by
  intro hsep; let h9 := u.historyAt 9
  let x0 := temp2 0#32 h9.x2 h9.x3 - h9.x0; let x1 := x0 ^^^ msb
  have h0 := hsep.1 x0 x1 0#32 1#32
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨7, by decide⟩ x y).localRes 16) x0 x1 0#32 1#32 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x4 := x, x1 := y } u.a10) x0 x1 0#32 1#32 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨7, by decide⟩ x y).localRes 16) =
        fun x y => u.w 16 - (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨7, by decide⟩ 0#32 y).w 14) +
          impliedWord (u.coeff 9) { h9 with x4 := x, x1 := y } u.a10 + smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d4_d1_ne_zero (u.coeff 9) h9 u.a10) h0

private theorem coupled_r21_a6_a9 (u : Unfrozen21) : ¬ AddSep5 u ⟨5, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep; let h10 := u.historyAt 10
  let x0 := temp2 0#32 h10.x2 h10.x3 - h10.x0; let x1 := x0 ^^^ msb
  have h0 := hsep.2.1 x0 x1 0#32 1#32
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨8, by decide⟩ x y).localRes 17) x0 x1 0#32 1#32 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x4 := x, x1 := y } u.a11) x0 x1 0#32 1#32 := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨8, by decide⟩ x y).localRes 17) =
        fun x y => u.w 17 - (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 15) +
          impliedWord (u.coeff 10) { h10 with x4 := x, x1 := y } u.a11 + smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n (impliedWord_mixedDiff2_d4_d1_ne_zero (u.coeff 10) h10 u.a11) h0

private theorem coupled_r21_a5_a7 (u : Unfrozen21) : ¬ AddSep5 u ⟨4, by decide⟩ ⟨6, by decide⟩ := by
  intro hsep; let h9 := u.historyAt 9
  rcases impliedWord_mixedDiff2_d4_d2_ne_zero (u.coeff 9) h9 u.a10 with ⟨x0, x1, hne⟩
  have h0 := hsep.1 x0 x1 0#32 1#32
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨6, by decide⟩ x y).localRes 16) x0 x1 0#32 1#32 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { h9 with x4 := x, x2 := y } u.a10) x0 x1 0#32 1#32 := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨6, by decide⟩ x y).localRes 16) =
        fun x y => u.w 16 - (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨6, by decide⟩ 0#32 y).w 14) +
          impliedWord (u.coeff 9) { h9 with x4 := x, x2 := y } u.a10 + smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a6_a8 (u : Unfrozen21) : ¬ AddSep5 u ⟨5, by decide⟩ ⟨7, by decide⟩ := by
  intro hsep; let h10 := u.historyAt 10
  rcases impliedWord_mixedDiff2_d4_d2_ne_zero (u.coeff 10) h10 u.a11 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.1 x0 x1 0#32 1#32
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨7, by decide⟩ x y).localRes 17) x0 x1 0#32 1#32 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x4 := x, x2 := y } u.a11) x0 x1 0#32 1#32 := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨7, by decide⟩ x y).localRes 17) =
        fun x y => u.w 17 - (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨7, by decide⟩ 0#32 y).w 15) +
          impliedWord (u.coeff 10) { h10 with x4 := x, x2 := y } u.a11 + smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a7_a9 (u : Unfrozen21) : ¬ AddSep5 u ⟨6, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep; let h11 := u.historyAt 11
  rcases impliedWord_mixedDiff2_d4_d2_ne_zero (u.coeff 11) h11 u.a12 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.1 x0 x1 0#32 1#32
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨8, by decide⟩ x y).localRes 18) x0 x1 0#32 1#32 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x4 := x, x2 := y } u.a12) x0 x1 0#32 1#32 := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨8, by decide⟩ x y).localRes 18) =
        fun x y => u.w 18 - (smallSigma1 ((setVar2 u ⟨6, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16) +
          impliedWord (u.coeff 11) { h11 with x4 := x, x2 := y } u.a12 + smallSigma0 (u.w 3) + u.w 2) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a8_a10 (u : Unfrozen21) : ¬ AddSep5 u ⟨7, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep; let h12 := u.historyAt 12
  rcases impliedWord_mixedDiff2_d4_d2_ne_zero (u.coeff 12) h12 u.a13 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.2.1 x0 x1 0#32 1#32
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨9, by decide⟩ x y).localRes 19) x0 x1 0#32 1#32 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x4 := x, x2 := y } u.a13) x0 x1 0#32 1#32 := by
    have hfun : (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨9, by decide⟩ x y).localRes 19) =
        fun x y => u.w 19 - (smallSigma1 ((setVar2 u ⟨7, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17) +
          impliedWord (u.coeff 12) { h12 with x4 := x, x2 := y } u.a13 + smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a9_a11 (u : Unfrozen21) : ¬ AddSep5 u ⟨8, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep; let h13 := u.historyAt 13
  rcases impliedWord_mixedDiff2_d4_d2_ne_zero (u.coeff 13) h13 (historyOf u.target).x7 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.2.2 x0 x1 0#32 1#32
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨10, by decide⟩ x y).localRes 20) x0 x1 0#32 1#32 =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x4 := x, x2 := y } (historyOf u.target).x7) x0 x1 0#32 1#32 := by
    have hfun : (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨10, by decide⟩ x y).localRes 20) =
        fun x y => u.w 20 - (smallSigma1 ((setVar2 u ⟨8, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18) +
          impliedWord (u.coeff 13) { h13 with x4 := x, x2 := y } (historyOf u.target).x7 + smallSigma0 (u.w 5) + u.w 4) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a6_a7 (u : Unfrozen21) : ¬ AddSep5 u ⟨5, by decide⟩ ⟨6, by decide⟩ := by
  intro hsep; let h10 := u.historyAt 10
  rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 10) h10 u.a11 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.1 x0 x1 0#32 msb
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨6, by decide⟩ x y).localRes 17) x0 x1 0#32 msb =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { h10 with x4 := x, x3 := y } u.a11) x0 x1 0#32 msb := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨6, by decide⟩ x y).localRes 17) =
        fun x y => u.w 17 - (smallSigma1 (u.w 15) +
          impliedWord (u.coeff 10) { h10 with x4 := x, x3 := y } u.a11 + smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a7_a8 (u : Unfrozen21) : ¬ AddSep5 u ⟨6, by decide⟩ ⟨7, by decide⟩ := by
  intro hsep; let h11 := u.historyAt 11
  rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 11) h11 u.a12 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.1 x0 x1 0#32 msb
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨7, by decide⟩ x y).localRes 18) x0 x1 0#32 msb =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { h11 with x4 := x, x3 := y } u.a12) x0 x1 0#32 msb := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨7, by decide⟩ x y).localRes 18) =
        fun x y => u.w 18 - (smallSigma1 (u.w 16) +
          impliedWord (u.coeff 11) { h11 with x4 := x, x3 := y } u.a12 + smallSigma0 (u.w 3) + u.w 2) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a8_a9 (u : Unfrozen21) : ¬ AddSep5 u ⟨7, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep; let h12 := u.historyAt 12
  rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 12) h12 u.a13 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.2.1 x0 x1 0#32 msb
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨8, by decide⟩ x y).localRes 19) x0 x1 0#32 msb =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { h12 with x4 := x, x3 := y } u.a13) x0 x1 0#32 msb := by
    have hfun : (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨8, by decide⟩ x y).localRes 19) =
        fun x y => u.w 19 - (smallSigma1 (u.w 17) +
          impliedWord (u.coeff 12) { h12 with x4 := x, x3 := y } u.a13 + smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a9_a10 (u : Unfrozen21) : ¬ AddSep5 u ⟨8, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep; let h13 := u.historyAt 13
  rcases impliedWord_mixedDiff2_d4_d3_ne_zero (u.coeff 13) h13 (historyOf u.target).x7 with ⟨x0, x1, hne⟩
  have h0 := hsep.2.2.2.2 x0 x1 0#32 msb
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨9, by decide⟩ x y).localRes 20) x0 x1 0#32 msb =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x4 := x, x3 := y } (historyOf u.target).x7) x0 x1 0#32 msb := by
    have hfun : (fun x y => (setVar2 u ⟨8, by decide⟩ ⟨9, by decide⟩ x y).localRes 20) =
        fun x y => u.w 20 - (smallSigma1 (u.w 18) +
          impliedWord (u.coeff 13) { h13 with x4 := x, x3 := y } (historyOf u.target).x7 + smallSigma0 (u.w 5) + u.w 4) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0; exact neg_ne_zero_n hne h0

private theorem coupled_r21_a10_a11 (u : Unfrozen21) : ¬ AddSep5 u ⟨9, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep; let h13 := u.historyAt 13
  have h0 := hsep.2.2.2.2 0#32 msb h13.x1 (~~~h13.x1)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨10, by decide⟩ x y).localRes 20) 0#32 msb h13.x1 (~~~h13.x1) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x3 := x, x2 := y } (historyOf u.target).x7) 0#32 msb h13.x1 (~~~h13.x1) := by
    have hfun : (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨10, by decide⟩ x y).localRes 20) =
        fun x y => u.w 20 - (smallSigma1 ((setVar2 u ⟨9, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18) +
          impliedWord (u.coeff 13) { h13 with x3 := x, x2 := y } (historyOf u.target).x7 + smallSigma0 (u.w 5) + u.w 4) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0
  exact neg_ne_zero_n (impliedWord_mixedDiff2_d3_d2_ne_zero (u.coeff 13) h13 (historyOf u.target).x7) h0

private theorem coupled_r21_a10_a12 (u : Unfrozen21) : ¬ AddSep5 u ⟨9, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep; let h13 := u.historyAt 13
  have h0 := hsep.2.2.2.2 0#32 msb h13.x2 (~~~h13.x2)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨11, by decide⟩ x y).localRes 20) 0#32 msb h13.x2 (~~~h13.x2) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 13) { h13 with x3 := x, x1 := y } (historyOf u.target).x7) 0#32 msb h13.x2 (~~~h13.x2) := by
    have hfun : (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨11, by decide⟩ x y).localRes 20) =
        fun x y => u.w 20 - (smallSigma1 ((setVar2 u ⟨9, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 18) +
          impliedWord (u.coeff 13) { h13 with x3 := x, x1 := y } (historyOf u.target).x7 + smallSigma0 (u.w 5) + u.w 4) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_const_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..)
  rw [hmd] at h0
  exact neg_ne_zero_n (impliedWord_mixedDiff2_d3_d1_ne_zero (u.coeff 13) h13 (historyOf u.target).x7) h0

/-! ### 2D: Certified 42-Edge Graph `adj42` & All 5 Non-Contiguous / Wagner Master Theorems -/

/-- Exact Boolean adjacency matrix of the 42 Lean-proved universal coupling edges on `Unfrozen21`. -/
def adj42 (p q : Fin 13) : Bool :=
  let a := Nat.min p.val q.val
  let b := Nat.max p.val q.val
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) || (a == 1 && b == 3) ||
  (a == 2 && b == 3) || (a == 2 && b == 4) || (a == 3 && b == 4) || (a == 0 && b == 5) ||
  (a == 3 && b == 5) || (a == 4 && b == 5) ||
  (a == 2 && b == 8) || (a == 3 && b == 9) || (a == 4 && b == 10) || (a == 5 && b == 11) || (a == 6 && b == 12) ||
  (a == 3 && b == 8) || (a == 4 && b == 9) || (a == 5 && b == 10) || (a == 6 && b == 11) || (a == 7 && b == 12) ||
  (a == 4 && b == 8) || (a == 5 && b == 9) || (a == 6 && b == 10) || (a == 7 && b == 11) || (a == 8 && b == 12) ||
  (a == 4 && b == 7) || (a == 5 && b == 8) || (a == 6 && b == 9) || (a == 7 && b == 10) || (a == 8 && b == 11) ||
  (a == 4 && b == 6) || (a == 5 && b == 7) || (a == 6 && b == 8) || (a == 7 && b == 9) || (a == 8 && b == 10) ||
  (a == 5 && b == 6) || (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 8 && b == 9) ||
  (a == 9 && b == 12) || (a == 9 && b == 10) || (a == 9 && b == 11)

/-- **Soundness of the 42-Edge Universal Coupling Graph `G_21`**:
Every edge of `adj42` is universally coupled (`¬ AddSep5 u p q`) across ALL `u : Unfrozen21`. -/
theorem adj42_sound (u : Unfrozen21) (p q : Fin 13) (h : adj42 p q = true) :
    ¬ AddSep5 u p q := by
  rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
  match pv, qv with
  | 0, 1 => exact coupled_r21_a1_a2 u
  | 1, 0 => exact fun hs => coupled_r21_a1_a2 u (addSep5_symm (fun _ _ => rfl) hs)
  | 0, 2 => exact coupled_r21_a1_a3 u
  | 2, 0 => exact fun hs => coupled_r21_a1_a3 u (addSep5_symm (fun _ _ => rfl) hs)
  | 1, 2 => exact coupled_r21_a2_a3 u
  | 2, 1 => exact fun hs => coupled_r21_a2_a3 u (addSep5_symm (fun _ _ => rfl) hs)
  | 1, 3 => exact coupled_r21_a2_a4 u
  | 3, 1 => exact fun hs => coupled_r21_a2_a4 u (addSep5_symm (fun _ _ => rfl) hs)
  | 2, 3 => exact coupled_r21_a3_a4 u
  | 3, 2 => exact fun hs => coupled_r21_a3_a4 u (addSep5_symm (fun _ _ => rfl) hs)
  | 2, 4 => exact coupled_r21_a3_a5 u
  | 4, 2 => exact fun hs => coupled_r21_a3_a5 u (addSep5_symm (fun _ _ => rfl) hs)
  | 3, 4 => exact coupled_r21_a4_a5 u
  | 4, 3 => exact fun hs => coupled_r21_a4_a5 u (addSep5_symm (fun _ _ => rfl) hs)
  | 0, 5 => exact coupled_r21_a1_a6 u
  | 5, 0 => exact fun hs => coupled_r21_a1_a6 u (addSep5_symm (fun _ _ => rfl) hs)
  | 3, 5 => exact coupled_r21_a4_a6 u
  | 5, 3 => exact fun hs => coupled_r21_a4_a6 u (addSep5_symm (fun _ _ => rfl) hs)
  | 4, 5 => exact coupled_r21_a5_a6 u
  | 5, 4 => exact fun hs => coupled_r21_a5_a6 u (addSep5_symm (fun _ _ => rfl) hs)
  | 2, 8 => exact coupled_r21_a3_a9 u
  | 8, 2 => exact fun hs => coupled_r21_a3_a9 u (addSep5_symm (fun _ _ => rfl) hs)
  | 3, 9 => exact coupled_r21_a4_a10 u
  | 9, 3 => exact fun hs => coupled_r21_a4_a10 u (addSep5_symm (fun _ _ => rfl) hs)
  | 4, 10 => exact coupled_r21_a5_a11 u
  | 10, 4 => exact fun hs => coupled_r21_a5_a11 u (addSep5_symm (fun _ _ => rfl) hs)
  | 5, 11 => exact coupled_r21_a6_a12 u
  | 11, 5 => exact fun hs => coupled_r21_a6_a12 u (addSep5_symm (fun _ _ => rfl) hs)
  | 6, 12 => exact coupled_r21_a7_a13 u
  | 12, 6 => exact fun hs => coupled_r21_a7_a13 u (addSep5_symm (fun _ _ => rfl) hs)
  | 3, 8 => exact coupled_r21_a4_a9 u
  | 8, 3 => exact fun hs => coupled_r21_a4_a9 u (addSep5_symm (fun _ _ => rfl) hs)
  | 4, 9 => exact coupled_r21_a5_a10 u
  | 9, 4 => exact fun hs => coupled_r21_a5_a10 u (addSep5_symm (fun _ _ => rfl) hs)
  | 5, 10 => exact coupled_r21_a6_a11 u
  | 10, 5 => exact fun hs => coupled_r21_a6_a11 u (addSep5_symm (fun _ _ => rfl) hs)
  | 6, 11 => exact coupled_r21_a7_a12 u
  | 11, 6 => exact fun hs => coupled_r21_a7_a12 u (addSep5_symm (fun _ _ => rfl) hs)
  | 7, 12 => exact coupled_r21_a8_a13 u
  | 12, 7 => exact fun hs => coupled_r21_a8_a13 u (addSep5_symm (fun _ _ => rfl) hs)
  | 4, 8 => exact coupled_r21_a5_a9 u
  | 8, 4 => exact fun hs => coupled_r21_a5_a9 u (addSep5_symm (fun _ _ => rfl) hs)
  | 5, 9 => exact coupled_r21_a6_a10 u
  | 9, 5 => exact fun hs => coupled_r21_a6_a10 u (addSep5_symm (fun _ _ => rfl) hs)
  | 6, 10 => exact coupled_r21_a7_a11 u
  | 10, 6 => exact fun hs => coupled_r21_a7_a11 u (addSep5_symm (fun _ _ => rfl) hs)
  | 7, 11 => exact coupled_r21_a8_a12 u
  | 11, 7 => exact fun hs => coupled_r21_a8_a12 u (addSep5_symm (fun _ _ => rfl) hs)
  | 8, 12 => exact coupled_r21_a9_a13 u
  | 12, 8 => exact fun hs => coupled_r21_a9_a13 u (addSep5_symm (fun _ _ => rfl) hs)
  | 4, 7 => exact coupled_r21_a5_a8 u
  | 7, 4 => exact fun hs => coupled_r21_a5_a8 u (addSep5_symm (fun _ _ => rfl) hs)
  | 5, 8 => exact coupled_r21_a6_a9 u
  | 8, 5 => exact fun hs => coupled_r21_a6_a9 u (addSep5_symm (fun _ _ => rfl) hs)
  | 6, 9 => exact coupled_r21_a7_a10 u
  | 9, 6 => exact fun hs => coupled_r21_a7_a10 u (addSep5_symm (fun _ _ => rfl) hs)
  | 7, 10 => exact coupled_r21_a8_a11 u
  | 10, 7 => exact fun hs => coupled_r21_a8_a11 u (addSep5_symm (fun _ _ => rfl) hs)
  | 8, 11 => exact coupled_r21_a9_a12 u
  | 11, 8 => exact fun hs => coupled_r21_a9_a12 u (addSep5_symm (fun _ _ => rfl) hs)
  | 4, 6 => exact coupled_r21_a5_a7 u
  | 6, 4 => exact fun hs => coupled_r21_a5_a7 u (addSep5_symm (fun _ _ => rfl) hs)
  | 5, 7 => exact coupled_r21_a6_a8 u
  | 7, 5 => exact fun hs => coupled_r21_a6_a8 u (addSep5_symm (fun _ _ => rfl) hs)
  | 6, 8 => exact coupled_r21_a7_a9 u
  | 8, 6 => exact fun hs => coupled_r21_a7_a9 u (addSep5_symm (fun _ _ => rfl) hs)
  | 7, 9 => exact coupled_r21_a8_a10 u
  | 9, 7 => exact fun hs => coupled_r21_a8_a10 u (addSep5_symm (fun _ _ => rfl) hs)
  | 8, 10 => exact coupled_r21_a9_a11 u
  | 10, 8 => exact fun hs => coupled_r21_a9_a11 u (addSep5_symm (fun _ _ => rfl) hs)
  | 5, 6 => exact coupled_r21_a6_a7 u
  | 6, 5 => exact fun hs => coupled_r21_a6_a7 u (addSep5_symm (fun _ _ => rfl) hs)
  | 6, 7 => exact coupled_r21_a7_a8 u
  | 7, 6 => exact fun hs => coupled_r21_a7_a8 u (addSep5_symm (fun _ _ => rfl) hs)
  | 7, 8 => exact coupled_r21_a8_a9 u
  | 8, 7 => exact fun hs => coupled_r21_a8_a9 u (addSep5_symm (fun _ _ => rfl) hs)
  | 8, 9 => exact coupled_r21_a9_a10 u
  | 9, 8 => exact fun hs => coupled_r21_a9_a10 u (addSep5_symm (fun _ _ => rfl) hs)
  | 9, 12 => exact coupled_r21_a10_a13 u
  | 12, 9 => exact fun hs => coupled_r21_a10_a13 u (addSep5_symm (fun _ _ => rfl) hs)
  | 9, 10 => exact coupled_r21_a10_a11 u
  | 10, 9 => exact fun hs => coupled_r21_a10_a11 u (addSep5_symm (fun _ _ => rfl) hs)
  | 9, 11 => exact coupled_r21_a10_a12 u
  | 11, 9 => exact fun hs => coupled_r21_a10_a12 u (addSep5_symm (fun _ _ => rfl) hs)
  | 0, 0 | 0, 3 | 0, 4 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 | 0, 11 | 0, 12
  | 1, 1 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 | 1, 11 | 1, 12
  | 2, 2 | 2, 5 | 2, 6 | 2, 7 | 2, 9 | 2, 10 | 2, 11 | 2, 12
  | 3, 0 | 3, 3 | 3, 6 | 3, 7 | 3, 10 | 3, 11 | 3, 12
  | 4, 0 | 4, 1 | 4, 4 | 4, 11 | 4, 12
  | 5, 1 | 5, 2 | 5, 5 | 5, 12
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 6
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 7
  | 8, 0 | 8, 1 | 8, 8
  | 9, 0 | 9, 1 | 9, 2 | 9, 9
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 10 | 10, 11 | 10, 12
  | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 10 | 11, 11 | 11, 12
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 10 | 12, 11 | 12, 12 =>
    simp [adj42] at h
  | _ + 13, _ => omega
  | _, _ + 13 => omega

/-! #### Fast Pruned Kernel-Decidable Coloring Checker for All 5 Master Theorems on `G_21` -/

private def vOrder : List (Fin 13) :=
  [⟨5, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩,
   ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩,
   ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]

private theorem vOrder_nodup : vOrder.Nodup := by decide
private theorem vOrder_length : vOrder.length = 13 := by decide

private def adjNat (a b : Nat) : Bool :=
  let lo := Nat.min a b
  let hi := Nat.max a b
  (lo == 0 && hi == 1) || (lo == 0 && hi == 2) || (lo == 1 && hi == 2) || (lo == 1 && hi == 3) ||
  (lo == 2 && hi == 3) || (lo == 2 && hi == 4) || (lo == 3 && hi == 4) || (lo == 0 && hi == 5) ||
  (lo == 3 && hi == 5) || (lo == 4 && hi == 5) ||
  (lo == 2 && hi == 8) || (lo == 3 && hi == 9) || (lo == 4 && hi == 10) || (lo == 5 && hi == 11) || (lo == 6 && hi == 12) ||
  (lo == 3 && hi == 8) || (lo == 4 && hi == 9) || (lo == 5 && hi == 10) || (lo == 6 && hi == 11) || (lo == 7 && hi == 12) ||
  (lo == 4 && hi == 8) || (lo == 5 && hi == 9) || (lo == 6 && hi == 10) || (lo == 7 && hi == 11) || (lo == 8 && hi == 12) ||
  (lo == 4 && hi == 7) || (lo == 5 && hi == 8) || (lo == 6 && hi == 9) || (lo == 7 && hi == 10) || (lo == 8 && hi == 11) ||
  (lo == 4 && hi == 6) || (lo == 5 && hi == 7) || (lo == 6 && hi == 8) || (lo == 7 && hi == 9) || (lo == 8 && hi == 10) ||
  (lo == 5 && hi == 6) || (lo == 6 && hi == 7) || (lo == 7 && hi == 8) || (lo == 8 && hi == 9) ||
  (lo == 9 && hi == 12) || (lo == 9 && hi == 10) || (lo == 9 && hi == 11)

private def isCompat (useCond : Bool) (v col : Nat) (asgn : List (Nat × Nat)) : Bool :=
  if col == 0 then true
  else
    asgn.all (fun p =>
      let u := p.1; let cu := p.2
      if cu == 0 then true
      else if adjNat v u then col == cu
      else true) &&
    (if useCond && v == 12 then
      match asgn.find? (fun p => p.1 == 11), asgn.find? (fun p => p.1 == 10) with
      | some (_, c11), some (_, c10) =>
        if c11 != 0 && c10 != 0 then col == c10 else true
      | _, _ => true
     else true)

private def check2DFS (maxPins minSide : Nat) (leafOk : List (Nat × Nat) → Bool) :
    List (Fin 13) → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | [], pins, c1, c2, asgn =>
    if pins ≤ maxPins && minSide ≤ c1 && minSide ≤ c2 then leafOk asgn else true
  | v :: rest, pins, c1, c2, asgn =>
    let rem := rest.length + 1
    if maxPins < pins || c1 + rem < minSide || c2 + rem < minSide then true
    else
      let b0 := check2DFS maxPins minSide leafOk rest (pins + 1) c1 c2 ((v.val, 0) :: asgn)
      let b1 := if isCompat false v.val 1 asgn then
          check2DFS maxPins minSide leafOk rest pins (c1 + 1) c2 ((v.val, 1) :: asgn)
        else true
      let b2 := if isCompat false v.val 2 asgn then
          check2DFS maxPins minSide leafOk rest pins c1 (c2 + 1) ((v.val, 2) :: asgn)
        else true
      b0 && b1 && b2

private def check3DFS (useCond : Bool) :
    List (Fin 13) → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | [], c1, c2, c3, _ => !(2 ≤ c1 && 2 ≤ c2 && 2 ≤ c3)
  | v :: rest, c1, c2, c3, asgn =>
    let rem := rest.length + 1
    let need := (2 - c1) + (2 - c2) + (2 - c3)
    if rem < need then true
    else
      let b0 := check3DFS useCond rest c1 c2 c3 ((v.val, 0) :: asgn)
      let b1 := if isCompat useCond v.val 1 asgn then
          check3DFS useCond rest (c1 + 1) c2 c3 ((v.val, 1) :: asgn)
        else true
      let b2 := if isCompat useCond v.val 2 asgn then
          check3DFS useCond rest c1 (c2 + 1) c3 ((v.val, 2) :: asgn)
        else true
      let b3 := if isCompat useCond v.val 3 asgn then
          check3DFS useCond rest c1 c2 (c3 + 1) ((v.val, 3) :: asgn)
        else true
      b0 && b1 && b2 && b3

private def leafIsStep21FullSep (asgn : List (Nat × Nat)) : Bool :=
  let get (k : Nat) : Nat := match asgn.find? (fun p => p.1 == k) with | some (_, c) => c | none => 0
  let pinsOk := get 4 == 0 && get 5 == 0 && get 8 == 0 && get 9 == 0
  let sideL1 := get 0 == 1 && get 1 == 1 && get 2 == 1 && get 3 == 1 &&
    get 6 != 1 && get 7 != 1 && get 10 != 1 && get 11 != 1 && get 12 != 1
  let sideL2 := get 0 == 2 && get 1 == 2 && get 2 == 2 && get 3 == 2 &&
    get 6 != 2 && get 7 != 2 && get 10 != 2 && get 11 != 2 && get 12 != 2
  pinsOk && (sideL1 || sideL2)

private theorem check2_3conn_true : check2DFS 2 1 (fun _ => false) vOrder 0 0 0 [] = true := by decide
private theorem check2_3pin_true : check2DFS 3 3 (fun _ => false) vOrder 0 0 0 [] = true := by decide
private theorem check2_unique128_true : check2DFS 5 4 leafIsStep21FullSep vOrder 0 0 0 [] = true := by decide
private theorem check3_min2_true : check3DFS true vOrder 0 0 0 [] = true := by decide

private theorem list_count_eq_finRange (P : Fin 13 → Bool) :
    vOrder.countP P = (List.finRange 13).countP P := by
  have hfr : List.finRange 13 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
     ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
     ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩] := by decide
  rw [hfr]; simp only [vOrder, List.countP_cons, List.countP_nil]; omega

private theorem check2DFS_sound (maxPins minSide : Nat) (leafOk : List (Nat × Nat) → Bool)
    (c : Fin 13 → Fin 3)
    (hvalid : ∀ p q : Fin 13, adj42 p q = true → (c p).val ≠ 0 → (c q).val ≠ 0 → c p = c q) :
    ∀ (vs : List (Fin 13)) (pins c1 c2 : Nat) (asgn : List (Nat × Nat)),
      (∀ p ∈ asgn, ∃ v : Fin 13, v.val = p.1 ∧ (c v).val = p.2) →
      check2DFS maxPins minSide leafOk vs pins c1 c2 asgn = true →
      pins + vs.countP (fun v => (c v).val == 0) ≤ maxPins →
      minSide ≤ c1 + vs.countP (fun v => (c v).val == 1) →
      minSide ≤ c2 + vs.countP (fun v => (c v).val == 2) →
      ∃ full : List (Nat × Nat),
        (∀ v ∈ vs, ∃ p ∈ full, p.1 = v.val ∧ p.2 = (c v).val) ∧
        (∀ p ∈ asgn, p ∈ full) ∧
        (∀ p ∈ full, ∃ v : Fin 13, v.val = p.1 ∧ (c v).val = p.2) ∧
        leafOk full = true := by
  intro vs
  induction vs with
  | nil =>
    intro pins c1 c2 asgn hasgn hchk hp h1 h2
    simp only [List.countP_nil, Nat.add_zero] at hp h1 h2
    simp only [check2DFS, hp, h1, h2, decide_true, Bool.and_self, ↓reduceIte] at hchk
    exact ⟨asgn, (fun _ hv => by cases hv), (fun _ hp => hp), hasgn, hchk⟩
  | cons v rest ih =>
    intro pins c1 c2 asgn hasgn hchk hp h1 h2
    have hc1_le : rest.countP (fun w => (c w).val == 1) ≤ rest.length := List.countP_le_length
    have hc2_le : rest.countP (fun w => (c w).val == 2) ≤ rest.length := List.countP_le_length
    have hnot_prune : ¬ (maxPins < pins ∨ c1 + (rest.length + 1) < minSide ∨ c2 + (rest.length + 1) < minSide) := by
      simp only [List.countP_cons] at hp h1 h2
      have h1' : (if ((c v).val == 1) = true then 1 else 0) ≤ 1 := by split <;> omega
      have h2' : (if ((c v).val == 2) = true then 1 else 0) ≤ 1 := by split <;> omega
      omega
    have hcond_f : (decide (maxPins < pins) || decide (c1 + (rest.length + 1) < minSide) ||
        decide (c2 + (rest.length + 1) < minSide)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    unfold check2DFS at hchk
    dsimp only at hchk
    rw [hcond_f] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hb0, hb1⟩, hb2⟩
    have hasgn' : ∀ p ∈ (v.val, (c v).val) :: asgn, ∃ w : Fin 13, w.val = p.1 ∧ (c w).val = p.2 := by
      intro p hp_in
      rcases List.mem_cons.mp hp_in with rfl | hmem
      · exact ⟨v, rfl, rfl⟩
      · exact hasgn p hmem
    have hcompat : ∀ col : Nat, (c v).val = col → isCompat false v.val col asgn = true := by
      intro col hcol
      unfold isCompat
      by_cases h0 : col = 0
      · subst h0; simp
      · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Bool.and_true]
        rw [List.all_eq_true]
        intro p hp_in
        rcases hasgn p hp_in with ⟨w, hw1, hw2⟩
        by_cases hcu : p.2 = 0
        · simp [hcu]
        · simp only [hcu, ↓reduceIte]
          by_cases hadj : adjNat v.val p.1 = true
          · simp only [hadj, ↓reduceIte, beq_iff_eq]
            have hadj42 : adj42 v w = true := by unfold adj42; rw [hw1]; exact hadj
            have hcw : (c w).val ≠ 0 := by rw [hw2]; exact hcu
            have hcv : (c v).val ≠ 0 := by rw [hcol]; exact h0
            have heq := hvalid v w hadj42 hcv hcw
            rw [← hcol, ← hw2, heq]
          · simp [hadj]
    rcases (show (c v).val = 0 ∨ (c v).val = 1 ∨ (c v).val = 2 by omega) with hcv0 | hcv1 | hcv2
    · simp only [List.countP_cons, hcv0, beq_self_eq_true, ↓reduceIte,
        show (0 == 1) = false by decide, show (0 == 2) = false by decide] at hp h1 h2
      rcases ih (pins + 1) c1 c2 ((v.val, 0) :: asgn) (by simpa [hcv0] using hasgn') hb0
        (by omega) h1 h2 with ⟨full, hmem, has, hall, hok⟩
      refine ⟨full, fun w hw => ?_, fun p hp => has p (List.mem_cons_of_mem _ hp), hall, hok⟩
      rcases List.mem_cons.mp hw with rfl | hr
      · exact ⟨(w.val, 0), has _ (List.mem_cons_self ..), rfl, hcv0.symm⟩
      · exact hmem w hr
    · have hc1 := hcompat 1 hcv1
      rw [hc1] at hb1; simp only [↓reduceIte] at hb1
      simp only [List.countP_cons, hcv1, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false by decide, show (1 == 2) = false by decide] at hp h1 h2
      rcases ih pins (c1 + 1) c2 ((v.val, 1) :: asgn) (by simpa [hcv1] using hasgn') hb1
        hp (by omega) h2 with ⟨full, hmem, has, hall, hok⟩
      refine ⟨full, fun w hw => ?_, fun p hp => has p (List.mem_cons_of_mem _ hp), hall, hok⟩
      rcases List.mem_cons.mp hw with rfl | hr
      · exact ⟨(w.val, 1), has _ (List.mem_cons_self ..), rfl, hcv1.symm⟩
      · exact hmem w hr
    · have hc2 := hcompat 2 hcv2
      rw [hc2] at hb2; simp only [↓reduceIte] at hb2
      simp only [List.countP_cons, hcv2, beq_self_eq_true, ↓reduceIte,
        show (2 == 0) = false by decide, show (2 == 1) = false by decide] at hp h1 h2
      rcases ih pins c1 (c2 + 1) ((v.val, 2) :: asgn) (by simpa [hcv2] using hasgn') hb2
        hp h1 (by omega) with ⟨full, hmem, has, hall, hok⟩
      refine ⟨full, fun w hw => ?_, fun p hp => has p (List.mem_cons_of_mem _ hp), hall, hok⟩
      rcases List.mem_cons.mp hw with rfl | hr
      · exact ⟨(w.val, 2), has _ (List.mem_cons_self ..), rfl, hcv2.symm⟩
      · exact hmem w hr

private theorem check3DFS_sound (c : Fin 13 → Fin 4)
    (hvalid : ∀ p q : Fin 13, adj42 p q = true → (c p).val ≠ 0 → (c q).val ≠ 0 → c p = c q)
    (hcond : (c ⟨11, by decide⟩).val ≠ 0 → (c ⟨10, by decide⟩).val ≠ 0 → (c ⟨12, by decide⟩).val ≠ 0 →
      c ⟨10, by decide⟩ = c ⟨12, by decide⟩) :
    ∀ (vs : List (Fin 13)) (c1 c2 c3 : Nat) (asgn : List (Nat × Nat)),
      (∀ p ∈ asgn, ∃ v : Fin 13, v.val = p.1 ∧ (c v).val = p.2) →
      check3DFS true vs c1 c2 c3 asgn = true →
      2 ≤ c1 + vs.countP (fun v => (c v).val == 1) →
      2 ≤ c2 + vs.countP (fun v => (c v).val == 2) →
      2 ≤ c3 + vs.countP (fun v => (c v).val == 3) →
      False := by
  intro vs
  induction vs with
  | nil =>
    intro c1 c2 c3 asgn _ hchk h1 h2 h3
    simp only [List.countP_nil, Nat.add_zero] at h1 h2 h3
    simp only [check3DFS, h1, h2, h3, decide_true, Bool.and_self, Bool.not_true] at hchk
    exact Bool.noConfusion hchk
  | cons v rest ih =>
    intro c1 c2 c3 asgn hasgn hchk h1 h2 h3
    have hsum_le : ∀ l : List (Fin 13),
        l.countP (fun w => (c w).val == 1) + l.countP (fun w => (c w).val == 2) +
          l.countP (fun w => (c w).val == 3) ≤ l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.countP_cons, List.length_cons]
        rcases (show (c x).val = 0 ∨ (c x).val = 1 ∨ (c x).val = 2 ∨ (c x).val = 3 by omega)
          with h0 | h1' | h2' | h3'
        · simp [h0]; omega
        · simp [h1']; omega
        · simp [h2']; omega
        · simp [h3']; omega
    have htot := hsum_le (v :: rest)
    simp only [List.length_cons] at htot
    have hnot_prune : ¬ (rest.length + 1 < (2 - c1) + (2 - c2) + (2 - c3)) := by omega
    unfold check3DFS at hchk; dsimp only at hchk
    rw [ite_eq_right hnot_prune] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩
    have hasgn' : ∀ p ∈ (v.val, (c v).val) :: asgn, ∃ w : Fin 13, w.val = p.1 ∧ (c w).val = p.2 := by
      intro p hp_in
      rcases List.mem_cons.mp hp_in with rfl | hmem
      · exact ⟨v, rfl, rfl⟩
      · exact hasgn p hmem
    have hcompat : ∀ col : Nat, (c v).val = col → isCompat true v.val col asgn = true := by
      intro col hcol
      unfold isCompat
      by_cases h0 : col = 0
      · subst h0; simp
      · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.true_and, Bool.and_eq_true]
        constructor
        · rw [List.all_eq_true]
          intro p hp_in
          rcases hasgn p hp_in with ⟨w, hw1, hw2⟩
          by_cases hcu : p.2 = 0
          · simp [hcu]
          · simp only [hcu, ↓reduceIte]
            by_cases hadj : adjNat v.val p.1 = true
            · simp only [hadj, ↓reduceIte, beq_iff_eq]
              have hadj42 : adj42 v w = true := by unfold adj42; rw [hw1]; exact hadj
              have heq := hvalid v w hadj42 (by rw [hcol]; exact h0) (by rw [hw2]; exact hcu)
              rw [← hcol, ← hw2, heq]
            · simp [hadj]
        · by_cases hv12 : v.val = 12
          · simp only [hv12, ↓reduceIte]
            cases hf11 : asgn.find? (fun p => p.1 == 11) with
            | none => rfl
            | some p11 =>
              cases hf10 : asgn.find? (fun p => p.1 == 10) with
              | none => rfl
              | some p10 =>
                dsimp only
                have hp11 := hasgn p11 (List.mem_of_find?_eq_some hf11)
                have hp10 := hasgn p10 (List.mem_of_find?_eq_some hf10)
                have h11eq : p11.1 = 11 := by simpa using List.find?_some hf11
                have h10eq : p10.1 = 10 := by simpa using List.find?_some hf10
                by_cases hnz : p11.2 ≠ 0 ∧ p10.2 ≠ 0
                · rcases hp11 with ⟨w11, hw11a, hw11b⟩
                  rcases hp10 with ⟨w10, hw10a, hw10b⟩
                  have hw11' : w11 = ⟨11, by decide⟩ := Fin.ext (hw11a.trans h11eq)
                  have hw10' : w10 = ⟨10, by decide⟩ := Fin.ext (hw10a.trans h10eq)
                  have hv' : v = ⟨12, by decide⟩ := Fin.ext hv12
                  subst hw11' hw10' hv'
                  have heq := hcond (by rw [hw11b]; exact hnz.1) (by rw [hw10b]; exact hnz.2) (by rw [hcol]; exact h0)
                  have hgoal : col = p10.2 := by rw [← hcol, ← hw10b, heq]
                  simp [hgoal]
                · by_cases h11z : p11.2 = 0
                  · simp [h11z]
                  · have h10z : p10.2 = 0 := Classical.byContradiction fun h10nz => hnz ⟨h11z, h10nz⟩
                    simp [h10z]
          · simp [hv12]
    rcases (show (c v).val = 0 ∨ (c v).val = 1 ∨ (c v).val = 2 ∨ (c v).val = 3 by omega)
      with hcv0 | hcv1 | hcv2 | hcv3
    · simp only [List.countP_cons, hcv0, show (0 == 1) = false by decide, show (0 == 2) = false by decide,
        show (0 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2 h3
      exact ih c1 c2 c3 ((v.val, 0) :: asgn) (by simpa [hcv0] using hasgn') hb0 h1 h2 h3
    · have hc1 := hcompat 1 hcv1; rw [hc1] at hb1; simp only [↓reduceIte] at hb1
      simp only [List.countP_cons, hcv1, beq_self_eq_true, show (1 == 2) = false by decide,
        show (1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2 h3
      exact ih (c1 + 1) c2 c3 ((v.val, 1) :: asgn) (by simpa [hcv1] using hasgn') hb1 (by omega) h2 h3
    · have hc2 := hcompat 2 hcv2; rw [hc2] at hb2; simp only [↓reduceIte] at hb2
      simp only [List.countP_cons, hcv2, beq_self_eq_true, show (2 == 1) = false by decide,
        show (2 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2 h3
      exact ih c1 (c2 + 1) c3 ((v.val, 2) :: asgn) (by simpa [hcv2] using hasgn') hb2 h1 (by omega) h3
    · have hc3 := hcompat 3 hcv3; rw [hc3] at hb3; simp only [↓reduceIte] at hb3
      simp only [List.countP_cons, hcv3, beq_self_eq_true, show (3 == 1) = false by decide,
        show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2 h3
      exact ih c1 c2 (c3 + 1) ((v.val, 3) :: asgn) (by simpa [hcv3] using hasgn') hb3 h1 h2 (by omega)

/-- **Master Theorem 2.1 (`G_21` is Universally 3-Vertex-Connected)**:
Across ALL `2^256` IVs and ALL `2^256` targets on `Unfrozen21`, ANY non-trivial additive
bipartition (contiguous, non-contiguous, or interleaved!) of ALL 5 equations `E16..E20` requires
pinning at least **`3` interior words**. -/
theorem r21_g42_3connected (u : Unfrozen21) (c : Fin 13 → Fin 3)
    (hsep : ∀ p q : Fin 13, (c p).val ≠ 0 → (c q).val ≠ 0 → c p ≠ c q → AddSep5 u p q)
    (hL : 1 ≤ (List.finRange 13).countP (fun v => (c v).val == 1))
    (hR : 1 ≤ (List.finRange 13).countP (fun v => (c v).val == 2)) :
    3 ≤ (List.finRange 13).countP (fun v => (c v).val == 0) := by
  have hvalid : ∀ p q : Fin 13, adj42 p q = true → (c p).val ≠ 0 → (c q).val ≠ 0 → c p = c q :=
    fun p q hadj hp hq => Classical.byContradiction fun hne => adj42_sound u p q hadj (hsep p q hp hq hne)
  apply Classical.byContradiction; intro hlt
  have hp2 : vOrder.countP (fun v => (c v).val == 0) ≤ 2 := by
    rw [list_count_eq_finRange]; omega
  have hL' : 1 ≤ vOrder.countP (fun v => (c v).val == 1) := by
    rw [list_count_eq_finRange]; exact hL
  have hR' : 1 ≤ vOrder.countP (fun v => (c v).val == 2) := by
    rw [list_count_eq_finRange]; exact hR
  rcases check2DFS_sound 2 1 (fun _ => false) c hvalid vOrder 0 0 0 []
    (fun _ h => nomatch h) check2_3conn_true (by simpa using hp2) (by simpa using hL') (by simpa using hR')
    with ⟨_, _, _, _, hfalse⟩
  exact Bool.noConfusion hfalse

/-- **Master Theorem 2.2 (3-Pin Non-Contiguous Capacity Floor `≤ 64` Bits)**:
ANY 3-pin additive bipartition (even non-contiguous / interleaved!) of `E16..E20` on `Unfrozen21`
has `min(|L|, |R|) ≤ 2` words (`64` bits), hitting the `≥ 2^96` MITM small-side floor! -/
theorem r21_3pin_max_min_side_64 (u : Unfrozen21) (c : Fin 13 → Fin 3)
    (hsep : ∀ p q : Fin 13, (c p).val ≠ 0 → (c q).val ≠ 0 → c p ≠ c q → AddSep5 u p q)
    (hpins : (List.finRange 13).countP (fun v => (c v).val == 0) ≤ 3) :
    min ((List.finRange 13).countP (fun v => (c v).val == 1))
        ((List.finRange 13).countP (fun v => (c v).val == 2)) ≤ 2 := by
  have hvalid : ∀ p q : Fin 13, adj42 p q = true → (c p).val ≠ 0 → (c q).val ≠ 0 → c p = c q :=
    fun p q hadj hp hq => Classical.byContradiction fun hne => adj42_sound u p q hadj (hsep p q hp hq hne)
  apply Classical.byContradiction; intro hgt
  have hL : 3 ≤ vOrder.countP (fun v => (c v).val == 1) := by
    rw [list_count_eq_finRange]; omega
  have hR : 3 ≤ vOrder.countP (fun v => (c v).val == 2) := by
    rw [list_count_eq_finRange]; omega
  have hp3 : vOrder.countP (fun v => (c v).val == 0) ≤ 3 := by
    rw [list_count_eq_finRange]; exact hpins
  rcases check2DFS_sound 3 3 (fun _ => false) c hvalid vOrder 0 0 0 []
    (fun _ h => nomatch h) check2_3pin_true (by simpa using hp3) (by simpa using hL) (by simpa using hR)
    with ⟨_, _, _, _, hfalse⟩
  exact Bool.noConfusion hfalse

/-- **Master Theorem 2.3 (Universal Non-Contiguous Uniqueness of `Step21FullSeparable`)**:
Across ALL `2^13 = 8,192` subsets of `a1..a13` (contiguous, non-contiguous, OR interleaved!) and
ALL `2^256` IVs & targets, ANY additive bipartition of `E16..E20` achieving `min(|L|, |R|) ≥ 4`
words (`128` bits — necessary to beat `2^64`!) MUST pin `{a5, a6, a9, a10}` AND place `{a1..a4}`
on one side and a subset of `{a7, a8, a11, a12, a13}` on the other (`Step21FullSeparable`)! -/
theorem r21_noncontig_unique_128_cut (u : Unfrozen21) (c : Fin 13 → Fin 3)
    (hsep : ∀ p q : Fin 13, (c p).val ≠ 0 → (c q).val ≠ 0 → c p ≠ c q → AddSep5 u p q)
    (hL : 4 ≤ (List.finRange 13).countP (fun v => (c v).val == 1))
    (hR : 4 ≤ (List.finRange 13).countP (fun v => (c v).val == 2)) :
    (c ⟨4, by decide⟩).val = 0 ∧ (c ⟨5, by decide⟩).val = 0 ∧
    (c ⟨8, by decide⟩).val = 0 ∧ (c ⟨9, by decide⟩).val = 0 ∧
    ((∀ i : Fin 13, i.val < 4 → (c i).val = 1) ∧ (∀ i : Fin 13, 4 ≤ i.val → (c i).val ≠ 1) ∨
     (∀ i : Fin 13, i.val < 4 → (c i).val = 2) ∧ (∀ i : Fin 13, 4 ≤ i.val → (c i).val ≠ 2)) := by
  have hsum : ∀ l : List (Fin 13),
      l.countP (fun v => (c v).val == 0) + l.countP (fun v => (c v).val == 1) +
        l.countP (fun v => (c v).val == 2) = l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      rcases (show (c x).val = 0 ∨ (c x).val = 1 ∨ (c x).val = 2 by omega) with h0 | h1 | h2
      · simp [h0]; omega
      · simp [h1]; omega
      · simp [h2]; omega
  have htot := hsum (List.finRange 13)
  have hlen : (List.finRange 13).length = 13 := by decide
  have hp5 : vOrder.countP (fun v => (c v).val == 0) ≤ 5 := by
    rw [list_count_eq_finRange]; omega
  have hL' : 4 ≤ vOrder.countP (fun v => (c v).val == 1) := by
    rw [list_count_eq_finRange]; exact hL
  have hR' : 4 ≤ vOrder.countP (fun v => (c v).val == 2) := by
    rw [list_count_eq_finRange]; exact hR
  have hvalid : ∀ p q : Fin 13, adj42 p q = true → (c p).val ≠ 0 → (c q).val ≠ 0 → c p = c q :=
    fun p q hadj hp hq => Classical.byContradiction fun hne => adj42_sound u p q hadj (hsep p q hp hq hne)
  rcases check2DFS_sound 5 4 leafIsStep21FullSep c hvalid vOrder 0 0 0 []
    (fun _ h => nomatch h) check2_unique128_true (by simpa using hp5) (by simpa using hL') (by simpa using hR')
    with ⟨full, hmem, _, hall, hok⟩
  have hget : ∀ k : Fin 13,
      (match full.find? (fun p => p.1 == k.val) with | some (_, col) => col | none => 0) = (c k).val := by
    intro k
    have hk_in : k ∈ vOrder := by
      have h : ∀ x : Fin 13, x ∈ vOrder := by decide
      exact h k
    rcases hmem k hk_in with ⟨p0, hp0_in, hp0_1, _⟩
    cases hf : full.find? (fun p => p.1 == k.val) with
    | none =>
      have hnot := (List.find?_eq_none.mp hf) p0 hp0_in
      simp [hp0_1] at hnot
    | some q =>
      dsimp only
      have hq_mem := List.mem_of_find?_eq_some hf
      have hq_1 : q.1 = k.val := by simpa using List.find?_some hf
      rcases hall q hq_mem with ⟨w, hw1, hw2⟩
      have hwk : w = k := Fin.ext (hw1.trans hq_1)
      rw [← hw2, hwk]
  unfold leafIsStep21FullSep at hok
  dsimp only at hok
  simp only [hget ⟨0, by decide⟩, hget ⟨1, by decide⟩, hget ⟨2, by decide⟩, hget ⟨3, by decide⟩,
    hget ⟨4, by decide⟩, hget ⟨5, by decide⟩, hget ⟨6, by decide⟩, hget ⟨7, by decide⟩,
    hget ⟨8, by decide⟩, hget ⟨9, by decide⟩, hget ⟨10, by decide⟩, hget ⟨11, by decide⟩,
    hget ⟨12, by decide⟩, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hok
  rcases hok with ⟨⟨⟨⟨hp4, hp5'⟩, hp8⟩, hp9⟩, hside1 | hside2⟩
  · refine ⟨hp4, hp5', hp8, hp9, Or.inl ⟨?_, ?_⟩⟩
    · intro i hi
      rcases i with ⟨iv, hiv⟩; dsimp only at hi
      match iv with
      | 0 => exact hside1.1.1.1.1.1.1.1.1
      | 1 => exact hside1.1.1.1.1.1.1.1.2
      | 2 => exact hside1.1.1.1.1.1.1.2
      | 3 => exact hside1.1.1.1.1.1.2
      | _ + 4 => omega
    · intro i hi
      rcases i with ⟨iv, hiv⟩; dsimp only at hi
      match iv with
      | 0 | 1 | 2 | 3 => omega
      | 4 => rw [hp4]; decide
      | 5 => rw [hp5']; decide
      | 6 => exact hside1.1.1.1.1.2
      | 7 => exact hside1.1.1.1.2
      | 8 => rw [hp8]; decide
      | 9 => rw [hp9]; decide
      | 10 => exact hside1.1.1.2
      | 11 => exact hside1.1.2
      | 12 => exact hside1.2
      | _ + 13 => omega
  · refine ⟨hp4, hp5', hp8, hp9, Or.inr ⟨?_, ?_⟩⟩
    · intro i hi
      rcases i with ⟨iv, hiv⟩; dsimp only at hi
      match iv with
      | 0 => exact hside2.1.1.1.1.1.1.1.1
      | 1 => exact hside2.1.1.1.1.1.1.1.2
      | 2 => exact hside2.1.1.1.1.1.1.2
      | 3 => exact hside2.1.1.1.1.1.2
      | _ + 4 => omega
    · intro i hi
      rcases i with ⟨iv, hiv⟩; dsimp only at hi
      match iv with
      | 0 | 1 | 2 | 3 => omega
      | 4 => rw [hp4]; decide
      | 5 => rw [hp5']; decide
      | 6 => exact hside2.1.1.1.1.2
      | 7 => exact hside2.1.1.1.2
      | 8 => rw [hp8]; decide
      | 9 => rw [hp9]; decide
      | 10 => exact hside2.1.1.2
      | 11 => exact hside2.1.2
      | 12 => exact hside2.2
      | _ + 13 => omega

/-- **Master Theorem 2.4 (Complete Universal 3-Way Wagner Obstruction on `Unfrozen21`)**:
In ANY 3-way active additive partition `c : Fin 13 → Fin 4` (`0` = pinned, `1,2,3` = groups) of
`E16..E20` (where any active `a12` can be instantiated at `a12 = 0#32`), the smallest group ALWAYS
has size **`≤ 1` word (`32` bits)** — forcing `T ≥ 2^64` by `wagner_3list_r21_one_word_wall`! -/
theorem r21_wagner_3way_wall (u : Unfrozen21) (c : Fin 13 → Fin 4)
    (hsep : ∀ p q : Fin 13, (c p).val ≠ 0 → (c q).val ≠ 0 → c p ≠ c q → AddSep5 u p q)
    (hsep_a12 : (c ⟨11, by decide⟩).val ≠ 0 →
      ∀ p q : Fin 13, (c p).val ≠ 0 → (c q).val ≠ 0 → c p ≠ c q → AddSep5 { u with a12 := 0#32 } p q) :
    min ((List.finRange 13).countP (fun v => (c v).val == 1))
      (min ((List.finRange 13).countP (fun v => (c v).val == 2))
           ((List.finRange 13).countP (fun v => (c v).val == 3))) ≤ 1 := by
  have hvalid : ∀ p q : Fin 13, adj42 p q = true → (c p).val ≠ 0 → (c q).val ≠ 0 → c p = c q :=
    fun p q hadj hp hq => Classical.byContradiction fun hne => adj42_sound u p q hadj (hsep p q hp hq hne)
  have hcond : (c ⟨11, by decide⟩).val ≠ 0 → (c ⟨10, by decide⟩).val ≠ 0 → (c ⟨12, by decide⟩).val ≠ 0 →
      c ⟨10, by decide⟩ = c ⟨12, by decide⟩ := fun h11 h10 h12 =>
    Classical.byContradiction fun hne =>
      coupled_r21_a11_a13_of_a12_zero { u with a12 := 0#32 } rfl (hsep_a12 h11 ⟨10, by decide⟩ ⟨12, by decide⟩ h10 h12 hne)
  apply Classical.byContradiction; intro hgt
  have h1 : 2 ≤ vOrder.countP (fun v => (c v).val == 1) := by
    rw [list_count_eq_finRange]; omega
  have h2 : 2 ≤ vOrder.countP (fun v => (c v).val == 2) := by
    rw [list_count_eq_finRange]; omega
  have h3 : 2 ≤ vOrder.countP (fun v => (c v).val == 3) := by
    rw [list_count_eq_finRange]; omega
  exact check3DFS_sound c hvalid hcond vOrder 0 0 0 [] (fun _ h => nomatch h) check3_min2_true
    (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- **Master Theorem 2.5 (Complete Universal 4-Way Wagner Obstruction on `Unfrozen21`)**:
In ANY 4-way active additive partition `c : Fin 13 → Fin 5` (`0` = pinned, `1..4` = groups) of
`E16..E20`, it is IMPOSSIBLE for three of the four groups to have size `≥ 2` words — i.e., at least
**TWO** of the four groups ALWAYS have size `≤ 1` word (`32` bits each), forcing `T ≥ 2^64` by
`wagner_4list_r21_two_one_word_wall`! -/
theorem r21_wagner_4way_wall (u : Unfrozen21) (c : Fin 13 → Fin 5)
    (hsep : ∀ p q : Fin 13, (c p).val ≠ 0 → (c q).val ≠ 0 → c p ≠ c q → AddSep5 u p q)
    (hsep_a12 : (c ⟨11, by decide⟩).val ≠ 0 →
      ∀ p q : Fin 13, (c p).val ≠ 0 → (c q).val ≠ 0 → c p ≠ c q → AddSep5 { u with a12 := 0#32 } p q) :
    ¬ (2 ≤ (List.finRange 13).countP (fun v => (c v).val == 1) ∧
       2 ≤ (List.finRange 13).countP (fun v => (c v).val == 2) ∧
       2 ≤ (List.finRange 13).countP (fun v => (c v).val == 3)) := by
  rintro ⟨h1, h2, h3⟩
  -- Drop group 4 into pins (`c'(v) = if c v == 4 then 0 else c v`): valid 3-way coloring!
  let c' : Fin 13 → Fin 4 := fun v =>
    if h4 : (c v).val < 4 then ⟨(c v).val, h4⟩ else ⟨0, by decide⟩
  have hc'_eq : ∀ k : Nat, k ∈ [1, 2, 3] → ∀ v : Fin 13, ((c' v).val == k) = ((c v).val == k) := by
    intro k hk v
    simp only [c']
    by_cases h4 : (c v).val < 4
    · simp [h4]
    · have hcv4 : (c v).val = 4 := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp [hcv4]
  have hc'_lt : ∀ v : Fin 13, (c' v).val ≠ 0 → (c v).val < 4 ∧ (c v).val ≠ 0 := by
    intro v hv
    by_cases h4 : (c v).val < 4
    · exact ⟨h4, by simpa [c', h4] using hv⟩
    · exfalso; exact hv (by simp [c', h4])
  have hsep' : ∀ p q : Fin 13, (c' p).val ≠ 0 → (c' q).val ≠ 0 → c' p ≠ c' q → AddSep5 u p q := by
    intro p q hp hq hne
    have ⟨hp4, hp0⟩ := hc'_lt p hp
    have ⟨hq4, hq0⟩ := hc'_lt q hq
    have hneq : c p ≠ c q := fun heq => hne (by simp [c', hq4, heq])
    exact hsep p q hp0 hq0 hneq
  have hsep_a12' : (c' ⟨11, by decide⟩).val ≠ 0 →
      ∀ p q : Fin 13, (c' p).val ≠ 0 → (c' q).val ≠ 0 → c' p ≠ c' q → AddSep5 { u with a12 := 0#32 } p q := by
    intro h11 p q hp hq hne
    have ⟨_, h11_0⟩ := hc'_lt ⟨11, by decide⟩ h11
    have ⟨hp4, hp0⟩ := hc'_lt p hp
    have ⟨hq4, hq0⟩ := hc'_lt q hq
    have hneq : c p ≠ c q := fun heq => hne (by simp [c', hq4, heq])
    exact hsep_a12 h11_0 p q hp0 hq0 hneq
  have hw := r21_wagner_3way_wall u c' hsep' hsep_a12'
  have hc1 : (List.finRange 13).countP (fun v => (c' v).val == 1) =
      (List.finRange 13).countP (fun v => (c v).val == 1) := by
    congr 1; funext v; exact hc'_eq 1 (by decide) v
  have hc2 : (List.finRange 13).countP (fun v => (c' v).val == 2) =
      (List.finRange 13).countP (fun v => (c v).val == 2) := by
    congr 1; funext v; exact hc'_eq 2 (by decide) v
  have hc3 : (List.finRange 13).countP (fun v => (c' v).val == 3) =
      (List.finRange 13).countP (fun v => (c v).val == 3) := by
    congr 1; funext v; exact hc'_eq 3 (by decide) v
  rw [hc1, hc2, hc3] at hw; omega

end GraphG21

/-! ## Section 3: Idea 3A Positive Discovery (`Bridge3_E17_20`, `128b L × 192b R`) & Idea 3B Complexity Laws -/

/-- **New 3-Pin Round-21 Bridge `Bridge3_E17_20`** (`a5 = c, a6 = ~~~c, e10 = 0`, `128b L × 192b R`):
Beating `Bridge3_21` (`96b L × 224b R`) by `+32` bits on the small side, it separates ALL FOUR
equations `{E17, E18, E19, E20}` with `L` solving `(L17, L18)` in `O(1)` via dual-`q0`! -/
structure Bridge3E17Left where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word

structure Bridge3E17Right where
  a7 : Word
  a8 : Word
  a9 : Word
  a11 : Word
  a12 : Word
  a13 : Word

structure Bridge3_E17_20 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace Bridge3_E17_20

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

def a10 (s : Bridge3_E17_20) (R : Bridge3E17Right) : Word :=
  temp2 R.a9 R.a8 R.a7 - (~~~s.c)

private def laterA (s : Bridge3_E17_20) (R : Bridge3E17Right) : Nat → Word
  | 5 => s.c | 6 => ~~~s.c | 7 => R.a7 | 8 => R.a8 | 9 => R.a9 | 10 => s.a10 R
  | 11 => R.a11 | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def a (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4
  | i + 5 => s.laterA R (i + 5)

def obs (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

def L0 : Bridge3E17Left := ⟨0#32, 0#32, 0#32, 0#32⟩
def R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

theorem e10_eq_zero (s : Bridge3_E17_20) (R : Bridge3E17Right) :
    (~~~s.c) + (s.a10 R - temp2 R.a9 R.a8 R.a7) = 0#32 := by
  unfold a10; simp only [BitVec.sub_eq_add_neg]
  calc ~~~s.c + (temp2 R.a9 R.a8 R.a7 + -(~~~s.c) + -temp2 R.a9 R.a8 R.a7)
      = (~~~s.c + -(~~~s.c)) + (temp2 R.a9 R.a8 R.a7 + -temp2 R.a9 R.a8 R.a7) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]

def w10Left (s : Bridge3_E17_20) (L : Bridge3E17Left) : Word :=
  bigSigma0 (~~~s.c) - L.a3

def w10Right (s : Bridge3_E17_20) (R : Bridge3E17Right) : Word :=
  R.a11 - temp2 (s.a10 R) R.a9 R.a8 - (R.a8 - bigSigma0 R.a7 + s.coeff 10)

/-- Exact `a4` cancellation and additive separation of `W[10]` in `Bridge3_E17_20`. -/
theorem word10_separable (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) :
    s.w L R 10 = s.w10Left L + s.w10Right R := by
  have he10 := s.e10_eq_zero R
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  change R.a11 - temp2 (s.a10 R) R.a9 R.a8 -
      ((L.a3 + (R.a7 - temp2 (~~~s.c) s.c L.a4)) +
        (bigSigma1 ((~~~s.c) + (s.a10 R - temp2 R.a9 R.a8 R.a7)) +
          choose ((~~~s.c) + (s.a10 R - temp2 R.a9 R.a8 R.a7))
            (s.c + (R.a9 - temp2 R.a8 R.a7 (~~~s.c)))
            (L.a4 + (R.a8 - temp2 R.a7 (~~~s.c) s.c)) + s.coeff 10)) = _
  rw [he10, choose_zero_n, hS1_0, BitVec.zero_add, temp2_comp_left'_n, temp2_comp_outer_n]
  simp only [w10Left, w10Right, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc R.a11 + -temp2 (s.a10 R) R.a9 R.a8 +
        ((-L.a3 + (-R.a7 + (bigSigma0 (~~~s.c) + L.a4))) +
          ((-L.a4 + (-R.a8 + (bigSigma0 R.a7 + R.a7))) + -s.coeff 10))
      = (L.a4 + -L.a4) + (R.a7 + -R.a7) +
          (bigSigma0 (~~~s.c) + -L.a3 + (R.a11 + -temp2 (s.a10 R) R.a9 R.a8 +
            (-R.a8 + bigSigma0 R.a7 + -s.coeff 10))) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem word11_separable (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) :
    s.w L R 11 = (-L.a4) + s.w L0 R 11 := by
  have h := impliedWord_oldest_n (s.coeff 11) (s.historyAt L0 R 11) (s.obs L0 R 19) L.a4
  rw [show s.w L R 11 = s.w L0 R 11 - L.a4 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]

def leftPart (s : Bridge3_E17_20) (i : Nat) (L : Bridge3E17Left) : Word :=
  let midL := match i with | 17 => s.w10Left L | 18 => -L.a4 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : Bridge3_E17_20) (i : Nat) (R : Bridge3E17Right) : Word :=
  let midR := match i with | 17 => s.w10Right R | _ => s.w L0 R (i - 7)
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

/-- **Exact 4-Equation Additive Separation of `Bridge3_E17_20` (`128b L × 192b R`)**:
All four equations `{E17, E18, E19, E20}` separate additively between `L = (a1..a4)` (`128b`) and
`R = (a7, a8, a9, a11, a12, a13)` (`192b`). -/
theorem bridge3_e17_20_four_eq_sep (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right)
    (i : Nat) (h17 : 17 ≤ i) (h20 : i ≤ 20) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  have hsplit : ∀ a b cL cR d e : Word, a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
    intro a b cL cR d e; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hcase : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · unfold localRes leftPart rightPart
    have h17w : s.w L R 17 = s.w L0 R 17 := rfl
    have h15w : s.w L R 15 = s.w L0 R 15 := rfl
    have h2w : s.w L R 2 = s.w L R0 2 := rfl
    have h1w : s.w L R 1 = s.w L R0 1 := rfl
    rw [h17w, h15w, h2w, h1w, show 17 - 7 = 10 by rfl, s.word10_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    have h18w : s.w L R 18 = s.w L0 R 18 := rfl
    have h16w : s.w L R 16 = s.w L0 R 16 := rfl
    have h3w : s.w L R 3 = s.w L R0 3 := rfl
    have h2w : s.w L R 2 = s.w L R0 2 := rfl
    rw [h18w, h16w, h3w, h2w, show 18 - 7 = 11 by rfl, s.word11_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    have h19w : s.w L R 19 = s.w L0 R 19 := rfl
    have h17w : s.w L R 17 = s.w L0 R 17 := rfl
    have h12w : s.w L R 12 = s.w L0 R 12 := rfl
    have h4w : s.w L R 4 = s.w L R0 4 := rfl
    have h3w : s.w L R 3 = s.w L R0 3 := rfl
    rw [h19w, h17w, h12w, h4w, h3w]; simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _
  · unfold localRes leftPart rightPart
    have h20w : s.w L R 20 = s.w L0 R 20 := rfl
    have h18w : s.w L R 18 = s.w L0 R 18 := rfl
    have h13w : s.w L R 13 = s.w L0 R 13 := rfl
    have h5w : s.w L R 5 = s.w L R0 5 := rfl
    have h4w : s.w L R 4 = s.w L R0 4 := rfl
    rw [h20w, h18w, h13w, h5w, h4w]; simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _

/-- **Dual-`q0` `O(1)` LEFT Elimination on `Bridge3_E17_20` (64 Free LEFT Bits `(a1, a2)`)**:
`L17 = T17` collapses to `sigma0Difference (a3 + b2)` (independent of `a4`!) and `L18 = T18`
collapses to `sigma0Difference (a4 + b3)`. -/
theorem bridge3_e17_20_left_dualQ0_o1 (s : Bridge3_E17_20) (a1 a2 a3 a4 T17 T18 : Word) :
    let b2 := s.w ⟨a1, a2, 0#32, 0#32⟩ R0 2
    let b3 := s.w ⟨a1, a2, a3, 0#32⟩ R0 3
    (s.leftPart 17 ⟨a1, a2, a3, a4⟩ = T17 ↔
      sigma0Difference (a3 + b2) = -T17 - bigSigma0 (~~~s.c) - s.w ⟨a1, a2, 0#32, 0#32⟩ R0 1 - b2) ∧
    (s.leftPart 18 ⟨a1, a2, a3, a4⟩ = T18 ↔
      sigma0Difference (a4 + b3) = -T18 - (a3 + b2) - b3) := by
  dsimp only
  have hw1 : s.w ⟨a1, a2, a3, a4⟩ R0 1 = s.w ⟨a1, a2, 0#32, 0#32⟩ R0 1 := rfl
  have hw2 : s.w ⟨a1, a2, a3, a4⟩ R0 2 = a3 + s.w ⟨a1, a2, 0#32, 0#32⟩ R0 2 :=
    impliedWord_next_add_n (s.coeff 2) (s.historyAt ⟨a1, a2, 0#32, 0#32⟩ R0 2) a3
  have hw3 : s.w ⟨a1, a2, a3, a4⟩ R0 3 = a4 + s.w ⟨a1, a2, a3, 0#32⟩ R0 3 :=
    impliedWord_next_add_n (s.coeff 3) (s.historyAt ⟨a1, a2, a3, 0#32⟩ R0 3) a4
  have hiff : ∀ S K T : Word, -(S + K) = T ↔ S = -T - K := fun S K T => by
    constructor
    · intro h
      have hn := congrArg (- ·) h; rw [BitVec.neg_neg] at hn
      rw [← hn]; simp only [BitVec.sub_eq_add_neg]
      calc S = (K + -K) + S := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = S + K + -K := by ac_rfl
    · intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc T + K + -K = (K + -K) + T := by ac_rfl
        _ = T := by rw [BitVec.add_right_neg, BitVec.zero_add]
  constructor
  · have h17 : s.leftPart 17 ⟨a1, a2, a3, a4⟩ =
        -(sigma0Difference (a3 + s.w ⟨a1, a2, 0#32, 0#32⟩ R0 2) +
          (bigSigma0 (~~~s.c) + s.w ⟨a1, a2, 0#32, 0#32⟩ R0 1 + s.w ⟨a1, a2, 0#32, 0#32⟩ R0 2)) := by
      unfold leftPart w10Left sigma0Difference
      rw [show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw2, hw1]
      let B := s.w ⟨a1, a2, 0#32, 0#32⟩ R0 2
      let W1 := s.w ⟨a1, a2, 0#32, 0#32⟩ R0 1
      change -(bigSigma0 (~~~s.c) - a3 + smallSigma0 (a3 + B) + W1) =
        -((smallSigma0 (a3 + B) - (a3 + B)) + (bigSigma0 (~~~s.c) + W1 + B))
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc bigSigma0 (~~~s.c) + -a3 + smallSigma0 (a3 + B) + W1
          = (B + -B) + (bigSigma0 (~~~s.c) + -a3 + smallSigma0 (a3 + B) + W1) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h17, hiff]; constructor <;> (intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl)
  · have h18 : s.leftPart 18 ⟨a1, a2, a3, a4⟩ =
        -(sigma0Difference (a4 + s.w ⟨a1, a2, a3, 0#32⟩ R0 3) +
          ((a3 + s.w ⟨a1, a2, 0#32, 0#32⟩ R0 2) + s.w ⟨a1, a2, a3, 0#32⟩ R0 3)) := by
      unfold leftPart sigma0Difference
      rw [show 18 - 15 = 3 by rfl, show 18 - 16 = 2 by rfl, hw3, hw2]
      let B3 := s.w ⟨a1, a2, a3, 0#32⟩ R0 3
      let W2 := a3 + s.w ⟨a1, a2, 0#32, 0#32⟩ R0 2
      change -(-a4 + smallSigma0 (a4 + B3) + W2) = -((smallSigma0 (a4 + B3) - (a4 + B3)) + (W2 + B3))
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc -a4 + smallSigma0 (a4 + B3) + W2
          = (B3 + -B3) + (-a4 + smallSigma0 (a4 + B3) + W2) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h18, hiff]; constructor <;> (intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl)

/-- **Universal Exact `BitVec 32` `E16` Non-Separability Obstruction in `Bridge3_E17_20`**:
Across ALL `(coeff, initial, target, c)`, `E16` is NEVER additively separable between `L` and `R`
because `W[9]` couples `a3 ∈ L` (`d = 6`) with `a9 ∈ R` (`d = 0`). -/
theorem bridge3_e17_20_e16_not_add_sep (s : Bridge3_E17_20) :
    ¬ ∃ (f : Bridge3E17Left → Word) (g : Bridge3E17Right → Word),
        ∀ L R, s.localRes L R 16 = f L + g R := by
  rintro ⟨f, g, hfg⟩
  let Rbase : Bridge3E17Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
  let h9 : History := s.historyAt L0 Rbase 9
  let y0 : Word := temp2 h9.x1 h9.x2 h9.x3 - h9.x4
  let y1 : Word := 0xffffffff#32 + y0
  let La : Bridge3E17Left := ⟨0#32, 0#32, 0#32, 0#32⟩
  let Lb : Bridge3E17Left := ⟨0#32, 0#32, 1#32, 0#32⟩
  let Ra : Bridge3E17Right := { Rbase with a9 := y0 }
  let Rb : Bridge3E17Right := { Rbase with a9 := y1 }
  have hmix0 : s.localRes Lb Rb 16 - s.localRes Lb Ra 16 - s.localRes La Rb 16 + s.localRes La Ra 16 = 0#32 := by
    rw [hfg Lb Rb, hfg Lb Ra, hfg La Rb, hfg La Ra]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc f Lb + g Rb + (-f Lb + -g Ra) + (-f La + -g Rb) + (f La + g Ra)
        = (f Lb + -f Lb) + (f La + -f La) + (g Rb + -g Rb) + (g Ra + -g Ra) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  have heval : ∀ x y : Word,
      s.localRes ⟨0#32, 0#32, x, 0#32⟩ { Rbase with a9 := y } 16 =
        s.w L0 { Rbase with a9 := y } 16 -
          (smallSigma1 (s.w L0 { Rbase with a9 := y } 14) +
            (s.a10 { Rbase with a9 := y } + impliedWord (s.coeff 9) { h9 with x6 := x, x0 := y } 0#32) +
            smallSigma0 (s.w L0 R0 1) + s.w L0 R0 0) := by
    intro x y
    change s.w L0 { Rbase with a9 := y } 16 -
      (smallSigma1 (s.w L0 { Rbase with a9 := y } 14) +
        s.w ⟨0#32, 0#32, x, 0#32⟩ { Rbase with a9 := y } 9 +
        smallSigma0 (s.w L0 R0 1) + s.w L0 R0 0) = _
    have hw9 : s.w ⟨0#32, 0#32, x, 0#32⟩ { Rbase with a9 := y } 9 =
        s.a10 { Rbase with a9 := y } + impliedWord (s.coeff 9) { h9 with x6 := x, x0 := y } 0#32 :=
      impliedWord_next_add_n (s.coeff 9) { h9 with x6 := x, x0 := y } (s.a10 { Rbase with a9 := y })
    rw [hw9]
  have hmd : mixedDiff2 (fun x y => s.localRes ⟨0#32, 0#32, x, 0#32⟩ { Rbase with a9 := y } 16) 0#32 1#32 y0 y1 =
      -mixedDiff2 (fun x y => impliedWord (s.coeff 9) { h9 with x6 := x, x0 := y } 0#32) 0#32 1#32 y0 y1 := by
    have hfun : (fun x y => s.localRes ⟨0#32, 0#32, x, 0#32⟩ { Rbase with a9 := y } 16) =
        fun x y => s.w L0 { Rbase with a9 := y } 16 -
          (smallSigma1 (s.w L0 { Rbase with a9 := y } 14) +
            (s.a10 { Rbase with a9 := y } + impliedWord (s.coeff 9) { h9 with x6 := x, x0 := y } 0#32) +
            smallSigma0 (s.w L0 R0 1) + s.w L0 R0 0) := funext fun x => funext fun y => heval x y
    rw [hfun]
    have hC : mixedDiff2 (fun x y => s.a10 { Rbase with a9 := y } +
        impliedWord (s.coeff 9) { h9 with x6 := x, x0 := y } 0#32) 0#32 1#32 y0 y1 =
        mixedDiff2 (fun x y => impliedWord (s.coeff 9) { h9 with x6 := x, x0 := y } 0#32) 0#32 1#32 y0 y1 := by
      rw [mixedDiff2_add_n, mixedDiff2_right_only_n, BitVec.zero_add]
    rw [mixedDiff2_five_only_C (mixedDiff2_right_only_n ..) (mixedDiff2_right_only_n ..)
      (mixedDiff2_const_n ..) (mixedDiff2_const_n ..), hC]
  have hzero : mixedDiff2 (fun x y => s.localRes ⟨0#32, 0#32, x, 0#32⟩ { Rbase with a9 := y } 16) 0#32 1#32 y0 y1 = 0#32 :=
    hmix0
  rw [hmd] at hzero
  exact neg_ne_zero_n (impliedWord_mixedDiff2_d6_d0_ne_zero (s.coeff 9) h9 0#32) hzero

end Bridge3_E17_20

/-! ### 3.2: Exact Idea 3B Complexity Walls & `Bridge3_E17_20` Sub-`2^64` Tradeoff -/

/-- **Exact `Bridge3_E17_20` Sub-`2^64` Tradeoff (`2 * T ≥ 96 + k_R`)**:
With `L` (`128b`) solving `(L17, L18)` in `O(1)` (`nL ≤ 64`), `R` (`192b`) generating `2^nR`
solutions to `(R17, R18)` at `kR` bits per hit (`time_R = nR + kR`), and `nL + nR ≥ 96`
(yielding `2^32` 4-eq collisions on `{E19, E20}` so ~1 solves `E16 = 0`), total exponent `T`
satisfies `2 * T ≥ 96 + kR` — hence **`kR < 32 ⇒ T < 64`** (e.g. `kR = 0 ⇒ 2^48`, `kR = 18 ⇒ 2^57`)! -/
theorem bridge3_e17_20_sub64_tradeoff (kR nL nR T : Nat)
    (hcoll : nL + nR ≥ 96) (htL : nL ≤ T) (htR : nR + kR ≤ T) :
    2 * T ≥ 96 + kR ∧ (kR ≥ 32 → T ≥ 64) := by
  omega

/-- **Exact 3-List Wagner One-Word Capacity Wall (`T ≥ 64`)**:
In ANY 3-list additive sum `L1 + L2 + L3 = 0` on `160` bits (`E16..E20`), if one list has capacity
`≤ 32` bits (`1` word, as forced universally by `r21_wagner_3way_wall`!), then `m1 + m2 + m3 ≥ 160`
and `m1 ≤ T, m2 ≤ T, m3 ≤ 32` ALWAYS forces **`T ≥ 64`**! -/
theorem wagner_3list_r21_one_word_wall (m1 m2 m3 T : Nat)
    (h1 : m1 ≤ T) (h2 : m2 ≤ T) (h3 : m3 ≤ 32) (hsum : m1 + m2 + m3 ≥ 160) :
    T ≥ 64 := by
  omega

/-- **Exact 4-List Wagner Two-One-Word Capacity Wall (`T ≥ 64`)**:
In ANY 4-list Wagner tree `L1 + L2 + L3 + L4 = 0` on `160` bits (`E16..E20`), if at least TWO lists
have capacity `≤ 32` bits (`1` word each, as forced universally by `r21_wagner_4way_wall`!), then:
- Balanced pairing `(L1, L3)` + `(L2, L4)` on `b` bits forces `4 * T + 64 ≥ 320 ⇒ T ≥ 64`!
- Unbalanced pairing `(L1, L2)` + `(L3, L4)` on `b` bits forces `M12 ≥ 96 ⇒ T ≥ 96`! -/
theorem wagner_4list_r21_two_one_word_wall :
    (∀ m1 m2 m3 m4 M13 M24 b T : Nat,
      m1 ≤ T → m2 ≤ T → m3 ≤ 32 → m4 ≤ 32 →
      M13 ≤ T → M24 ≤ T → M13 + b ≤ m1 + m3 → M24 + b ≤ m2 + m4 →
      M13 + M24 + b ≥ 160 → T ≥ 64) ∧
    (∀ m3 m4 M12 M34 b T : Nat,
      m3 ≤ 32 → m4 ≤ 32 → M12 ≤ T → M34 + b ≤ m3 + m4 →
      M12 + M34 + b ≥ 160 → T ≥ 96) := by
  constructor <;> intros <;> omega

/-- **4-Equation Separation Small-Side Floor (`s ≤ 96 ⇒ mBig ≥ 64`)**:
Even when separating ONLY 4 of 5 equations (`128b`) and generating `2^32` collisions to hit the
5th coupled equation (`Bridge3_21`), a small side of size `s ≤ 96` STILL forces `mBig ≥ 160 - s ≥ 64`
(explaining why `Bridge3_E17_20`'s `s = 128` is strictly required to cross below `2^64`). -/
theorem four_eq_sep_small_side_wall (s b mSmall mBig : Nat)
    (hcap : mSmall + b ≤ s) (h4coll : mSmall + mBig + b ≥ 128 + 32) :
    mBig ≥ 160 - s ∧ (s ≤ 96 → mBig ≥ 64) := by
  omega

/-! ## Section 4: High-Priority Point 2 — `S4Sep21` RIGHT `(R16, R17)` Deep Audit &
Universal `{R17}` 4-Edge Spanning Tree -/

section S4Sep21RightAudit

open StepLeanFirstR21ManifoldBreak (S4Config S4Left S4Right)
open StepLeanFirstR21ManifoldBreak.S4Sep21

private def s4L0 : S4Left := ⟨0#32, 0#32, 0#32⟩

private theorem s4_e8_eq_zero (c : S4Config) (R : S4Right) :
    c.c4 + (a8 c R - temp2 R.a7 c.c6 (~~~c.c4)) = 0#32 := by
  unfold a8
  simp only [BitVec.sub_eq_add_neg]
  calc c.c4 + (temp2 R.a7 c.c6 (~~~c.c4) + -c.c4 + -temp2 R.a7 c.c6 (~~~c.c4))
      = (c.c4 + -c.c4) + (temp2 R.a7 c.c6 (~~~c.c4) + -temp2 R.a7 c.c6 (~~~c.c4)) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem s4_e9_eq_zero (c : S4Config) (R : S4Right) :
    (~~~c.c4) + (a9 c R - temp2 (a8 c R) R.a7 c.c6) = 0#32 := by
  unfold a9
  simp only [BitVec.sub_eq_add_neg]
  calc (~~~c.c4) + (temp2 (a8 c R) R.a7 c.c6 + -(~~~c.c4) + -temp2 (a8 c R) R.a7 c.c6)
      = ((~~~c.c4) + -(~~~c.c4)) +
          (temp2 (a8 c R) R.a7 c.c6 + -temp2 (a8 c R) R.a7 c.c6) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem choose_any_zero_zero (e : Word) : choose e 0#32 0#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_self]

private theorem lowEq_sub_zero_of_lowEq {k : Nat} {a b : Word} (h : lowEq k a b) :
    lowEq k (a - b) 0#32 := by
  have h1 := lowEq_sub' h (lowEq_refl k b)
  rwa [BitVec.sub_self] at h1

private theorem sub_getLsbD_zero (a b : Word) :
    (a - b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := by
  have h1 : (1#32 : Word).getLsbD 0 = true := by decide
  have hlt : (0 : Nat) < 32 := by decide
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.getLsbD_add hlt, BitVec.carry_zero,
    Bool.xor_false, BitVec.getLsbD_add hlt, BitVec.carry_zero, Bool.xor_false, BitVec.getLsbD_not, h1]
  simp only [hlt, decide_true, Bool.true_and]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> rfl

/-- **Positive Identity 4.1 (`W[10]` Zero-`choose` Collapse in `S4Sep21`)**:
Because `e8 = e9 = 0#32` identically in `S4Sep21`, `choose e10 f10 g10 = 0#32` identically in `W[10]`. -/
theorem s4Sep21_w10_zero_choose (c : S4Config) (R : S4Right) :
    w c s4L0 R 10 =
      R.a11 - temp2 R.a10 (a9 c R) (a8 c R) -
        ((R.a7 - (bigSigma0 c.c6 + c.c6)) +
          (bigSigma1 (c.c6 + (R.a10 - temp2 (a9 c R) (a8 c R) R.a7)) + c.coeff 10)) := by
  change R.a11 - temp2 R.a10 (a9 c R) (a8 c R) -
      ((0#32 + (R.a7 - temp2 c.c6 (~~~c.c4) c.c4)) +
        (bigSigma1 (c.c6 + (R.a10 - temp2 (a9 c R) (a8 c R) R.a7)) +
          choose (c.c6 + (R.a10 - temp2 (a9 c R) (a8 c R) R.a7))
            ((~~~c.c4) + (a9 c R - temp2 (a8 c R) R.a7 c.c6))
            (c.c4 + (a8 c R - temp2 R.a7 c.c6 (~~~c.c4))) +
          c.coeff 10)) = _
  rw [s4_e9_eq_zero, s4_e8_eq_zero, choose_any_zero_zero, BitVec.add_zero, BitVec.zero_add,
    show temp2 c.c6 (~~~c.c4) c.c4 = bigSigma0 c.c6 + c.c6 from by
      unfold temp2; rw [majority_comp_outer_n]]

/-- **Positive Identity 4.2 (`W[17]` Strictly Affine `-a10` in `S4Sep21`)**: -/
theorem s4Sep21_w17_linear_a10 (c : S4Config) (R : S4Right) :
    w c s4L0 R 17 = w c s4L0 { R with a10 := 0#32 } 17 - R.a10 := by
  unfold w
  have hh : historyAt c s4L0 R 17 = { historyAt c s4L0 { R with a10 := 0#32 } 17 with x7 := R.a10 } := rfl
  rw [hh]
  exact impliedWord_oldest_n _ _ _ R.a10

/-- **Positive Identity 4.3 (`w9Right` Strictly Affine `+a10` in `S4Sep21`)**: -/
theorem s4Sep21_w9Right_linear_a10 (c : S4Config) (R : S4Right) :
    w9Right c R = w9Right c { R with a10 := 0#32 } + R.a10 := by
  unfold w9Right
  have ha8 : a8 c { R with a10 := 0#32 } = a8 c R := rfl
  have ha9 : a9 c { R with a10 := 0#32 } = a9 c R := rfl
  rw [ha8, ha9]
  simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
  ac_rfl

private theorem ror_lowEq_of_le (r b : Nat) (hr : r ≤ 25) (hb : 1 ≤ b) (hb' : b ≤ 6)
    {x y : Word} (h : lowEq (32 - b) x y) :
    lowEq (7 - b) (BitVec.rotateRight x r) (BitVec.rotateRight y r) := by
  intro i hi
  rw [rotateRight_getLsbD_mod_n x r i (by omega), rotateRight_getLsbD_mod_n y r i (by omega)]
  have hmod : (i + r) % 32 = i + r := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  exact h (i + r) (by omega)

private theorem bigSigma0_lowEq_sub (b : Nat) (hb : 1 ≤ b) (hb' : b ≤ 6)
    {x y : Word} (h : lowEq (32 - b) x y) :
    lowEq (7 - b) (bigSigma0 x) (bigSigma0 y) := by
  unfold bigSigma0
  exact lowEq_xor (lowEq_xor (ror_lowEq_of_le 2 b (by omega) hb hb' h)
    (ror_lowEq_of_le 13 b (by omega) hb hb' h))
    (ror_lowEq_of_le 22 b (by omega) hb hb' h)

private theorem bigSigma1_lowEq_sub (b : Nat) (hb : 1 ≤ b) (hb' : b ≤ 6)
    {x y : Word} (h : lowEq (32 - b) x y) :
    lowEq (7 - b) (bigSigma1 x) (bigSigma1 y) := by
  unfold bigSigma1
  exact lowEq_xor (lowEq_xor (ror_lowEq_of_le 6 b (by omega) hb hb' h)
    (ror_lowEq_of_le 11 b (by omega) hb hb' h))
    (ror_lowEq_of_le 25 b (by omega) hb hb' h)

private theorem smallSigma1_lowEq_sub (b : Nat) (hb : 1 ≤ b) (hb' : b ≤ 6)
    {x y : Word} (h : lowEq (32 - b) x y) :
    lowEq (7 - b) (smallSigma1 x) (smallSigma1 y) := by
  unfold smallSigma1
  refine lowEq_xor (lowEq_xor (ror_lowEq_of_le 17 b (by omega) hb hb' h)
    (ror_lowEq_of_le 19 b (by omega) hb hb' h)) ?_
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  exact h (10 + i) (by omega)

/-- **Positive Sub-Word Decoupling 4.4 (`S4Sep21` `R17` Low-Bit Preservation Under Top-`b`-Bit `a10` Shifts)**:
For `1 ≤ b ≤ 6`, changing ONLY the top `b` bits of `a10` (`lowEq (32 - b) a10' a10`) preserves the
low `7 - b` bits (`lowEq (7 - b)`) of `R17` identically across ALL `S4Config` and ALL `R`! -/
theorem s4Sep21_r17_lowEq_a10 (c : S4Config) (R : S4Right) (a10' : Word)
    (b : Nat) (hb : 1 ≤ b) (hb' : b ≤ 6) (hlo : lowEq (32 - b) a10' R.a10) :
    lowEq (7 - b) (rightPart c 17 { R with a10 := a10' }) (rightPart c 17 R) := by
  let R' : S4Right := { R with a10 := a10' }
  have h17 : lowEq (7 - b) (w c s4L0 R' 17) (w c s4L0 R 17) := by
    rw [s4Sep21_w17_linear_a10 c R', s4Sep21_w17_linear_a10 c R]
    have h0 : w c s4L0 { R' with a10 := 0#32 } 17 = w c s4L0 { R with a10 := 0#32 } 17 := rfl
    rw [h0]
    exact lowEq_sub' (lowEq_refl _ _) (lowEq_mono_n (by omega) hlo)
  have h10 : lowEq (7 - b) (w c s4L0 R' 10) (w c s4L0 R 10) := by
    rw [s4Sep21_w10_zero_choose c R', s4Sep21_w10_zero_choose c R]
    have ha8 : a8 c R' = a8 c R := rfl
    have ha9 : a9 c R' = a9 c R := rfl
    change lowEq (7 - b)
      (R.a11 - temp2 a10' (a9 c R') (a8 c R') -
        ((R.a7 - (bigSigma0 c.c6 + c.c6)) +
          (bigSigma1 (c.c6 + (a10' - temp2 (a9 c R') (a8 c R') R.a7)) + c.coeff 10)))
      (R.a11 - temp2 R.a10 (a9 c R) (a8 c R) -
        ((R.a7 - (bigSigma0 c.c6 + c.c6)) +
          (bigSigma1 (c.c6 + (R.a10 - temp2 (a9 c R) (a8 c R) R.a7)) + c.coeff 10)))
    rw [ha8, ha9]
    have ht2 : lowEq (7 - b) (temp2 a10' (a9 c R) (a8 c R)) (temp2 R.a10 (a9 c R) (a8 c R)) := by
      unfold temp2
      exact lowEq_add' (bigSigma0_lowEq_sub b hb hb' hlo)
        (lowEq_majority (lowEq_mono_n (by omega) hlo) (lowEq_refl _ _) (lowEq_refl _ _))
    have he10 : lowEq (32 - b) (c.c6 + (a10' - temp2 (a9 c R) (a8 c R) R.a7))
        (c.c6 + (R.a10 - temp2 (a9 c R) (a8 c R) R.a7)) :=
      lowEq_add' (lowEq_refl _ _) (lowEq_sub' hlo (lowEq_refl _ _))
    exact lowEq_sub' (lowEq_sub' (lowEq_refl _ _) ht2)
      (lowEq_add' (lowEq_refl _ _) (lowEq_add' (bigSigma1_lowEq_sub b hb hb' he10) (lowEq_refl _ _)))
  have h15 : lowEq (32 - b) (w c s4L0 R' 15) (w c s4L0 R 15) := by
    let h15b := historyAt c s4L0 R 15
    change lowEq (32 - b)
      (impliedWord (c.coeff 15) { h15b with x5 := a10' } (historyOf c.target).x5)
      (impliedWord (c.coeff 15) h15b (historyOf c.target).x5)
    simp only [impliedWord, temp1Base, stateOf, temp2]
    have hh : lowEq (32 - b)
        (h15b.x7 + (h15b.x3 - (bigSigma0 h15b.x4 + majority h15b.x4 a10' h15b.x6)))
        (h15b.x7 + (h15b.x3 - (bigSigma0 h15b.x4 + majority h15b.x4 h15b.x5 h15b.x6))) :=
      lowEq_add' (lowEq_refl _ _) (lowEq_sub' (lowEq_refl _ _)
        (lowEq_add' (lowEq_refl _ _) (lowEq_majority (lowEq_refl _ _) hlo (lowEq_refl _ _))))
    have hf : lowEq (32 - b)
        (a10' + (h15b.x1 - (bigSigma0 h15b.x2 + majority h15b.x2 h15b.x3 h15b.x4)))
        (h15b.x5 + (h15b.x1 - (bigSigma0 h15b.x2 + majority h15b.x2 h15b.x3 h15b.x4))) :=
      lowEq_add' hlo (lowEq_refl _ _)
    have hg : lowEq (32 - b)
        (h15b.x6 + (h15b.x2 - (bigSigma0 h15b.x3 + majority h15b.x3 h15b.x4 a10')))
        (h15b.x6 + (h15b.x2 - (bigSigma0 h15b.x3 + majority h15b.x3 h15b.x4 h15b.x5))) :=
      lowEq_add' (lowEq_refl _ _) (lowEq_sub' (lowEq_refl _ _)
        (lowEq_add' (lowEq_refl _ _) (lowEq_majority (lowEq_refl _ _) (lowEq_refl _ _) hlo)))
    exact lowEq_sub' (lowEq_refl _ _)
      (lowEq_add' hh (lowEq_add' (lowEq_add' (lowEq_refl _ _) (lowEq_choose (lowEq_refl _ _) hf hg))
        (lowEq_refl _ _)))
  unfold rightPart
  exact lowEq_sub' h17 (lowEq_add' (smallSigma1_lowEq_sub b hb hb' h15) h10)

/-! ### 4.2: Universal `{R17}` 4-Edge Spanning Tree Helpers -/

private theorem choose_0x7fffffff_lowEq31 (f1 f2 g1 g2 : Word) (hf : lowEq 31 f1 f2) :
    lowEq 31 (choose 0x7fffffff#32 f1 g1) (choose 0xffffffff#32 f2 g2) := by
  intro i hi
  have h7 : (0x7fffffff#32 : Word).getLsbD i = true := by
    have hall : ∀ j : Fin 32, j.val < 31 → (0x7fffffff#32 : Word).getLsbD j.val = true := by decide
    exact hall ⟨i, by omega⟩ hi
  have hf1 : (0xffffffff#32 : Word).getLsbD i = true := by
    have hall : ∀ j : Fin 32, j.val < 31 → (0xffffffff#32 : Word).getLsbD j.val = true := by decide
    exact hall ⟨i, by omega⟩ hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show i < 32 by omega, decide_true, Bool.true_and, h7, hf1, Bool.not_true,
    Bool.false_and, Bool.xor_false]
  exact hf i hi

private theorem majority_outer_eq_n (a b : Word) : majority a b a = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem s4_r17_mixedDiff2_eq_neg_s1_w15 (c : S4Config)
    (F : Word → Word → S4Right) (x0 x1 y0 y1 : Word)
    (h17 : mixedDiff2 (fun x y => w c s4L0 (F x y) 17) x0 x1 y0 y1 = 0#32)
    (h10 : mixedDiff2 (fun x y => w c s4L0 (F x y) 10) x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => rightPart c 17 (F x y)) x0 x1 y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (w c s4L0 (F x y) 15)) x0 x1 y0 y1 := by
  have hfun : (fun x y => rightPart c 17 (F x y)) =
      fun x y => w c s4L0 (F x y) 17 - (smallSigma1 (w c s4L0 (F x y) 15) + w c s4L0 (F x y) 10) := rfl
  rw [hfun, mixedDiff2_sub_n, mixedDiff2_add_n, h17, h10, BitVec.add_zero, BitVec.zero_sub]

/-- **Universal `{R17}` Edge 1: `(a10, a11)` Coupled Across ALL `S4Config` (`2^256` Targets, All `(c4, c6)`)**. -/
theorem s4Sep21_r17_couples_a10_a11 (c : S4Config) :
    ∃ (a7 a10a a10b a11a a11b a12 a13 : Word),
      mixedDiff2 (fun a10 a11 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a10a a10b a11a a11b ≠ 0#32 := by
  let ht := historyOf c.target
  let Rbase : S4Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
  let a90 : Word := a9 c Rbase
  let a80 : Word := a8 c Rbase
  let a13v : Word := ~~~ht.x7
  let a11a : Word := a90
  let a11b : Word := a11a ^^^ msb
  let a12v : Word := a11a + ht.x6 - bigSigma0 ht.x7 - 0xffffffff#32
  let h15a : History := ⟨ht.x6, ht.x7, a13v, a12v, a11a, 0#32, a90, a80⟩
  let h15b : History := ⟨ht.x6, ht.x7, a13v, a12v, a11b, 0#32, a90, a80⟩
  have he_a : a11a + (ht.x6 - temp2 ht.x7 a13v a12v) = 0xffffffff#32 := by
    simp only [temp2, a13v, majority_comp_left_n, a12v, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a11a + (ht.x6 + (-bigSigma0 ht.x7 + (-a11a + -ht.x6 + bigSigma0 ht.x7 + 0xffffffff#32)))
        = (a11a + -a11a) + (ht.x6 + -ht.x6) + (-bigSigma0 ht.x7 + bigSigma0 ht.x7) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have he_b : a11b + (ht.x6 - temp2 ht.x7 a13v a12v) = 0x7fffffff#32 := by
    change (a11a ^^^ msb) + (ht.x6 - temp2 ht.x7 a13v a12v) = 0x7fffffff#32
    rw [← add_msb_eq_xor_msb_n]
    have hrc : a11a + msb + (ht.x6 - temp2 ht.x7 a13v a12v) =
        (a11a + (ht.x6 - temp2 ht.x7 a13v a12v)) + msb := by ac_rfl
    rw [hrc, he_a]; decide
  let C1 : Word := impliedWord (c.coeff 15) h15a ht.x5
  have hw_a : ∀ x : Word, w c s4L0 ⟨0#32, x, a11a, a12v, a13v⟩ 15 = C1 - x := fun x => by
    change impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5 = C1 - x
    have heval : ∀ z : Word, impliedWord (c.coeff 15) { h15a with x5 := z } ht.x5 =
        ht.x5 - temp2 ht.x6 ht.x7 a13v -
          ((a80 + (a12v - (bigSigma0 a11a + a11a))) +
            (bigSigma1 0xffffffff#32 + (z + (ht.x7 - temp2 a13v a12v a11a)) + c.coeff 15)) := fun z => by
      simp only [impliedWord, temp1Base, stateOf, h15a, he_a, choose_allOnes_n]
      have hm : temp2 a11a z a90 = bigSigma0 a11a + a11a := by
        simp only [temp2, a11a, majority_outer_eq_n]
      rw [hm]
    rw [heval x, show C1 = impliedWord (c.coeff 15) { h15a with x5 := 0#32 } ht.x5 from rfl, heval 0#32]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  let Δ : Word := (bigSigma0 a11b - bigSigma0 a11a) - (bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32)
  have hw_b : ∀ x : Word, lowEq 31 (w c s4L0 ⟨0#32, x, a11b, a12v, a13v⟩ 15) (C1 - x + Δ) := by
    intro x
    have hdiff : lowEq 31
        (impliedWord (c.coeff 15) { h15b with x5 := x } ht.x5 -
         impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5) Δ := by
      have ha11_l31 : lowEq 31 a11b a11a := lowEq31_xor_msb_n a11a
      have hmaj : lowEq 31 (majority a11b x a90) (majority a11a x a90) :=
        lowEq_majority ha11_l31 (lowEq_refl 31 x) (lowEq_refl 31 a90)
      have hf : lowEq 31 (x + (ht.x7 - temp2 a13v a12v a11b)) (x + (ht.x7 - temp2 a13v a12v a11a)) :=
        lowEq_add' (lowEq_refl 31 x) (lowEq_sub' (lowEq_refl 31 ht.x7)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) ha11_l31)))
      have hch := choose_0x7fffffff_lowEq31 _ _
        (a90 + (a13v - temp2 a12v a11b x)) (a90 + (a13v - temp2 a12v a11a x)) hf
      have hsub : impliedWord (c.coeff 15) { h15b with x5 := x } ht.x5 -
          impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5 =
          Δ + (majority a11b x a90 - majority a11a x a90) -
            (choose 0x7fffffff#32 (x + (ht.x7 - temp2 a13v a12v a11b)) (a90 + (a13v - temp2 a12v a11b x)) -
             choose 0xffffffff#32 (x + (ht.x7 - temp2 a13v a12v a11a)) (a90 + (a13v - temp2 a12v a11a x))) := by
        simp only [impliedWord, temp1Base, stateOf, h15b, h15a, he_b, he_a, Δ]
        change (ht.x5 - temp2 ht.x6 ht.x7 a13v -
            (a80 + (a12v - (bigSigma0 a11b + majority a11b x a90)) +
              (bigSigma1 0x7fffffff#32 + choose 0x7fffffff#32 (x + (ht.x7 - temp2 a13v a12v a11b))
                (a90 + (a13v - temp2 a12v a11b x)) + c.coeff 15))) -
          (ht.x5 - temp2 ht.x6 ht.x7 a13v -
            (a80 + (a12v - (bigSigma0 a11a + majority a11a x a90)) +
              (bigSigma1 0xffffffff#32 + choose 0xffffffff#32 (x + (ht.x7 - temp2 a13v a12v a11a))
                (a90 + (a13v - temp2 a12v a11a x)) + c.coeff 15))) = _
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc ht.x5 + -temp2 ht.x6 ht.x7 a13v +
              (-a80 + (-a12v + (bigSigma0 a11b + majority a11b x a90)) +
                (-bigSigma1 0x7fffffff#32 + -choose 0x7fffffff#32 (x + (ht.x7 + -temp2 a13v a12v a11b))
                  (a90 + (a13v + -temp2 a12v a11b x)) + -c.coeff 15)) +
              (-ht.x5 + temp2 ht.x6 ht.x7 a13v +
                (a80 + (a12v + (-bigSigma0 a11a + -majority a11a x a90)) +
                  (bigSigma1 0xffffffff#32 + choose 0xffffffff#32 (x + (ht.x7 + -temp2 a13v a12v a11a))
                    (a90 + (a13v + -temp2 a12v a11a x)) + c.coeff 15)))
            = (ht.x5 + -ht.x5) + (-temp2 ht.x6 ht.x7 a13v + temp2 ht.x6 ht.x7 a13v) +
              (-a80 + a80) + (-a12v + a12v) + (-c.coeff 15 + c.coeff 15) +
              (bigSigma0 a11b + -bigSigma0 a11a + (-bigSigma1 0x7fffffff#32 + bigSigma1 0xffffffff#32) +
                (majority a11b x a90 + -majority a11a x a90) +
                (-choose 0x7fffffff#32 (x + (ht.x7 + -temp2 a13v a12v a11b)) (a90 + (a13v + -temp2 a12v a11b x)) +
                  choose 0xffffffff#32 (x + (ht.x7 + -temp2 a13v a12v a11a)) (a90 + (a13v + -temp2 a12v a11a x)))) := by ac_rfl
          _ = _ := by
              rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg,
                BitVec.add_left_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add,
                BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rw [hsub]
      simpa only [BitVec.add_zero, BitVec.sub_zero] using
        lowEq_sub' (lowEq_add' (lowEq_refl 31 Δ) (lowEq_sub_zero_of_lowEq hmaj)) (lowEq_sub_zero_of_lowEq hch)
    have hadd := lowEq_add' (lowEq_refl 31 (C1 - x)) hdiff
    have hcancel : (C1 - x) + (w c s4L0 ⟨0#32, x, a11b, a12v, a13v⟩ 15 - w c s4L0 ⟨0#32, x, a11a, a12v, a13v⟩ 15) =
        w c s4L0 ⟨0#32, x, a11b, a12v, a13v⟩ 15 := by
      rw [← hw_a x, BitVec.add_comm, BitVec.sub_add_cancel]
    change lowEq 31 ((C1 - x) + (w c s4L0 ⟨0#32, x, a11b, a12v, a13v⟩ 15 - w c s4L0 ⟨0#32, x, a11a, a12v, a13v⟩ 15))
      (C1 - x + Δ) at hadd
    rwa [hcancel] at hadd
  let x0 : Word := C1
  let x1 : Word := C1 - 0x00010000#32
  refine ⟨0#32, x0, x1, a11a, a11b, a12v, a13v, ?_⟩
  have h17 : mixedDiff2 (fun x y => w c s4L0 ⟨0#32, x, y, a12v, a13v⟩ 17) x0 x1 a11a a11b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨0#32, x, y, a12v, a13v⟩ 17) =
        fun x y => w c s4L0 ⟨0#32, 0#32, y, a12v, a13v⟩ 17 - x := funext fun x => funext fun y =>
      s4Sep21_w17_linear_a10 c ⟨0#32, x, y, a12v, a13v⟩
    rw [hfun, mixedDiff2_sub_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.sub_self]
  have h10 : mixedDiff2 (fun x y => w c s4L0 ⟨0#32, x, y, a12v, a13v⟩ 10) x0 x1 a11a a11b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨0#32, x, y, a12v, a13v⟩ 10) =
        fun x y => y + w c s4L0 ⟨0#32, x, 0#32, a12v, a13v⟩ 10 := funext fun x => funext fun y => by
      unfold w; exact impliedWord_next_add_n _ _ y
    rw [hfun, mixedDiff2_add_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.add_zero]
  rw [s4_r17_mixedDiff2_eq_neg_s1_w15 c (fun x y => ⟨0#32, x, y, a12v, a13v⟩) x0 x1 a11a a11b h17 h10]
  apply neg_ne_zero_n
  intro hzero
  have hcx0 : C1 - x0 = 0#32 := BitVec.sub_self C1
  have hcx1 : C1 - x1 = 0x00010000#32 := by
    simp only [x1, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc C1 + (-C1 + 0x00010000#32) = (C1 + -C1) + 0x00010000#32 := by ac_rfl
      _ = 0x00010000#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hs1_11 := smallSigma1_lowEq12_of_lowEq31_n (hw_b x1)
  have hs1_01 := smallSigma1_lowEq12_of_lowEq31_n (hw_b x0)
  rw [hcx1] at hs1_11; rw [hcx0, BitVec.zero_add] at hs1_01
  have hlow12 : lowEq 12 (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
      (smallSigma1 Δ - smallSigma1 0#32)) 0#32 := by
    have hre : smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
        (smallSigma1 Δ - smallSigma1 0#32) =
        smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
          smallSigma1 Δ + smallSigma1 0#32 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hmd : lowEq 12
        (mixedDiff2 (fun x y => smallSigma1 (w c s4L0 ⟨0#32, x, y, a12v, a13v⟩ 15)) x0 x1 a11a a11b)
        (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
          (smallSigma1 Δ - smallSigma1 0#32)) := by
      rw [hre]; unfold mixedDiff2; dsimp only
      rw [hw_a x1, hw_a x0, hcx1, hcx0]
      exact lowEq_add' (lowEq_sub' (lowEq_sub' hs1_11 (lowEq_refl 12 _)) hs1_01) (lowEq_refl 12 _)
    rw [hzero] at hmd; exact lowEq_symm_n hmd
  rcases bigSigma0_xor_msb_cases a11a with ⟨s9, s18, s29, hS0⟩
  have hcS1 : -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32) = 0x02100040#32 := by decide
  have hΔeq : Δ = 0x02100040#32 +
      (if s9 then -(0x00000200#32 : Word) else 0x00000200#32) +
      (if s18 then -(0x00040000#32 : Word) else 0x00040000#32) +
      (if s29 then -(0x20000000#32 : Word) else 0x20000000#32) := by
    simp only [Δ, a11b, hS0, BitVec.sub_eq_add_neg] at *
    have h1 : -(bigSigma1 0x7fffffff#32 + -bigSigma1 0xffffffff#32) = 0x02100040#32 := hcS1
    rw [h1]; ac_rfl
  rw [hΔeq] at hlow12
  exact s1_8deltas_low12_ne s9 s18 s29 hlow12

/-- **Universal `{R17}` Edge 2: `(a10, a12)` Coupled Across ALL `S4Config` (`2^256` Targets, All `(c4, c6)`)**. -/
theorem s4Sep21_r17_couples_a10_a12 (c : S4Config) :
    ∃ (a7 a10a a10b a11 a12a a12b a13 : Word),
      mixedDiff2 (fun a10 a12 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a10a a10b a12a a12b ≠ 0#32 := by
  let ht := historyOf c.target
  let Rbase : S4Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
  let a90 : Word := a9 c Rbase
  let a80 : Word := a8 c Rbase
  let a13v : Word := ~~~ht.x7
  let a11v : Word := a90
  let a12a : Word := a11v + ht.x6 - bigSigma0 ht.x7 - 0xffffffff#32
  let a12b : Word := a12a ^^^ msb
  let h15a : History := ⟨ht.x6, ht.x7, a13v, a12a, a11v, 0#32, a90, a80⟩
  let h15b : History := ⟨ht.x6, ht.x7, a13v, a12b, a11v, 0#32, a90, a80⟩
  have he_a : a11v + (ht.x6 - temp2 ht.x7 a13v a12a) = 0xffffffff#32 := by
    simp only [temp2, a13v, majority_comp_left_n, a12a, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a11v + (ht.x6 + (-bigSigma0 ht.x7 + (-a11v + -ht.x6 + bigSigma0 ht.x7 + 0xffffffff#32)))
        = (a11v + -a11v) + (ht.x6 + -ht.x6) + (-bigSigma0 ht.x7 + bigSigma0 ht.x7) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have he_b : a11v + (ht.x6 - temp2 ht.x7 a13v a12b) = 0x7fffffff#32 := by
    simp only [temp2, a13v, majority_comp_left_n]
    change a11v + (ht.x6 - (bigSigma0 ht.x7 + (a12a ^^^ msb))) = 0x7fffffff#32
    rw [← add_msb_eq_xor_msb_n]
    have hneg : -msb = msb := by decide
    have hrc : a11v + (ht.x6 - (bigSigma0 ht.x7 + (a12a + msb))) =
        (a11v + (ht.x6 - (bigSigma0 ht.x7 + a12a))) + msb := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
    have he_a' : a11v + (ht.x6 - (bigSigma0 ht.x7 + a12a)) = 0xffffffff#32 := by
      simpa only [temp2, a13v, majority_comp_left_n] using he_a
    rw [hrc, he_a']; decide
  let C1 : Word := impliedWord (c.coeff 15) h15a ht.x5
  have hw_a : ∀ x : Word, w c s4L0 ⟨0#32, x, a11v, a12a, a13v⟩ 15 = C1 - x := fun x => by
    change impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5 = C1 - x
    have heval : ∀ z : Word, impliedWord (c.coeff 15) { h15a with x5 := z } ht.x5 =
        ht.x5 - temp2 ht.x6 ht.x7 a13v -
          ((a80 + (a12a - (bigSigma0 a11v + a11v))) +
            (bigSigma1 0xffffffff#32 + (z + (ht.x7 - temp2 a13v a12a a11v)) + c.coeff 15)) := fun z => by
      simp only [impliedWord, temp1Base, stateOf, h15a, he_a, choose_allOnes_n]
      have hm : temp2 a11v z a90 = bigSigma0 a11v + a11v := by
        simp only [temp2, a11v, majority_outer_eq_n]
      rw [hm]
    rw [heval x, show C1 = impliedWord (c.coeff 15) { h15a with x5 := 0#32 } ht.x5 from rfl, heval 0#32]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hcS1 : -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32) = 0x02100040#32 := by decide
  have hw_b : ∀ x : Word, lowEq 31 (w c s4L0 ⟨0#32, x, a11v, a12b, a13v⟩ 15) (C1 - x + 0x02100040#32) := by
    intro x
    have hdiff : lowEq 31
        (impliedWord (c.coeff 15) { h15b with x5 := x } ht.x5 -
         impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5) 0x02100040#32 := by
      have ha12_l31 : lowEq 31 a12b a12a := lowEq31_xor_msb_n a12a
      have hf : lowEq 31 (x + (ht.x7 - temp2 a13v a12b a11v)) (x + (ht.x7 - temp2 a13v a12a a11v)) :=
        lowEq_add' (lowEq_refl 31 x) (lowEq_sub' (lowEq_refl 31 ht.x7)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) ha12_l31 (lowEq_refl 31 _))))
      have hch := choose_0x7fffffff_lowEq31 _ _
        (a90 + (a13v - temp2 a12b a11v x)) (a90 + (a13v - temp2 a12a a11v x)) hf
      have hsub : impliedWord (c.coeff 15) { h15b with x5 := x } ht.x5 -
          impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5 =
          -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32) - (a12b - a12a) -
            (choose 0x7fffffff#32 (x + (ht.x7 - temp2 a13v a12b a11v)) (a90 + (a13v - temp2 a12b a11v x)) -
             choose 0xffffffff#32 (x + (ht.x7 - temp2 a13v a12a a11v)) (a90 + (a13v - temp2 a12a a11v x))) := by
        simp only [impliedWord, temp1Base, stateOf, h15b, h15a, he_b, he_a]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc ht.x5 + -temp2 ht.x6 ht.x7 a13v +
              (-a80 + (-a12b + temp2 a11v x a90) +
                (-bigSigma1 0x7fffffff#32 + -choose 0x7fffffff#32 (x + (ht.x7 + -temp2 a13v a12b a11v))
                  (a90 + (a13v + -temp2 a12b a11v x)) + -c.coeff 15)) +
              (-ht.x5 + temp2 ht.x6 ht.x7 a13v +
                (a80 + (a12a + -temp2 a11v x a90) +
                  (bigSigma1 0xffffffff#32 + choose 0xffffffff#32 (x + (ht.x7 + -temp2 a13v a12a a11v))
                    (a90 + (a13v + -temp2 a12a a11v x)) + c.coeff 15)))
            = (ht.x5 + -ht.x5) + (-temp2 ht.x6 ht.x7 a13v + temp2 ht.x6 ht.x7 a13v) +
              (-a80 + a80) + (temp2 a11v x a90 + -temp2 a11v x a90) + (-c.coeff 15 + c.coeff 15) +
              ((-bigSigma1 0x7fffffff#32 + bigSigma1 0xffffffff#32) + (-a12b + a12a) +
                (-choose 0x7fffffff#32 (x + (ht.x7 + -temp2 a13v a12b a11v)) (a90 + (a13v + -temp2 a12b a11v x)) +
                  choose 0xffffffff#32 (x + (ht.x7 + -temp2 a13v a12a a11v)) (a90 + (a13v + -temp2 a12a a11v x)))) := by ac_rfl
          _ = _ := by
              rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg,
                BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add,
                BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rw [hsub, hcS1]
      simpa only [BitVec.sub_zero] using
        lowEq_sub' (lowEq_sub' (lowEq_refl 31 0x02100040#32) (lowEq_sub_zero_of_lowEq ha12_l31))
          (lowEq_sub_zero_of_lowEq hch)
    have hadd := lowEq_add' (lowEq_refl 31 (C1 - x)) hdiff
    have hcancel : (C1 - x) + (w c s4L0 ⟨0#32, x, a11v, a12b, a13v⟩ 15 - w c s4L0 ⟨0#32, x, a11v, a12a, a13v⟩ 15) =
        w c s4L0 ⟨0#32, x, a11v, a12b, a13v⟩ 15 := by
      rw [← hw_a x, BitVec.add_comm, BitVec.sub_add_cancel]
    change lowEq 31 ((C1 - x) + (w c s4L0 ⟨0#32, x, a11v, a12b, a13v⟩ 15 - w c s4L0 ⟨0#32, x, a11v, a12a, a13v⟩ 15))
      (C1 - x + 0x02100040#32) at hadd
    rwa [hcancel] at hadd
  let x0 : Word := C1
  let x1 : Word := C1 - 0x00010000#32
  refine ⟨0#32, x0, x1, a11v, a12a, a12b, a13v, ?_⟩
  have h17 : mixedDiff2 (fun x y => w c s4L0 ⟨0#32, x, a11v, y, a13v⟩ 17) x0 x1 a12a a12b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨0#32, x, a11v, y, a13v⟩ 17) =
        fun x y => w c s4L0 ⟨0#32, 0#32, a11v, y, a13v⟩ 17 - x := funext fun x => funext fun y =>
      s4Sep21_w17_linear_a10 c ⟨0#32, x, a11v, y, a13v⟩
    rw [hfun, mixedDiff2_sub_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.sub_self]
  have h10 : mixedDiff2 (fun x y => w c s4L0 ⟨0#32, x, a11v, y, a13v⟩ 10) x0 x1 a12a a12b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨0#32, x, a11v, y, a13v⟩ 10) =
        fun x _ => w c s4L0 ⟨0#32, x, a11v, 0#32, a13v⟩ 10 := rfl
    rw [hfun, mixedDiff2_left_only_n]
  rw [s4_r17_mixedDiff2_eq_neg_s1_w15 c (fun x y => ⟨0#32, x, a11v, y, a13v⟩) x0 x1 a12a a12b h17 h10]
  apply neg_ne_zero_n
  intro hzero
  have hcx0 : C1 - x0 = 0#32 := BitVec.sub_self C1
  have hcx1 : C1 - x1 = 0x00010000#32 := by
    simp only [x1, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc C1 + (-C1 + 0x00010000#32) = (C1 + -C1) + 0x00010000#32 := by ac_rfl
      _ = 0x00010000#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hs1_11 := smallSigma1_lowEq12_of_lowEq31_n (hw_b x1)
  have hs1_01 := smallSigma1_lowEq12_of_lowEq31_n (hw_b x0)
  rw [hcx1] at hs1_11; rw [hcx0, BitVec.zero_add] at hs1_01
  have hre : smallSigma1 (0x00010000#32 + 0x02100040#32) - smallSigma1 0x00010000#32 -
      (smallSigma1 0x02100040#32 - smallSigma1 0#32) =
      smallSigma1 (0x00010000#32 + 0x02100040#32) - smallSigma1 0x00010000#32 -
        smallSigma1 0x02100040#32 + smallSigma1 0#32 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hmd : lowEq 12
      (mixedDiff2 (fun x y => smallSigma1 (w c s4L0 ⟨0#32, x, a11v, y, a13v⟩ 15)) x0 x1 a12a a12b)
      (smallSigma1 (0x00010000#32 + 0x02100040#32) - smallSigma1 0x00010000#32 -
        (smallSigma1 0x02100040#32 - smallSigma1 0#32)) := by
    rw [hre]; unfold mixedDiff2; dsimp only
    rw [hw_a x1, hw_a x0, hcx1, hcx0]
    exact lowEq_add' (lowEq_sub' (lowEq_sub' hs1_11 (lowEq_refl 12 _)) hs1_01) (lowEq_refl 12 _)
  rw [hzero] at hmd
  exact s1_delta_d12_low12_ne (lowEq_symm_n hmd)

/-- **Universal `{R17}` Edge 3: `(a10, a13)` Coupled Across ALL `S4Config` (`2^256` Targets, All `(c4, c6)`)**. -/
theorem s4Sep21_r17_couples_a10_a13 (c : S4Config) :
    ∃ (a7 a10a a10b a11 a12 a13a a13b : Word),
      mixedDiff2 (fun a10 a13 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a10a a10b a13a a13b ≠ 0#32 := by
  let ht := historyOf c.target
  let Rbase : S4Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
  let a90 : Word := a9 c Rbase
  let a80 : Word := a8 c Rbase
  let a12v : Word := ~~~ht.x7
  let a11v : Word := a90
  let a13a : Word := a11v + ht.x6 - bigSigma0 ht.x7 - 0xffffffff#32
  let a13b : Word := a13a ^^^ msb
  let h15a : History := ⟨ht.x6, ht.x7, a13a, a12v, a11v, 0#32, a90, a80⟩
  let h15b : History := ⟨ht.x6, ht.x7, a13b, a12v, a11v, 0#32, a90, a80⟩
  have he_a : a11v + (ht.x6 - temp2 ht.x7 a13a a12v) = 0xffffffff#32 := by
    simp only [temp2, a12v, majority_comp_right_n, a13a, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a11v + (ht.x6 + (-bigSigma0 ht.x7 + (-a11v + -ht.x6 + bigSigma0 ht.x7 + 0xffffffff#32)))
        = (a11v + -a11v) + (ht.x6 + -ht.x6) + (-bigSigma0 ht.x7 + bigSigma0 ht.x7) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have he_b : a11v + (ht.x6 - temp2 ht.x7 a13b a12v) = 0x7fffffff#32 := by
    simp only [temp2, a12v, majority_comp_right_n]
    change a11v + (ht.x6 - (bigSigma0 ht.x7 + (a13a ^^^ msb))) = 0x7fffffff#32
    rw [← add_msb_eq_xor_msb_n]
    have hneg : -msb = msb := by decide
    have hrc : a11v + (ht.x6 - (bigSigma0 ht.x7 + (a13a + msb))) =
        (a11v + (ht.x6 - (bigSigma0 ht.x7 + a13a))) + msb := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
    have he_a' : a11v + (ht.x6 - (bigSigma0 ht.x7 + a13a)) = 0xffffffff#32 := by
      simpa only [temp2, a12v, majority_comp_right_n] using he_a
    rw [hrc, he_a']; decide
  let C1 : Word := impliedWord (c.coeff 15) h15a ht.x5
  have hw_a : ∀ x : Word, w c s4L0 ⟨0#32, x, a11v, a12v, a13a⟩ 15 = C1 - x := fun x => by
    change impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5 = C1 - x
    have heval : ∀ z : Word, impliedWord (c.coeff 15) { h15a with x5 := z } ht.x5 =
        ht.x5 - temp2 ht.x6 ht.x7 a13a -
          ((a80 + (a12v - (bigSigma0 a11v + a11v))) +
            (bigSigma1 0xffffffff#32 + (z + (ht.x7 - temp2 a13a a12v a11v)) + c.coeff 15)) := fun z => by
      simp only [impliedWord, temp1Base, stateOf, h15a, he_a, choose_allOnes_n]
      have hm : temp2 a11v z a90 = bigSigma0 a11v + a11v := by
        simp only [temp2, a11v, majority_outer_eq_n]
      rw [hm]
    rw [heval x, show C1 = impliedWord (c.coeff 15) { h15a with x5 := 0#32 } ht.x5 from rfl, heval 0#32]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  let Δ : Word := (bigSigma0 a13b - bigSigma0 a13a) - (bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32)
  have hw_b : ∀ x : Word, lowEq 31 (w c s4L0 ⟨0#32, x, a11v, a12v, a13b⟩ 15) (C1 - x + Δ) := by
    intro x
    have hdiff : lowEq 31
        (impliedWord (c.coeff 15) { h15b with x5 := x } ht.x5 -
         impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5) Δ := by
      have ha13_l31 : lowEq 31 a13b a13a := lowEq31_xor_msb_n a13a
      have hm0 : lowEq 31 (majority ht.x6 ht.x7 a13b) (majority ht.x6 ht.x7 a13a) :=
        lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) ha13_l31
      have hm2 : lowEq 31 (majority a13b a12v a11v) (majority a13a a12v a11v) :=
        lowEq_majority ha13_l31 (lowEq_refl 31 _) (lowEq_refl 31 _)
      have hch_b : lowEq 31
          (choose 0x7fffffff#32 (x + (ht.x7 - (bigSigma0 a13b + majority a13b a12v a11v)))
            (a90 + (a13b - temp2 a12v a11v x)))
          (x + (ht.x7 - (bigSigma0 a13b + majority a13b a12v a11v))) := by
        simpa only [choose_allOnes_n] using
          choose_0x7fffffff_lowEq31 _ _ (a90 + (a13b - temp2 a12v a11v x)) 0#32 (lowEq_refl 31 _)
      have hsub : impliedWord (c.coeff 15) { h15b with x5 := x } ht.x5 -
          impliedWord (c.coeff 15) { h15a with x5 := x } ht.x5 =
          Δ - (majority ht.x6 ht.x7 a13b - majority ht.x6 ht.x7 a13a) +
            (majority a13b a12v a11v - majority a13a a12v a11v) -
            (choose 0x7fffffff#32 (x + (ht.x7 - (bigSigma0 a13b + majority a13b a12v a11v)))
              (a90 + (a13b - temp2 a12v a11v x)) -
             (x + (ht.x7 - (bigSigma0 a13b + majority a13b a12v a11v)))) := by
        have halg : ∀ t5 s06 m6b m6a a8 a12 t11 s1b s1a chB k xw t7 s013b s013a m13b m13a : Word,
            (t5 - (s06 + m6b) - ((a8 + (a12 - t11)) + (s1b + chB + k))) -
            (t5 - (s06 + m6a) - ((a8 + (a12 - t11)) + (s1a + (xw + (t7 - (s013a + m13a))) + k))) =
            ((s013b - s013a) - (s1b - s1a)) - (m6b - m6a) + (m13b - m13a) -
              (chB - (xw + (t7 - (s013b + m13b)))) := by
          intro t5 s06 m6b m6a a8 a12 t11 s1b s1a chB k xw t7 s013b s013a m13b m13a
          have hStep1 : ∀ A B C D : Word, (A - B) - (C - D) = (A - C) - (B - D) := fun A B C D => by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
          have hStep2 : ∀ X A B : Word, (X - A) - (X - B) = -(A - B) := fun X A B => by
            rw [hStep1, BitVec.sub_self, BitVec.zero_sub]
          have hStep3 : ∀ X A B : Word, (X + A) - (X + B) = A - B := fun X A B => by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
            calc X + A + (-X + -B) = (X + -X) + (A + -B) := by ac_rfl
              _ = A + -B := by rw [BitVec.add_right_neg, BitVec.zero_add]
          have hStep4 : ∀ A B K : Word, (A + K) - (B + K) = A - B := fun A B K => by
            rw [BitVec.add_comm A K, BitVec.add_comm B K]; exact hStep3 K A B
          rw [hStep1, hStep2 t5 (s06 + m6b) (s06 + m6a), hStep3 s06 m6b m6a,
            hStep3 (a8 + (a12 - t11)), hStep4 (s1b + chB) (s1a + (xw + (t7 - (s013a + m13a)))) k]
          have hStep5 : ∀ M S1b S1a ChB fA S0b S0a M13b M13a : Word,
              -M - ((S1b + ChB) - (S1a + (fA - (S0a + M13a)))) =
                ((S0b - S0a) - (S1b - S1a)) - M + (M13b - M13a) - (ChB - (fA - (S0b + M13b))) := by
            intro M S1b S1a ChB fA S0b S0a M13b M13a
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            calc -M + ((-S1b + -ChB) + (S1a + (fA + (-S0a + -M13a))))
                = (S0b + -S0b) + (M13b + -M13b) +
                  (-M + ((-S1b + -ChB) + (S1a + (fA + (-S0a + -M13a))))) := by
                    rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
              _ = (S0b + -S0a + (-S1b + S1a) + -M + (M13b + -M13a) + (-ChB + (fA + (-S0b + -M13b)))) := by ac_rfl
          have hassoc : ∀ A B C : Word, A + (B - C) = (A + B) - C := fun A B C => by
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
          rw [hassoc xw t7 (s013a + m13a), hassoc xw t7 (s013b + m13b)]
          exact hStep5 (m6b - m6a) s1b s1a chB (xw + t7) s013b s013a m13b m13a
        simp only [impliedWord, temp1Base, stateOf, h15b, h15a]
        rw [he_b, he_a, choose_allOnes_n]
        exact halg ht.x5 (bigSigma0 ht.x6) (majority ht.x6 ht.x7 a13b) (majority ht.x6 ht.x7 a13a)
          a80 a12v (temp2 a11v x a90) (bigSigma1 0x7fffffff#32) (bigSigma1 0xffffffff#32)
          (choose 0x7fffffff#32 (x + (ht.x7 - (bigSigma0 a13b + majority a13b a12v a11v)))
            (a90 + (a13b - temp2 a12v a11v x)))
          (c.coeff 15) x ht.x7 (bigSigma0 a13b) (bigSigma0 a13a) (majority a13b a12v a11v) (majority a13a a12v a11v)
      rw [hsub]
      simpa only [BitVec.add_zero, BitVec.sub_zero] using
        lowEq_sub' (lowEq_add' (lowEq_sub' (lowEq_refl 31 Δ) (lowEq_sub_zero_of_lowEq hm0))
          (lowEq_sub_zero_of_lowEq hm2)) (lowEq_sub_zero_of_lowEq hch_b)
    have hadd := lowEq_add' (lowEq_refl 31 (C1 - x)) hdiff
    have hcancel : (C1 - x) + (w c s4L0 ⟨0#32, x, a11v, a12v, a13b⟩ 15 - w c s4L0 ⟨0#32, x, a11v, a12v, a13a⟩ 15) =
        w c s4L0 ⟨0#32, x, a11v, a12v, a13b⟩ 15 := by
      rw [← hw_a x, BitVec.add_comm, BitVec.sub_add_cancel]
    change lowEq 31 ((C1 - x) + (w c s4L0 ⟨0#32, x, a11v, a12v, a13b⟩ 15 - w c s4L0 ⟨0#32, x, a11v, a12v, a13a⟩ 15))
      (C1 - x + Δ) at hadd
    rwa [hcancel] at hadd
  let x0 : Word := C1
  let x1 : Word := C1 - 0x00010000#32
  refine ⟨0#32, x0, x1, a11v, a12v, a13a, a13b, ?_⟩
  have h17 : mixedDiff2 (fun x y => w c s4L0 ⟨0#32, x, a11v, a12v, y⟩ 17) x0 x1 a13a a13b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨0#32, x, a11v, a12v, y⟩ 17) =
        fun x y => w c s4L0 ⟨0#32, 0#32, a11v, a12v, y⟩ 17 - x := funext fun x => funext fun y =>
      s4Sep21_w17_linear_a10 c ⟨0#32, x, a11v, a12v, y⟩
    rw [hfun, mixedDiff2_sub_n, mixedDiff2_right_only_n, mixedDiff2_left_only_n, BitVec.sub_self]
  have h10 : mixedDiff2 (fun x y => w c s4L0 ⟨0#32, x, a11v, a12v, y⟩ 10) x0 x1 a13a a13b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨0#32, x, a11v, a12v, y⟩ 10) =
        fun x _ => w c s4L0 ⟨0#32, x, a11v, a12v, 0#32⟩ 10 := rfl
    rw [hfun, mixedDiff2_left_only_n]
  rw [s4_r17_mixedDiff2_eq_neg_s1_w15 c (fun x y => ⟨0#32, x, a11v, a12v, y⟩) x0 x1 a13a a13b h17 h10]
  apply neg_ne_zero_n
  intro hzero
  have hcx0 : C1 - x0 = 0#32 := BitVec.sub_self C1
  have hcx1 : C1 - x1 = 0x00010000#32 := by
    simp only [x1, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc C1 + (-C1 + 0x00010000#32) = (C1 + -C1) + 0x00010000#32 := by ac_rfl
      _ = 0x00010000#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hs1_11 := smallSigma1_lowEq12_of_lowEq31_n (hw_b x1)
  have hs1_01 := smallSigma1_lowEq12_of_lowEq31_n (hw_b x0)
  rw [hcx1] at hs1_11; rw [hcx0, BitVec.zero_add] at hs1_01
  have hlow12 : lowEq 12 (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
      (smallSigma1 Δ - smallSigma1 0#32)) 0#32 := by
    have hre : smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
        (smallSigma1 Δ - smallSigma1 0#32) =
        smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
          smallSigma1 Δ + smallSigma1 0#32 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hmd : lowEq 12
        (mixedDiff2 (fun x y => smallSigma1 (w c s4L0 ⟨0#32, x, a11v, a12v, y⟩ 15)) x0 x1 a13a a13b)
        (smallSigma1 (0x00010000#32 + Δ) - smallSigma1 0x00010000#32 -
          (smallSigma1 Δ - smallSigma1 0#32)) := by
      rw [hre]; unfold mixedDiff2; dsimp only
      rw [hw_a x1, hw_a x0, hcx1, hcx0]
      exact lowEq_add' (lowEq_sub' (lowEq_sub' hs1_11 (lowEq_refl 12 _)) hs1_01) (lowEq_refl 12 _)
    rw [hzero] at hmd; exact lowEq_symm_n hmd
  rcases bigSigma0_xor_msb_cases a13a with ⟨s9, s18, s29, hS0⟩
  have hcS1 : -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32) = 0x02100040#32 := by decide
  have hΔeq : Δ = 0x02100040#32 +
      (if s9 then -(0x00000200#32 : Word) else 0x00000200#32) +
      (if s18 then -(0x00040000#32 : Word) else 0x00040000#32) +
      (if s29 then -(0x20000000#32 : Word) else 0x20000000#32) := by
    simp only [Δ, a13b, hS0, BitVec.sub_eq_add_neg] at *
    have h1 : -(bigSigma1 0x7fffffff#32 + -bigSigma1 0xffffffff#32) = 0x02100040#32 := hcS1
    rw [h1]; ac_rfl
  rw [hΔeq] at hlow12
  exact s1_8deltas_low12_ne s9 s18 s29 hlow12

/-! ### 4.3: Universal `{R17}` Edge 4 (`(a7, a12)`) via 5-Bit `mk_a7` Bit-0 Parity Separation -/

private def mkA7 (d5 : BitVec 5) : Word :=
  let w : Word := d5.zeroExtend 32
  ((w &&& 7#32) <<< 19) ||| (((w >>> 3) &&& 3#32) <<< 11)

private theorem mkA7_lowEq11_zero (d5 : BitVec 5) : lowEq 11 (mkA7 d5) 0#32 := by
  intro i hi
  have hall : ∀ (d : BitVec 5) (j : Fin 11), (mkA7 d).getLsbD j.val = (0#32 : Word).getLsbD j.val := by decide
  exact hall d5 ⟨i, hi⟩

private theorem mkA7_bigSigma0_lowEq11 (d5 : BitVec 5) :
    lowEq 11 (bigSigma0 (mkA7 d5)) ((d5.zeroExtend 32) <<< 6) := by
  intro i hi
  have hall : ∀ (d : BitVec 5) (j : Fin 11),
      (bigSigma0 (mkA7 d)).getLsbD j.val = ((d.zeroExtend 32) <<< 6).getLsbD j.val := by decide
  exact hall d5 ⟨i, hi⟩

private theorem a8_mkA7_lowEq11 (c : S4Config) (d5 : BitVec 5) :
    lowEq 11 (a8 c ⟨mkA7 d5, 0#32, 0#32, 0#32, 0#32⟩)
      (a8 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ + ((d5.zeroExtend 32) <<< 6)) := by
  unfold a8 temp2
  have hm := lowEq_majority (mkA7_lowEq11_zero d5) (lowEq_refl 11 c.c6) (lowEq_refl 11 (~~~c.c4))
  have hs := mkA7_bigSigma0_lowEq11 d5
  have h0 : bigSigma0 0#32 = 0#32 := by decide
  have h1 := lowEq_sub' (lowEq_add' hs hm) (lowEq_refl 11 c.c4)
  have hre : (d5.zeroExtend 32 <<< 6) + majority 0#32 c.c6 (~~~c.c4) - c.c4 =
      bigSigma0 0#32 + majority 0#32 c.c6 (~~~c.c4) - c.c4 + (d5.zeroExtend 32 <<< 6) := by
    rw [h0, BitVec.zero_add]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rwa [hre] at h1

private theorem carry_add_0x02100040_below6 (u : Word) :
    ∀ k, k ≤ 6 → BitVec.carry k u 0x02100040#32 false = false := by
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
    rw [BitVec.carry_succ, ih (by omega)]
    have hd : (0x02100040#32 : Word).getLsbD m = false := by
      have hall : ∀ j : Fin 6, (0x02100040#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨m, by omega⟩
    simp [hd]

private theorem carry_add_0x02100040_range (u : Word) (s : Nat) (hs7 : 7 ≤ s) (hs20 : s ≤ 20)
    (hc0 : BitVec.carry s u 0x02100040#32 false = false) :
    ∀ k, s ≤ k → k ≤ 20 → BitVec.carry k u 0x02100040#32 false = false := by
  intro k hsk hk20
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases heq : m + 1 = s
    · rwa [heq]
    · rw [BitVec.carry_succ, ih (by omega) (by omega)]
      have hd : (0x02100040#32 : Word).getLsbD m = false := by
        have hall : ∀ j : Fin 20, 7 ≤ j.val → (0x02100040#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨m, by omega⟩ (show 7 ≤ m by omega)
      simp [hd]

private theorem s1_add_D_bit0_of_low0 (u : Word) (h6 : u.getLsbD 6 = false) :
    (smallSigma1 (u + 0x02100040#32) - smallSigma1 u).getLsbD 0 = false := by
  have hc6 := carry_add_0x02100040_below6 u 6 (by omega)
  have hc7 : BitVec.carry 7 u 0x02100040#32 false = false := by
    rw [BitVec.carry_succ, hc6, h6]; simp
  have hcr := carry_add_0x02100040_range u 7 (by omega) (by omega) hc7
  have hbit : ∀ j : Nat, 7 ≤ j → j < 20 → (u + 0x02100040#32).getLsbD j = u.getLsbD j := fun j hj1 hj2 => by
    rw [BitVec.getLsbD_add (by omega), hcr j hj1 (by omega)]
    have hd : (0x02100040#32 : Word).getLsbD j = false := by
      have hall : ∀ m : Fin 20, 7 ≤ m.val → (0x02100040#32 : Word).getLsbD m.val = false := by decide
      exact hall ⟨j, hj2⟩ hj1
    rw [hd]; simp
  have hs0 : (smallSigma1 (u + 0x02100040#32)).getLsbD 0 = (smallSigma1 u).getLsbD 0 := by
    simp only [smallSigma1, BitVec.getLsbD_xor, rotateRight_getLsbD_mod_n _ _ 0 (by omega),
      BitVec.getLsbD_ushiftRight]
    rw [hbit 17 (by omega) (by omega), hbit 19 (by omega) (by omega), hbit 10 (by omega) (by omega)]
  rw [sub_getLsbD_zero, hs0]; simp

private theorem s1_add_D_bit0_of_low01111 (u : Word)
    (h6 : u.getLsbD 6 = true) (h7 : u.getLsbD 7 = true) (h8 : u.getLsbD 8 = true)
    (h9 : u.getLsbD 9 = true) (h10 : u.getLsbD 10 = false) :
    (smallSigma1 (u + 0x02100040#32) - smallSigma1 u).getLsbD 0 = true := by
  have hc6 := carry_add_0x02100040_below6 u 6 (by omega)
  have hd6 : (0x02100040#32 : Word).getLsbD 6 = true := by decide
  have hd7 : (0x02100040#32 : Word).getLsbD 7 = false := by decide
  have hd8 : (0x02100040#32 : Word).getLsbD 8 = false := by decide
  have hd9 : (0x02100040#32 : Word).getLsbD 9 = false := by decide
  have hd10 : (0x02100040#32 : Word).getLsbD 10 = false := by decide
  have hc7 : BitVec.carry 7 u 0x02100040#32 false = true := by rw [BitVec.carry_succ, hc6, h6, hd6]; rfl
  have hc8 : BitVec.carry 8 u 0x02100040#32 false = true := by rw [BitVec.carry_succ, hc7, h7, hd7]; rfl
  have hc9 : BitVec.carry 9 u 0x02100040#32 false = true := by rw [BitVec.carry_succ, hc8, h8, hd8]; rfl
  have hc10 : BitVec.carry 10 u 0x02100040#32 false = true := by rw [BitVec.carry_succ, hc9, h9, hd9]; rfl
  have hc11 : BitVec.carry 11 u 0x02100040#32 false = false := by rw [BitVec.carry_succ, hc10, h10, hd10]; rfl
  have hcr := carry_add_0x02100040_range u 11 (by omega) (by omega) hc11
  have hbit10 : (u + 0x02100040#32).getLsbD 10 = true := by
    rw [BitVec.getLsbD_add (by omega), hc10, h10, hd10]; rfl
  have hbit17 : (u + 0x02100040#32).getLsbD 17 = u.getLsbD 17 := by
    rw [BitVec.getLsbD_add (by omega), hcr 17 (by omega) (by omega),
      show (0x02100040#32 : Word).getLsbD 17 = false by decide]; simp
  have hbit19 : (u + 0x02100040#32).getLsbD 19 = u.getLsbD 19 := by
    rw [BitVec.getLsbD_add (by omega), hcr 19 (by omega) (by omega),
      show (0x02100040#32 : Word).getLsbD 19 = false by decide]; simp
  have hs0 : (smallSigma1 (u + 0x02100040#32)).getLsbD 0 = !((smallSigma1 u).getLsbD 0) := by
    simp only [smallSigma1, BitVec.getLsbD_xor, rotateRight_getLsbD_mod_n _ _ 0 (by omega),
      BitVec.getLsbD_ushiftRight]
    rw [hbit17, hbit19, hbit10, h10]
    cases u.getLsbD 17 <;> cases u.getLsbD 19 <;> rfl
  rw [sub_getLsbD_zero, hs0]
  cases (smallSigma1 u).getLsbD 0 <;> rfl

private theorem sub_shl6_extract_bits (u0 : Word) (d : BitVec 5) :
    ∀ k : Fin 5, (u0 - (d.zeroExtend 32 <<< 6)).getLsbD (k.val + 6) =
      (((u0.extractLsb' 6 5) - d)).getLsbD k.val := by
  have hc6 : ∀ a : Word, BitVec.carry 6 a (-(d.zeroExtend 32 <<< 6)) false = false := by
    intro a
    have hlow : ∀ m : Fin 6, (-(d.zeroExtend 32 <<< 6)).getLsbD m.val = false := by
      have hall : ∀ (dv : BitVec 5) (m : Fin 6), (-(dv.zeroExtend 32 <<< 6)).getLsbD m.val = false := by decide
      exact hall d
    have hgen : ∀ n, n ≤ 6 → BitVec.carry n a (-(d.zeroExtend 32 <<< 6)) false = false := by
      intro n hn; induction n with
      | zero => simp
      | succ m ih => rw [BitVec.carry_succ, ih (by omega), hlow ⟨m, by omega⟩]; simp
    exact hgen 6 (by omega)
  have hneg_bit : ∀ m : Fin 5, (-(d.zeroExtend 32 <<< 6)).getLsbD (m.val + 6) = (-d).getLsbD m.val := by
    have hall : ∀ (dv : BitVec 5) (m : Fin 5),
        (-(dv.zeroExtend 32 <<< 6)).getLsbD (m.val + 6) = (-dv).getLsbD m.val := by decide
    exact hall d
  have hcarry : ∀ n, n ≤ 5 →
      BitVec.carry (n + 6) u0 (-(d.zeroExtend 32 <<< 6)) false =
        BitVec.carry n (u0.extractLsb' 6 5) (-d) false := by
    intro n hn
    induction n with
    | zero => simpa using hc6 u0
    | succ m ih =>
      rw [show m + 1 + 6 = (m + 6) + 1 by omega]
      rw [BitVec.carry_succ (m + 6), BitVec.carry_succ m,
        ih (by omega), hneg_bit ⟨m, by omega⟩, BitVec.getLsbD_extractLsb']
      simp [show m < 5 by omega, show 6 + m = m + 6 by omega]
  intro k
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.getLsbD_add (by omega),
    BitVec.getLsbD_add (by omega), hcarry k.val (by omega), hneg_bit k, BitVec.getLsbD_extractLsb']
  simp [k.isLt, show 6 + k.val = k.val + 6 by omega]

/-- **Universal `{R17}` Edge 4: `(a7, a12)` Coupled Across ALL `S4Config` (`2^256` Targets, All `(c4, c6)`)**. -/
theorem s4Sep21_r17_couples_a7_a12 (c : S4Config) :
    ∃ (a7a a7b a10 a11 a12a a12b a13 : Word),
      mixedDiff2 (fun a7 a12 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a7a a7b a12a a12b ≠ 0#32 := by
  let ht := historyOf c.target
  let a13v : Word := ~~~ht.x7
  let a12a : Word := ht.x6 - bigSigma0 ht.x7 - 0xffffffff#32
  let a12b : Word := a12a ^^^ msb
  have he_a : 0#32 + (ht.x6 - temp2 ht.x7 a13v a12a) = 0xffffffff#32 := by
    simp only [BitVec.zero_add, temp2, a13v, majority_comp_left_n, a12a, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.neg_neg]
    calc ht.x6 + (-bigSigma0 ht.x7 + (-ht.x6 + bigSigma0 ht.x7 + 0xffffffff#32))
        = (ht.x6 + -ht.x6) + (-bigSigma0 ht.x7 + bigSigma0 ht.x7) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have he_b : 0#32 + (ht.x6 - temp2 ht.x7 a13v a12b) = 0x7fffffff#32 := by
    simp only [BitVec.zero_add, temp2, a13v, majority_comp_left_n]
    change ht.x6 - (bigSigma0 ht.x7 + (a12a ^^^ msb)) = 0x7fffffff#32
    rw [← add_msb_eq_xor_msb_n]
    have hneg : -msb = msb := by decide
    have hrc : ht.x6 - (bigSigma0 ht.x7 + (a12a + msb)) =
        (ht.x6 - (bigSigma0 ht.x7 + a12a)) + msb := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
    have he_a' : ht.x6 - (bigSigma0 ht.x7 + a12a) = 0xffffffff#32 := by
      simpa only [BitVec.zero_add, temp2, a13v, majority_comp_left_n] using he_a
    rw [hrc, he_a']; decide
  have hm00 : ∀ z : Word, majority 0#32 0#32 z = 0#32 := fun z => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.and_false, Bool.false_and, Bool.xor_self]
  let C0 : Word := ht.x5 - temp2 ht.x6 ht.x7 a13v -
    ((a12a - bigSigma0 0#32) + (bigSigma1 0xffffffff#32 + (ht.x7 - temp2 a13v a12a 0#32) + c.coeff 15))
  have hw_a : ∀ z : Word, w c s4L0 ⟨z, 0#32, 0#32, a12a, a13v⟩ 15 =
      C0 - a8 c ⟨z, 0#32, 0#32, a12a, a13v⟩ := fun z => by
    change ht.x5 - temp2 ht.x6 ht.x7 a13v -
      ((a8 c ⟨z, 0#32, 0#32, a12a, a13v⟩ + (a12a - temp2 0#32 0#32 (a9 c ⟨z, 0#32, 0#32, a12a, a13v⟩))) +
        (bigSigma1 (0#32 + (ht.x6 - temp2 ht.x7 a13v a12a)) +
          choose (0#32 + (ht.x6 - temp2 ht.x7 a13v a12a))
            (0#32 + (ht.x7 - temp2 a13v a12a 0#32))
            (a9 c ⟨z, 0#32, 0#32, a12a, a13v⟩ + (a13v - temp2 a12a 0#32 0#32)) + c.coeff 15)) = _
    rw [he_a, choose_allOnes_n, BitVec.zero_add]
    have ht0 : temp2 0#32 0#32 (a9 c ⟨z, 0#32, 0#32, a12a, a13v⟩) = bigSigma0 0#32 := by
      simp only [temp2, hm00, BitVec.add_zero]
    rw [ht0]
    simp only [C0, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hcS1 : -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32) = 0x02100040#32 := by decide
  have hw_b : ∀ z : Word, lowEq 31 (w c s4L0 ⟨z, 0#32, 0#32, a12b, a13v⟩ 15)
      (w c s4L0 ⟨z, 0#32, 0#32, a12a, a13v⟩ 15 + 0x02100040#32) := by
    intro z
    let a8z := a8 c ⟨z, 0#32, 0#32, a12a, a13v⟩
    let a9z := a9 c ⟨z, 0#32, 0#32, a12a, a13v⟩
    have ha12_l31 : lowEq 31 a12b a12a := lowEq31_xor_msb_n a12a
    have hf : lowEq 31 (0#32 + (ht.x7 - temp2 a13v a12b 0#32)) (0#32 + (ht.x7 - temp2 a13v a12a 0#32)) :=
      lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
        (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) ha12_l31 (lowEq_refl 31 _))))
    have hch := choose_0x7fffffff_lowEq31 _ _
      (a9z + (a13v - temp2 a12b 0#32 0#32)) (a9z + (a13v - temp2 a12a 0#32 0#32)) hf
    have hdiff : lowEq 31
        (w c s4L0 ⟨z, 0#32, 0#32, a12b, a13v⟩ 15 - w c s4L0 ⟨z, 0#32, 0#32, a12a, a13v⟩ 15) 0x02100040#32 := by
      have hsub : w c s4L0 ⟨z, 0#32, 0#32, a12b, a13v⟩ 15 - w c s4L0 ⟨z, 0#32, 0#32, a12a, a13v⟩ 15 =
          -(bigSigma1 0x7fffffff#32 - bigSigma1 0xffffffff#32) - (a12b - a12a) -
            (choose 0x7fffffff#32 (0#32 + (ht.x7 - temp2 a13v a12b 0#32)) (a9z + (a13v - temp2 a12b 0#32 0#32)) -
             choose 0xffffffff#32 (0#32 + (ht.x7 - temp2 a13v a12a 0#32)) (a9z + (a13v - temp2 a12a 0#32 0#32))) := by
        change (ht.x5 - temp2 ht.x6 ht.x7 a13v -
            ((a8z + (a12b - temp2 0#32 0#32 a9z)) +
              (bigSigma1 (0#32 + (ht.x6 - temp2 ht.x7 a13v a12b)) +
                choose (0#32 + (ht.x6 - temp2 ht.x7 a13v a12b)) (0#32 + (ht.x7 - temp2 a13v a12b 0#32))
                  (a9z + (a13v - temp2 a12b 0#32 0#32)) + c.coeff 15))) -
          (ht.x5 - temp2 ht.x6 ht.x7 a13v -
            ((a8z + (a12a - temp2 0#32 0#32 a9z)) +
              (bigSigma1 (0#32 + (ht.x6 - temp2 ht.x7 a13v a12a)) +
                choose (0#32 + (ht.x6 - temp2 ht.x7 a13v a12a)) (0#32 + (ht.x7 - temp2 a13v a12a 0#32))
                  (a9z + (a13v - temp2 a12a 0#32 0#32)) + c.coeff 15))) = _
        rw [he_b, he_a]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc ht.x5 + -temp2 ht.x6 ht.x7 a13v +
              (-a8z + (-a12b + temp2 0#32 0#32 a9z) +
                (-bigSigma1 0x7fffffff#32 + -choose 0x7fffffff#32 (0#32 + (ht.x7 + -temp2 a13v a12b 0#32))
                  (a9z + (a13v + -temp2 a12b 0#32 0#32)) + -c.coeff 15)) +
              (-ht.x5 + temp2 ht.x6 ht.x7 a13v +
                (a8z + (a12a + -temp2 0#32 0#32 a9z) +
                  (bigSigma1 0xffffffff#32 + choose 0xffffffff#32 (0#32 + (ht.x7 + -temp2 a13v a12a 0#32))
                    (a9z + (a13v + -temp2 a12a 0#32 0#32)) + c.coeff 15)))
            = (ht.x5 + -ht.x5) + (-temp2 ht.x6 ht.x7 a13v + temp2 ht.x6 ht.x7 a13v) +
              (-a8z + a8z) + (temp2 0#32 0#32 a9z + -temp2 0#32 0#32 a9z) + (-c.coeff 15 + c.coeff 15) +
              ((-bigSigma1 0x7fffffff#32 + bigSigma1 0xffffffff#32) + (-a12b + a12a) +
                (-choose 0x7fffffff#32 (0#32 + (ht.x7 + -temp2 a13v a12b 0#32)) (a9z + (a13v + -temp2 a12b 0#32 0#32)) +
                  choose 0xffffffff#32 (0#32 + (ht.x7 + -temp2 a13v a12a 0#32)) (a9z + (a13v + -temp2 a12a 0#32 0#32)))) := by ac_rfl
          _ = _ := by
              rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg,
                BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add,
                BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rw [hsub, hcS1]
      simpa only [BitVec.sub_zero] using
        lowEq_sub' (lowEq_sub' (lowEq_refl 31 0x02100040#32) (lowEq_sub_zero_of_lowEq ha12_l31))
          (lowEq_sub_zero_of_lowEq hch)
    have hadd := lowEq_add' (lowEq_refl 31 (w c s4L0 ⟨z, 0#32, 0#32, a12a, a13v⟩ 15)) hdiff
    have hcancel : w c s4L0 ⟨z, 0#32, 0#32, a12a, a13v⟩ 15 +
        (w c s4L0 ⟨z, 0#32, 0#32, a12b, a13v⟩ 15 - w c s4L0 ⟨z, 0#32, 0#32, a12a, a13v⟩ 15) =
        w c s4L0 ⟨z, 0#32, 0#32, a12b, a13v⟩ 15 := by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    rwa [hcancel] at hadd
  let u0 : Word := C0 - a8 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
  let dA : BitVec 5 := u0.extractLsb' 6 5
  let dB : BitVec 5 := dA - 15#5
  let a7a : Word := mkA7 dA
  let a7b : Word := mkA7 dB
  refine ⟨a7a, a7b, 0#32, 0#32, a12a, a12b, a13v, ?_⟩
  have h17 : mixedDiff2 (fun x y => w c s4L0 ⟨x, 0#32, 0#32, y, a13v⟩ 17) a7a a7b a12a a12b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨x, 0#32, 0#32, y, a13v⟩ 17) =
        fun _ y => w c s4L0 ⟨0#32, 0#32, 0#32, y, a13v⟩ 17 := rfl
    rw [hfun, mixedDiff2_right_only_n]
  have h10 : mixedDiff2 (fun x y => w c s4L0 ⟨x, 0#32, 0#32, y, a13v⟩ 10) a7a a7b a12a a12b = 0#32 := by
    have hfun : (fun x y => w c s4L0 ⟨x, 0#32, 0#32, y, a13v⟩ 10) =
        fun x _ => w c s4L0 ⟨x, 0#32, 0#32, 0#32, a13v⟩ 10 := rfl
    rw [hfun, mixedDiff2_left_only_n]
  rw [s4_r17_mixedDiff2_eq_neg_s1_w15 c (fun x y => ⟨x, 0#32, 0#32, y, a13v⟩) a7a a7b a12a a12b h17 h10]
  apply neg_ne_zero_n
  let uA : Word := w c s4L0 ⟨a7a, 0#32, 0#32, a12a, a13v⟩ 15
  let uB : Word := w c s4L0 ⟨a7b, 0#32, 0#32, a12a, a13v⟩ 15
  have huA_lo11 : lowEq 11 uA (u0 - (dA.zeroExtend 32 <<< 6)) := by
    have h1 : uA = C0 - a8 c ⟨mkA7 dA, 0#32, 0#32, 0#32, 0#32⟩ := hw_a a7a
    rw [h1]
    have h2 := lowEq_sub' (lowEq_refl 11 C0) (a8_mkA7_lowEq11 c dA)
    have hre : C0 - (a8 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ + (dA.zeroExtend 32 <<< 6)) =
        u0 - (dA.zeroExtend 32 <<< 6) := by
      simp only [u0, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rwa [hre] at h2
  have huB_lo11 : lowEq 11 uB (u0 - (dB.zeroExtend 32 <<< 6)) := by
    have h1 : uB = C0 - a8 c ⟨mkA7 dB, 0#32, 0#32, 0#32, 0#32⟩ := hw_a a7b
    rw [h1]
    have h2 := lowEq_sub' (lowEq_refl 11 C0) (a8_mkA7_lowEq11 c dB)
    have hre : C0 - (a8 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩ + (dB.zeroExtend 32 <<< 6)) =
        u0 - (dB.zeroExtend 32 <<< 6) := by
      simp only [u0, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rwa [hre] at h2
  have huA6 : uA.getLsbD 6 = false := by
    rw [huA_lo11 6 (by omega), sub_shl6_extract_bits u0 dA ⟨0, by decide⟩, BitVec.sub_self]; rfl
  have hdB_sub : u0.extractLsb' 6 5 - dB = 15#5 := by
    simp only [dB, dA, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc u0.extractLsb' 6 5 + (-u0.extractLsb' 6 5 + 15#5)
        = (u0.extractLsb' 6 5 + -u0.extractLsb' 6 5) + 15#5 := by ac_rfl
      _ = 15#5 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have huB6 : uB.getLsbD 6 = true := by
    rw [huB_lo11 6 (by omega), sub_shl6_extract_bits u0 dB ⟨0, by decide⟩, hdB_sub]; decide
  have huB7 : uB.getLsbD 7 = true := by
    rw [huB_lo11 7 (by omega), sub_shl6_extract_bits u0 dB ⟨1, by decide⟩, hdB_sub]; decide
  have huB8 : uB.getLsbD 8 = true := by
    rw [huB_lo11 8 (by omega), sub_shl6_extract_bits u0 dB ⟨2, by decide⟩, hdB_sub]; decide
  have huB9 : uB.getLsbD 9 = true := by
    rw [huB_lo11 9 (by omega), sub_shl6_extract_bits u0 dB ⟨3, by decide⟩, hdB_sub]; decide
  have huB10 : uB.getLsbD 10 = false := by
    rw [huB_lo11 10 (by omega), sub_shl6_extract_bits u0 dB ⟨4, by decide⟩, hdB_sub]; decide
  have hbA := s1_add_D_bit0_of_low0 uA huA6
  have hbB := s1_add_D_bit0_of_low01111 uB huB6 huB7 huB8 huB9 huB10
  have hs1B := smallSigma1_lowEq12_of_lowEq31_n (hw_b a7b)
  have hs1A := smallSigma1_lowEq12_of_lowEq31_n (hw_b a7a)
  intro hzero
  have hbit0 : (mixedDiff2 (fun x y => smallSigma1 (w c s4L0 ⟨x, 0#32, 0#32, y, a13v⟩ 15)) a7a a7b a12a a12b).getLsbD 0 =
      ((smallSigma1 (uB + 0x02100040#32) - smallSigma1 uB) -
       (smallSigma1 (uA + 0x02100040#32) - smallSigma1 uA)).getLsbD 0 := by
    have hre : mixedDiff2 (fun x y => smallSigma1 (w c s4L0 ⟨x, 0#32, 0#32, y, a13v⟩ 15)) a7a a7b a12a a12b =
        (smallSigma1 (w c s4L0 ⟨a7b, 0#32, 0#32, a12b, a13v⟩ 15) - smallSigma1 uB) -
        (smallSigma1 (w c s4L0 ⟨a7a, 0#32, 0#32, a12b, a13v⟩ 15) - smallSigma1 uA) := by
      unfold mixedDiff2; simp only [uA, uB, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hre]
    exact (lowEq_sub' (lowEq_sub' hs1B (lowEq_refl 12 _)) (lowEq_sub' hs1A (lowEq_refl 12 _))) 0 (by omega)
  rw [hzero, BitVec.getLsbD_zero, sub_getLsbD_zero, hbB, hbA] at hbit0
  exact Bool.noConfusion hbit0

/-- **Direct Pairwise Formulation of Master Theorem 4.5 (`{R17}` 4-Edge Spanning Tree)**:
If a side assignment `side : Fin 5 → Bool` makes `R17` additively separable across every pair of
opposite-side RIGHT variables `(a7, a10, a11, a12, a13)`, then `side` MUST be constant! -/
theorem s4Sep21_r17_spanning_tree_constant_side (c : S4Config) (side : Fin 5 → Bool)
    (h10_11 : side ⟨1, by decide⟩ ≠ side ⟨2, by decide⟩ →
      ∀ a7 a10a a10b a11a a11b a12 a13,
        mixedDiff2 (fun a10 a11 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a10a a10b a11a a11b = 0#32)
    (h10_12 : side ⟨1, by decide⟩ ≠ side ⟨3, by decide⟩ →
      ∀ a7 a10a a10b a11 a12a a12b a13,
        mixedDiff2 (fun a10 a12 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a10a a10b a12a a12b = 0#32)
    (h10_13 : side ⟨1, by decide⟩ ≠ side ⟨4, by decide⟩ →
      ∀ a7 a10a a10b a11 a12 a13a a13b,
        mixedDiff2 (fun a10 a13 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a10a a10b a13a a13b = 0#32)
    (h7_12 : side ⟨0, by decide⟩ ≠ side ⟨3, by decide⟩ →
      ∀ a7a a7b a10 a11 a12a a12b a13,
        mixedDiff2 (fun a7 a12 => rightPart c 17 ⟨a7, a10, a11, a12, a13⟩) a7a a7b a12a a12b = 0#32) :
    ∀ i j : Fin 5, side i = side j := by
  have e1 : side ⟨1, by decide⟩ = side ⟨2, by decide⟩ := Classical.byContradiction fun hne => by
    rcases s4Sep21_r17_couples_a10_a11 c with ⟨a7, x0, x1, y0, y1, a12, a13, h⟩
    exact h (h10_11 hne a7 x0 x1 y0 y1 a12 a13)
  have e2 : side ⟨1, by decide⟩ = side ⟨3, by decide⟩ := Classical.byContradiction fun hne => by
    rcases s4Sep21_r17_couples_a10_a12 c with ⟨a7, x0, x1, a11, y0, y1, a13, h⟩
    exact h (h10_12 hne a7 x0 x1 a11 y0 y1 a13)
  have e3 : side ⟨1, by decide⟩ = side ⟨4, by decide⟩ := Classical.byContradiction fun hne => by
    rcases s4Sep21_r17_couples_a10_a13 c with ⟨a7, x0, x1, a11, a12, y0, y1, h⟩
    exact h (h10_13 hne a7 x0 x1 a11 a12 y0 y1)
  have e4 : side ⟨0, by decide⟩ = side ⟨3, by decide⟩ := Classical.byContradiction fun hne => by
    rcases s4Sep21_r17_couples_a7_a12 c with ⟨x0, x1, a10, a11, y0, y1, a13, h⟩
    exact h (h7_12 hne x0 x1 a10 a11 y0 y1 a13)
  have hall : ∀ k : Fin 5, side k = side ⟨1, by decide⟩ := fun ⟨k, hk⟩ => by
    match k with
    | 0 => exact e4.trans e2.symm
    | 1 => rfl
    | 2 => exact e1.symm
    | 3 => exact e2.symm
    | 4 => exact e3.symm
    | _ + 5 => omega
  intro i j; rw [hall i, hall j]

/-- **MASTER THEOREM 4.5 (Universal `{R17}` 4-Edge Spanning-Tree Non-Separability on `S4Sep21` RIGHT)**:
Across ALL `S4Config` (ALL `2^256` targets — including ALL `2^224` Block-1 `S20` targets! — and ALL
`(c4, c6)`), NO non-constant side assignment `side : Fin 5 → Bool` of `R = (a7, a10, a11, a12, a13)`
admits functions `f, g : S4Right → Word` depending only on `side = false` and `side = true` variables
respectively with `R17 = f + g`! -/
theorem s4Sep21_no_nontrivial_right_bipartition_r17 (c : S4Config) (side : Fin 5 → Bool)
    (f g : S4Right → Word)
    (hf : ∀ R1 R2 : S4Right,
      (side ⟨0, by decide⟩ = false → R1.a7 = R2.a7) →
      (side ⟨1, by decide⟩ = false → R1.a10 = R2.a10) →
      (side ⟨2, by decide⟩ = false → R1.a11 = R2.a11) →
      (side ⟨3, by decide⟩ = false → R1.a12 = R2.a12) →
      (side ⟨4, by decide⟩ = false → R1.a13 = R2.a13) → f R1 = f R2)
    (hg : ∀ R1 R2 : S4Right,
      (side ⟨0, by decide⟩ = true → R1.a7 = R2.a7) →
      (side ⟨1, by decide⟩ = true → R1.a10 = R2.a10) →
      (side ⟨2, by decide⟩ = true → R1.a11 = R2.a11) →
      (side ⟨3, by decide⟩ = true → R1.a12 = R2.a12) →
      (side ⟨4, by decide⟩ = true → R1.a13 = R2.a13) → g R1 = g R2)
    (hadd : ∀ R : S4Right, rightPart c 17 R = f R + g R) :
    ∀ i j : Fin 5, side i = side j := by
  have hmd0 : ∀ (F : Word → Word → S4Right) (x0 x1 y0 y1 : Word),
      ((∀ x y, f (F x y) = f (F x 0#32)) ∧ (∀ x y, g (F x y) = g (F 0#32 y)) ∨
       (∀ x y, f (F x y) = f (F 0#32 y)) ∧ (∀ x y, g (F x y) = g (F x 0#32))) →
      mixedDiff2 (fun x y => rightPart c 17 (F x y)) x0 x1 y0 y1 = 0#32 := by
    intro F x0 x1 y0 y1 hcase
    have hfun : (fun x y => rightPart c 17 (F x y)) = fun x y => f (F x y) + g (F x y) :=
      funext fun x => funext fun y => hadd (F x y)
    rw [hfun, mixedDiff2_add_n]
    rcases hcase with ⟨hfl, hgr⟩ | ⟨hfr, hgl⟩
    · have hf0 : mixedDiff2 (fun x y => f (F x y)) x0 x1 y0 y1 = 0#32 := by
        rw [show (fun x y => f (F x y)) = fun x _ => f (F x 0#32) from funext fun x => funext fun y => hfl x y]
        exact mixedDiff2_left_only_n ..
      have hg0 : mixedDiff2 (fun x y => g (F x y)) x0 x1 y0 y1 = 0#32 := by
        rw [show (fun x y => g (F x y)) = fun _ y => g (F 0#32 y) from funext fun x => funext fun y => hgr x y]
        exact mixedDiff2_right_only_n ..
      rw [hf0, hg0, BitVec.add_zero]
    · have hf0 : mixedDiff2 (fun x y => f (F x y)) x0 x1 y0 y1 = 0#32 := by
        rw [show (fun x y => f (F x y)) = fun _ y => f (F 0#32 y) from funext fun x => funext fun y => hfr x y]
        exact mixedDiff2_right_only_n ..
      have hg0 : mixedDiff2 (fun x y => g (F x y)) x0 x1 y0 y1 = 0#32 := by
        rw [show (fun x y => g (F x y)) = fun x _ => g (F x 0#32) from funext fun x => funext fun y => hgl x y]
        exact mixedDiff2_left_only_n ..
      rw [hf0, hg0, BitVec.add_zero]
  apply s4Sep21_r17_spanning_tree_constant_side c side
  · intro hne a7 x0 x1 y0 y1 a12 a13
    apply hmd0 (fun x y => ⟨a7, x, y, a12, a13⟩)
    cases h1 : side ⟨1, by decide⟩ <;> cases h2 : side ⟨2, by decide⟩
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨fun x y => hf _ _ (fun _ => rfl) (fun _ => rfl) (fun h => by rw [h2] at h; exact Bool.noConfusion h)
        (fun _ => rfl) (fun _ => rfl),
        fun x y => hg _ _ (fun _ => rfl) (fun h => by rw [h1] at h; exact Bool.noConfusion h) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)⟩
    · exact Or.inr ⟨fun x y => hf _ _ (fun _ => rfl) (fun h => by rw [h1] at h; exact Bool.noConfusion h) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl),
        fun x y => hg _ _ (fun _ => rfl) (fun _ => rfl) (fun h => by rw [h2] at h; exact Bool.noConfusion h)
        (fun _ => rfl) (fun _ => rfl)⟩
    · exact absurd (h1.trans h2.symm) hne
  · intro hne a7 x0 x1 a11 y0 y1 a13
    apply hmd0 (fun x y => ⟨a7, x, a11, y, a13⟩)
    cases h1 : side ⟨1, by decide⟩ <;> cases h3 : side ⟨3, by decide⟩
    · exact absurd (h1.trans h3.symm) hne
    · exact Or.inl ⟨fun x y => hf _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun h => by rw [h3] at h; exact Bool.noConfusion h) (fun _ => rfl),
        fun x y => hg _ _ (fun _ => rfl) (fun h => by rw [h1] at h; exact Bool.noConfusion h) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)⟩
    · exact Or.inr ⟨fun x y => hf _ _ (fun _ => rfl) (fun h => by rw [h1] at h; exact Bool.noConfusion h) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl),
        fun x y => hg _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun h => by rw [h3] at h; exact Bool.noConfusion h) (fun _ => rfl)⟩
    · exact absurd (h1.trans h3.symm) hne
  · intro hne a7 x0 x1 a11 a12 y0 y1
    apply hmd0 (fun x y => ⟨a7, x, a11, a12, y⟩)
    cases h1 : side ⟨1, by decide⟩ <;> cases h4 : side ⟨4, by decide⟩
    · exact absurd (h1.trans h4.symm) hne
    · exact Or.inl ⟨fun x y => hf _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun h => by rw [h4] at h; exact Bool.noConfusion h),
        fun x y => hg _ _ (fun _ => rfl) (fun h => by rw [h1] at h; exact Bool.noConfusion h) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)⟩
    · exact Or.inr ⟨fun x y => hf _ _ (fun _ => rfl) (fun h => by rw [h1] at h; exact Bool.noConfusion h) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl),
        fun x y => hg _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun h => by rw [h4] at h; exact Bool.noConfusion h)⟩
    · exact absurd (h1.trans h4.symm) hne
  · intro hne x0 x1 a10 a11 y0 y1 a13
    apply hmd0 (fun x y => ⟨x, a10, a11, y, a13⟩)
    cases h0 : side ⟨0, by decide⟩ <;> cases h3 : side ⟨3, by decide⟩
    · exact absurd (h0.trans h3.symm) hne
    · exact Or.inl ⟨fun x y => hf _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun h => by rw [h3] at h; exact Bool.noConfusion h) (fun _ => rfl),
        fun x y => hg _ _ (fun h => by rw [h0] at h; exact Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)⟩
    · exact Or.inr ⟨fun x y => hf _ _ (fun h => by rw [h0] at h; exact Bool.noConfusion h) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl),
        fun x y => hg _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun h => by rw [h3] at h; exact Bool.noConfusion h) (fun _ => rfl)⟩
    · exact absurd (h0.trans h3.symm) hne

end S4Sep21RightAudit

/-! ## Section 5: Idea 3C — New `Unfrozen21` Zero-Target-Pin Curves (`curve710_21`, `curve246_21`,
`curve357_21`, `r21ZeroCarryJ9`) & Universal Backwards Cycle-Conservation Obstruction -/

section Idea3CCurvesAndObstructions

private theorem lin_solve_alg_n (wHi s1 wMid s0 wLo v : Word) :
    wHi - (s1 + (wMid - v) + s0 + wLo) = (wHi - (s1 + wMid + s0 + wLo)) + v := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem magicC0_he_pin_n :
    magicC0 + ((0xffffffff#32 + bigSigma0 magicC0) - (bigSigma0 magicC0 + magicC0)) = 0xffffffff#32 := by
  decide

private theorem magicC0_he_self_n :
    magicC0 + (magicC0 - (bigSigma0 magicC0 + magicC0)) = 0xffffffff#32 := by
  decide

private theorem impliedWord_lin_d6_neg_n (k : Word) (h : History) (nxt x6' : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32) (h45 : h.x4 = h.x5) :
    impliedWord k { h with x6 := x6' } nxt = impliedWord k { h with x6 := 0#32 } nxt - x6' := by
  have hm : ∀ z : Word, majority h.x4 h.x4 z = h.x4 := fun z => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases h.x4.getLsbD i <;> cases z.getLsbD i <;> rfl
  have ht : ∀ z : Word, temp2 h.x4 h.x5 z = bigSigma0 h.x4 + h.x4 := fun z => by
    rw [← h45, temp2, hm z]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, choose_zero_n, choose_zero_n, ht x6', ht 0#32]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-! ### 5.1: BRAND-NEW Zero-Target-Pin `magicC0` Curve `curve710_21` (`(E19, E20)`, 160 Free LEFT Bits) -/

/-- **New Zero-Target-Pin `magicC0` Curve `curve710_21` on `Unfrozen21`**:
Uses `magicC0 = 0x327853f5` to solve BOTH `E19 = 0` AND `E20 = 0` identically in closed form via
`(a7, a10)` for ALL **5 free LEFT words `(a1..a5)` = 160 bits** and ALL `2^256` IVs & targets,
while keeping `W[18..20]` completely constant! -/
def curve710_21 (coeff : Nat → Word) (initial target : State) (a1 a2 a3 a4 a5 : Word) : Unfrozen21 :=
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen21 :=
    ⟨coeff, initial, target, a1, a2, a3, a4, a5, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
  let a10 := -(u0.localRes 20)
  let u1 := { u0 with a10 := a10 }
  let a7 := -(u1.localRes 19)
  { u1 with a7 := a7 }

private theorem curve710_21_aux (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 x y : Word) :
    let aPin := 0xffffffff#32 + bigSigma0 magicC0
    let u0 : Unfrozen21 :=
      ⟨coeff, initial, target, a1, a2, a3, a4, a5, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
    let u1 := { u0 with a10 := x }
    let u2 := { u1 with a7 := y }
    u2.localRes 19 = u1.localRes 19 + y ∧ u2.localRes 20 = u0.localRes 20 + x := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen21 :=
    ⟨coeff, initial, target, a1, a2, a3, a4, a5, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
  let u1 := { u0 with a10 := x }
  let u2 := { u1 with a7 := y }
  have hw12 : u2.w 12 = u1.w 12 - y :=
    impliedWord_linear_d5_neg_indep_d2 (coeff 12) (u0.historyAt 12) aPin x y rfl rfl magicC0_he_self_n
  have hw13 : u2.w 13 = u0.w 13 - x :=
    impliedWord_kill_d6_linear_d3_neg (coeff 13) (u0.historyAt 13) (historyOf target).x7 x y rfl rfl rfl magicC0_he_pin_n
  refine ⟨?_, ?_⟩
  · change u1.w 19 - (smallSigma1 (u1.w 17) + u2.w 12 + smallSigma0 (u1.w 4) + u1.w 3) = _
    rw [hw12]; exact lin_solve_alg_n ..
  · change u0.w 20 - (smallSigma1 (u0.w 18) + u2.w 13 + smallSigma0 (u0.w 5) + u0.w 4) = _
    rw [hw13]; exact lin_solve_alg_n ..

theorem curve710_21_solves_e19_and_e20 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 : Word) :
    let u := curve710_21 coeff initial target a1 a2 a3 a4 a5
    let uBase := curve710_21 coeff initial target 0#32 0#32 0#32 0#32 0#32
    u.initial = initial ∧ u.target = target ∧
    u.localRes 19 = 0#32 ∧ u.localRes 20 = 0#32 ∧
    u.w 18 = uBase.w 18 ∧ u.w 19 = uBase.w 19 ∧ u.w 20 = uBase.w 20 := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen21 :=
    ⟨coeff, initial, target, a1, a2, a3, a4, a5, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
  let a10 := -(u0.localRes 20)
  let u1 := { u0 with a10 := a10 }
  let a7 := -(u1.localRes 19)
  have ⟨h19, h20⟩ := curve710_21_aux coeff initial target a1 a2 a3 a4 a5 a10 a7
  let uZ : Unfrozen21 :=
    ⟨coeff, initial, target, 0#32, 0#32, 0#32, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
  have hw18 : ∀ x1 x2 x3 x4 x5 x y : Word,
      (⟨coeff, initial, target, x1, x2, x3, x4, x5, magicC0, y, magicC0, magicC0, x, magicC0, magicC0, aPin⟩ : Unfrozen21).w 18 =
        uZ.w 18 := fun _ _ _ _ _ _ _ => rfl
  have hw19 : ∀ x1 x2 x3 x4 x5 x y : Word,
      (⟨coeff, initial, target, x1, x2, x3, x4, x5, magicC0, y, magicC0, magicC0, x, magicC0, magicC0, aPin⟩ : Unfrozen21).w 19 =
        uZ.w 19 := fun _ _ _ _ _ _ _ => rfl
  have hw20 : ∀ x1 x2 x3 x4 x5 x y : Word,
      (⟨coeff, initial, target, x1, x2, x3, x4, x5, magicC0, y, magicC0, magicC0, x, magicC0, magicC0, aPin⟩ : Unfrozen21).w 20 =
        uZ.w 20 := fun _ _ _ _ _ _ _ => rfl
  exact ⟨rfl, rfl, h19.trans (BitVec.add_right_neg _), h20.trans (BitVec.add_right_neg _),
    (hw18 a1 a2 a3 a4 a5 _ _).trans (hw18 0#32 0#32 0#32 0#32 0#32 _ _).symm,
    (hw19 a1 a2 a3 a4 a5 _ _).trans (hw19 0#32 0#32 0#32 0#32 0#32 _ _).symm,
    (hw20 a1 a2 a3 a4 a5 _ _).trans (hw20 0#32 0#32 0#32 0#32 0#32 _ _).symm⟩

/-! ### 5.2: Lifted 5-Free-Word (`160` Bits) Zero-Target-Pin Curves `curve246_21` & `curve357_21` -/

/-- **Zero-Target-Pin Curve `curve246_21` on `Unfrozen21` (`(E16, E19)`, 5 Free Words = 160 Bits)**: -/
def curve246_21 (coeff : Nat → Word) (initial target : State) (c a1 a2 a10 a13 : Word) : Unfrozen21 :=
  let a5 := ~~~c
  let a9 := 0xffffffff#32 + (bigSigma0 c + c) - a5
  let a11 := 0xffffffff#32 + temp2 a10 a9 c - c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12, a13⟩
  let a4 := -(u0.localRes 16)
  let u1 := { u0 with a4 := a4 }
  let a6 := -(u1.localRes 19)
  { u1 with a6 := a6 }

private theorem curve246_21_aux (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a10 a13 x y : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 + (bigSigma0 c + c) - a5
    let a11 := 0xffffffff#32 + temp2 a10 a9 c - c
    let a12 := temp2 a11 a10 a9 - c
    let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12, a13⟩
    let u1 := { u0 with a4 := x }
    let u2 := { u1 with a6 := y }
    u2.localRes 16 = u0.localRes 16 + x ∧ u2.localRes 19 = u1.localRes 19 + y := by
  let a5 := ~~~c
  let a9 := 0xffffffff#32 + (bigSigma0 c + c) - a5
  let a11 := 0xffffffff#32 + temp2 a10 a9 c - c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12, a13⟩
  let u1 := { u0 with a4 := x }
  let u2 := { u1 with a6 := y }
  have he9 : a5 + (a9 - (bigSigma0 c + c)) = 0xffffffff#32 := by
    simp only [a9, BitVec.sub_eq_add_neg]
    calc a5 + (0xffffffff#32 + (bigSigma0 c + c) + -a5 + -(bigSigma0 c + c))
        = (a5 + -a5) + ((bigSigma0 c + c) + -(bigSigma0 c + c)) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have he12 : c + (a12 - temp2 a11 a10 a9) = 0#32 := by
    simp only [a12, BitVec.sub_eq_add_neg]
    calc c + (temp2 a11 a10 a9 + -c + -temp2 a11 a10 a9)
        = (c + -c) + (temp2 a11 a10 a9 + -temp2 a11 a10 a9) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have hw9 : u2.w 9 = u0.w 9 - x :=
    impliedWord_kill_d3_linear_d5_neg (coeff 9) (u0.historyAt 9) a10 y x rfl rfl rfl he9
  have hw12 : u2.w 12 = u1.w 12 - y :=
    impliedWord_lin_d6_neg_n (coeff 12) (u1.historyAt 12) a13 y he12 rfl
  refine ⟨?_, ?_⟩
  · change u0.w 16 - (smallSigma1 (u0.w 14) + u2.w 9 + smallSigma0 (u0.w 1) + u0.w 0) = _
    rw [hw9]; exact lin_solve_alg_n ..
  · change u1.w 19 - (smallSigma1 (u1.w 17) + u2.w 12 + smallSigma0 (u1.w 4) + u1.w 3) = _
    rw [hw12]; exact lin_solve_alg_n ..

theorem curve246_21_solves_e16_and_e19 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a10 a13 : Word) :
    let u := curve246_21 coeff initial target c a1 a2 a10 a13
    u.initial = initial ∧ u.target = target ∧ u.localRes 16 = 0#32 ∧ u.localRes 19 = 0#32 := by
  let a5 := ~~~c
  let a9 := 0xffffffff#32 + (bigSigma0 c + c) - a5
  let a11 := 0xffffffff#32 + temp2 a10 a9 c - c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12, a13⟩
  let a4 := -(u0.localRes 16)
  let u1 := { u0 with a4 := a4 }
  let a6 := -(u1.localRes 19)
  have ⟨h16, h19⟩ := curve246_21_aux coeff initial target c a1 a2 a10 a13 a4 a6
  exact ⟨rfl, rfl, h16.trans (BitVec.add_right_neg _), h19.trans (BitVec.add_right_neg _)⟩

/-- **Zero-Target-Pin Curve `curve357_21` on `Unfrozen21` (`(E17, E20)`, 5 Free Words = 160 Bits)**: -/
def curve357_21 (coeff : Nat → Word) (initial target : State) (c a1 a2 a3 a11 : Word) : Unfrozen21 :=
  let a6 := ~~~c
  let a10 := 0xffffffff#32 + (bigSigma0 c + c) - a6
  let a12 := 0xffffffff#32 + temp2 a11 a10 c - c
  let a13 := temp2 a12 a11 a10 - c
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a6, 0#32, a6, 0#32, c, c, a10, a11, a12, a13⟩
  let a5 := -(u0.localRes 17)
  let u1 := { u0 with a5 := a5 }
  let a7 := -(u1.localRes 20)
  { u1 with a7 := a7 }

private theorem curve357_21_aux (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a11 x y : Word) :
    let a6 := ~~~c
    let a10 := 0xffffffff#32 + (bigSigma0 c + c) - a6
    let a12 := 0xffffffff#32 + temp2 a11 a10 c - c
    let a13 := temp2 a12 a11 a10 - c
    let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a6, 0#32, a6, 0#32, c, c, a10, a11, a12, a13⟩
    let u1 := { u0 with a5 := x }
    let u2 := { u1 with a7 := y }
    u2.localRes 17 = u0.localRes 17 + x ∧ u2.localRes 20 = u1.localRes 20 + y := by
  let a6 := ~~~c
  let a10 := 0xffffffff#32 + (bigSigma0 c + c) - a6
  let a12 := 0xffffffff#32 + temp2 a11 a10 c - c
  let a13 := temp2 a12 a11 a10 - c
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a6, 0#32, a6, 0#32, c, c, a10, a11, a12, a13⟩
  let u1 := { u0 with a5 := x }
  let u2 := { u1 with a7 := y }
  have he10 : a6 + (a10 - (bigSigma0 c + c)) = 0xffffffff#32 := by
    simp only [a10, BitVec.sub_eq_add_neg]
    calc a6 + (0xffffffff#32 + (bigSigma0 c + c) + -a6 + -(bigSigma0 c + c))
        = (a6 + -a6) + ((bigSigma0 c + c) + -(bigSigma0 c + c)) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have he13 : c + (a13 - temp2 a12 a11 a10) = 0#32 := by
    simp only [a13, BitVec.sub_eq_add_neg]
    calc c + (temp2 a12 a11 a10 + -c + -temp2 a12 a11 a10)
        = (c + -c) + (temp2 a12 a11 a10 + -temp2 a12 a11 a10) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have hw10 : u2.w 10 = u0.w 10 - x :=
    impliedWord_kill_d3_linear_d5_neg (coeff 10) (u0.historyAt 10) a11 y x rfl rfl rfl he10
  have hw13 : u2.w 13 = u1.w 13 - y :=
    impliedWord_lin_d6_neg_n (coeff 13) (u1.historyAt 13) (historyOf target).x7 y he13 rfl
  refine ⟨?_, ?_⟩
  · change u0.w 17 - (smallSigma1 (u0.w 15) + u2.w 10 + smallSigma0 (u0.w 2) + u0.w 1) = _
    rw [hw10]; exact lin_solve_alg_n ..
  · change u1.w 20 - (smallSigma1 (u1.w 18) + u2.w 13 + smallSigma0 (u1.w 5) + u1.w 4) = _
    rw [hw13]; exact lin_solve_alg_n ..

theorem curve357_21_solves_e17_and_e20 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a11 : Word) :
    let u := curve357_21 coeff initial target c a1 a2 a3 a11
    u.initial = initial ∧ u.target = target ∧ u.localRes 17 = 0#32 ∧ u.localRes 20 = 0#32 := by
  let a6 := ~~~c
  let a10 := 0xffffffff#32 + (bigSigma0 c + c) - a6
  let a12 := 0xffffffff#32 + temp2 a11 a10 c - c
  let a13 := temp2 a12 a11 a10 - c
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a6, 0#32, a6, 0#32, c, c, a10, a11, a12, a13⟩
  let a5 := -(u0.localRes 17)
  let u1 := { u0 with a5 := a5 }
  let a7 := -(u1.localRes 20)
  have ⟨h17, h20⟩ := curve357_21_aux coeff initial target c a1 a2 a3 a11 a5 a7
  exact ⟨rfl, rfl, h17.trans (BitVec.add_right_neg _), h20.trans (BitVec.add_right_neg _)⟩

/-! ### 5.3: Unpinned-`e` Zero-Carry 5-Equation Separation `r21ZeroCarryJ9` & Exact `2^65` Wall -/

/-- **Unpinned-`e` Zero-Carry Slice `r21ZeroCarryJ9` on `Unfrozen21`**:
Leaves `a5` completely unpinned (only odd + masked by `j9F9 a8`), kills `a3` in `E16`, kills `a5`
in `E17, E18`, and separates ALL FIVE equations `E16..E20` between `L = (a1, a2, a3, a5)` and
`R = (a8, a12, a13)` with ZERO target pins! -/
def r21ZeroCarryJ9 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a8 a12 a13 : Word) : Unfrozen21 :=
  let a9 := temp2 a8 0xfffffffe#32 0xffffffff#32
  let a10 := temp2 a9 a8 0xfffffffe#32 - 0xffffffff#32
  let a11 := 0xffffffff#32 + temp2 a10 a9 a8 - 0xfffffffe#32
  ⟨coeff, initial, target, a1, a2, a3, 0xffffffff#32, a5, 0xffffffff#32, 0xfffffffe#32, a8, a9, a10, a11, a12, a13⟩

private theorem temp2_neg2_allOnes_odd_n (x : Word) (hodd : x.getLsbD 0 = true) :
    temp2 0xfffffffe#32 0xffffffff#32 x = bigSigma0 0xfffffffe#32 + 0xffffffff#32 := by
  unfold temp2; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  have hf : (0xffffffff#32 : Word).getLsbD i = true := by
    have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
  by_cases hi0 : i = 0
  · subst hi0; rw [hf, hodd]; decide
  · have h2 : (0xfffffffe#32 : Word).getLsbD i = true := by
      have hall : ∀ j : Fin 32, j.val ≠ 0 → (0xfffffffe#32 : Word).getLsbD j.val = true := by decide
      exact hall ⟨i, hi⟩ hi0
    rw [hf, h2]; cases x.getLsbD i <;> rfl

private theorem temp2_allOnes_outer_n (x : Word) :
    temp2 0xffffffff#32 x 0xffffffff#32 = 0xfffffffe#32 := by
  have hm : majority 0xffffffff#32 x 0xffffffff#32 = 0xffffffff#32 := majority_outer_eq_n 0xffffffff#32 x
  rw [temp2, hm]; decide

private theorem zeroCarry_maj_sub_choose_n (x f y : Word) :
    majority x 0xffffffff#32 y - choose x f y = x - (x &&& f) := by
  have h1 : majority x 0xffffffff#32 y = x ||| y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hf : (0xffffffff#32 : Word).getLsbD i = true := by
      have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      rw [h, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, hf]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hdisj : ∀ a b : Word, a &&& b = 0#32 → a + b = a ||| b := by
    intro a b hab
    have hc : ∀ n, n < 32 → BitVec.carry n a b false = false := by
      intro n hn; induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hk := congrArg (fun w : Word => w.getLsbD k) hab
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hk
        cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_add hi, hc i hi, BitVec.getLsbD_or]
    have hi' := congrArg (fun w : Word => w.getLsbD i) hab
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hi'
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  have hch : choose x f y = (x &&& f) + (~~~x &&& y) := by
    have hd : (x &&& f) &&& (~~~x &&& y) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases f.getLsbD i <;> cases y.getLsbD i <;> rfl
    rw [hdisj _ _ hd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases f.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hor : x ||| y = x + (~~~x &&& y) := by
    have hd : x &&& (~~~x &&& y) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    rw [hdisj _ _ hd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [h1, hor, hch]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc x + (~~~x &&& y) + (-(x &&& f) + -(~~~x &&& y))
      = ((~~~x &&& y) + -(~~~x &&& y)) + (x + -(x &&& f)) := by ac_rfl
    _ = x + -(x &&& f) := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **All-5-Equation Separation of `r21ZeroCarryJ9` on `Unfrozen21` (Zero Target Pins, Unpinned Odd `a5`)**:
Under `a5[0] = 1` and `a5 &&& ~~~(j9F9 a8) = 0`, `a3` cancels out of `W[9]`/`E16`, `a5` cancels out
of `W[10..11]`/`E17..E18`, and ALL FIVE equations `E16..E20` separate additively between
`L = (a1, a2, a3, a5)` and `R = (a8, a12, a13)`! -/
theorem r21ZeroCarryJ9_kills_a3_a5_and_separates (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a8 a12 a13 : Word) (hodd : a5.getLsbD 0 = true)
    (hmask : a5 &&& ~~~(j9F9 a8) = 0#32) :
    let u := r21ZeroCarryJ9 coeff initial target a1 a2 a3 a5 a8 a12 a13
    let uL0 := r21ZeroCarryJ9 coeff initial target 0#32 0#32 0#32 1#32 a8 a12 a13
    u.w 9 = uL0.w 9 - a2 + ((bigSigma0 a5 - bigSigma1 a5) - (bigSigma0 1#32 - bigSigma1 1#32)) ∧
    u.w 10 = uL0.w 10 - a3 ∧
    u.w 11 = uL0.w 11 ∧
    u.w 12 = uL0.w 12 - a5 + 1#32 ∧
    u.w 13 = uL0.w 13 := by
  let a9 := temp2 a8 0xfffffffe#32 0xffffffff#32
  let a10 := temp2 a9 a8 0xfffffffe#32 - 0xffffffff#32
  let a11 := 0xffffffff#32 + temp2 a10 a9 a8 - 0xfffffffe#32
  have he10 : 0xffffffff#32 + (a10 - temp2 a9 a8 0xfffffffe#32) = 0#32 := by
    simp only [a10, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + (temp2 a9 a8 0xfffffffe#32 + -0xffffffff#32 + -temp2 a9 a8 0xfffffffe#32)
        = (0xffffffff#32 + -0xffffffff#32) + (temp2 a9 a8 0xfffffffe#32 + -temp2 a9 a8 0xfffffffe#32) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have he11 : 0xfffffffe#32 + (a11 - temp2 a10 a9 a8) = 0xffffffff#32 := by
    simp only [a11, BitVec.sub_eq_add_neg]
    calc 0xfffffffe#32 + (0xffffffff#32 + temp2 a10 a9 a8 + -0xfffffffe#32 + -temp2 a10 a9 a8)
        = (0xfffffffe#32 + -0xfffffffe#32) + (temp2 a10 a9 a8 + -temp2 a10 a9 a8) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have h1bit : (1#32 : Word) &&& ~~~(j9F9 a8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD 0) hmask
    simp only [BitVec.getLsbD_and, hodd, Bool.true_and, BitVec.getLsbD_zero] at h0
    by_cases hi0 : i = 0
    · subst hi0; rw [BitVec.getLsbD_and, h0, Bool.and_false, BitVec.getLsbD_zero]
    · have h1f : (1#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩ hi0
      rw [BitVec.getLsbD_and, h1f, Bool.false_and, BitVec.getLsbD_zero]
  have hsub_and : ∀ x F : Word, x &&& ~~~F = 0#32 → x - (x &&& F) = 0#32 := fun x F hz => by
    have heq : x &&& F = x := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hzi := congrArg (fun w : Word => w.getLsbD i) hz
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hzi
      rw [BitVec.getLsbD_and]
      cases hx : x.getLsbD i <;> cases hf : F.getLsbD i <;> simp_all
    rw [heq, BitVec.sub_self]
  have hw9_eval : ∀ z2 z3 z5 : Word, z5.getLsbD 0 = true → z5 &&& ~~~(j9F9 a8) = 0#32 →
      impliedWord (coeff 9) ⟨a9, a8, 0xfffffffe#32, 0xffffffff#32, z5, 0xffffffff#32, z3, z2⟩ a10 =
        (a10 - temp2 a9 a8 0xfffffffe#32 - (0xffffffff#32 + coeff 9)) - z2 +
          (bigSigma0 z5 - bigSigma1 z5) := by
    intro z2 z3 z5 hz5 hzm
    have he9 : z5 + (a9 - temp2 a8 0xfffffffe#32 0xffffffff#32) = z5 := by
      simp only [a9, BitVec.sub_self, BitVec.add_zero]
    have hg9 : z3 + (0xfffffffe#32 - temp2 0xffffffff#32 z5 0xffffffff#32) = z3 := by
      rw [temp2_allOnes_outer_n, BitVec.sub_self, BitVec.add_zero]
    have hf9 : 0xffffffff#32 + (a8 - temp2 0xfffffffe#32 0xffffffff#32 z5) = j9F9 a8 := by
      rw [temp2_neg2_allOnes_odd_n z5 hz5]; rfl
    have hsplit : z2 + (0xffffffff#32 - temp2 z5 0xffffffff#32 z3) =
        (z2 + (0xffffffff#32 - bigSigma0 z5)) - majority z5 0xffffffff#32 z3 := by
      simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
      intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9, hg9, hf9, hsplit,
      show bigSigma1 z5 + choose z5 (j9F9 a8) z3 + coeff 9 =
        (bigSigma1 z5 + coeff 9) + choose z5 (j9F9 a8) z3 by ac_rfl,
      hre, zeroCarry_maj_sub_choose_n, hsub_and z5 (j9F9 a8) hzm, BitVec.add_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change impliedWord (coeff 9) ⟨a9, a8, 0xfffffffe#32, 0xffffffff#32, a5, 0xffffffff#32, a3, a2⟩ a10 =
      impliedWord (coeff 9) ⟨a9, a8, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0#32⟩ a10 - a2 +
        ((bigSigma0 a5 - bigSigma1 a5) - (bigSigma0 1#32 - bigSigma1 1#32))
    rw [hw9_eval a2 a3 a5 hodd hmask, hw9_eval 0#32 0#32 1#32 (by decide) h1bit]
    have halg : ∀ K x s5 s1 : Word, K - x + s5 = (K - 0#32 + s1) - x + (s5 - s1) := fun K x s5 s1 => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]
      calc K + -x + s5 = (s1 + -s1) + (K + -x + s5) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = K + s1 + -x + (s5 + -s1) := by ac_rfl
    exact halg _ a2 (bigSigma0 a5 - bigSigma1 a5) (bigSigma0 1#32 - bigSigma1 1#32)
  · have heval : ∀ z3 z5 : Word, z5.getLsbD 0 = true →
        impliedWord (coeff 10) ⟨a10, a9, a8, 0xfffffffe#32, 0xffffffff#32, z5, 0xffffffff#32, z3⟩ a11 =
          a11 - temp2 a10 a9 a8 -
            ((z3 + (0xfffffffe#32 - 0xfffffffe#32)) +
              (bigSigma1 0#32 + (0xffffffff#32 + (a8 - (bigSigma0 0xfffffffe#32 + 0xffffffff#32))) + coeff 10)) := by
      intro z3 z5 hz5
      simp only [impliedWord, temp1Base, stateOf, he10, choose_zero_n,
        temp2_neg2_allOnes_odd_n z5 hz5, temp2_allOnes_outer_n]
    change impliedWord (coeff 10) ⟨a10, a9, a8, 0xfffffffe#32, 0xffffffff#32, a5, 0xffffffff#32, a3⟩ a11 =
      impliedWord (coeff 10) ⟨a10, a9, a8, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32⟩ a11 - a3
    rw [heval a3 a5 hodd, heval 0#32 1#32 (by decide)]
    simp only [BitVec.sub_self, BitVec.add_zero, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  · have heval : ∀ z5 : Word, z5.getLsbD 0 = true →
        impliedWord (coeff 11) ⟨a11, a10, a9, a8, 0xfffffffe#32, 0xffffffff#32, z5, 0xffffffff#32⟩ a12 =
          a12 - temp2 a11 a10 a9 -
            ((0xffffffff#32 + (a8 - (bigSigma0 0xfffffffe#32 + 0xffffffff#32))) +
              (bigSigma1 0xffffffff#32 + 0#32 + coeff 11)) := by
      intro z5 hz5
      simp only [impliedWord, temp1Base, stateOf, he11, he10, choose_allOnes_n,
        temp2_neg2_allOnes_odd_n z5 hz5]
    exact (heval a5 hodd).trans (heval 1#32 (by decide)).symm
  · let h12 : History := ⟨a12, a11, a10, a9, a8, 0xfffffffe#32, 0xffffffff#32, 0#32⟩
    have h1 : impliedWord (coeff 12) { h12 with x7 := a5 } a13 = impliedWord (coeff 12) h12 a13 - a5 :=
      impliedWord_oldest_n (coeff 12) h12 a13 a5
    have h2 : impliedWord (coeff 12) { h12 with x7 := 1#32 } a13 = impliedWord (coeff 12) h12 a13 - 1#32 :=
      impliedWord_oldest_n (coeff 12) h12 a13 1#32
    change impliedWord (coeff 12) { h12 with x7 := a5 } a13 =
      impliedWord (coeff 12) { h12 with x7 := 1#32 } a13 - a5 + 1#32
    rw [h1, h2]
    have halg : ∀ B x : Word, B - x = B - 1#32 - x + 1#32 := fun B x => by
      simp only [BitVec.sub_eq_add_neg]
      calc B + -x = (-1#32 + 1#32) + (B + -x) := by rw [BitVec.add_left_neg, BitVec.zero_add]
        _ = B + -1#32 + -x + 1#32 := by ac_rfl
    exact halg _ a5

/-- **Exact `r21ZeroCarryJ9` Capacity Wall (`min(127 - k, 64 + k) ≤ 95 ⇒ mBig ≥ 65`)**:
Despite separating ALL FIVE Round-21 equations with ZERO target pins and unpinned odd `a5`,
choosing `k` free bits on `a8` (`|R| = 64 + k`) leaves `|L| = 127 - k`, forcing
`min(|L|, |R|) ≤ 95` bits and therefore `mBig ≥ 65` (`> 2^64`) for ALL `k`! -/
theorem r21ZeroCarryJ9_capacity_wall (k mSmall mBig : Nat)
    (hSmall : mSmall ≤ min (127 - k) (64 + k)) (hsum : mSmall + mBig ≥ 160) :
    min (127 - k) (64 + k) ≤ 95 ∧ mBig ≥ 65 := by
  omega

/-! ### 5.4: Universal Backwards `e14`/`e15` Cycle-Conservation Obstruction -/

/-- **Universal Backwards `e14`/`e15` Cycle-Conservation Obstruction on `Unfrozen21`**:
1. In the zero-target-pin backwards `e14 = -1, a9 = ~~~a10` kill, setting `a8 = a7 + d` cancels
   `a7` identically out of `W[14]` (`E16`), while strictly leaking `-a7` into `W[15]` (`E17`),
   so `W[15]` is NEVER independent of `a7` (injective in `a7`!).
2. Attempting to simultaneously cancel `a8 = a7 + d` out of `W[15]` via the shifted backwards kill
   (`a9 = a8 + d'`) clashes identically with `a9 = ~~~a10`: no two distinct `a7 ≠ a7'` can satisfy
   both `a9 = ~~~a10` and `a9 = (a7 + d) + d'`. -/
theorem unfrozen21_backwards_e14_e15_cycle_conservation (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a6 a11 a12 a13 d d' : Word) :
    let a10b : Word := 0xffffffff#32 + temp2 a13 a12 a11 - (historyOf target).x7
    let a9b : Word := ~~~a10b
    let mk (a7 : Word) : Unfrozen21 :=
      ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, a7, a7 + d, a9b, a10b, a11, a12, a13⟩
    (∀ a7 : Word, (mk a7).w 14 = (mk 0#32).w 14 ∧ (mk a7).w 15 = (mk 0#32).w 15 - a7) ∧
    (∀ a7 a7' : Word, a9b = (a7 + d) + d' → a9b = (a7' + d) + d' → a7 = a7') := by
  intro a10b a9b mk
  constructor
  · intro a7
    have h1 := Unfrozen21.unfrozen21_backwards_e14_linearizes_w14_w15
      coeff initial target a1 a2 a3 a4 a5 a6 a11 a12 a13 a7 (a7 + d)
    have h0 := Unfrozen21.unfrozen21_backwards_e14_linearizes_w14_w15
      coeff initial target a1 a2 a3 a4 a5 a6 a11 a12 a13 0#32 (0#32 + d)
    rcases h1 with ⟨h14, h15⟩
    rcases h0 with ⟨h140, h150⟩
    constructor
    · change (mk a7).w 14 = (mk 0#32).w 14
      rw [h14, h140]
      have halg : ∀ B x y : Word, B - x + (x + y) = B - 0#32 + (0#32 + y) := fun B x y => by
        simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]
        calc B + -x + (x + y) = (-x + x) + (B + y) := by ac_rfl
          _ = B + y := by rw [BitVec.add_left_neg, BitVec.zero_add]
      exact halg _ a7 d
    · change (mk a7).w 15 = (mk 0#32).w 15 - a7
      rw [h15, h150]
      have halg : ∀ B x y : Word, B - (x + y) = B - (0#32 + y) - x := fun B x y => by
        simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      exact halg _ a7 d
  · intro a7 a7' h1 h2
    have heq : (a7 + d) + d' = (a7' + d) + d' := h1.symm.trans h2
    have hsub := congrArg (fun w => w - d' - d) heq
    have hcancel : ∀ x : Word, ((x + d) + d') - d' - d = x := fun x => by
      simp only [BitVec.sub_eq_add_neg]
      calc x + d + d' + -d' + -d = (d' + -d') + (d + -d) + x := by ac_rfl
        _ = x := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    rwa [hcancel a7, hcancel a7'] at hsub

end Idea3CCurvesAndObstructions

end WordRecurrences.StepLeanFirstR21NonContigClaw
