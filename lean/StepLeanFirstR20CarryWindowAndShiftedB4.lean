import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import Step20CrossSigmaAndLinearA6
import StepLeanFirstCompKillKnot
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21Bridge3AndTopMask

namespace WordRecurrences.StepLeanFirstR20CarryWindowAndShiftedB4

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (bigSigma0Inv inv_bigSigma0 smallSigma0Inv smallSigma1Inv
  inv_smallSigma0 inv_smallSigma1 smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open StepLeanFirstCompKillKnot (Unfrozen20 linearA6_w10_exact_e10_coupling)
open StepLeanFirstR21NonSepAudit (mixedDiff2 mixedDiff2_eq_zero_of_add_sep)
open StepLeanFirstR21Bridge3AndTopMask (impliedWord_msb_x4_leaks_bit6)

/-!
# Round-20 Replicating-Table `B < 30` & Truncated Carry-Window `{-1, 0, +1}` Audit +
# Round-21 `ShiftedBridge4_E17_20` (`96b` Free LEFT, `128b` RIGHT) Carry-Window Audit

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `LinearA6_20`,
`Unfrozen20`, `Step20FullSep`, and `ShiftedB4` (**zero `sorry`**, **zero `bv_decide`**,
**zero `native_decide`**, **zero `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Target 1 (R=20 Replicating-Table `B < 30` Bucketed MITM on `E17`)**:
   - Exact replicating-table loophole arithmetic (`r20_replicating_table_sub32_loophole`):
     `B ≤ 30` with `|R| = 2^{(32 - B)/2}` gives `T = 2^{(32 + B)/2} < 2^{32}` (`B = 30 ⇒ |R| = 2,
     T = 2^{31}`).
   - **Positive Discovery (`linearA6_20_msb_a6_w10_diff_exact_7bit_bucket`)**: Across ALL `2^256`
     IVs/targets and ALL `(c, a10, a1, a2, a4, a6)`, `W[10](a6 + msb) - W[10](a6)` in `LinearA6_20`
     depends on ONLY **7 bits (`B = 7`, `≤ 128` buckets)** (`3` from `bigSigma0 a6`, `3` from
     `bigSigma1 e10`, and `1` combined bit-31 parity `p31`), while leaving `E16` and `E18` 100%
     invariant (`linearA6_20_msb_a6_preserves_e16_e18`), and shifting `E19` injectively by `+msb`.
   - **Universal 5-Pin Rigidity on `Unfrozen20`** (`unfrozen20_w9_indep_a4_a6_forces_a7_a8_a9`,
     `unfrozen20_w11_indep_a6_forces_a11Free`, `unfrozen20_w12_linear_a6_forces_a12LinearA6`,
     `unfrozen20_e16_e18_e19_rigidity_master`): directly on `Unfrozen20` with `a3 = c, a5 = ~~~c`,
     requiring `W[9]` indep of `(a4, a6)`, `W[11]` indep of `a6`, and `W[12]` linear `-a6`
     **UNIQUELY FORCES ALL 5 RIGHT PINS** `a7 = c, a8 = c, a9 = a9Free c, a11 = a11Free c a10,
     a12 = a12LinearA6 c a10`, leaving only `a10` (`32b`) against `64b` `(R16, R18)`!
   - **Universal Shift Breakage & `Step20FullSep` Discovery**: MSB shifts on `a3`, `a10`, `a12`
     universally break `W[3]`, `W[9]`, `W[14]`, `W[16]`; new `Step20FullSep` (`a5 = c, a6 = ~~~c,
     e9 = 0, e10 = 0`, `B = 0` on all 4 eqs) `c = -1, a8 = 0, a7[0] = 0` collapse gives `O(1)`
     `bigSigma0Inv(a7)` elimination of `R17` and `q1` collapse of `R16`, yet 2 residual equations
     (`64b`) still enforce `max(N_L, N_R) ≥ 2^32`.

2. **Section 2 — Target 2 (R=20 Truncated Carry-Window `{-1, 0, +1}` Matching & `128b` vs `160b` Phase Transition)**:
   - Exact `BitVec 32` soundness of contiguous carry-window matching (`truncated_carry_window_two_val_sound`,
     `truncated_carry_window_three_val_sound`: `{-1, 0, +1}` deterministic 100% coverage).
   - Universal R=20 truncated carry-window floors (`r20_truncated_carry_window_universal_floors`) and
     exact `128`-bit (`4.0 × 32`, `0` slack) vs `160`-bit (`2.5 × 64`, `+32` slack) phase transition
     (`r20_vs_r21_128_vs_160_phase_transition`).

3. **Section 3 — Target 3 (R=21 `ShiftedBridge4_E17_20` `96b` Free LEFT + Truncated Carry-Window Audit)**:
   - Self-contained `ShiftedB4` (`a6 = c, a7 = ~~~c, e10 = 0, e11 = 0`, `160b L × 128b R`), exact
     4-eq separation `{E17..E20}`, dual-`q0` `(L18, L19)` `O(1)` elimination (`96b` free `L`), and
     end-to-end 21-round preimage equivalence.
   - **Positive Discovery (`shiftedB4_a9_zero_o1_r18_and_w12_choose_kill`)**: at `c = -1, a9 = 0,
     a8[0] = 0`, `a10 = 1, a11 = S0(1)` are constant, `R18` collapses to `R18(0) - bigSigma0 a8`
     (`O(1)` `bigSigma0Inv`), and `W[12]` kills `choose(e12, 0, 0) = 0`.
   - **Universal `D_R = 128` Capacity Walls & `a9 — a8 — a12 — a13` Spanning Tree**:
     `p`-bit RIGHT pin wall `T ≥ 32 + p` (`p ≥ 32 ⇒ T ≥ 64`; `p ≥ 26 ⇒ T ≥ 58 > 57.78`);
     `96b` LEFT non-binding theorem (`T < 64 ⇒ n_L < 64`); `a8 &&& a9 = 0` fails to kill `a10 = S0(a9) + 1`;
     universal `R19` spanning tree `{ (a8, a12), (a8, a9), (a12, a13) }` closing ALL 7 nontrivial
     RIGHT bipartitions of `{a8, a9, a12, a13}` across ALL `2^256` IVs & targets; plus universal
     `L17` `(a4, a5)` `majority` coupling blocking 3-eq LEFT elimination.
-/

/-! ## Shared BitVec, Low-Bit, and Mixed-Difference Helpers -/

private def msb : Word := 0x80000000#32

private theorem fin32_lt {c : Word} {n : Nat} {b : Bool}
    (h : ∀ j : Fin 32, j.val < n → c.getLsbD j.val = b) {i : Nat} (hi : i < 32) (h1 : i < n) :
    c.getLsbD i = b := h ⟨i, hi⟩ h1

private theorem fin32_all {c : Word} {b : Bool}
    (h : ∀ j : Fin 32, c.getLsbD j.val = b) {i : Nat} (hi : i < 32) :
    c.getLsbD i = b := h ⟨i, hi⟩

private theorem bool_not_self_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem neg_ne_zero_of_ne {x : Word} (h : x ≠ 0#32) : -x ≠ 0#32 := by
  intro hz
  have := congrArg Neg.neg hz
  rw [BitVec.neg_neg, BitVec.neg_zero] at this
  exact h this

private theorem lowEq_symm {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans {k : Nat} {x y z : Word}
    (h1 : lowEq k x y) (h2 : lowEq k y z) : lowEq k x z :=
  fun i hi => (h1 i hi).trans (h2 i hi)

private theorem lowEq_mono {k m : Nat} (hkm : k ≤ m) {x y : Word} (h : lowEq m x y) :
    lowEq k x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hkm)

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

private theorem carry_congr_lowEq {k : Nat} {a1 a2 b1 b2 : Word}
    (ha : lowEq k a1 a2) (hb : lowEq k b1 b2) :
    ∀ n, n ≤ k → BitVec.carry n a1 b1 false = BitVec.carry n a2 b2 false := by
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), ha m (by omega), hb m (by omega)]

private theorem add_lowEq_flip_bit {k : Nat} (hk : k < 32) {a1 a2 b1 b2 : Word}
    (ha_low : lowEq k a1 a2) (ha_flip : a1.getLsbD k = !a2.getLsbD k)
    (hb : lowEq (k + 1) b1 b2) :
    lowEq k (a1 + b1) (a2 + b2) ∧ (a1 + b1).getLsbD k = !(a2 + b2).getLsbD k := by
  have hb_low : lowEq k b1 b2 := fun i hi => hb i (by omega)
  refine ⟨lowEq_add' ha_low hb_low, ?_⟩
  rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk,
    carry_congr_lowEq ha_low hb_low k (Nat.le_refl k), ha_flip, hb k (by omega)]
  cases a2.getLsbD k <;> cases b2.getLsbD k <;> cases BitVec.carry k a2 b2 false <;> rfl

private theorem sub_lowEq_flip_bit {k : Nat} (hk : k < 32) {c1 c2 x1 x2 : Word}
    (hc : lowEq (k + 1) c1 c2)
    (h_low : lowEq k x1 x2) (h_flip : x1.getLsbD k = !x2.getLsbD k) :
    lowEq k (c1 - x1) (c2 - x2) ∧ (c1 - x1).getLsbD k = !(c2 - x2).getLsbD k := by
  have hneg : lowEq k (-x1) (-x2) ∧ (-x1).getLsbD k = !(-x2).getLsbD k := by
    have hnot_low : lowEq k (~~~x1) (~~~x2) := lowEq_not h_low
    have hnot_flip : (~~~x1).getLsbD k = !(~~~x2).getLsbD k := by
      simp only [BitVec.getLsbD_not, hk, decide_true, Bool.true_and, h_flip]
    rw [BitVec.neg_eq_not_add x1, BitVec.neg_eq_not_add x2]
    exact add_lowEq_flip_bit hk hnot_low hnot_flip (lowEq_refl (k + 1) 1#32)
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_comm c1, BitVec.add_comm c2]
  exact add_lowEq_flip_bit hk hneg.1 hneg.2 hc

private theorem getLsbD_one_shl (b i : Nat) (hi : i < 32) :
    ((1#32 : Word) <<< b).getLsbD i = decide (i = b) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
  by_cases h : i < b
  · simp [h, show i ≠ b by omega]
  · simp [h, show i - b = 0 ↔ i = b by omega]

private theorem add_msb_eq_xor_msb (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
      have hk : k < 31 := by omega
      have h0 := fin32_lt hall (by omega) hk
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem sub_msb_eq_xor_msb (x : Word) : x - msb = (x ^^^ msb) := by
  have hneg : -msb = msb := by decide
  rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor_msb]

private theorem rotateRight_xor (u v : Word) (r : Nat) :
    BitVec.rotateRight (u ^^^ v) r = (BitVec.rotateRight u r ^^^ BitVec.rotateRight v r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32 <;> simp [h]

private theorem bigSigma0_xor (u v : Word) : bigSigma0 (u ^^^ v) = (bigSigma0 u ^^^ bigSigma0 v) := by
  unfold bigSigma0; rw [rotateRight_xor, rotateRight_xor, rotateRight_xor]; ac_rfl

private theorem bigSigma1_xor (u v : Word) : bigSigma1 (u ^^^ v) = (bigSigma1 u ^^^ bigSigma1 v) := by
  unfold bigSigma1; rw [rotateRight_xor, rotateRight_xor, rotateRight_xor]; ac_rfl

private theorem bigSigma0_inj : Function.Injective bigSigma0 := fun x y h => by
  have := congrArg bigSigma0Inv h
  rwa [inv_bigSigma0, inv_bigSigma0] at this

private theorem choose_zero_l (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false, Bool.true_and]

private theorem choose_allOnes_l (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    fin32_all hall hi, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false]

private theorem choose_mid_allOnes_l (e g : Word) : choose e 0xffffffff#32 g = (e ||| g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_or, hi, decide_true, Bool.true_and, fin32_all hall hi, Bool.and_true]
  cases e.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem choose_same_l (e x : Word) : choose e x x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_same_left_l (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_right_l (x y : Word) : majority y x x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left_l (c y : Word) : majority (~~~c) c y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_l (c y : Word) : majority y (~~~c) c = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_mid_l (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_mid_l2 (c y : Word) : majority (~~~c) y c = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_zero_left_l (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_zero_right_l (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_false]

private theorem impliedWord_next_add_l (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem impliedWord_oldest_l (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_add_l (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  unfold mixedDiff2; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub_l (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  unfold mixedDiff2; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only_l (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 := by
  unfold mixedDiff2; simp only [BitVec.sub_eq_add_neg]
  calc f u1 + -f u1 + -f u0 + f u0 = (f u1 + -f u1) + (-f u0 + f u0) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero]

private theorem mixedDiff2_right_only_l (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 := by
  unfold mixedDiff2; simp only [BitVec.sub_eq_add_neg]
  calc g v1 + -g v0 + -g v1 + g v0 = (g v1 + -g v1) + (-g v0 + g v0) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero]

private theorem add_bit_flip_eq_xor (x : Word) (b : Nat) (hb : b < 32) :
    x ^^^ ((1#32 : Word) <<< b) =
      x + (if x.getLsbD b then -((1#32 : Word) <<< b) else ((1#32 : Word) <<< b)) := by
  cases hxb : x.getLsbD b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcarry : ∀ n, n ≤ 32 → BitVec.carry n x ((1#32 : Word) <<< b) false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega), getLsbD_one_shl b k (by omega)]
        by_cases hkb : k = b
        · subst hkb; simp [hxb]
        · simp [hkb]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false]
  · simp only [↓reduceIte]
    have hdisj : (x ^^^ ((1#32 : Word) <<< b)) + ((1#32 : Word) <<< b) = x := by
      have hcarry : ∀ n, n ≤ 32 → BitVec.carry n (x ^^^ ((1#32 : Word) <<< b)) ((1#32 : Word) <<< b) false = false := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_xor, getLsbD_one_shl b k (by omega)]
          by_cases hkb : k = b
          · subst hkb; simp [hxb]
          · simp [hkb]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    calc x ^^^ ((1#32 : Word) <<< b)
        = ((x ^^^ ((1#32 : Word) <<< b)) + ((1#32 : Word) <<< b)) + -((1#32 : Word) <<< b) := by
          rw [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]
      _ = x + -((1#32 : Word) <<< b) := by rw [hdisj]

private theorem xor_bit_sub_self (x : Word) (b : Nat) (hb : b < 32) :
    (x ^^^ ((1#32 : Word) <<< b)) - x =
      if x.getLsbD b then -((1#32 : Word) <<< b) else ((1#32 : Word) <<< b) := by
  rw [add_bit_flip_eq_xor x b hb, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem xor_three_bits_sub_self (x : Word) (b1 b2 b3 : Nat)
    (hb1 : b1 < 32) (hb2 : b2 < 32) (hb3 : b3 < 32)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) :
    (x ^^^ (((1#32 : Word) <<< b1) ^^^ ((1#32 : Word) <<< b2) ^^^ ((1#32 : Word) <<< b3))) - x =
      (if x.getLsbD b1 then -((1#32 : Word) <<< b1) else ((1#32 : Word) <<< b1)) +
      (if x.getLsbD b2 then -((1#32 : Word) <<< b2) else ((1#32 : Word) <<< b2)) +
      (if x.getLsbD b3 then -((1#32 : Word) <<< b3) else ((1#32 : Word) <<< b3)) := by
  let x1 := x ^^^ ((1#32 : Word) <<< b1)
  let x2 := x1 ^^^ ((1#32 : Word) <<< b2)
  let x3 := x2 ^^^ ((1#32 : Word) <<< b3)
  have hx2_b2 : x1.getLsbD b2 = x.getLsbD b2 := by
    simp only [x1, BitVec.getLsbD_xor, getLsbD_one_shl b1 b2 hb2, show b2 ≠ b1 by omega,
      decide_false, Bool.xor_false]
  have hx3_b3 : x2.getLsbD b3 = x.getLsbD b3 := by
    simp only [x2, x1, BitVec.getLsbD_xor, getLsbD_one_shl b1 b3 hb3, getLsbD_one_shl b2 b3 hb3,
      show b3 ≠ b1 by omega, show b3 ≠ b2 by omega, decide_false, Bool.xor_false]
  have hx3_eq : x ^^^ (((1#32 : Word) <<< b1) ^^^ ((1#32 : Word) <<< b2) ^^^ ((1#32 : Word) <<< b3)) = x3 := by
    simp only [x3, x2, x1]; ac_rfl
  rw [hx3_eq]
  have htele : x3 - x = (x1 - x) + (x2 - x1) + (x3 - x2) := by
    simp only [BitVec.sub_eq_add_neg]
    calc x3 + -x = (x1 + -x1) + (x2 + -x2) + (x3 + -x) := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      _ = (x1 + -x) + (x2 + -x1) + (x3 + -x2) := by ac_rfl
  rw [htele, xor_bit_sub_self x b1 hb1, xor_bit_sub_self x1 b2 hb2, xor_bit_sub_self x2 b3 hb3,
    hx2_b2, hx3_b3]

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private theorem lowEq31_add_msb (x : Word) : lowEq 31 (x + msb) x := by
  rw [add_msb_eq_xor_msb]; intro i hi
  have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
  rw [BitVec.getLsbD_xor, fin32_lt hall (by omega) hi, Bool.xor_false]

private theorem bigSigma0_add_msb_lowEq9 (x : Word) :
    lowEq 9 (bigSigma0 (x + msb)) (bigSigma0 x) := by
  rw [add_msb_eq_xor_msb, bigSigma0_xor]; intro i hi
  have hall : ∀ j : Fin 32, j.val < 9 → (bigSigma0 msb).getLsbD j.val = false := by decide
  rw [BitVec.getLsbD_xor, fin32_lt hall (by omega) hi, Bool.xor_false]

private theorem bigSigma1_add_msb_lowEq6_flip6 (x : Word) :
    lowEq 6 (bigSigma1 (x + msb)) (bigSigma1 x) ∧
    (bigSigma1 (x + msb)).getLsbD 6 = !(bigSigma1 x).getLsbD 6 := by
  rw [add_msb_eq_xor_msb, bigSigma1_xor]
  constructor
  · intro i hi
    have hall : ∀ j : Fin 32, j.val < 6 → (bigSigma1 msb).getLsbD j.val = false := by decide
    rw [BitVec.getLsbD_xor, fin32_lt hall (by omega) hi, Bool.xor_false]
  · have h6 : (bigSigma1 msb).getLsbD 6 = true := by decide
    rw [BitVec.getLsbD_xor, h6, Bool.xor_true]

/-- Local copy of universal 1-bit `x0` MSB bit-6 leakage on `impliedWord` (all `2^256` contexts). -/
private theorem impliedWord_msb_x0_leaks_bit6_l (k : Word) (h : History) (nxt : Word) :
    (impliedWord k { h with x0 := h.x0 + msb } nxt).getLsbD 6 ≠
      (impliedWord k h nxt).getLsbD 6 := by
  have hx0_7 : lowEq 7 (h.x0 + msb) h.x0 := fun i hi => (lowEq31_add_msb h.x0) i (by omega)
  let e0 := h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)
  have he : h.x4 + (h.x0 + msb - temp2 h.x1 h.x2 h.x3) = e0 + msb := by
    simp only [e0, BitVec.sub_eq_add_neg]; ac_rfl
  have hS1 := bigSigma1_add_msb_lowEq6_flip6 e0
  have htop7 : lowEq 7 (nxt - temp2 (h.x0 + msb) h.x1 h.x2) (nxt - temp2 h.x0 h.x1 h.x2) := by
    refine lowEq_sub' (lowEq_refl 7 nxt) (lowEq_add' ?_ (lowEq_majority hx0_7 (lowEq_refl 7 _) (lowEq_refl 7 _)))
    exact fun i hi => (bigSigma0_add_msb_lowEq9 h.x0) i (by omega)
  have hrest7 : lowEq 7
      ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
        (choose (e0 + msb)
          (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k))
      ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
        (choose e0
          (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)) :=
    lowEq_add' (lowEq_refl 7 _)
      (lowEq_add' (lowEq_choose (fun i hi => (lowEq31_add_msb e0) i (by omega))
        (lowEq_refl 7 _) (lowEq_refl 7 _)) (lowEq_refl 7 k))
  have hsum := add_lowEq_flip_bit (by decide : 6 < 32) hS1.1 hS1.2 hrest7
  have hsub := sub_lowEq_flip_bit (by decide : 6 < 32) htop7 hsum.1 hsum.2
  have hrew : ∀ (hT s1T chT : Word), hT + (s1T + chT + k) = s1T + (hT + (chT + k)) := fun _ _ _ => by ac_rfl
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, hrew, hrew]
  change (nxt - temp2 (h.x0 + msb) h.x1 h.x2 -
      (bigSigma1 (e0 + msb) +
        (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6) +
          (choose (e0 + msb) (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
            (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)))).getLsbD 6 ≠
    (nxt - temp2 h.x0 h.x1 h.x2 -
      (bigSigma1 e0 +
        (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6) +
          (choose e0 (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
            (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)))).getLsbD 6
  rw [hsub.2]
  exact bool_not_self_ne _

/-! ## Section 1: Target 1 — Replicating-Table `B < 30` Bucketed MITM on Round-20 `E17` -/

section Target1R20ReplicatingTable

/-- **Exact Replicating-Table `B < 30` Arithmetic Loophole & Converse Floors**:
1. **Positive loophole**: If `E17(L, R) = F_L(L) + F_R(R, bucket(L)) = 0` with `bucket(L) ∈ 2^B` and
   `B ≤ 30`, then setting `r = (32 - B) / 2 ≥ 1`, `|R| = 2^r`, and `N_L = 2^{32 - r}` yields:
   - `N_L * |R| = 2^{32}` (full 32-bit coverage of `E17 = 0`),
   - table build `2^B * |R| ≤ 2^{31} < 2^{32}` AND stream `N_L ≤ 2^{31} < 2^{32}`!
   Concretely: at `B = 30`, `|R| = 2` (`1` free bit!), `T = 2^{31} < 2^{32}`;
   at `B = 7`, `|R| = 2^{12}`, `T = 2^{20} < 2^{32}`!
2. **Converse trivial-shift wall**: If `|R| = 1`, `N_L * 1 ≥ 2^{32}` forces `N_L ≥ 2^{32}`.
3. **Converse `(R16, R18)` 64-bit collision wall**: If constructing a pair `r0 ≠ r1` preserving
   the 64-bit pair `(R16, R18)` requires birthday search `T_coll^2 ≥ 2^{64}`, then `T_coll ≥ 2^{32}`. -/
theorem r20_replicating_table_sub32_loophole :
    (∀ B : Nat, B ≤ 30 →
      let r := (32 - B) / 2
      2 ^ (32 - r) * 2 ^ r = 2 ^ 32 ∧
      2 ^ B * 2 ^ r < 2 ^ 32 ∧
      2 ^ (32 - r) < 2 ^ 32) ∧
    (2 ^ 30 * 2 ^ 1 = 2 ^ 31 ∧ 2 ^ 31 * 2 ^ 1 = 2 ^ 32 ∧ 2 ^ 31 < 2 ^ 32) ∧
    (2 ^ 7 * 2 ^ 12 = 2 ^ 19 ∧ 2 ^ 20 * 2 ^ 12 = 2 ^ 32 ∧ 2 ^ 20 < 2 ^ 32) ∧
    (∀ NL : Nat, 2 ^ 32 ≤ NL * 1 → 2 ^ 32 ≤ NL) ∧
    (∀ Tcoll : Nat, 2 ^ 64 ≤ Tcoll * Tcoll → 2 ^ 32 ≤ Tcoll) := by
  refine ⟨?_, by decide, by decide, fun NL h => by omega, ?_⟩
  · intro B hB
    dsimp only
    have hr1 : 1 ≤ (32 - B) / 2 := by omega
    have hr32 : (32 - B) / 2 ≤ 32 := by omega
    have hBr : B + (32 - B) / 2 < 32 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.pow_add, Nat.sub_add_cancel hr32]
    · rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) hBr
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · intro Tcoll h
    apply Classical.byContradiction; intro hlt
    have h1 : Tcoll < 2 ^ 32 := Nat.lt_of_not_le hlt
    have h2 : Tcoll * Tcoll < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
    rw [← Nat.pow_add] at h2
    omega

/-! ### 1.1: POSITIVE DISCOVERY — Exact 7-Bit (`B = 7`) `LinearA6_20` `W[10]` MSB-`a6` Shift -/

/-- Exact 7-bit lookup function for `W[10](a6 + msb) - W[10](a6)` in `LinearA6_20` (`2^7 = 128` values!). -/
def linA6MsbA6Diff7 (s0_9 s0_18 s0_29 s1_6 s1_20 s1_25 p31 : Bool) : Word :=
  ((if s0_9 then -((1#32 : Word) <<< 9) else ((1#32 : Word) <<< 9)) +
   (if s0_18 then -((1#32 : Word) <<< 18) else ((1#32 : Word) <<< 18)) +
   (if s0_29 then -((1#32 : Word) <<< 29) else ((1#32 : Word) <<< 29))) -
  ((if s1_6 then -((1#32 : Word) <<< 6) else ((1#32 : Word) <<< 6)) +
   (if s1_20 then -((1#32 : Word) <<< 20) else ((1#32 : Word) <<< 20)) +
   (if s1_25 then -((1#32 : Word) <<< 25) else ((1#32 : Word) <<< 25))) +
  (if p31 then msb else 0#32)

/-- **POSITIVE DISCOVERY (`LinearA6_20`: Exact `B = 7` Sparse MSB-`a6` Shift in `W[10]`)**:
Across ALL `2^256` IVs, ALL `2^256` targets, and ALL `(c, a10, a1, a2, a4, a6)`:
1. Shifting `a6 ↦ a6 + msb` leaves `W[10](a6 + msb) - W[10](a6)` **100% DETERMINED BY ONLY 7 BITS**
   (`3` bits of `bigSigma0 a6` at `{9, 18, 29}`, `3` bits of `bigSigma1 e10` at `{6, 20, 25}`, and
   `1` combined bit-31 parity `p31`), i.e., **`B = 7 << 30`** (`≤ 128` bucket values)!
2. It leaves BOTH `E16` and `E18` **100% INVARIANT** (`localRes 16` and `localRes 18` unchanged),
3. Yet shifts `E19` strictly by **`+msb ≠ 0`** (`E19` is strictly injective in `a6`)! -/
theorem linearA6_20_msb_a6_w10_diff_exact_7bit_bucket (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    let e10 := a6 + (s.a10 - temp2 s.a9 s.c s.c)
    let g10 := a4 + (s.c - (bigSigma0 s.c + a6))
    let p31 := ((majority (a6 + msb) (~~~s.c) a4).getLsbD 31 ^^ (majority a6 (~~~s.c) a4).getLsbD 31) ^^
               (((e10 + msb) ||| (g10 - msb)).getLsbD 31 ^^ (e10 ||| g10).getLsbD 31)
    s.w a1 a2 a4 (a6 + msb) 10 - s.w a1 a2 a4 a6 10 =
      linA6MsbA6Diff7
        ((bigSigma0 a6).getLsbD 9) ((bigSigma0 a6).getLsbD 18) ((bigSigma0 a6).getLsbD 29)
        ((bigSigma1 e10).getLsbD 6) ((bigSigma1 e10).getLsbD 20) ((bigSigma1 e10).getLsbD 25)
        p31 := by
  dsimp only
  let e10 := a6 + (s.a10 - temp2 s.a9 s.c s.c)
  let g10 := a4 + (s.c - (bigSigma0 s.c + a6))
  have hw0 := linearA6_w10_exact_e10_coupling s a1 a2 a4 a6
  have hw1 := linearA6_w10_exact_e10_coupling s a1 a2 a4 (a6 + msb)
  have he1 : a6 + msb + (s.a10 - temp2 s.a9 s.c s.c) = e10 + msb := by
    simp only [e10]; ac_rfl
  have hg1 : a4 + (s.c - (bigSigma0 s.c + (a6 + msb))) = g10 - msb := by
    simp only [g10, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hw1, hw0, he1, hg1]
  have hS0_msb : bigSigma0 msb = (((1#32 : Word) <<< 9) ^^^ ((1#32 : Word) <<< 18) ^^^ ((1#32 : Word) <<< 29)) := by
    decide
  have hS1_msb : bigSigma1 msb = (((1#32 : Word) <<< 6) ^^^ ((1#32 : Word) <<< 20) ^^^ ((1#32 : Word) <<< 25)) := by
    decide
  have hdS0 : bigSigma0 (a6 + msb) - bigSigma0 a6 =
      (if (bigSigma0 a6).getLsbD 9 then -((1#32 : Word) <<< 9) else ((1#32 : Word) <<< 9)) +
      (if (bigSigma0 a6).getLsbD 18 then -((1#32 : Word) <<< 18) else ((1#32 : Word) <<< 18)) +
      (if (bigSigma0 a6).getLsbD 29 then -((1#32 : Word) <<< 29) else ((1#32 : Word) <<< 29)) := by
    rw [add_msb_eq_xor_msb, bigSigma0_xor, hS0_msb]
    exact xor_three_bits_sub_self (bigSigma0 a6) 9 18 29
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdS1 : bigSigma1 (e10 + msb) - bigSigma1 e10 =
      (if (bigSigma1 e10).getLsbD 6 then -((1#32 : Word) <<< 6) else ((1#32 : Word) <<< 6)) +
      (if (bigSigma1 e10).getLsbD 20 then -((1#32 : Word) <<< 20) else ((1#32 : Word) <<< 20)) +
      (if (bigSigma1 e10).getLsbD 25 then -((1#32 : Word) <<< 25) else ((1#32 : Word) <<< 25)) := by
    rw [add_msb_eq_xor_msb, bigSigma1_xor, hS1_msb]
    exact xor_three_bits_sub_self (bigSigma1 e10) 6 20 25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmsb_sub : ∀ u v : Word, lowEq 31 u v →
      u - v = if (u.getLsbD 31 ^^ v.getLsbD 31) then msb else 0#32 := by
    intro u v hlo
    cases hxor : (u.getLsbD 31 ^^ v.getLsbD 31)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : u = v := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h31 : i = 31
        · subst h31; cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
        · exact hlo i (by omega)
      rw [heq, BitVec.sub_self]
    · simp only [↓reduceIte]
      have hxu : u = v ^^^ msb := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_xor]
        by_cases h31 : i = 31
        · subst h31
          have hm31 : msb.getLsbD 31 = true := by decide
          rw [hm31]
          cases hu : u.getLsbD 31 <;> cases hv : v.getLsbD 31 <;> simp_all
        · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
          rw [fin32_lt hall hi (by omega), Bool.xor_false]
          exact hlo i (by omega)
      rw [hxu, ← add_msb_eq_xor_msb, BitVec.add_comm, BitVec.add_sub_cancel]
  have hmaj_lo : lowEq 31 (majority (a6 + msb) (~~~s.c) a4) (majority a6 (~~~s.c) a4) :=
    lowEq_majority (lowEq31_add_msb a6) (lowEq_refl 31 _) (lowEq_refl 31 _)
  have hor_lo : lowEq 31 ((e10 + msb) ||| (g10 - msb)) (e10 ||| g10) := by
    intro i hi
    have he_i := lowEq31_add_msb e10 i hi
    have hg_i : (g10 - msb).getLsbD i = g10.getLsbD i := by
      rw [sub_msb_eq_xor_msb, ← add_msb_eq_xor_msb]; exact lowEq31_add_msb g10 i hi
    simp only [BitVec.getLsbD_or, he_i, hg_i]
  have hdmaj := hmsb_sub _ _ hmaj_lo
  have hdor := hmsb_sub _ _ hor_lo
  have hpar : ∀ b1 b2 : Bool,
      (if b1 then msb else 0#32) - (if b2 then msb else 0#32) =
        if (b1 ^^ b2) then msb else 0#32 := by
    intro b1 b2; cases b1 <;> cases b2 <;> decide
  have halg : ∀ C S01 S00 M1 M0 S11 S10 O1 O0 K : Word,
      (C - ((s.c + (s.c - (S01 + M1))) + (S11 + O1 + K))) -
      (C - ((s.c + (s.c - (S00 + M0))) + (S10 + O0 + K))) =
      (S01 - S00) - (S11 - S10) + ((M1 - M0) - (O1 - O0)) := by
    intro C S01 S00 M1 M0 S11 S10 O1 O0 K
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc C + (-s.c + (-s.c + (S01 + M1)) + (-S11 + -O1 + -K)) +
          (-C + (s.c + (s.c + (-S00 + -M0)) + (S10 + O0 + K)))
        = (C + -C) + (-s.c + s.c) + (-s.c + s.c) + (-K + K) +
            ((S01 + -S00) + (-S11 + S10) + ((M1 + -M0) + (-O1 + O0))) := by ac_rfl
      _ = _ := by
          simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have hw_unfold : ∀ x y z : Word, temp2 x y z = bigSigma0 x + majority x y z := fun _ _ _ => rfl
  rw [hw_unfold (a6 + msb), hw_unfold a6]
  unfold linA6MsbA6Diff7
  rw [halg, hdS0, hdS1, hdmaj, hdor, hpar]

theorem linearA6_20_msb_a6_preserves_e16_e18_and_shifts_e19 (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    s.localRes a1 a2 a4 (a6 + msb) 16 = s.localRes a1 a2 a4 a6 16 ∧
    s.localRes a1 a2 a4 (a6 + msb) 18 = s.localRes a1 a2 a4 a6 18 ∧
    s.localRes a1 a2 a4 (a6 + msb) 19 = s.localRes a1 a2 a4 a6 19 + msb ∧
    s.localRes a1 a2 a4 (a6 + msb) 19 ≠ s.localRes a1 a2 a4 a6 19 := by
  have h16 : s.localRes a1 a2 a4 (a6 + msb) 16 = s.localRes a1 a2 a4 a6 16 := by
    rw [Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 a4 (a6 + msb),
      Step20CrossSigmaAndLinearA6.e16_indep_a4_a6 s a1 a2 a4 a6]
  have h18 : s.localRes a1 a2 a4 (a6 + msb) 18 = s.localRes a1 a2 a4 a6 18 := by
    rw [Step20CrossSigmaAndLinearA6.e18_indep_a6 s a1 a2 a4 (a6 + msb),
      Step20CrossSigmaAndLinearA6.e18_indep_a6 s a1 a2 a4 a6]
  have h19 : s.localRes a1 a2 a4 (a6 + msb) 19 = s.localRes a1 a2 a4 a6 19 + msb := by
    rw [Step20CrossSigmaAndLinearA6.e19_linear_a6 s a1 a2 a4 (a6 + msb),
      Step20CrossSigmaAndLinearA6.e19_linear_a6 s a1 a2 a4 a6]; ac_rfl
  refine ⟨h16, h18, h19, ?_⟩
  intro heq
  rw [h19] at heq
  have hm : msb = 0#32 := by
    have := congrArg (fun z : Word => z - s.localRes a1 a2 a4 a6 19) heq
    simpa only [BitVec.add_comm _ msb, BitVec.add_sub_cancel, BitVec.sub_self] using this
  exact absurd hm (by decide)

/-! ### 1.2: UNIVERSAL 5-PIN RIGIDITY ON `Unfrozen20` (`LinearA6_20` IS UNIQUELY FORCED!) -/

private theorem exists_lowest_zero_bit (e : Word) (he : e ≠ 0xffffffff#32) :
    ∃ k : Nat, k < 32 ∧ e.getLsbD k = false ∧ ∀ i, i < k → e.getLsbD i = true := by
  have hex : ∃ k : Nat, k < 32 ∧ e.getLsbD k = false := by
    apply Classical.byContradiction; intro hnone
    apply he; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
    rw [fin32_all hall hi]
    cases hei : e.getLsbD i
    · exact absurd ⟨i, hi, hei⟩ hnone
    · rfl
  have hmin : ∀ n : Nat, (∃ k, k < n ∧ k < 32 ∧ e.getLsbD k = false) →
      ∃ k, k < 32 ∧ e.getLsbD k = false ∧ ∀ i, i < k → e.getLsbD i = true := by
    intro n
    induction n with
    | zero => rintro ⟨k, hk, _⟩; omega
    | succ m ih =>
      rintro ⟨k, hkm, hk32, hkf⟩
      by_cases hex_prev : ∃ j, j < m ∧ j < 32 ∧ e.getLsbD j = false
      · exact ih hex_prev
      · refine ⟨k, hk32, hkf, ?_⟩
        intro i hik
        cases hei : e.getLsbD i
        · exfalso; exact hex_prev ⟨i, by omega, by omega, hei⟩
        · rfl
  rcases hex with ⟨k, hk32, hkf⟩
  exact hmin 32 ⟨k, hk32, hk32, hkf⟩

private theorem choose_sub_linear_const_forces_allOnes (e F0 G0 : Word)
    (hconst : ∀ x : Word, choose e (x + F0) G0 - x = choose e (0#32 + F0) G0 - 0#32) :
    e = 0xffffffff#32 := by
  apply Classical.byContradiction; intro hne
  rcases exists_lowest_zero_bit e hne with ⟨k, hk32, hek, hlo⟩
  have hbit := congrArg (fun w : Word => w.getLsbD k) (hconst ((1#32 : Word) <<< k))
  have hx_lo : lowEq k ((1#32 : Word) <<< k) 0#32 := by
    intro i hi; rw [getLsbD_one_shl k i (by omega), BitVec.getLsbD_zero]; simp [show i ≠ k by omega]
  have hx_k : ((1#32 : Word) <<< k).getLsbD k = !(0#32 : Word).getLsbD k := by
    rw [getLsbD_one_shl k k hk32, BitVec.getLsbD_zero]; simp
  have hf_lo : lowEq k (((1#32 : Word) <<< k) + F0) (0#32 + F0) :=
    lowEq_add' hx_lo (lowEq_refl k F0)
  have hch_lo : lowEq (k + 1) (choose e (((1#32 : Word) <<< k) + F0) G0) (choose e (0#32 + F0) G0) := by
    intro i hi
    by_cases hik : i = k
    · subst hik; simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, hek, Bool.false_and]
    · exact lowEq_choose (lowEq_refl k e) hf_lo (lowEq_refl k G0) i (by omega)
  have hflip := (sub_lowEq_flip_bit hk32 hch_lo hx_lo hx_k).2
  rw [hflip] at hbit
  exact bool_not_self_ne _ hbit

private theorem majority_sub_linear_const_forces_comp (a c : Word)
    (hconst : ∀ x : Word, x - majority a x (~~~c) = 0#32 - majority a 0#32 (~~~c)) :
    a = c := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  apply Classical.byContradiction; intro hne
  have ha_eq : a.getLsbD b = (~~~c).getLsbD b := by
    rw [BitVec.getLsbD_not, decide_eq_true hb, Bool.true_and]
    cases ha : a.getLsbD b <;> cases hc : c.getLsbD b <;> simp_all
  have hmaj_eq : majority a ((1#32 : Word) <<< b) (~~~c) = majority a 0#32 (~~~c) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl b i hi,
      BitVec.getLsbD_zero]
    by_cases hib : i = b
    · subst hib; rw [ha_eq]; simp only [decide_true]; cases (~~~c).getLsbD i <;> rfl
    · simp [hib]
  have hEq := hconst ((1#32 : Word) <<< b)
  rw [hmaj_eq] at hEq
  have hzero : ((1#32 : Word) <<< b) = 0#32 := by
    have h1 := congrArg (fun z : Word => z + majority a 0#32 (~~~c)) hEq
    simpa only [BitVec.sub_add_cancel] using h1
  have hb1 := congrArg (fun z : Word => z.getLsbD b) hzero
  rw [getLsbD_one_shl b b hb, BitVec.getLsbD_zero] at hb1
  simp at hb1

/-- **UNIVERSAL 3-PIN RIGIDITY OF `W[9]` ON `Unfrozen20` (All `2^256` IVs & Targets)**:
Directly on `Unfrozen20` with `a3 = c, a5 = ~~~c`, if `W[9]` is independent of `(a4, a6)`, then
**`a7 = c ∧ a8 = c ∧ a9 = a9Free c`** are ALL UNIQUELY FORCED! -/
theorem unfrozen20_w9_indep_a4_a6_forces_a7_a8_a9 (u : Unfrozen20) (c : Word)
    (ha3 : u.a3 = c) (ha5 : u.a5 = ~~~c)
    (hind : ∀ a4 a6 : Word,
      ({ u with a4 := a4, a6 := a6 }.w 9) = ({ u with a4 := 0#32, a6 := 0#32 }.w 9)) :
    u.a7 = c ∧ u.a8 = c ∧ u.a9 = a9Free c := by
  have hw9_eq : ∀ a4 a6 : Word,
      ({ u with a4 := a4, a6 := a6 }.w 9) =
        u.a10 - temp2 u.a9 u.a8 u.a7 -
          ((u.a2 + a6 - bigSigma0 (~~~c) - a4) +
            (bigSigma1 (~~~c + (u.a9 - temp2 u.a8 u.a7 a6)) +
              choose (~~~c + (u.a9 - temp2 u.a8 u.a7 a6))
                (a4 + (u.a8 - temp2 u.a7 a6 (~~~c)))
                (c + (u.a7 - temp2 a6 (~~~c) a4)) + u.coeff 9)) := by
    intro a4 a6
    change impliedWord (u.coeff 9) ⟨u.a9, u.a8, u.a7, a6, u.a5, a4, u.a3, u.a2⟩ u.a10 = _
    rw [ha3, ha5]
    simp only [impliedWord, temp1Base, stateOf, temp2, majority_comp_mid_l2]
    congr 1; congr 1
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  -- Step 1: Fix `a6 = ~~~c` to force `e9(~~~c) = 0xffffffff`
  let e9Of : Word → Word := fun a6 => ~~~c + (u.a9 - temp2 u.a8 u.a7 a6)
  have he9_notc : e9Of (~~~c) = 0xffffffff#32 := by
    apply choose_sub_linear_const_forces_allOnes (e9Of (~~~c))
      (u.a8 - temp2 u.a7 (~~~c) (~~~c)) (c + (u.a7 - (bigSigma0 (~~~c) + ~~~c)))
    intro a4
    have hEq := (hind a4 (~~~c)).trans (hind 0#32 (~~~c)).symm
    rw [hw9_eq a4 (~~~c), hw9_eq 0#32 (~~~c)] at hEq
    have hmaj_const : ∀ x : Word, temp2 (~~~c) (~~~c) x = bigSigma0 (~~~c) + ~~~c := fun x => by
      rw [temp2, majority_same_left_l]
    rw [hmaj_const a4, hmaj_const 0#32] at hEq
    have hcancel : ∀ T H S K A B : Word, T - (H + A + (S + B + K)) = T - (H + S + K) - (A + B) :=
      fun _ _ _ _ _ _ => by simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hrew : ∀ x : Word, u.a2 + ~~~c - bigSigma0 (~~~c) - x = (u.a2 + ~~~c - bigSigma0 (~~~c)) + (-x) :=
      fun x => by simp only [BitVec.sub_eq_add_neg]
    rw [hrew a4, hrew 0#32, hcancel, hcancel] at hEq
    have hsub := (BitVec.sub_right_inj _).mp hEq
    change choose (e9Of (~~~c)) (a4 + (u.a8 - temp2 u.a7 (~~~c) (~~~c)))
        (c + (u.a7 - (bigSigma0 (~~~c) + ~~~c))) - a4 =
      choose (e9Of (~~~c)) (0#32 + (u.a8 - temp2 u.a7 (~~~c) (~~~c)))
        (c + (u.a7 - (bigSigma0 (~~~c) + ~~~c))) - 0#32
    dsimp only [e9Of]
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_comm] using hsub
  -- Step 2: Prove `u.a8 = u.a7`
  have ha87 : u.a8 = u.a7 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    apply Classical.byContradiction; intro hne
    let a6_0 : Word := ~~~c
    let a6_1 : Word := (~~~c) ^^^ ((1#32 : Word) <<< b)
    have hmaj_diff : ∀ i : Nat, i < 32 →
        (majority u.a8 u.a7 a6_1).getLsbD i =
          if i = b then !(majority u.a8 u.a7 a6_0).getLsbD i else (majority u.a8 u.a7 a6_0).getLsbD i := by
      intro i hi
      simp only [a6_1, a6_0, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl b i hi]
      by_cases hib : i = b
      · subst hib
        cases h8 : u.a8.getLsbD i <;> cases h7 : u.a7.getLsbD i <;> cases hc : (~~~c).getLsbD i <;>
          simp_all
      · simp [hib]
    have hmaj_eq_xor : majority u.a8 u.a7 a6_1 = majority u.a8 u.a7 a6_0 ^^^ ((1#32 : Word) <<< b) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [hmaj_diff i hi, BitVec.getLsbD_xor, getLsbD_one_shl b i hi]
      by_cases hib : i = b <;> simp [hib]
    have hmaj_bit_b : (majority u.a8 u.a7 a6_0).getLsbD b = (~~~c).getLsbD b := by
      simp only [a6_0, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases h8 : u.a8.getLsbD b <;> cases h7 : u.a7.getLsbD b <;> cases hc : (~~~c).getLsbD b <;>
        simp_all
    have he9_shift : e9Of a6_1 =
        0xffffffff#32 + (if (~~~c).getLsbD b then ((1#32 : Word) <<< b) else -((1#32 : Word) <<< b)) := by
      have hdiff : e9Of a6_1 - e9Of a6_0 = -(majority u.a8 u.a7 a6_1 - majority u.a8 u.a7 a6_0) := by
        simp only [e9Of, temp2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc ~~~c + (u.a9 + (-bigSigma0 u.a8 + -majority u.a8 u.a7 a6_1)) +
              (-(~~~c) + (-u.a9 + (bigSigma0 u.a8 + majority u.a8 u.a7 a6_0)))
            = (~~~c + -(~~~c)) + (u.a9 + -u.a9) + (-bigSigma0 u.a8 + bigSigma0 u.a8) +
                (-majority u.a8 u.a7 a6_1 + majority u.a8 u.a7 a6_0) := by ac_rfl
          _ = -majority u.a8 u.a7 a6_1 + majority u.a8 u.a7 a6_0 := by
              rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_left_neg,
                BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rw [he9_notc, hmaj_eq_xor, xor_bit_sub_self _ b hb, hmaj_bit_b] at hdiff
      have hneg_ite : -(if (~~~c).getLsbD b then -((1#32 : Word) <<< b) else ((1#32 : Word) <<< b)) =
          if (~~~c).getLsbD b then ((1#32 : Word) <<< b) else -((1#32 : Word) <<< b) := by
        cases (~~~c).getLsbD b <;> simp [BitVec.neg_neg]
      rw [hneg_ite] at hdiff
      calc e9Of a6_1 = (e9Of a6_1 - 0xffffffff#32) + 0xffffffff#32 := (BitVec.sub_add_cancel _ _).symm
        _ = 0xffffffff#32 + _ := by rw [hdiff, BitVec.add_comm]
    cases hncb : (~~~c).getLsbD b
    · -- Subcase 2b: `(~~~c)[b] = false`, so `a6_1 = a6_0 + (1<<<b)`, `e9Of a6_1 = 0xffffffff ^^^ (1<<<b)`
      simp only [hncb, Bool.false_eq_true, ↓reduceIte] at he9_shift
      have he9_xor : e9Of a6_1 = 0xffffffff#32 ^^^ ((1#32 : Word) <<< b) := by
        rw [he9_shift]; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : 0xffffffff#32 + -((1#32 : Word) <<< b) = 0xffffffff#32 - ((1#32 : Word) <<< b) :=
          (BitVec.sub_eq_add_neg _ _).symm
        rw [h1]
        have hsub_xor : (0xffffffff#32 : Word) - ((1#32 : Word) <<< b) = 0xffffffff#32 ^^^ ((1#32 : Word) <<< b) := by
          have hall1 : (0xffffffff#32 : Word).getLsbD b = true := by
            have hf : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
            exact hf ⟨b, hb⟩
          have hfx := add_bit_flip_eq_xor 0xffffffff#32 b hb
          rw [hall1] at hfx; simp only [↓reduceIte] at hfx; rw [hfx, BitVec.sub_eq_add_neg]
        rw [hsub_xor]
      have ha6_add : a6_1 = a6_0 + ((1#32 : Word) <<< b) := by
        rw [show a6_1 = a6_0 ^^^ ((1#32 : Word) <<< b) from rfl, add_bit_flip_eq_xor a6_0 b hb]
        simp [a6_0, hncb]
      have hEq := (hind 0#32 a6_1).trans (hind 0#32 a6_0).symm
      rw [hw9_eq 0#32 a6_1, hw9_eq 0#32 a6_0] at hEq
      change u.a10 - temp2 u.a9 u.a8 u.a7 -
          ((u.a2 + a6_1 - bigSigma0 (~~~c) - 0#32) +
            (bigSigma1 (e9Of a6_1) +
              choose (e9Of a6_1) (0#32 + (u.a8 - temp2 u.a7 a6_1 (~~~c)))
                (c + (u.a7 - temp2 a6_1 (~~~c) 0#32)) + u.coeff 9)) =
        u.a10 - temp2 u.a9 u.a8 u.a7 -
          ((u.a2 + a6_0 - bigSigma0 (~~~c) - 0#32) +
            (bigSigma1 (e9Of a6_0) +
              choose (e9Of a6_0) (0#32 + (u.a8 - temp2 u.a7 a6_0 (~~~c)))
                (c + (u.a7 - temp2 a6_0 (~~~c) 0#32)) + u.coeff 9)) at hEq
      have hinner := (BitVec.sub_right_inj _).mp hEq
      rw [he9_notc, he9_xor, choose_allOnes_l] at hinner
      have hS1_ff : bigSigma1 0xffffffff#32 = 0xffffffff#32 := by decide
      have hS1_diff : bigSigma1 (0xffffffff#32 ^^^ ((1#32 : Word) <<< b)) - bigSigma1 0xffffffff#32 =
          -(bigSigma1 ((1#32 : Word) <<< b)) := by
        rw [bigSigma1_xor, hS1_ff]
        apply BitVec.eq_of_toNat_eq
        have hxor_not : (0xffffffff#32 : Word) ^^^ bigSigma1 ((1#32 : Word) <<< b) =
            ~~~(bigSigma1 ((1#32 : Word) <<< b)) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hf : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, hf ⟨i, hi⟩]
          cases (bigSigma1 ((1#32 : Word) <<< b)).getLsbD i <;> rfl
        rw [hxor_not]
        have hsub : ~~~(bigSigma1 ((1#32 : Word) <<< b)) - 0xffffffff#32 = -(bigSigma1 ((1#32 : Word) <<< b)) := by
          have h1 : (0xffffffff#32 : Word) = -1#32 := by decide
          rw [h1, BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.neg_eq_not_add]
        rw [hsub]
      -- Extract `Δ(h9 + choose) = bigSigma1 (1 <<< b)`
      let f0 := 0#32 + (u.a8 - temp2 u.a7 a6_0 (~~~c))
      let f1 := 0#32 + (u.a8 - temp2 u.a7 a6_1 (~~~c))
      let g1 := c + (u.a7 - temp2 a6_1 (~~~c) 0#32)
      let ch1 := choose (0xffffffff#32 ^^^ ((1#32 : Word) <<< b)) f1 g1
      have hΔ_eq : ((1#32 : Word) <<< b) + (f1 - f0) + (ch1 - f1) = bigSigma1 ((1#32 : Word) <<< b) := by
        have h1 : ((u.a2 + a6_1 - bigSigma0 (~~~c) - 0#32) - (u.a2 + a6_0 - bigSigma0 (~~~c) - 0#32)) +
            (ch1 - f0) = -(bigSigma1 (0xffffffff#32 ^^^ ((1#32 : Word) <<< b)) - bigSigma1 0xffffffff#32) := by
          have hsub0 : ((u.a2 + a6_1 - bigSigma0 (~~~c) - 0#32) +
              (bigSigma1 (0xffffffff#32 ^^^ ((1#32 : Word) <<< b)) + ch1 + u.coeff 9)) -
            ((u.a2 + a6_0 - bigSigma0 (~~~c) - 0#32) +
              (bigSigma1 0xffffffff#32 + f0 + u.coeff 9)) = 0#32 := by
            rw [hinner, BitVec.sub_self]
          have hre : ∀ H1 H0 S1 S0 C1 C0 K : Word,
              (H1 + (S1 + C1 + K)) - (H0 + (S0 + C0 + K)) = 0#32 →
              (H1 - H0) + (C1 - C0) = -(S1 - S0) := by
            intro H1 H0 S1 S0 C1 C0 K hz
            apply (sub_eq_zero_iff _ _).mp
            rw [← hz]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            calc H1 + -H0 + (C1 + -C0) + (S1 + -S0)
                = (K + -K) + (H1 + -H0 + (C1 + -C0) + (S1 + -S0)) := by
                    rw [BitVec.add_right_neg, BitVec.zero_add]
              _ = _ := by ac_rfl
          exact hre _ _ _ _ _ _ _ hsub0
        rw [hS1_diff, BitVec.neg_neg] at h1
        have hH : (u.a2 + a6_1 - bigSigma0 (~~~c) - 0#32) - (u.a2 + a6_0 - bigSigma0 (~~~c) - 0#32) =
            ((1#32 : Word) <<< b) := by
          rw [ha6_add]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero,
            BitVec.add_zero]
          calc u.a2 + (a6_0 + ((1#32 : Word) <<< b)) + -bigSigma0 (~~~c) +
                (-u.a2 + -a6_0 + bigSigma0 (~~~c))
              = (u.a2 + -u.a2) + (a6_0 + -a6_0) + (-bigSigma0 (~~~c) + bigSigma0 (~~~c)) +
                  ((1#32 : Word) <<< b) := by ac_rfl
            _ = ((1#32 : Word) <<< b) := by
                rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_left_neg,
                  BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
        have hC : ch1 - f0 = (f1 - f0) + (ch1 - f1) := by
          simp only [BitVec.sub_eq_add_neg]
          calc ch1 + -f0 = (f1 + -f1) + (ch1 + -f0) := by rw [BitVec.add_right_neg, BitVec.zero_add]
            _ = _ := by ac_rfl
        rw [hH, hC, ← BitVec.add_assoc] at h1
        exact h1
      -- `f1 - f0 ∈ {0, -(1<<<b)}` and `ch1 - f1 ∈ {0, +(1<<<b), -(1<<<b)}`
      have hf_cases : f1 - f0 = 0#32 ∨ f1 - f0 = -((1#32 : Word) <<< b) := by
        have hfd : f1 - f0 = -(majority u.a7 a6_1 (~~~c) - majority u.a7 a6_0 (~~~c)) := by
          simp only [f1, f0, temp2, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc u.a8 + (-bigSigma0 u.a7 + -majority u.a7 a6_1 (~~~c)) +
                (-u.a8 + (bigSigma0 u.a7 + majority u.a7 a6_0 (~~~c)))
              = (u.a8 + -u.a8) + (-bigSigma0 u.a7 + bigSigma0 u.a7) +
                  (-majority u.a7 a6_1 (~~~c) + majority u.a7 a6_0 (~~~c)) := by ac_rfl
            _ = _ := by
                rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
        rw [hfd]
        cases ha7b : u.a7.getLsbD b
        · left
          have hm : majority u.a7 a6_1 (~~~c) = majority u.a7 a6_0 (~~~c) := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [a6_1, a6_0, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl b i hi]
            by_cases hib : i = b
            · subst hib; rw [ha7b, hncb]; simp
            · simp [hib]
          rw [hm, BitVec.sub_self, BitVec.neg_zero]
        · right
          have hm : majority u.a7 a6_1 (~~~c) = majority u.a7 a6_0 (~~~c) ^^^ ((1#32 : Word) <<< b) := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [a6_1, a6_0, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl b i hi]
            by_cases hib : i = b
            · subst hib; rw [ha7b, hncb]; simp
            · simp [hib]
          have hm0 : (majority u.a7 a6_0 (~~~c)).getLsbD b = false := by
            simp only [a6_0, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha7b, hncb]; rfl
          rw [hm, xor_bit_sub_self _ b hb, hm0]; simp
      have hch_cases : ch1 - f1 = 0#32 ∨ ch1 - f1 = ((1#32 : Word) <<< b) ∨ ch1 - f1 = -((1#32 : Word) <<< b) := by
        cases hfg : (g1.getLsbD b == f1.getLsbD b)
        · have hne_fg : g1.getLsbD b = !f1.getLsbD b := by
            cases hg : g1.getLsbD b <;> cases hf : f1.getLsbD b <;> simp_all
          have hch_xor : ch1 = f1 ^^^ ((1#32 : Word) <<< b) := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [ch1, choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
              hi, decide_true, Bool.true_and, getLsbD_one_shl b i hi]
            have hff : (0xffffffff#32 : Word).getLsbD i = true := by
              have hf : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
              exact hf ⟨i, hi⟩
            rw [hff]
            by_cases hib : i = b
            · subst hib; simp [hne_fg]
            · simp [hib]
          rw [hch_xor, xor_bit_sub_self f1 b hb]
          cases f1.getLsbD b
          · exact Or.inr (Or.inl (by simp))
          · exact Or.inr (Or.inr (by simp))
        · have heq_fg : g1.getLsbD b = f1.getLsbD b := by
            cases hg : g1.getLsbD b <;> cases hf : f1.getLsbD b <;> simp_all
          have hch_eq : ch1 = f1 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [ch1, choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
              hi, decide_true, Bool.true_and, getLsbD_one_shl b i hi]
            have hff : (0xffffffff#32 : Word).getLsbD i = true := by
              have hf : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
              exact hf ⟨i, hi⟩
            rw [hff]
            by_cases hib : i = b
            · subst hib; simp [heq_fg]
            · simp [hib]
          exact Or.inl (by rw [hch_eq, BitVec.sub_self])
      have hS1_not_small : ∀ k : Fin 32,
          bigSigma1 ((1#32 : Word) <<< k.val) ≠ -((1#32 : Word) <<< k.val) ∧
          bigSigma1 ((1#32 : Word) <<< k.val) ≠ 0#32 ∧
          bigSigma1 ((1#32 : Word) <<< k.val) ≠ ((1#32 : Word) <<< k.val) ∧
          bigSigma1 ((1#32 : Word) <<< k.val) ≠ ((1#32 : Word) <<< k.val) + ((1#32 : Word) <<< k.val) := by
        decide
      have ⟨h1, h2, h3, h4⟩ := hS1_not_small ⟨b, hb⟩
      have hkill : ∀ u : Word, u + (-u) = 0#32 := BitVec.add_right_neg
      rcases hf_cases with hf0 | hfm <;> rcases hch_cases with hc0 | hcp | hcm
      · rw [hf0, hc0, BitVec.add_zero, BitVec.add_zero] at hΔ_eq; exact h3 hΔ_eq.symm
      · rw [hf0, hcp, BitVec.add_zero] at hΔ_eq; exact h4 hΔ_eq.symm
      · rw [hf0, hcm, BitVec.add_zero, hkill] at hΔ_eq; exact h2 hΔ_eq.symm
      · rw [hfm, hc0, hkill, BitVec.add_zero] at hΔ_eq; exact h2 hΔ_eq.symm
      · rw [hfm, hcp, hkill, BitVec.zero_add] at hΔ_eq; exact h3 hΔ_eq.symm
      · rw [hfm, hcm, hkill, BitVec.zero_add] at hΔ_eq; exact h1 hΔ_eq.symm
    · -- Subcase 2a: `(~~~c)[b] = true`, so `e9Of a6_1 = 0xffffffff + (1<<<b)`
      simp only [hncb, ↓reduceIte] at he9_shift
      by_cases hb31 : b = 31
      · -- `b = 31`: `a6_1 = a6_0 + msb`, `e9Of a6_1 = 0xffffffff + msb`, `W[9]` flips bit 6!
        subst hb31
        have ha6_msb : a6_1 = a6_0 + msb := by
          have h1s : ((1#32 : Word) <<< 31) = msb := by decide
          rw [show a6_1 = a6_0 ^^^ ((1#32 : Word) <<< 31) from rfl, h1s, add_msb_eq_xor_msb]
        have he9_msb : e9Of a6_1 = e9Of a6_0 + msb := by
          have h1s : ((1#32 : Word) <<< 31) = msb := by decide
          rw [he9_shift, he9_notc, h1s]
        have hEq := (hind 0#32 a6_1).trans (hind 0#32 a6_0).symm
        rw [hw9_eq 0#32 a6_1, hw9_eq 0#32 a6_0] at hEq
        change u.a10 - temp2 u.a9 u.a8 u.a7 -
            ((u.a2 + a6_1 - bigSigma0 (~~~c) - 0#32) +
              (bigSigma1 (e9Of a6_1) +
                choose (e9Of a6_1) (0#32 + (u.a8 - temp2 u.a7 a6_1 (~~~c)))
                  (c + (u.a7 - temp2 a6_1 (~~~c) 0#32)) + u.coeff 9)) =
          u.a10 - temp2 u.a9 u.a8 u.a7 -
            ((u.a2 + a6_0 - bigSigma0 (~~~c) - 0#32) +
              (bigSigma1 (e9Of a6_0) +
                choose (e9Of a6_0) (0#32 + (u.a8 - temp2 u.a7 a6_0 (~~~c)))
                  (c + (u.a7 - temp2 a6_0 (~~~c) 0#32)) + u.coeff 9)) at hEq
        rw [he9_msb, ha6_msb] at hEq
        have hS1 := bigSigma1_add_msb_lowEq6_flip6 (e9Of a6_0)
        have ha6_7 : lowEq 7 (a6_0 + msb) a6_0 := fun i hi => (lowEq31_add_msb a6_0) i (by omega)
        have he9_7 : lowEq 7 (e9Of a6_0 + msb) (e9Of a6_0) := fun i hi => (lowEq31_add_msb (e9Of a6_0)) i (by omega)
        have hS0_7 : lowEq 7 (bigSigma0 (a6_0 + msb)) (bigSigma0 a6_0) := fun i hi =>
          (bigSigma0_add_msb_lowEq9 a6_0) i (by omega)
        have hf7 : lowEq 7 (0#32 + (u.a8 - temp2 u.a7 (a6_0 + msb) (~~~c)))
            (0#32 + (u.a8 - temp2 u.a7 a6_0 (~~~c))) :=
          lowEq_add' (lowEq_refl 7 _) (lowEq_sub' (lowEq_refl 7 _)
            (lowEq_add' (lowEq_refl 7 _) (lowEq_majority (lowEq_refl 7 _) ha6_7 (lowEq_refl 7 _))))
        have hg7 : lowEq 7 (c + (u.a7 - temp2 (a6_0 + msb) (~~~c) 0#32))
            (c + (u.a7 - temp2 a6_0 (~~~c) 0#32)) :=
          lowEq_add' (lowEq_refl 7 _) (lowEq_sub' (lowEq_refl 7 _)
            (lowEq_add' hS0_7 (lowEq_majority ha6_7 (lowEq_refl 7 _) (lowEq_refl 7 _))))
        have hrest7 : lowEq 7
            ((u.a2 + (a6_0 + msb) - bigSigma0 (~~~c) - 0#32) +
              (choose (e9Of a6_0 + msb) (0#32 + (u.a8 - temp2 u.a7 (a6_0 + msb) (~~~c)))
                (c + (u.a7 - temp2 (a6_0 + msb) (~~~c) 0#32)) + u.coeff 9))
            ((u.a2 + a6_0 - bigSigma0 (~~~c) - 0#32) +
              (choose (e9Of a6_0) (0#32 + (u.a8 - temp2 u.a7 a6_0 (~~~c)))
                (c + (u.a7 - temp2 a6_0 (~~~c) 0#32)) + u.coeff 9)) :=
          lowEq_add' (lowEq_sub' (lowEq_sub' (lowEq_add' (lowEq_refl 7 _) ha6_7) (lowEq_refl 7 _)) (lowEq_refl 7 _))
            (lowEq_add' (lowEq_choose he9_7 hf7 hg7) (lowEq_refl 7 _))
        have hsum := add_lowEq_flip_bit (by decide : 6 < 32) hS1.1 hS1.2 hrest7
        have hsub := sub_lowEq_flip_bit (by decide : 6 < 32) (lowEq_refl 7 (u.a10 - temp2 u.a9 u.a8 u.a7)) hsum.1 hsum.2
        have hrew : ∀ H S C K : Word, H + (S + C + K) = S + (H + (C + K)) := fun _ _ _ _ => by ac_rfl
        rw [hrew, hrew] at hEq
        have hb6 := congrArg (fun z : Word => z.getLsbD 6) hEq
        rw [hsub.2] at hb6
        exact bool_not_self_ne _ hb6
      · -- `b < 31`: `e9Of a6_1` has bit `b + 1` equal to `false` while `a6_1[b + 1] = (~~~c)[b + 1]`!
        have hb1 : b + 1 < 32 := by omega
        have he_b1 : (e9Of a6_1).getLsbD (b + 1) = false := by
          rw [he9_shift]
          have hall : ∀ k : Fin 32, k.val < 31 →
              ((0xffffffff#32 : Word) + ((1#32 : Word) <<< k.val)).getLsbD (k.val + 1) = false := by decide
          have hblt : b < 31 := by omega
          exact hall ⟨b, hb⟩ hblt
        have ha6_b1 : a6_1.getLsbD (b + 1) = (~~~c).getLsbD (b + 1) := by
          simp only [a6_1, BitVec.getLsbD_xor, getLsbD_one_shl b (b + 1) hb1,
            show b + 1 ≠ b by omega, decide_false, Bool.xor_false]
        have hEq := (hind ((1#32 : Word) <<< (b + 1)) a6_1).trans (hind 0#32 a6_1).symm
        rw [hw9_eq ((1#32 : Word) <<< (b + 1)) a6_1, hw9_eq 0#32 a6_1] at hEq
        have hx_lo : lowEq (b + 1) ((1#32 : Word) <<< (b + 1)) 0#32 := by
          intro i hi; rw [getLsbD_one_shl (b + 1) i (by omega), BitVec.getLsbD_zero]
          simp [show i ≠ b + 1 by omega]
        have hx_flip : ((1#32 : Word) <<< (b + 1)).getLsbD (b + 1) = !(0#32 : Word).getLsbD (b + 1) := by
          rw [getLsbD_one_shl (b + 1) (b + 1) hb1, BitVec.getLsbD_zero]; simp
        have hmaj_eq : majority a6_1 (~~~c) ((1#32 : Word) <<< (b + 1)) = majority a6_1 (~~~c) 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl (b + 1) i hi,
            BitVec.getLsbD_zero]
          by_cases hib : i = b + 1
          · subst hib; rw [ha6_b1]; simp only [decide_true]; cases (~~~c).getLsbD (b + 1) <;> rfl
          · simp [hib]
        have hg_eq : c + (u.a7 - temp2 a6_1 (~~~c) ((1#32 : Word) <<< (b + 1))) =
            c + (u.a7 - temp2 a6_1 (~~~c) 0#32) := by
          unfold temp2; rw [hmaj_eq]
        have hch_lo : lowEq (b + 2)
            (choose (e9Of a6_1) (((1#32 : Word) <<< (b + 1)) + (u.a8 - temp2 u.a7 a6_1 (~~~c)))
              (c + (u.a7 - temp2 a6_1 (~~~c) ((1#32 : Word) <<< (b + 1)))))
            (choose (e9Of a6_1) (0#32 + (u.a8 - temp2 u.a7 a6_1 (~~~c)))
              (c + (u.a7 - temp2 a6_1 (~~~c) 0#32))) := by
          rw [hg_eq]
          intro i hi
          by_cases hib : i = b + 1
          · subst hib
            simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, he_b1, Bool.false_and]
          · exact lowEq_choose (lowEq_refl (b + 1) _) (lowEq_add' hx_lo (lowEq_refl _ _))
              (lowEq_refl _ _) i (by omega)
        have hH_flip := sub_lowEq_flip_bit hb1 (lowEq_refl (b + 2) (u.a2 + a6_1 - bigSigma0 (~~~c))) hx_lo hx_flip
        have hrest_lo : lowEq (b + 2)
            (bigSigma1 (e9Of a6_1) +
              choose (e9Of a6_1) (((1#32 : Word) <<< (b + 1)) + (u.a8 - temp2 u.a7 a6_1 (~~~c)))
                (c + (u.a7 - temp2 a6_1 (~~~c) ((1#32 : Word) <<< (b + 1)))) + u.coeff 9)
            (bigSigma1 (e9Of a6_1) +
              choose (e9Of a6_1) (0#32 + (u.a8 - temp2 u.a7 a6_1 (~~~c)))
                (c + (u.a7 - temp2 a6_1 (~~~c) 0#32)) + u.coeff 9) :=
          lowEq_add' (lowEq_add' (lowEq_refl _ _) hch_lo) (lowEq_refl _ _)
        have hsum := add_lowEq_flip_bit hb1 hH_flip.1 hH_flip.2 hrest_lo
        have hsub := sub_lowEq_flip_bit hb1 (lowEq_refl (b + 2) (u.a10 - temp2 u.a9 u.a8 u.a7)) hsum.1 hsum.2
        have hbit := congrArg (fun z : Word => z.getLsbD (b + 1)) hEq
        change (u.a10 - temp2 u.a9 u.a8 u.a7 -
            ((u.a2 + a6_1 - bigSigma0 (~~~c) - ((1#32 : Word) <<< (b + 1))) +
              (bigSigma1 (e9Of a6_1) +
                choose (e9Of a6_1) (((1#32 : Word) <<< (b + 1)) + (u.a8 - temp2 u.a7 a6_1 (~~~c)))
                  (c + (u.a7 - temp2 a6_1 (~~~c) ((1#32 : Word) <<< (b + 1)))) + u.coeff 9))).getLsbD (b + 1) = _ at hbit
        rw [hsub.2] at hbit
        exact bool_not_self_ne _ hbit
  -- Step 3: With `u.a8 = u.a7`, `e9Of a6 = 0xffffffff` for ALL `a6`, forcing `u.a7 = c` and `u.a9 = a9Free c`
  have he9_all : ∀ a6 : Word, e9Of a6 = 0xffffffff#32 := by
    intro a6
    have hm : temp2 u.a8 u.a7 a6 = temp2 u.a8 u.a7 (~~~c) := by
      rw [ha87, temp2, temp2, majority_same_left_l, majority_same_left_l]
    change ~~~c + (u.a9 - temp2 u.a8 u.a7 a6) = 0xffffffff#32
    rw [hm]; exact he9_notc
  have ha7c : u.a7 = c := by
    apply majority_sub_linear_const_forces_comp u.a7 c
    intro a6
    have hEq := hind 0#32 a6
    rw [hw9_eq 0#32 a6, hw9_eq 0#32 0#32] at hEq
    change u.a10 - temp2 u.a9 u.a8 u.a7 -
        ((u.a2 + a6 - bigSigma0 (~~~c) - 0#32) +
          (bigSigma1 (e9Of a6) +
            choose (e9Of a6) (0#32 + (u.a8 - temp2 u.a7 a6 (~~~c)))
              (c + (u.a7 - temp2 a6 (~~~c) 0#32)) + u.coeff 9)) =
      u.a10 - temp2 u.a9 u.a8 u.a7 -
        ((u.a2 + 0#32 - bigSigma0 (~~~c) - 0#32) +
          (bigSigma1 (e9Of 0#32) +
            choose (e9Of 0#32) (0#32 + (u.a8 - temp2 u.a7 0#32 (~~~c)))
              (c + (u.a7 - temp2 0#32 (~~~c) 0#32)) + u.coeff 9)) at hEq
    rw [he9_all a6, he9_all 0#32, choose_allOnes_l, choose_allOnes_l] at hEq
    have hinner := (BitVec.sub_right_inj _).mp hEq
    have hrew : ∀ x : Word,
        (u.a2 + x - bigSigma0 (~~~c) - 0#32) +
          (bigSigma1 0xffffffff#32 + (0#32 + (u.a8 - temp2 u.a7 x (~~~c))) + u.coeff 9) =
        (u.a2 - bigSigma0 (~~~c) + bigSigma1 0xffffffff#32 + u.a8 - bigSigma0 u.a7 + u.coeff 9) +
          (x - majority u.a7 x (~~~c)) := by
      intro x; unfold temp2
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_zero, BitVec.zero_add, BitVec.add_zero]
      ac_rfl
    rw [hrew a6, hrew 0#32] at hinner
    exact (BitVec.add_right_inj _).mp hinner
  have ha8c : u.a8 = c := ha87.trans ha7c
  have ha9_eq : u.a9 = a9Free c := by
    have h := he9_notc
    simp only [e9Of, ha8c, ha7c, temp2, majority_same_left_l] at h
    unfold a9Free
    have h1 := congrArg (fun z : Word => z + (bigSigma0 c + c) - ~~~c) h
    simp only [BitVec.sub_eq_add_neg] at h1 ⊢
    calc u.a9 = (~~~c + -(~~~c)) + (-(bigSigma0 c + c) + (bigSigma0 c + c)) + u.a9 := by
            rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
      _ = ~~~c + (u.a9 + -(bigSigma0 c + c)) + (bigSigma0 c + c) + -(~~~c) := by ac_rfl
      _ = 0xffffffff#32 + (bigSigma0 c + c) + -(~~~c) := h1
  exact ⟨ha7c, ha8c, ha9_eq⟩

/-- **UNIVERSAL 4th-PIN RIGIDITY OF `W[11]` ON `Unfrozen20`**:
Given `a3 = c, a5 = ~~~c, a7 = c, a8 = c, a9 = a9Free c`, if `W[11]` is independent of `a6`, then
**`a11 = a11Free c a10`** is UNIQUELY FORCED! -/
theorem unfrozen20_w11_indep_a6_forces_a11Free (u : Unfrozen20) (c : Word)
    (ha5 : u.a5 = ~~~c) (ha7 : u.a7 = c) (ha8 : u.a8 = c) (ha9 : u.a9 = a9Free c)
    (hind : ∀ a6 : Word, ({ u with a6 := a6 }.w 11) = ({ u with a6 := 0#32 }.w 11)) :
    u.a11 = a11Free c u.a10 := by
  have he9 : ∀ a6 : Word, ~~~c + (a9Free c - temp2 c c a6) = 0xffffffff#32 := by
    intro a6; unfold a9Free temp2; rw [majority_same_left_l]
    simp only [BitVec.sub_eq_add_neg]
    calc ~~~c + (0xffffffff#32 + (bigSigma0 c + c) + -(~~~c) + -(bigSigma0 c + c))
        = (~~~c + -(~~~c)) + ((bigSigma0 c + c) + -(bigSigma0 c + c)) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hw11_eq : ∀ a6 : Word,
      ({ u with a6 := a6 }.w 11) =
        u.a12 - temp2 u.a11 u.a10 (a9Free c) -
          ((u.a4 + c - bigSigma0 c + bigSigma1 (c + (u.a11 - temp2 u.a10 (a9Free c) c)) + u.coeff 11) +
            (choose (c + (u.a11 - temp2 u.a10 (a9Free c) c))
              (a6 + (u.a10 - temp2 (a9Free c) c c)) 0xffffffff#32 - a6)) := by
    intro a6
    change impliedWord (u.coeff 11) ⟨u.a11, u.a10, u.a9, u.a8, u.a7, a6, u.a5, u.a4⟩ u.a12 = _
    rw [ha5, ha7, ha8, ha9]
    simp only [impliedWord, temp1Base, stateOf, he9 a6]
    have ht : temp2 c a6 (~~~c) = bigSigma0 c + a6 := by rw [temp2, majority_comp_mid_l]
    rw [ht]; congr 1
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have he11 : c + (u.a11 - temp2 u.a10 (a9Free c) c) = 0xffffffff#32 := by
    apply choose_sub_linear_const_forces_allOnes _ (u.a10 - temp2 (a9Free c) c c) 0xffffffff#32
    intro a6
    have hEq := hind a6
    rw [hw11_eq a6, hw11_eq 0#32] at hEq
    exact (BitVec.add_right_inj _).mp ((BitVec.sub_right_inj _).mp hEq)
  unfold a11Free
  have h1 := congrArg (fun z : Word => z + temp2 u.a10 (a9Free c) c - c) he11
  simp only [BitVec.sub_eq_add_neg] at h1 ⊢
  calc u.a11 = (c + -c) + (-temp2 u.a10 (a9Free c) c + temp2 u.a10 (a9Free c) c) + u.a11 := by
          rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
    _ = c + (u.a11 + -temp2 u.a10 (a9Free c) c) + temp2 u.a10 (a9Free c) c + -c := by ac_rfl
    _ = 0xffffffff#32 + temp2 u.a10 (a9Free c) c + -c := h1

/-- **UNIVERSAL 5th-PIN RIGIDITY OF `W[12]` ON `Unfrozen20`**:
Given `a5 = ~~~c, a7 = c, a8 = c, a9 = a9Free c, a11 = a11Free c a10`, if `W[12]` is affine `-a6`
(`∀ a6, W[12](a6) = W[12](0) - a6`), then **`a12 = a12LinearA6 c a10`** is UNIQUELY FORCED! -/
theorem unfrozen20_w12_linear_a6_forces_a12LinearA6 (u : Unfrozen20) (c : Word)
    (ha5 : u.a5 = ~~~c) (ha7 : u.a7 = c) (ha8 : u.a8 = c)
    (ha9 : u.a9 = a9Free c) (ha11 : u.a11 = a11Free c u.a10)
    (hlin : ∀ a6 : Word, ({ u with a6 := a6 }.w 12) = ({ u with a6 := 0#32 }.w 12) - a6) :
    u.a12 = a12LinearA6 c u.a10 := by
  have he9 : ∀ a6 : Word, ~~~c + (a9Free c - temp2 c c a6) = 0xffffffff#32 := by
    intro a6; unfold a9Free temp2; rw [majority_same_left_l]
    simp only [BitVec.sub_eq_add_neg]
    calc ~~~c + (0xffffffff#32 + (bigSigma0 c + c) + -(~~~c) + -(bigSigma0 c + c))
        = (~~~c + -(~~~c)) + ((bigSigma0 c + c) + -(bigSigma0 c + c)) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have he11 : c + (a11Free c u.a10 - temp2 u.a10 (a9Free c) c) = 0xffffffff#32 := by
    unfold a11Free; simp only [BitVec.sub_eq_add_neg]
    calc c + (0xffffffff#32 + temp2 u.a10 (a9Free c) c + -c + -temp2 u.a10 (a9Free c) c)
        = (c + -c) + (temp2 u.a10 (a9Free c) c + -temp2 u.a10 (a9Free c) c) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  let e12 := c + (u.a12 - temp2 (a11Free c u.a10) u.a10 (a9Free c))
  let C10 := u.a10 - temp2 (a9Free c) c c
  have hw12_eq : ∀ a6 : Word,
      ({ u with a6 := a6 }.w 12) =
        ((historyOf u.target).x7 - temp2 u.a12 (a11Free c u.a10) u.a10 -
          (0xffffffff#32 + bigSigma1 e12 + u.coeff 12)) - (e12 ||| (a6 + C10)) := by
    intro a6
    change impliedWord (u.coeff 12) ⟨u.a12, u.a11, u.a10, u.a9, u.a8, u.a7, a6, u.a5⟩
      (historyOf u.target).x7 = _
    rw [ha5, ha7, ha8, ha9, ha11]
    simp only [impliedWord, temp1Base, stateOf, he9 a6, he11, choose_mid_allOnes_l]
    change _ = _ - (e12 ||| (a6 + C10))
    simp only [e12, C10, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have he12_zero : e12 = 0#32 := by
    have hEq := hlin (-C10)
    have hEq2 := hlin (0xffffffff#32 - C10)
    rw [hw12_eq (-C10), hw12_eq 0#32] at hEq
    rw [hw12_eq (0xffffffff#32 - C10), hw12_eq 0#32] at hEq2
    have h1 : (e12 ||| (-C10 + C10)) = (e12 ||| C10) - C10 := by
      have hre : ∀ A X Y D : Word, A - X = A - Y - D → X = Y + D := fun A X Y D h => by
        have h' : A - X = A - (Y + D) := by
          rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        exact (BitVec.sub_right_inj A).mp h'
      have := hre _ _ _ _ hEq
      simpa only [BitVec.zero_add, BitVec.sub_eq_add_neg] using this
    have h2 : (e12 ||| (0xffffffff#32 - C10 + C10)) = (e12 ||| C10) + (0xffffffff#32 - C10) := by
      have hre : ∀ A X Y D : Word, A - X = A - Y - D → X = Y + D := fun A X Y D h => by
        have h' : A - X = A - (Y + D) := by
          rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        exact (BitVec.sub_right_inj A).mp h'
      have := hre _ _ _ _ hEq2
      simpa only [BitVec.zero_add] using this
    rw [BitVec.add_left_neg, BitVec.or_zero] at h1
    rw [BitVec.sub_add_cancel] at h2
    have hor1 : (e12 ||| 0xffffffff#32) = 0xffffffff#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hf : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
      simp [BitVec.getLsbD_or, hf ⟨i, hi⟩]
    rw [hor1] at h2
    have hdiff : e12 = 0#32 := by
      have hadd : (e12 ||| C10) - C10 + 0xffffffff#32 = 0xffffffff#32 := by
        have hrw : (e12 ||| C10) - C10 + 0xffffffff#32 = (e12 ||| C10) + (0xffffffff#32 - C10) := by
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
        rw [hrw, ← h2]
      rw [← h1] at hadd
      have := congrArg (fun z : Word => z - 0xffffffff#32) hadd
      simpa only [BitVec.add_sub_cancel, BitVec.sub_self] using this
    exact hdiff
  unfold a12LinearA6
  have h1 := congrArg (fun z : Word => z + temp2 (a11Free c u.a10) u.a10 (a9Free c) - c) he12_zero
  simp only [e12, BitVec.zero_add, BitVec.sub_eq_add_neg] at h1 ⊢
  calc u.a12 = (c + -c) + (-temp2 (a11Free c u.a10) u.a10 (a9Free c) +
          temp2 (a11Free c u.a10) u.a10 (a9Free c)) + u.a12 := by
        rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
    _ = c + (u.a12 + -temp2 (a11Free c u.a10) u.a10 (a9Free c)) +
          temp2 (a11Free c u.a10) u.a10 (a9Free c) + -c := by ac_rfl
    _ = temp2 (a11Free c u.a10) u.a10 (a9Free c) + -c := h1

/-- **MASTER 5-PIN RIGIDITY THEOREM ON `Unfrozen20`**:
Across ALL `2^256` IVs/targets and ALL `c`, ANY `Unfrozen20` state with `a3 = c, a5 = ~~~c`
whose `W[9]` is indep of `(a4, a6)`, `W[11]` is indep of `a6`, and `W[12]` is linear `-a6`
has ALL FIVE right pins `(a7, a8, a9, a11, a12)` uniquely forced to `LinearA6_20` — leaving ONLY
`a10` (`32b`) against the 64-bit `(R16, R18)` invariance requirement! -/
theorem unfrozen20_e16_e18_e19_rigidity_master (u : Unfrozen20) (c : Word)
    (ha3 : u.a3 = c) (ha5 : u.a5 = ~~~c)
    (hw9 : ∀ a4 a6 : Word,
      ({ u with a4 := a4, a6 := a6 }.w 9) = ({ u with a4 := 0#32, a6 := 0#32 }.w 9))
    (hw11 : ∀ a6 : Word, ({ u with a6 := a6 }.w 11) = ({ u with a6 := 0#32 }.w 11))
    (hw12 : ∀ a6 : Word, ({ u with a6 := a6 }.w 12) = ({ u with a6 := 0#32 }.w 12) - a6) :
    u.a7 = c ∧ u.a8 = c ∧ u.a9 = a9Free c ∧
    u.a11 = a11Free c u.a10 ∧ u.a12 = a12LinearA6 c u.a10 := by
  have ⟨h7, h8, h9⟩ := unfrozen20_w9_indep_a4_a6_forces_a7_a8_a9 u c ha3 ha5 hw9
  have h11 := unfrozen20_w11_indep_a6_forces_a11Free u c ha5 h7 h8 h9 hw11
  have h12 := unfrozen20_w12_linear_a6_forces_a12LinearA6 u c ha5 h7 h8 h9 h11 hw12
  exact ⟨h7, h8, h9, h11, h12⟩

/-- **Universal MSB Breakage of `a3`, `a10`, `a12` in `(E16, E18)` on `Unfrozen20`**:
Shifting `a3 ↦ a3 + msb` ALWAYS flips bit 6 of `W[3]` (`E18`), shifting `a10 ↦ a10 + msb`
ALWAYS flips bit 31 of `W[9]` AND bit 6 of `W[14]` (`E16`), and relaxing `a12 ↦ a12 + msb`
ALWAYS flips bit 6 of `W[16]` (`E16, E18`) across ALL `2^256` IVs & targets! -/
theorem unfrozen20_msb_a3_a10_a12_break_e16_e18 (u : Unfrozen20) :
    (({ u with a3 := u.a3 + msb }.w 3).getLsbD 6 ≠ (u.w 3).getLsbD 6) ∧
    (({ u with a10 := u.a10 + msb }.w 9) = u.w 9 + msb) ∧
    (({ u with a10 := u.a10 + msb }.w 14).getLsbD 6 ≠ (u.w 14).getLsbD 6) ∧
    (({ u with a12 := u.a12 + msb }.w 16).getLsbD 6 ≠ (u.w 16).getLsbD 6) := by
  have h1s : ((1#32 : Word) <<< 31) = msb := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact impliedWord_msb_x0_leaks_bit6_l (u.coeff 3)
      ⟨u.a3, u.a2, u.a1, (historyOf u.initial).x0, (historyOf u.initial).x1,
        (historyOf u.initial).x2, (historyOf u.initial).x3, (historyOf u.initial).x4⟩ u.a4
  · change impliedWord (u.coeff 9) ⟨u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, u.a3, u.a2⟩ (u.a10 + msb) =
      impliedWord (u.coeff 9) ⟨u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, u.a3, u.a2⟩ u.a10 + msb
    rw [impliedWord_next_add_l (u.coeff 9) _ (u.a10 + msb),
      impliedWord_next_add_l (u.coeff 9) _ u.a10]; ac_rfl
  · rw [← h1s]
    exact impliedWord_msb_x4_leaks_bit6 (u.coeff 14)
      ⟨(historyOf u.target).x6, (historyOf u.target).x7, u.a12, u.a11, u.a10, u.a9, u.a8, u.a7⟩
      (historyOf u.target).x5
  · rw [← h1s]
    exact impliedWord_msb_x4_leaks_bit6 (u.coeff 16)
      ⟨(historyOf u.target).x4, (historyOf u.target).x5, (historyOf u.target).x6,
        (historyOf u.target).x7, u.a12, u.a11, u.a10, u.a9⟩ (historyOf u.target).x3

/-! ### 1.3: `Step20FullSep` (`B = 0`, `128b L × 128b R`) — New `a8 = 0` `O(1)` `R17` Collapse & 64-Bit Wall -/

structure Step20FSL where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word

structure Step20FSR where
  a7 : Word
  a8 : Word
  a11 : Word
  a12 : Word

/-- Self-contained 4-equation `B = 0` Round-20 bridge (`a5 = c, a6 = ~~~c, e9 = 0, e10 = 0`, `128b × 128b`). -/
structure Step20FullSep where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace Step20FullSep

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

def a9 (s : Step20FullSep) (R : Step20FSR) : Word :=
  temp2 R.a8 R.a7 (~~~s.c) - s.c

def a10 (s : Step20FullSep) (R : Step20FSR) : Word :=
  temp2 (s.a9 R) R.a8 R.a7 - (~~~s.c)

private def laterA (s : Step20FullSep) (R : Step20FSR) : Nat → Word
  | 5 => s.c | 6 => ~~~s.c | 7 => R.a7 | 8 => R.a8 | 9 => s.a9 R | 10 => s.a10 R
  | 11 => R.a11 | 12 => R.a12
  | 13 => (historyOf s.target).x7 | 14 => (historyOf s.target).x6
  | 15 => (historyOf s.target).x5 | 16 => (historyOf s.target).x4
  | 17 => (historyOf s.target).x3 | 18 => (historyOf s.target).x2
  | 19 => (historyOf s.target).x1 | 20 => (historyOf s.target).x0 | _ => 0#32

def a (s : Step20FullSep) (L : Step20FSL) (R : Step20FSR) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4
  | i + 5 => s.laterA R (i + 5)

def obs (s : Step20FullSep) (L : Step20FSL) (R : Step20FSR) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : Step20FullSep) (L : Step20FSL) (R : Step20FSR) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : Step20FullSep) (L : Step20FSL) (R : Step20FSR) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : Step20FullSep) (L : Step20FSL) (R : Step20FSR) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

def L0 : Step20FSL := ⟨0#32, 0#32, 0#32, 0#32⟩
def R0 : Step20FSR := ⟨0#32, 0#32, 0#32, 0#32⟩

def w9Left (s : Step20FullSep) (L : Step20FSL) : Word :=
  temp2 s.c L.a4 L.a3 + bigSigma0 (~~~s.c) + L.a4 - L.a3 - L.a2

def w9Right (s : Step20FullSep) (R : Step20FSR) : Word :=
  s.a10 R - temp2 (s.a9 R) R.a8 R.a7 - (~~~s.c + R.a7 + s.coeff 9)

def w10Left (s : Step20FullSep) (L : Step20FSL) : Word :=
  bigSigma0 (~~~s.c) - L.a3

def w10Right (s : Step20FullSep) (R : Step20FSR) : Word :=
  R.a11 - temp2 (s.a10 R) (s.a9 R) R.a8 - (R.a8 - bigSigma0 R.a7 + s.coeff 10)

def leftPart (s : Step20FullSep) (i : Nat) (L : Step20FSL) : Word :=
  let midL := match i with | 16 => s.w9Left L | 17 => s.w10Left L | 18 => -L.a4 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : Step20FullSep) (i : Nat) (R : Step20FSR) : Word :=
  let midR := match i with | 16 => s.w9Right R | 17 => s.w10Right R | _ => s.w L0 R (i - 7);
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

theorem four_eq_sep (s : Step20FullSep) (L : Step20FSL) (R : Step20FSR)
    (i : Nat) (h16 : 16 ≤ i) (h19 : i ≤ 19) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  have he9 : s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c)) = 0#32 := by
    unfold a9; simp only [BitVec.sub_eq_add_neg]
    calc s.c + (temp2 R.a8 R.a7 (~~~s.c) + -s.c + -temp2 R.a8 R.a7 (~~~s.c))
        = (s.c + -s.c) + (temp2 R.a8 R.a7 (~~~s.c) + -temp2 R.a8 R.a7 (~~~s.c)) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have he10 : ~~~s.c + (s.a10 R - temp2 (s.a9 R) R.a8 R.a7) = 0#32 := by
    unfold a10; simp only [BitVec.sub_eq_add_neg]
    calc ~~~s.c + (temp2 (s.a9 R) R.a8 R.a7 + -(~~~s.c) + -temp2 (s.a9 R) R.a8 R.a7)
        = (~~~s.c + -(~~~s.c)) + (temp2 (s.a9 R) R.a8 R.a7 + -temp2 (s.a9 R) R.a8 R.a7) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  have hw9 : s.w L R 9 = s.w9Left L + s.w9Right R := by
    change s.a10 R - temp2 (s.a9 R) R.a8 R.a7 -
        ((L.a2 + (~~~s.c - temp2 s.c L.a4 L.a3)) +
          (bigSigma1 (s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c))) +
            choose (s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c)))
              (L.a4 + (R.a8 - temp2 R.a7 (~~~s.c) s.c))
              (L.a3 + (R.a7 - temp2 (~~~s.c) s.c L.a4)) + s.coeff 9)) = _
    rw [he9, choose_zero_l, hS1_0, BitVec.zero_add]
    have ht : temp2 (~~~s.c) s.c L.a4 = bigSigma0 (~~~s.c) + L.a4 := by rw [temp2, majority_comp_left_l]
    rw [ht]; unfold w9Left w9Right; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hw10 : s.w L R 10 = s.w10Left L + s.w10Right R := by
    change R.a11 - temp2 (s.a10 R) (s.a9 R) R.a8 -
        ((L.a3 + (R.a7 - temp2 (~~~s.c) s.c L.a4)) +
          (bigSigma1 (~~~s.c + (s.a10 R - temp2 (s.a9 R) R.a8 R.a7)) +
            choose (~~~s.c + (s.a10 R - temp2 (s.a9 R) R.a8 R.a7))
              (s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c)))
              (L.a4 + (R.a8 - temp2 R.a7 (~~~s.c) s.c)) + s.coeff 10)) = _
    rw [he10, choose_zero_l, hS1_0, BitVec.zero_add]
    have ht1 : temp2 (~~~s.c) s.c L.a4 = bigSigma0 (~~~s.c) + L.a4 := by rw [temp2, majority_comp_left_l]
    have ht2 : temp2 R.a7 (~~~s.c) s.c = bigSigma0 R.a7 + R.a7 := by rw [temp2, majority_comp_outer_l]
    rw [ht1, ht2]; unfold w10Left w10Right; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc R.a11 + -temp2 (s.a10 R) (s.a9 R) R.a8 +
          ((-L.a3 + (-R.a7 + (bigSigma0 (~~~s.c) + L.a4))) +
            ((-L.a4 + (-R.a8 + (bigSigma0 R.a7 + R.a7))) + -s.coeff 10))
        = (L.a4 + -L.a4) + (R.a7 + -R.a7) +
            (bigSigma0 (~~~s.c) + -L.a3 + (R.a11 + -temp2 (s.a10 R) (s.a9 R) R.a8 +
              (-R.a8 + bigSigma0 R.a7 + -s.coeff 10))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hw11 : s.w L R 11 = (-L.a4) + s.w L0 R 11 := by
    have h := impliedWord_oldest_l (s.coeff 11) (s.historyAt L0 R 11) (s.obs L0 R 19) L.a4
    rw [show s.w L R 11 = s.w L0 R 11 - L.a4 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]
  have hsplit : ∀ a b cL cR d e : Word, a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
    intro a b cL cR d e; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · unfold localRes leftPart rightPart
    change s.w L0 R 16 - (smallSigma1 (s.w L0 R 14) + s.w L R 9 + smallSigma0 (s.w L R0 1) + s.w L R0 0) = _
    rw [hw9]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 17 - (smallSigma1 (s.w L0 R 15) + s.w L R 10 + smallSigma0 (s.w L R0 2) + s.w L R0 1) = _
    rw [hw10]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 18 - (smallSigma1 (s.w L0 R 16) + s.w L R 11 + smallSigma0 (s.w L R0 3) + s.w L R0 2) = _
    rw [hw11]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 19 - (smallSigma1 (s.w L0 R 17) + s.w L0 R 12 + smallSigma0 (s.w L R0 4) + s.w L R0 3) = _
    simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _

/-- **POSITIVE DISCOVERY ON `Step20FullSep` (`c = -1, a8 = 0, a7[0] = 0`)**:
Pinning `c = 0xffffffff#32` and `a8 = 0#32` with `a7.getLsbD 0 = false` collapses BOTH `a9 = 1#32`
AND `a10 = bigSigma0 1#32` to constants independent of `a7`, making `W[15..19]` independent of `a7`
and turning `R17` into pure `R17(0) - bigSigma0 a7` (`O(1)` `bigSigma0Inv(a7)` elimination!) and
`R16` into pure `q1(B14 - a7)`! -/
theorem c_allOnes_a8_zero_o1_r17_collapse (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 : Word) (heven : a7.getLsbD 0 = false) :
    let s : Step20FullSep := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : Step20FSR := ⟨a7, 0#32, a11, a12⟩
    let Rz : Step20FSR := ⟨0#32, 0#32, a11, a12⟩
    s.a9 R = 1#32 ∧ s.a10 R = bigSigma0 1#32 ∧
    s.rightPart 17 R = s.rightPart 17 Rz - bigSigma0 a7 ∧
    s.rightPart 16 R =
      s.w L0 Rz 16 + coeff 9 + s.w L0 Rz 14 -
        (smallSigma1 (s.w L0 Rz 14 - a7) + (s.w L0 Rz 14 - a7)) := by
  dsimp only
  let s : Step20FullSep := ⟨coeff, initial, target, 0xffffffff#32⟩
  let R : Step20FSR := ⟨a7, 0#32, a11, a12⟩
  let Rz : Step20FSR := ⟨0#32, 0#32, a11, a12⟩
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have ha9 : s.a9 R = 1#32 := by
    change temp2 0#32 a7 (~~~0xffffffff#32) - 0xffffffff#32 = 1#32
    rw [hnot, temp2, hS0_0, majority_zero_left_l, BitVec.and_zero]; decide
  have ha9z : s.a9 Rz = 1#32 := by
    change temp2 0#32 0#32 (~~~0xffffffff#32) - 0xffffffff#32 = 1#32
    rw [hnot, temp2, hS0_0, majority_zero_left_l, BitVec.and_zero]; decide
  have hmaj1 : majority 1#32 0#32 a7 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false]
    by_cases hi0 : i = 0
    · subst hi0; rw [heven, Bool.and_false]
    · have h1 : (1#32 : Word).getLsbD i = false := by
        have hf : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : Word).getLsbD j.val = false := by decide
        exact hf ⟨i, hi⟩ hi0
      simp [h1]
  have ha10 : s.a10 R = bigSigma0 1#32 := by
    change temp2 (s.a9 R) 0#32 a7 - ~~~0xffffffff#32 = bigSigma0 1#32
    rw [ha9, hnot, temp2, hmaj1, BitVec.add_zero, BitVec.sub_zero]
  have ha10z : s.a10 Rz = bigSigma0 1#32 := by
    change temp2 (s.a9 Rz) 0#32 0#32 - ~~~0xffffffff#32 = bigSigma0 1#32
    rw [ha9z, hnot, temp2, majority_zero_right_l, BitVec.and_zero, BitVec.add_zero, BitVec.sub_zero]
  have hw17 : s.w L0 R 17 = s.w L0 Rz 17 := by
    change impliedWord (coeff 17)
      ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
        (historyOf target).x7, a12, a11, s.a10 R⟩ (historyOf target).x2 =
      impliedWord (coeff 17)
      ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
        (historyOf target).x7, a12, a11, s.a10 Rz⟩ (historyOf target).x2
    rw [ha10, ha10z]
  have hw16 : s.w L0 R 16 = s.w L0 Rz 16 := by
    change impliedWord (coeff 16)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a12, a11, s.a10 R, s.a9 R⟩ (historyOf target).x3 =
      impliedWord (coeff 16)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a12, a11, s.a10 Rz, s.a9 Rz⟩ (historyOf target).x3
    rw [ha9, ha9z, ha10, ha10z]
  have hw15 : s.w L0 R 15 = s.w L0 Rz 15 := by
    change impliedWord (coeff 15)
      ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a12, a11,
        s.a10 R, s.a9 R, 0#32⟩ (historyOf target).x4 =
      impliedWord (coeff 15)
      ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a12, a11,
        s.a10 Rz, s.a9 Rz, 0#32⟩ (historyOf target).x4
    rw [ha9, ha9z, ha10, ha10z]
  have hw14 : s.w L0 R 14 = s.w L0 Rz 14 - a7 := by
    change impliedWord (coeff 14)
      ⟨(historyOf target).x6, (historyOf target).x7, a12, a11, s.a10 R, s.a9 R, 0#32, a7⟩
        (historyOf target).x5 =
      impliedWord (coeff 14)
      ⟨(historyOf target).x6, (historyOf target).x7, a12, a11, s.a10 Rz, s.a9 Rz, 0#32, 0#32⟩
        (historyOf target).x5 - a7
    rw [ha9, ha9z, ha10, ha10z]
    exact impliedWord_oldest_l (coeff 14)
      ⟨(historyOf target).x6, (historyOf target).x7, a12, a11, bigSigma0 1#32, 1#32, 0#32, 0#32⟩
      (historyOf target).x5 a7
  refine ⟨ha9, ha10, ?_, ?_⟩
  · unfold rightPart w10Right
    dsimp only
    rw [hw17, hw15, ha9, ha9z, ha10, ha10z, hS0_0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero,
      BitVec.zero_add, BitVec.add_zero]; ac_rfl
  · unfold rightPart w9Right
    dsimp only
    have ht10 : s.a10 R - temp2 (s.a9 R) 0#32 a7 = 0#32 := by
      rw [ha10, ha9, temp2, hmaj1, BitVec.add_zero, BitVec.sub_self]
    rw [hw16, hw14, ht10, hnot]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
    calc s.w L0 Rz 16 + (-smallSigma1 (s.w L0 Rz 14 + -a7) + (a7 + coeff 9))
        = (s.w L0 Rz 14 + -s.w L0 Rz 14) +
            (s.w L0 Rz 16 + (-smallSigma1 (s.w L0 Rz 14 + -a7) + (a7 + coeff 9))) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = s.w L0 Rz 16 + coeff 9 + s.w L0 Rz 14 +
            (-smallSigma1 (s.w L0 Rz 14 + -a7) + (-s.w L0 Rz 14 + a7)) := by ac_rfl

/-- Even with `B = 0` and `O(1)` elimination of `L17, L18` AND `R17`, `2` residual equations (`64b`)
still force `max(NL, NR) ≥ 2^32` on `Step20FullSep`. -/
theorem sub32_64bit_residual_wall (NL NR : Nat) (h64 : 2 ^ 64 ≤ NL * NR) :
    2 ^ 32 ≤ NL ∨ 2 ^ 32 ≤ NR := by
  by_cases hL : 2 ^ 32 ≤ NL
  · exact Or.inl hL
  · right
    apply Classical.byContradiction; intro hR
    have hmul : NL * NR < 2 ^ 32 * 2 ^ 32 :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_le hL) (Nat.lt_of_not_le hR)
    rw [← Nat.pow_add] at hmul; omega

end Step20FullSep

end Target1R20ReplicatingTable

/-! ## Section 2: Target 2 — Truncated Carry-Window `{-1, 0, +1}` Matching on Round 20
## & Exact `128`-Bit vs `160`-Bit Phase Transition -/

section Target2R20TruncatedCarryWindow

private theorem window_add_carry_eq (lo k : Nat) (hlk : lo + k ≤ 32) (X Z : Word) :
    (((X + Z) >>> lo).setWidth k) =
      ((X >>> lo).setWidth k) + ((Z >>> lo).setWidth k) +
        (if X.toNat % 2 ^ lo + Z.toNat % 2 ^ lo < 2 ^ lo then 0#k else 1#k) := by
  have hpow_lo_pos : 0 < 2 ^ lo := Nat.pow_pos (by decide)
  have hpow_k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hdiv_mod : ∀ w : Word, (((w >>> lo).setWidth k)).toNat = (w.toNat / 2 ^ lo) % 2 ^ k := by
    intro w
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hdvd : 2 ^ (lo + k) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hlk
  rcases hdvd with ⟨Q, hQ⟩
  have h32_eq : 2 ^ 32 = (Q * 2 ^ k) * 2 ^ lo := by
    rw [hQ, Nat.pow_add]; ac_rfl
  have hdiv_32 : ∀ n : Nat, ((n % 2 ^ 32) / 2 ^ lo) % 2 ^ k = (n / 2 ^ lo) % 2 ^ k := by
    intro n
    have h1 : (n % ((Q * 2 ^ k) * 2 ^ lo)) / 2 ^ lo = (n / 2 ^ lo) % (Q * 2 ^ k) := by
      have hdiv := Nat.div_add_mod n (2 ^ lo)
      have hdivQ := Nat.div_add_mod (n / 2 ^ lo) (Q * 2 ^ k)
      have hlt : ((n / 2 ^ lo) % (Q * 2 ^ k)) * 2 ^ lo + n % 2 ^ lo < (Q * 2 ^ k) * 2 ^ lo := by
        have hm1 : (n / 2 ^ lo) % (Q * 2 ^ k) + 1 ≤ Q * 2 ^ k := by
          have hQpos : 0 < Q := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at hQ; omega)
          exact Nat.mod_lt _ (Nat.mul_pos hQpos hpow_k_pos)
        have hm2 : n % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ hpow_lo_pos
        calc ((n / 2 ^ lo) % (Q * 2 ^ k)) * 2 ^ lo + n % 2 ^ lo
            < ((n / 2 ^ lo) % (Q * 2 ^ k)) * 2 ^ lo + 2 ^ lo := Nat.add_lt_add_left hm2 _
          _ = ((n / 2 ^ lo) % (Q * 2 ^ k) + 1) * 2 ^ lo := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ (Q * 2 ^ k) * 2 ^ lo := Nat.mul_le_mul_right _ hm1
      have hrew : n = ((Q * 2 ^ k) * 2 ^ lo) * ((n / 2 ^ lo) / (Q * 2 ^ k)) +
          (((n / 2 ^ lo) % (Q * 2 ^ k)) * 2 ^ lo + n % 2 ^ lo) := by
        have htmp : (n / 2 ^ lo) * 2 ^ lo =
            ((Q * 2 ^ k) * 2 ^ lo) * ((n / 2 ^ lo) / (Q * 2 ^ k)) +
              ((n / 2 ^ lo) % (Q * 2 ^ k)) * 2 ^ lo := by
          conv => lhs; rw [← hdivQ, Nat.add_mul]
          ac_rfl
        have hdiv' : (n / 2 ^ lo) * 2 ^ lo + n % 2 ^ lo = n := by rw [Nat.mul_comm]; exact hdiv
        omega
      have hmod_eq : n % ((Q * 2 ^ k) * 2 ^ lo) =
          ((n / 2 ^ lo) % (Q * 2 ^ k)) * 2 ^ lo + n % 2 ^ lo := by
        conv => lhs; rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod_eq, Nat.mul_comm ((n / 2 ^ lo) % (Q * 2 ^ k)) (2 ^ lo),
        Nat.mul_add_div hpow_lo_pos, Nat.div_eq_of_lt (Nat.mod_lt n hpow_lo_pos), Nat.add_zero]
    rw [h32_eq, h1, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left (2 ^ k) Q)]
  have hsum_div : (X.toNat + Z.toNat) / 2 ^ lo =
      X.toNat / 2 ^ lo + Z.toNat / 2 ^ lo +
        (if X.toNat % 2 ^ lo + Z.toNat % 2 ^ lo < 2 ^ lo then 0 else 1) := by
    have hX := Nat.div_add_mod X.toNat (2 ^ lo)
    have hZ := Nat.div_add_mod Z.toNat (2 ^ lo)
    have hXlt : X.toNat % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ hpow_lo_pos
    have hZlt : Z.toNat % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ hpow_lo_pos
    by_cases hc : X.toNat % 2 ^ lo + Z.toNat % 2 ^ lo < 2 ^ lo
    · simp only [hc, ↓reduceIte, Nat.add_zero]
      have hrew : X.toNat + Z.toNat =
          2 ^ lo * (X.toNat / 2 ^ lo + Z.toNat / 2 ^ lo) +
            (X.toNat % 2 ^ lo + Z.toNat % 2 ^ lo) := by
        rw [Nat.mul_add]; omega
      rw [hrew, Nat.mul_add_div hpow_lo_pos, Nat.div_eq_of_lt hc, Nat.add_zero]
    · simp only [hc, ↓reduceIte]
      have hrem_lt : X.toNat % 2 ^ lo + Z.toNat % 2 ^ lo - 2 ^ lo < 2 ^ lo := by omega
      have hrew : X.toNat + Z.toNat =
          2 ^ lo * (X.toNat / 2 ^ lo + Z.toNat / 2 ^ lo + 1) +
            (X.toNat % 2 ^ lo + Z.toNat % 2 ^ lo - 2 ^ lo) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      rw [hrew, Nat.mul_add_div hpow_lo_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [hdiv_mod, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hdiv_mod, hdiv_mod,
    hdiv_32, hsum_div]
  by_cases hc : X.toNat % 2 ^ lo + Z.toNat % 2 ^ lo < 2 ^ lo
  · simp only [hc, ↓reduceIte, Nat.add_zero, BitVec.toNat_zero]
    rw [Nat.mod_mod, Nat.add_mod]
  · simp only [hc, ↓reduceIte]
    have h1k : (1#k : BitVec k).toNat = 1 % 2 ^ k := BitVec.toNat_ofNat 1 k
    rw [h1k, Nat.add_mod ((X.toNat / 2 ^ lo % 2 ^ k + Z.toNat / 2 ^ lo % 2 ^ k) % 2 ^ k),
      Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod (X.toNat / 2 ^ lo + Z.toNat / 2 ^ lo) 1,
      Nat.add_mod (X.toNat / 2 ^ lo) (Z.toNat / 2 ^ lo),
      ← Nat.add_mod]

/-- **Exact 2-Value Contiguous Carry-Window Matching Theorem (`{0, +1}`, 100% Deterministic Coverage)**:
Whenever `A + B = Y` with `Y` vanishing on ANY contiguous `k`-bit window `[lo, lo + k)` (`lo + k ≤ 32`),
the window-projected sum `A_w + B_w` satisfies `A_w + B_w = 0#k ∨ A_w + B_w + 1#k = 0#k`! -/
theorem truncated_carry_window_two_val_sound (lo k : Nat) (hlk : lo + k ≤ 32)
    (A B Y : Word) (hY : ((Y >>> lo).setWidth k) = 0#k) (heq : A + B = Y) :
    ((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) = 0#k ∨
    ((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) + 1#k = 0#k := by
  have h := window_add_carry_eq lo k hlk A B
  rw [heq, hY] at h
  by_cases hc : A.toNat % 2 ^ lo + B.toNat % 2 ^ lo < 2 ^ lo
  · left; simp only [hc, ↓reduceIte, BitVec.add_zero] at h; exact h.symm
  · right; simp only [hc, ↓reduceIte] at h; exact h.symm

/-- **Exact `{-1, 0, +1}` Three-Term Truncated Carry-Window Matching Theorem (100% Deterministic Coverage)**:
Whenever `A + B - C = Y` with `Y` vanishing on ANY contiguous `k`-bit window `[lo, lo + k)` (`lo + k ≤ 32`),
the window-projected residue `W_res = A_w + B_w - C_w` ALWAYS lies in **`{-1#k, 0#k, 1#k}`** (zero missed roots)! -/
theorem truncated_carry_window_three_val_sound (lo k : Nat) (hlk : lo + k ≤ 32)
    (A B C Y : Word) (hY : ((Y >>> lo).setWidth k) = 0#k) (heq : A + B - C = Y) :
    let wRes := ((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) - ((C >>> lo).setWidth k)
    wRes = 0#k ∨ wRes = 1#k ∨ wRes = -(1#k) := by
  dsimp only
  have hsum : A + B = C + Y := by
    have := congrArg (fun z : Word => z + C) heq
    simpa only [BitVec.sub_add_cancel, BitVec.add_comm Y C] using this
  have hL := window_add_carry_eq lo k hlk A B
  have hR := window_add_carry_eq lo k hlk C Y
  rw [hsum] at hL
  have hEq := hL.symm.trans hR
  rw [hY, BitVec.add_zero] at hEq
  let c1 : BitVec k := if A.toNat % 2 ^ lo + B.toNat % 2 ^ lo < 2 ^ lo then 0#k else 1#k
  let c2 : BitVec k := if C.toNat % 2 ^ lo + Y.toNat % 2 ^ lo < 2 ^ lo then 0#k else 1#k
  have hdiff : ((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) - ((C >>> lo).setWidth k) = c2 - c1 := by
    have h1 : (((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) + c1) - ((C >>> lo).setWidth k) - c1 =
        (((C >>> lo).setWidth k) + c2) - ((C >>> lo).setWidth k) - c1 := by rw [hEq]
    have hLsimp : (((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) + c1) - ((C >>> lo).setWidth k) - c1 =
        ((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) - ((C >>> lo).setWidth k) := by
      simp only [BitVec.sub_eq_add_neg]
      calc ((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) + c1 + -((C >>> lo).setWidth k) + -c1
          = (c1 + -c1) + (((A >>> lo).setWidth k) + ((B >>> lo).setWidth k) + -((C >>> lo).setWidth k)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hRsimp : (((C >>> lo).setWidth k) + c2) - ((C >>> lo).setWidth k) - c1 = c2 - c1 := by
      simp only [BitVec.sub_eq_add_neg]
      calc ((C >>> lo).setWidth k) + c2 + -((C >>> lo).setWidth k) + -c1
          = (((C >>> lo).setWidth k) + -((C >>> lo).setWidth k)) + (c2 + -c1) := by ac_rfl
        _ = c2 + -c1 := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [hLsimp, hRsimp] at h1; exact h1
  rw [hdiff]
  by_cases h1 : A.toNat % 2 ^ lo + B.toNat % 2 ^ lo < 2 ^ lo <;>
    by_cases h2 : C.toNat % 2 ^ lo + Y.toNat % 2 ^ lo < 2 ^ lo
  · left; simp [c1, c2, h1, h2]
  · right; left; simp [c1, c2, h1, h2]
  · right; right; simp [c1, c2, h1, h2]
  · left; simp [c1, c2, h1, h2]

/-- **UNIVERSAL R=20 TRUNCATED CARRY-WINDOW `{-1, 0, +1}` MITM ARITHMETIC FLOORS**:
Proves that across ALL four structural regimes on 1-block Fixed-IV R=20 (`128` equation bits),
truncated carry-window `{-1, 0, +1}` matching CANNOT beat `T = 2^32`:
1. **3-list `(L, U, V)` (`128b`)**: `3T ≥ 128 + B ⇒ T ≥ 43 >> 32`, AND candidate cost gives
   `2T ≥ 96 - t ⇒ T ≥ 32` (strictly `T ≥ 33` for every truncated window `t ≤ 30`).
2. **2-list `(L, R)` with `e_elim = 2` (`Step20FullSep`, `base236`, `LinearA6_20` with `a6 ∈ R`)**:
   `nL + nR ≥ 64 ⇒ T ≥ 32` regardless of `t, B`, or `{-1, 0, +1}`.
3. **4-list `(L1, L2, U, V)` with `e_elim = 0` (`128b`)**:
   `4T ≥ 128 + BL + BR ⇒ T ≥ 32` EVEN AT `BL = BR = 0`!
4. **1-eq `E17` (`e_elim = 3`, `32b`)**:
   `T ≥ 32` whenever `nR = 0` (`|R| = 1`, forced by Section 1 Rigidity) OR `t = 0` OR `B ≥ 32`! -/
theorem r20_truncated_carry_window_universal_floors :
    (∀ nL nU nV B t T : Nat, nL ≤ T → B + nU ≤ T → nV ≤ T → nU + nV ≤ T + 32 + t →
      nL + nU + nV ≥ 128 →
      3 * T ≥ 128 + B ∧ T ≥ 43 ∧ (t ≤ 32 → 2 * T ≥ 96 - t ∧ T ≥ 32) ∧ (t ≤ 30 → T ≥ 33)) ∧
    (∀ nL nR T : Nat, nL ≤ T → nR ≤ T → nL + nR ≥ 64 → T ≥ 32) ∧
    (∀ n1 n2 n3 n4 BL BR T : Nat, n1 ≤ T → BL + n2 ≤ T → BR + n3 ≤ T → n4 ≤ T →
      n1 + n2 + n3 + n4 ≥ 128 → 4 * T ≥ 128 + BL + BR ∧ T ≥ 32) ∧
    (∀ nL nR B t T : Nat, nL ≤ T → B + nR ≤ T → nL + nR ≤ T + t → nL + nR ≥ 32 →
      (nR = 0 → T ≥ 32) ∧ (t = 0 → T ≥ 32) ∧ (B ≥ 32 → T ≥ 32)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nL nU nV B t T hL hU hV hC h128; refine ⟨by omega, by omega, fun _ => by omega, fun _ => by omega⟩
  · intro nL nR T hL hR h64; omega
  · intro n1 n2 n3 n4 BL BR T h1 h2 h3 h4 h128; omega
  · intro nL nR B t T hL hR hC h32; exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

/-- **EXACT `128`-BIT (R=20) VS `160`-BIT (R=21) PHASE-TRANSITION THEOREM**:
Pinpoints the exact arithmetic reason why Truncated Carry-Window `{-1, 0, +1}` matching breaks R=21
(`2^{61.44} → < 2^{58} << 2^{64}`) yet CANNOT break `2^{32}` on R=20:
- **R=21 (`160` bits, benchmark `64`)**: `3 * 64 = 160 + 32` (`+32` bits of 3-list slack!), so at
  `B = 12, t = 13`, `T = 58 < 64` satisfies BOTH `3 * 58 ≥ 160 + 12` and `2 * 58 ≥ 128 - 13`.
- **R=20 (`128` bits, benchmark `32`)**: `3 * 32 + 32 = 128` (`-32` bit 3-list deficit!) and
  `4 * 32 = 128` (`0` bits of 4-list slack!), so for EVERY `k ≤ 4`, `k * T ≥ 128 + B` forces `T ≥ 32`! -/
theorem r20_vs_r21_128_vs_160_phase_transition :
    (3 * 64 = 160 + 32 ∧ 3 * 58 ≥ 160 + 12 ∧ 2 * 58 ≥ 128 - 13 ∧ 58 < 64) ∧
    (3 * 32 + 32 = 128 ∧ 4 * 32 = 128) ∧
    (∀ k B T : Nat, 1 ≤ k → k ≤ 4 → k * T ≥ 128 + B → T ≥ 32) := by
  refine ⟨by decide, by decide, ?_⟩
  intro k B T hk1 hk4 hbound
  have h1 : 4 * T ≥ k * T := Nat.mul_le_mul_right T hk4
  omega

end Target2R20TruncatedCarryWindow

/-! ## Section 3: Target 3 — R=21 `ShiftedBridge4_E17_20` (`96b` Free LEFT, `128b` RIGHT)
## + `a8 &&& a9 = 0` + Truncated Carry-Window Audit -/

section Target3R21ShiftedBridge4

structure ShiftedB4Left where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word
  a5 : Word

structure ShiftedB4Right where
  a8 : Word
  a9 : Word
  a12 : Word
  a13 : Word

/-- Self-contained 4-pin shifted Round-21 bridge `ShiftedB4` (`a6 = c, a7 = ~~~c, e10 = 0, e11 = 0`,
`160b L × 128b R`, `96` free LEFT bits after dual-`q0` `(L18, L19)`). -/
structure ShiftedB4 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace ShiftedB4

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

def a10 (s : ShiftedB4) (R : ShiftedB4Right) : Word :=
  temp2 R.a9 R.a8 (~~~s.c) - s.c

def a11 (s : ShiftedB4) (R : ShiftedB4Right) : Word :=
  temp2 (s.a10 R) R.a9 R.a8 - (~~~s.c)

private def laterA (s : ShiftedB4) (R : ShiftedB4Right) : Nat → Word
  | 6 => s.c | 7 => ~~~s.c | 8 => R.a8 | 9 => R.a9 | 10 => s.a10 R | 11 => s.a11 R
  | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def a (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4 | 5 => L.a5
  | i + 6 => s.laterA R (i + 6)

def obs (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

def L0 : ShiftedB4Left := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
def R0 : ShiftedB4Right := ⟨0#32, 0#32, 0#32, 0#32⟩

def seedBlock (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w L R i

def w10Left (s : ShiftedB4) (L : ShiftedB4Left) : Word :=
  temp2 s.c L.a5 L.a4 + bigSigma0 (~~~s.c) + L.a5 - L.a4 - L.a3

def w10Right (s : ShiftedB4) (R : ShiftedB4Right) : Word :=
  s.a11 R - temp2 (s.a10 R) R.a9 R.a8 - (~~~s.c + R.a8 + s.coeff 10)

def w11Left (s : ShiftedB4) (L : ShiftedB4Left) : Word :=
  bigSigma0 (~~~s.c) - L.a4

def w11Right (s : ShiftedB4) (R : ShiftedB4Right) : Word :=
  R.a12 - temp2 (s.a11 R) (s.a10 R) R.a9 - (R.a9 - bigSigma0 R.a8 + s.coeff 11)

def leftPart (s : ShiftedB4) (i : Nat) (L : ShiftedB4Left) : Word :=
  let midL := match i with | 17 => s.w10Left L | 18 => s.w11Left L | 19 => -L.a5 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : ShiftedB4) (i : Nat) (R : ShiftedB4Right) : Word :=
  let midR := match i with | 17 => s.w10Right R | 18 => s.w11Right R | _ => s.w L0 R (i - 7);
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

theorem four_eq_sep (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right)
    (i : Nat) (h17 : 17 ≤ i) (h20 : i ≤ 20) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  have he10 : s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c)) = 0#32 := by
    unfold a10; simp only [BitVec.sub_eq_add_neg]
    calc s.c + (temp2 R.a9 R.a8 (~~~s.c) + -s.c + -temp2 R.a9 R.a8 (~~~s.c))
        = (s.c + -s.c) + (temp2 R.a9 R.a8 (~~~s.c) + -temp2 R.a9 R.a8 (~~~s.c)) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have he11 : ~~~s.c + (s.a11 R - temp2 (s.a10 R) R.a9 R.a8) = 0#32 := by
    unfold a11; simp only [BitVec.sub_eq_add_neg]
    calc ~~~s.c + (temp2 (s.a10 R) R.a9 R.a8 + -(~~~s.c) + -temp2 (s.a10 R) R.a9 R.a8)
        = (~~~s.c + -(~~~s.c)) + (temp2 (s.a10 R) R.a9 R.a8 + -temp2 (s.a10 R) R.a9 R.a8) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  have hw10 : s.w L R 10 = s.w10Left L + s.w10Right R := by
    change s.a11 R - temp2 (s.a10 R) R.a9 R.a8 -
        ((L.a3 + (~~~s.c - temp2 s.c L.a5 L.a4)) +
          (bigSigma1 (s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c))) +
            choose (s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c)))
              (L.a5 + (R.a9 - temp2 R.a8 (~~~s.c) s.c))
              (L.a4 + (R.a8 - temp2 (~~~s.c) s.c L.a5)) + s.coeff 10)) = _
    rw [he10, choose_zero_l, hS1_0, BitVec.zero_add]
    have ht : temp2 (~~~s.c) s.c L.a5 = bigSigma0 (~~~s.c) + L.a5 := by rw [temp2, majority_comp_left_l]
    rw [ht]; unfold w10Left w10Right; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hw11 : s.w L R 11 = s.w11Left L + s.w11Right R := by
    change R.a12 - temp2 (s.a11 R) (s.a10 R) R.a9 -
        ((L.a4 + (R.a8 - temp2 (~~~s.c) s.c L.a5)) +
          (bigSigma1 (~~~s.c + (s.a11 R - temp2 (s.a10 R) R.a9 R.a8)) +
            choose (~~~s.c + (s.a11 R - temp2 (s.a10 R) R.a9 R.a8))
              (s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c)))
              (L.a5 + (R.a9 - temp2 R.a8 (~~~s.c) s.c)) + s.coeff 11)) = _
    rw [he11, choose_zero_l, hS1_0, BitVec.zero_add]
    have ht1 : temp2 (~~~s.c) s.c L.a5 = bigSigma0 (~~~s.c) + L.a5 := by rw [temp2, majority_comp_left_l]
    have ht2 : temp2 R.a8 (~~~s.c) s.c = bigSigma0 R.a8 + R.a8 := by rw [temp2, majority_comp_outer_l]
    rw [ht1, ht2]; unfold w11Left w11Right; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc R.a12 + -temp2 (s.a11 R) (s.a10 R) R.a9 +
          ((-L.a4 + (-R.a8 + (bigSigma0 (~~~s.c) + L.a5))) +
            ((-L.a5 + (-R.a9 + (bigSigma0 R.a8 + R.a8))) + -s.coeff 11))
        = (L.a5 + -L.a5) + (R.a8 + -R.a8) +
            (bigSigma0 (~~~s.c) + -L.a4 + (R.a12 + -temp2 (s.a11 R) (s.a10 R) R.a9 +
              (-R.a9 + bigSigma0 R.a8 + -s.coeff 11))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hw12 : s.w L R 12 = (-L.a5) + s.w L0 R 12 := by
    have h := impliedWord_oldest_l (s.coeff 12) (s.historyAt L0 R 12) (s.obs L0 R 20) L.a5
    rw [show s.w L R 12 = s.w L0 R 12 - L.a5 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]
  have hsplit : ∀ a b cL cR d e : Word, a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
    intro a b cL cR d e; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hcase : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · unfold localRes leftPart rightPart
    change s.w L0 R 17 - (smallSigma1 (s.w L0 R 15) + s.w L R 10 + smallSigma0 (s.w L R0 2) + s.w L R0 1) = _
    rw [hw10]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 18 - (smallSigma1 (s.w L0 R 16) + s.w L R 11 + smallSigma0 (s.w L R0 3) + s.w L R0 2) = _
    rw [hw11]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 19 - (smallSigma1 (s.w L0 R 17) + s.w L R 12 + smallSigma0 (s.w L R0 4) + s.w L R0 3) = _
    rw [hw12]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 20 - (smallSigma1 (s.w L0 R 18) + s.w L0 R 13 + smallSigma0 (s.w L R0 5) + s.w L R0 4) = _
    simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _

/-- **End-to-End 21-Round Preimage Equivalence for `ShiftedB4`**:
Satisfying the 5 schedule residuals `E16..E20 = 0` is 100% equivalent to the 16-word seed block
driving `ReferenceRoundState.state` to `s.target` at round 21. -/
theorem all_localRes_zero_iff_state_scheduled (s : ShiftedB4) (L : ShiftedB4Left) (R : ShiftedB4Right) :
    (∀ i, 16 ≤ i → i < 21 → s.localRes L R i = 0#32) ↔
      ((∀ i, i < 21 → word (s.seedBlock L R) i = s.w L R i) ∧
        state (word (s.seedBlock L R)) s.coeff s.initial 21 = s.target) := by
  have hst : ∀ n : Nat, state (s.w L R) s.coeff s.initial n = stateOf (s.historyAt L R n) := by
    intro n
    induction n with
    | zero =>
      change s.initial = stateOf ⟨(historyOf s.initial).x0, (historyOf s.initial).x1,
        (historyOf s.initial).x2, (historyOf s.initial).x3, (historyOf s.initial).x4,
        (historyOf s.initial).x5, (historyOf s.initial).x6, (historyOf s.initial).x7⟩
      exact (stateOf_historyOf s.initial).symm
    | succ k ih =>
      change step (s.coeff k) (s.w L R k) (state (s.w L R) s.coeff s.initial k) = _
      rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl
  have hhit : state (s.w L R) s.coeff s.initial 21 = s.target := by
    rw [hst 21]
    change stateOf (historyOf s.target) = s.target
    exact stateOf_historyOf s.target
  constructor
  · intro hz
    have hweq : ∀ i, i < 21 → word (s.seedBlock L R) i = s.w L R i := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi
        by_cases h16 : i < 16
        · rw [word_seed _ i h16]; simp [seedBlock]
        · have hge : 16 ≤ i := by omega
          rw [word_step _ i hge, ih (i - 2) (by omega) (by omega), ih (i - 7) (by omega) (by omega),
            ih (i - 15) (by omega) (by omega), ih (i - 16) (by omega) (by omega)]
          exact ((sub_eq_zero_iff _ _).mp (hz i hge hi)).symm
    exact ⟨hweq, (state_eq_of_words_eq _ _ s.coeff s.initial 21 hweq).trans hhit⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (s.seedBlock L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    unfold localRes; rw [hs, BitVec.sub_self]

/-- **Dual-`q0` `O(1)` LEFT Elimination on `ShiftedB4` (`96` Free LEFT Bits `(a1, a2, a3)`)**: -/
theorem left_dualQ0_o1 (s : ShiftedB4) (a1 a2 a3 a4 a5 T18 T19 : Word) :
    let b3 := s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3
    let b4 := s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4
    (s.leftPart 18 ⟨a1, a2, a3, a4, a5⟩ = T18 ↔
      sigma0Difference (a4 + b3) = -T18 - bigSigma0 (~~~s.c) - s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2 - b3) ∧
    (s.leftPart 19 ⟨a1, a2, a3, a4, a5⟩ = T19 ↔
      sigma0Difference (a5 + b4) = -T19 - (a4 + b3) - b4) := by
  dsimp only
  have hw2 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 2 = s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2 := rfl
  have hw3 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 3 = a4 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3 :=
    impliedWord_next_add_l (s.coeff 3) (s.historyAt ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3) a4
  have hw4 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 4 = a5 + s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4 :=
    impliedWord_next_add_l (s.coeff 4) (s.historyAt ⟨a1, a2, a3, a4, 0#32⟩ R0 4) a5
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
  · have h18 : s.leftPart 18 ⟨a1, a2, a3, a4, a5⟩ =
        -(sigma0Difference (a4 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3) +
          (bigSigma0 (~~~s.c) + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3)) := by
      unfold leftPart w11Left sigma0Difference
      rw [show 18 - 15 = 3 by rfl, show 18 - 16 = 2 by rfl, hw3, hw2]
      let B := s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3
      let W2 := s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2
      change -(bigSigma0 (~~~s.c) - a4 + smallSigma0 (a4 + B) + W2) =
        -((smallSigma0 (a4 + B) - (a4 + B)) + (bigSigma0 (~~~s.c) + W2 + B))
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc bigSigma0 (~~~s.c) + -a4 + smallSigma0 (a4 + B) + W2
          = (B + -B) + (bigSigma0 (~~~s.c) + -a4 + smallSigma0 (a4 + B) + W2) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h18, hiff]; constructor <;> (intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl)
  · have h19 : s.leftPart 19 ⟨a1, a2, a3, a4, a5⟩ =
        -(sigma0Difference (a5 + s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4) +
          ((a4 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3) + s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4)) := by
      unfold leftPart sigma0Difference
      rw [show 19 - 15 = 4 by rfl, show 19 - 16 = 3 by rfl, hw4, hw3]
      let B4 := s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4
      let W3 := a4 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3
      change -(-a5 + smallSigma0 (a5 + B4) + W3) = -((smallSigma0 (a5 + B4) - (a5 + B4)) + (W3 + B4))
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc -a5 + smallSigma0 (a5 + B4) + W3
          = (B4 + -B4) + (-a5 + smallSigma0 (a5 + B4) + W3) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h19, hiff]; constructor <;> (intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl)

/-! ### 3.1: POSITIVE DISCOVERY — `c = -1, a9 = 0, a8[0] = 0` `O(1)` `R18` Collapse & `W[12]` `choose` Kill -/

/-- **POSITIVE DISCOVERY ON `ShiftedB4` (`c = -1, a9 = 0, a8[0] = 0`)**:
1. BOTH `a10 = 1#32` and `a11 = bigSigma0 1#32` collapse to constants independent of `a8`,
2. `W[16], W[17], W[18], W[19]` are 100% independent of `a8`,
3. **`R18` collapses to `R18(0) - bigSigma0 a8`** (`O(1)` `bigSigma0Inv(a8)` elimination!), AND
4. **`W[12]` kills `choose(e12, 0, 0) = 0`** to pure
   `a13 - temp2 a12 (S0 1) 1 + bigSigma0 a8 + a8 - bigSigma1 (a8 + (a12 - temp2 (S0 1) 1 0)) - coeff 12`! -/
theorem a9_zero_o1_r18_and_w12_choose_kill (coeff : Nat → Word) (initial target : State)
    (a8 a12 a13 : Word) (heven : a8.getLsbD 0 = false) :
    let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
    let R : ShiftedB4Right := ⟨a8, 0#32, a12, a13⟩
    let Rz : ShiftedB4Right := ⟨0#32, 0#32, a12, a13⟩
    s.a10 R = 1#32 ∧ s.a11 R = bigSigma0 1#32 ∧
    s.rightPart 18 R = s.rightPart 18 Rz - bigSigma0 a8 ∧
    s.w L0 R 12 =
      a13 - temp2 a12 (bigSigma0 1#32) 1#32 + bigSigma0 a8 + a8 -
        bigSigma1 (a8 + (a12 - temp2 (bigSigma0 1#32) 1#32 0#32)) - coeff 12 := by
  dsimp only
  let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
  let R : ShiftedB4Right := ⟨a8, 0#32, a12, a13⟩
  let Rz : ShiftedB4Right := ⟨0#32, 0#32, a12, a13⟩
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have ha10 : s.a10 R = 1#32 := by
    change temp2 0#32 a8 (~~~0xffffffff#32) - 0xffffffff#32 = 1#32
    rw [hnot, temp2, hS0_0, majority_zero_left_l, BitVec.and_zero]; decide
  have ha10z : s.a10 Rz = 1#32 := by
    change temp2 0#32 0#32 (~~~0xffffffff#32) - 0xffffffff#32 = 1#32
    rw [hnot, temp2, hS0_0, majority_zero_left_l, BitVec.and_zero]; decide
  have hmaj1 : majority 1#32 0#32 a8 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false]
    by_cases hi0 : i = 0
    · subst hi0; rw [heven, Bool.and_false]
    · have h1 : (1#32 : Word).getLsbD i = false := by
        have hf : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : Word).getLsbD j.val = false := by decide
        exact hf ⟨i, hi⟩ hi0
      simp [h1]
  have ha11 : s.a11 R = bigSigma0 1#32 := by
    change temp2 (s.a10 R) 0#32 a8 - ~~~0xffffffff#32 = bigSigma0 1#32
    rw [ha10, hnot, temp2, hmaj1, BitVec.add_zero, BitVec.sub_zero]
  have ha11z : s.a11 Rz = bigSigma0 1#32 := by
    change temp2 (s.a10 Rz) 0#32 0#32 - ~~~0xffffffff#32 = bigSigma0 1#32
    rw [ha10z, hnot, temp2, majority_zero_right_l, BitVec.and_zero, BitVec.add_zero, BitVec.sub_zero]
  have hw18 : s.w L0 R 18 = s.w L0 Rz 18 := by
    change impliedWord (coeff 18)
      ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
        (historyOf target).x7, a13, a12, s.a11 R⟩ (historyOf target).x2 =
      impliedWord (coeff 18)
      ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
        (historyOf target).x7, a13, a12, s.a11 Rz⟩ (historyOf target).x2
    rw [ha11, ha11z]
  have hw16 : s.w L0 R 16 = s.w L0 Rz 16 := by
    change impliedWord (coeff 16)
      ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12,
        s.a11 R, s.a10 R, 0#32⟩ (historyOf target).x4 =
      impliedWord (coeff 16)
      ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12,
        s.a11 Rz, s.a10 Rz, 0#32⟩ (historyOf target).x4
    rw [ha10, ha10z, ha11, ha11z]
  refine ⟨ha10, ha11, ?_, ?_⟩
  · unfold rightPart w11Right; dsimp only
    rw [hw18, hw16, ha10, ha10z, ha11, ha11z, hS0_0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero,
      BitVec.zero_add, BitVec.add_zero]; ac_rfl
  · change impliedWord (coeff 12)
      ⟨a12, s.a11 R, s.a10 R, 0#32, a8, ~~~0xffffffff#32, 0xffffffff#32, 0#32⟩ a13 = _
    rw [ha10, ha11, hnot]
    simp only [impliedWord, temp1Base, stateOf]
    have ht1 : temp2 1#32 0#32 a8 = bigSigma0 1#32 := by rw [temp2, hmaj1, BitVec.add_zero]
    have ht2 : temp2 0#32 a8 0#32 = 0#32 := by rw [temp2, hS0_0, majority_zero_left_l, BitVec.and_zero, BitVec.add_zero]
    have ht3 : temp2 a8 0#32 0xffffffff#32 = bigSigma0 a8 + a8 := by
      have hmaj : majority a8 0#32 0xffffffff#32 = a8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hf : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
        simp [majority, hf ⟨i, hi⟩]
      rw [temp2, hmaj]
    have hf12 : (0#32 : Word) + (bigSigma0 1#32 - temp2 1#32 0#32 a8) = 0#32 := by
      rw [ht1, BitVec.sub_self, BitVec.add_zero]
    have hg12 : (0xffffffff#32 : Word) + (1#32 - temp2 0#32 a8 0#32) = 0#32 := by
      rw [ht2, BitVec.sub_zero]; decide
    rw [hf12, hg12, choose_same_l, ht3]
    simp only [BitVec.zero_add, BitVec.add_zero, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-! ### 3.2: UNIVERSAL `D_R = 128` CAPACITY WALLS & `96b` LEFT NON-BINDING THEOREM -/

/-- **UNIVERSAL `ShiftedB4` (`D_R = 128`, `96b` Free LEFT) CAPACITY & DOMINANCE WALLS**:
1. **Exact `p`-bit RIGHT-pin entropy wall**: With `D_R = 128` and `64b` of `(R18, R19)` equations,
   ANY `p`-bit restriction on `R` leaves `nR ≤ 64 - p`, forcing `nL ≥ 32 + p` (hence `T ≥ 32 + p`):
   - Any 1-word pin on `R` (`p ≥ 32`, including our `a9 = 0` `O(1)` `R18` collapse!) forces **`T ≥ 64`**!
   - Any `p ≥ 26` bits of RIGHT restriction forces **`T ≥ 58 > 57.78`**!
2. **`96b` LEFT non-binding theorem**: For ANY solver beating `2^64` (`T < 64`, in particular `T < 57.78`),
   `nL ≤ T < 64` — so `Bridge3_E17_20`'s `64b` LEFT cap is NEVER active! Trading `64b` of `D_R`
   (`192 → 128`) for `32b` of unused LEFT space (`64 → 96`) is strictly dominated.
3. **`a9 = 0` brute-force `R19` wall**: Even with `R18` solved in `O(1)` via `bigSigma0Inv(a8)`,
   generating `2^{nR}` solutions of `R19 = T19` costs `nR + 32 ≤ T`, forcing `2T ≥ 128 ⇒ T ≥ 64`.
4. **Single-fixed-target `T18` wall**: Leaving `E19` unpinned leaves `128b` (`E16, E17, E19, E20`),
   forcing `2T ≥ 128 ⇒ T ≥ 64`. -/
theorem dr128_capacity_and_left96_walls :
    (∀ nL nR p T : Nat, nR + p ≤ 64 → nL + nR ≥ 96 → nL ≤ T →
      T ≥ 32 + p ∧ (p ≥ 32 → T ≥ 64) ∧ (p ≥ 26 → T ≥ 58)) ∧
    (∀ nL T : Nat, nL ≤ T → T < 64 → nL < 64) ∧
    (∀ nL nR T : Nat, nL ≤ T → nR + 32 ≤ T → nL + nR ≥ 96 → T ≥ 64) ∧
    (∀ nL nR T : Nat, nL ≤ T → nR ≤ T → nL + nR ≥ 128 → T ≥ 64) := by
  exact ⟨fun _ _ _ _ _ _ _ => ⟨by omega, fun _ => by omega, fun _ => by omega⟩,
    fun _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega⟩

/-! ### 3.3: ALGEBRAIC FAILURE OF `a8 &&& a9 = 0` & UNIVERSAL `R19` SPANNING TREE ON `{a8, a9, a12, a13}` -/

/-- **Failure of `a8 &&& a9 = 0` to Kill `a10` in `ShiftedB4`**:
Unlike `Bridge3_E17_20` (where `a9 = 0, a7 &&& a8 = 0 ⇒ a10 = 0`), in `ShiftedB4` at `c = -1`,
`a8 &&& a9 = 0` STILL leaves `a10 = bigSigma0 a9 + 1#32` — **strictly injective in `a9`**!
Moreover, for EVERY `c : Word` and `a8 = 0`, shifting `a9 ↦ a9 + msb` ALWAYS flips bit `9` of `a10`! -/
theorem disjoint_a8_a9_a10_inj_a9 (coeff : Nat → Word) (initial target : State) :
    let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
    (∀ a8 a9 a12 a13 : Word, (a8 &&& a9) = 0#32 →
      s.a10 ⟨a8, a9, a12, a13⟩ = bigSigma0 a9 + 1#32) ∧
    Function.Injective (fun a9 : Word => bigSigma0 a9 + 1#32) ∧
    (∀ (c a9 a12 a13 : Word),
      let sc : ShiftedB4 := ⟨coeff, initial, target, c⟩
      (sc.a10 ⟨0#32, a9 + msb, a12, a13⟩).getLsbD 9 ≠
        (sc.a10 ⟨0#32, a9, a12, a13⟩).getLsbD 9) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro a8 a9 a12 a13 hdisj
    change temp2 a9 a8 (~~~0xffffffff#32) - 0xffffffff#32 = bigSigma0 a9 + 1#32
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    have hneg1 : -(0xffffffff#32 : Word) = 1#32 := by decide
    rw [hnot, temp2, majority_zero_right_l, BitVec.and_comm, hdisj, BitVec.add_zero,
      BitVec.sub_eq_add_neg, hneg1]
  · intro x y hxy
    apply bigSigma0_inj
    have := congrArg (fun z : Word => z - 1#32) hxy
    simpa only [BitVec.add_sub_cancel] using this
  · intro c a9 a12 a13
    change (temp2 (a9 + msb) 0#32 (~~~c) - c).getLsbD 9 ≠ (temp2 a9 0#32 (~~~c) - c).getLsbD 9
    unfold temp2
    have hS0_lo : lowEq 9 (bigSigma0 (a9 + msb)) (bigSigma0 a9) := bigSigma0_add_msb_lowEq9 a9
    have hS0_9 : (bigSigma0 (a9 + msb)).getLsbD 9 = !(bigSigma0 a9).getLsbD 9 := by
      rw [add_msb_eq_xor_msb, bigSigma0_xor, BitVec.getLsbD_xor]
      have h9 : (bigSigma0 msb).getLsbD 9 = true := by decide
      rw [h9, Bool.xor_true]
    have hmaj_10 : lowEq 10 (majority (a9 + msb) 0#32 (~~~c)) (majority a9 0#32 (~~~c)) :=
      lowEq_majority (fun i hi => lowEq31_add_msb a9 i (by omega)) (lowEq_refl 10 _) (lowEq_refl 10 _)
    have hsum := add_lowEq_flip_bit (by decide : 9 < 32) hS0_lo hS0_9 hmaj_10
    have hsub : ((bigSigma0 (a9 + msb) + majority (a9 + msb) 0#32 (~~~c)) - c).getLsbD 9 =
        !((bigSigma0 a9 + majority a9 0#32 (~~~c)) - c).getLsbD 9 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      exact (add_lowEq_flip_bit (by decide : 9 < 32) hsum.1 hsum.2 (lowEq_refl 10 (-c))).2
    rw [hsub]; exact bool_not_self_ne _

private theorem nat_testBit_eq_div_mod (n k : Nat) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  match h : (n / 2 ^ k) % 2 with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private theorem double_bigSigma1_sub_msb_ne_zero (u : Word) :
    (bigSigma1 u - bigSigma1 (msb + u)) + (bigSigma1 u - bigSigma1 (msb + u)) ≠ 0#32 := by
  intro hz
  let d := bigSigma1 u - bigSigma1 (msb + u)
  have hS1 := bigSigma1_add_msb_lowEq6_flip6 u
  have hd_6 : d.getLsbD 6 = true := by
    have hflip := (sub_lowEq_flip_bit (by decide : 6 < 32) (lowEq_refl 7 (bigSigma1 u)) hS1.1 hS1.2).2
    rw [BitVec.sub_self, BitVec.getLsbD_zero] at hflip
    simpa only [d, BitVec.add_comm msb u, Bool.not_false] using hflip
  have hbit7 : (d + d).getLsbD 7 = true := by
    have hdd : (d + d).toNat = (2 * d.toNat) % 2 ^ 32 := by
      rw [BitVec.toNat_add, Nat.two_mul]
    rw [BitVec.getLsbD_eq_getElem (by decide : 7 < 32), BitVec.getElem_eq_testBit_toNat, hdd,
      Nat.testBit_mod_two_pow]
    simp only [show 7 < 32 by decide, decide_true, Bool.true_and]
    rw [nat_testBit_eq_div_mod]
    have hdiv : (2 * d.toNat) / 2 ^ 7 = d.toNat / 2 ^ 6 := by omega
    rw [hdiv, ← nat_testBit_eq_div_mod]
    have h6 : d.toNat.testBit 6 = true := by
      have h' := hd_6
      rw [BitVec.getLsbD_eq_getElem (by decide : 6 < 32), BitVec.getElem_eq_testBit_toNat] at h'
      exact h'
    exact h6
  have hz7 := congrArg (fun w : Word => w.getLsbD 7) hz
  change (d + d).getLsbD 7 = (0#32 : Word).getLsbD 7 at hz7
  rw [hbit7, BitVec.getLsbD_zero] at hz7
  cases hz7

private theorem rightPart_19_eq (s : ShiftedB4) (R : ShiftedB4Right) :
    s.rightPart 19 R = s.w L0 R 19 - (smallSigma1 (s.w L0 R 17) + s.w L0 R 12) := rfl

private theorem w19_eq (s : ShiftedB4) (R : ShiftedB4Right) :
    s.w L0 R 19 = impliedWord (s.coeff 19)
      ⟨(historyOf s.target).x2, (historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
        (historyOf s.target).x6, (historyOf s.target).x7, R.a13, R.a12⟩ (historyOf s.target).x1 := rfl

private theorem w17_eq (s : ShiftedB4) (R : ShiftedB4Right) :
    s.w L0 R 17 = impliedWord (s.coeff 17)
      ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7,
        R.a13, R.a12, s.a11 R, s.a10 R⟩ (historyOf s.target).x3 := rfl

private theorem w12_eq (s : ShiftedB4) (R : ShiftedB4Right) :
    s.w L0 R 12 = impliedWord (s.coeff 12)
      ⟨R.a12, s.a11 R, s.a10 R, R.a9, R.a8, ~~~s.c, s.c, 0#32⟩ R.a13 := rfl

private theorem sub_add_mixedDiff_cancel (W S1 S2 x11 x10 x01 x00 : Word) :
    (W - (S2 + x11)) - (W - (S1 + x10)) - (W - (S2 + x01)) + (W - (S1 + x00)) =
    -(x11 - x10 - x01 + x00) := by
  have h1 : ∀ a b c : Word, (W - (a + b)) - (W - (S1 + c)) = (S1 - a) + (c - b) := by
    intro a b c
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W + (-a + -b) + (-W + (S1 + c))
        = (W + -W) + (S1 + -a) + (c + -b) := by ac_rfl
      _ = (S1 + -a) + (c + -b) := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hgrp : ∀ p q r s : Word, p - q - r + s = (p - q) - (r - s) := by
    intro p q r s; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hgrp, h1 S2 x11 x10, h1 S2 x01 x00]
  have h2 : ∀ u v w : Word, (u + v) - (u + w) = v - w := by
    intro u v w; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc u + v + (-u + -w) = (u + -u) + (v + -w) := by ac_rfl
      _ = v + -w := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [h2]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem extract_S_from_implied (T H S C K : Word) :
    S = T - (H + C + K) - (T - (H + (S + C + K))) := by
  have h1 : ∀ a b : Word, (T - a) - (T - b) = b - a := by
    intro a b; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc T + -a + (-T + b) = (T + -T) + (b + -a) := by ac_rfl
      _ = b + -a := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [h1]
  have h2 : H + (S + C + K) = S + (H + C + K) := by ac_rfl
  rw [h2, BitVec.add_sub_cancel]

private theorem sub_add_split6 (W S1 X A B K : Word) :
    W - (S1 + (X + A - B - K)) = (W - S1 - (X - K)) + (-A) + B := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have h1 : -X + -A + B + K = (-X + K) + -A + B := by
    rw [BitVec.add_assoc (-X) (-A) B, BitVec.add_assoc (-X) (-A + B) K,
      BitVec.add_comm (-A + B) K, ← BitVec.add_assoc (-X) K (-A + B),
      ← BitVec.add_assoc (-X + K) (-A) B]
  rw [h1, ← BitVec.add_assoc W (-S1) ((-X + K) + -A + B),
    ← BitVec.add_assoc (W + -S1) (-X + K + -A) B,
    ← BitVec.add_assoc (W + -S1) (-X + K) (-A)]

private theorem add_triple_mixedDiff2 (F1 F0 G1 G0 B11 B10 B01 B00 : Word) :
    (F1 + G1 + B11) - (F0 + G1 + B10) - (F1 + G0 + B01) + (F0 + G0 + B00) =
    B11 - B10 - B01 + B00 := by
  have hsub1 : ∀ x y z w : Word, (x + y + z) - (w + y + B10) = (x - w) + (z - B10) := by
    intro x y z w
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc x + y + z + (-w + -y + -B10)
        = (x + -w) + (y + -y) + (z + -B10) := by ac_rfl
      _ = (x + -w) + (z + -B10) := by rw [BitVec.add_right_neg, BitVec.add_zero]
  have hsub2 : ∀ x y z w : Word, (x + y + z) - (w + y + B00) = (x - w) + (z - B00) := by
    intro x y z w
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc x + y + z + (-w + -y + -B00)
        = (x + -w) + (y + -y) + (z + -B00) := by ac_rfl
      _ = (x + -w) + (z + -B00) := by rw [BitVec.add_right_neg, BitVec.add_zero]
  have hgrp : ∀ p q r s : Word, p - q - r + s = (p - q) - (r - s) := by
    intro p q r s
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hgrp, hsub1 F1 G1 B11 F0, hsub2 F1 G0 B01 F0, hgrp]
  have hcancel : ∀ u v w : Word, (u + v) - (u + w) = v - w := by
    intro u v w
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc u + v + (-u + -w) = (u + -u) + (v + -w) := by ac_rfl
      _ = v + -w := by rw [BitVec.add_right_neg, BitVec.zero_add]
  exact hcancel (F1 - F0) (B11 - B10) (B01 - B00)

private theorem r19_eval_a9_zero (coeff : Nat → Word) (initial target : State)
    (a8 a12 a13 : Word) (hev : a8.getLsbD 0 = false) :
    let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
    s.rightPart 19 ⟨a8, 0#32, a12, a13⟩ =
      (s.w L0 ⟨0#32, 0#32, a12, a13⟩ 19 - smallSigma1 (s.w L0 ⟨0#32, 0#32, a12, a13⟩ 17) -
        (a13 - temp2 a12 (bigSigma0 1#32) 1#32 - coeff 12)) +
      (-(bigSigma0 a8 + a8)) + bigSigma1 (a8 + (a12 - temp2 (bigSigma0 1#32) 1#32 0#32)) := by
  dsimp only
  let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
  have h0e : (0#32 : Word).getLsbD 0 = false := by decide
  have hk := a9_zero_o1_r18_and_w12_choose_kill coeff initial target a8 a12 a13 hev
  have hkz := a9_zero_o1_r18_and_w12_choose_kill coeff initial target 0#32 a12 a13 h0e
  have hw19 : s.w L0 ⟨a8, 0#32, a12, a13⟩ 19 = s.w L0 ⟨0#32, 0#32, a12, a13⟩ 19 := by
    rw [w19_eq, w19_eq]
  have hw17 : s.w L0 ⟨a8, 0#32, a12, a13⟩ 17 = s.w L0 ⟨0#32, 0#32, a12, a13⟩ 17 := by
    rw [w17_eq, w17_eq, hk.1, hk.2.1, hkz.1, hkz.2.1]
  rw [rightPart_19_eq, hw19, hw17]
  have hw12 : s.w L0 ⟨a8, 0#32, a12, a13⟩ 12 =
      (a13 - temp2 a12 (bigSigma0 1#32) 1#32) + (bigSigma0 a8 + a8) -
        bigSigma1 (a8 + (a12 - temp2 (bigSigma0 1#32) 1#32 0#32)) - coeff 12 := by
    have h := hk.2.2.2
    rw [h, BitVec.add_assoc (a13 - temp2 a12 (bigSigma0 1#32) 1#32)]
  rw [hw12, sub_add_split6]

private theorem bigSigma1_msb_mixedDiff2_ne_zero (C : Word) :
    bigSigma1 (msb + (msb - C)) - bigSigma1 (msb + (0#32 - C)) -
      bigSigma1 (0#32 + (msb - C)) + bigSigma1 (0#32 + (0#32 - C)) ≠ 0#32 := by
  have hm2 : msb + (msb - C) = 0#32 - C := by
    have hmm : msb + msb = 0#32 := by decide
    calc msb + (msb - C) = (msb + msb) - C := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
      _ = 0#32 - C := by rw [hmm]
  have hm1 : 0#32 + (msb - C) = msb + (0#32 - C) := by simp only [BitVec.zero_add, BitVec.sub_eq_add_neg]
  have hm0 : 0#32 + (0#32 - C) = 0#32 - C := BitVec.zero_add _
  rw [hm2, hm1, hm0]
  have hdoub : bigSigma1 (0#32 - C) - bigSigma1 (msb + (0#32 - C)) - bigSigma1 (msb + (0#32 - C)) + bigSigma1 (0#32 - C) =
      (bigSigma1 (0#32 - C) - bigSigma1 (msb + (0#32 - C))) + (bigSigma1 (0#32 - C) - bigSigma1 (msb + (0#32 - C))) := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hdoub]
  exact double_bigSigma1_sub_msb_ne_zero (0#32 - C)

/-- **Spanning Tree Edge 1 (`(a8, a12)` in `R19`, All `2^256` IVs & Targets)**:
Even on `a8 &&& a9 = 0` (`a9 = 0`), `R19` universally couples `a8` and `a12` via `bigSigma1(a8 + a12 - C)`:
bit `7` of `mixedDiff2` at `(a8 = 0, msb) × (a12 = 0, msb)` is ALWAYS `true`! -/
theorem r19_couples_a8_a12 (coeff : Nat → Word) (initial target : State) (a13 : Word) :
    let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
    mixedDiff2 (fun a8 a12 => s.rightPart 19 ⟨a8, 0#32, a12, a13⟩) 0#32 msb 0#32 msb ≠ 0#32 := by
  have h0e : (0#32 : Word).getLsbD 0 = false := by decide
  have hme : msb.getLsbD 0 = false := by decide
  unfold mixedDiff2
  dsimp only
  rw [r19_eval_a9_zero coeff initial target msb msb a13 hme,
    r19_eval_a9_zero coeff initial target msb 0#32 a13 hme,
    r19_eval_a9_zero coeff initial target 0#32 msb a13 h0e,
    r19_eval_a9_zero coeff initial target 0#32 0#32 a13 h0e]
  rw [add_triple_mixedDiff2]
  exact bigSigma1_msb_mixedDiff2_ne_zero (temp2 (bigSigma0 1#32) 1#32 0#32)

private theorem div14_mod2_eq (n : Nat) : (n / 2 ^ 14) % 2 = (n % 2 ^ 15) / 2 ^ 14 := by omega

private theorem div13_mod2_eq (n : Nat) : (n / 2 ^ 13) % 2 = ((n % 2 ^ 15) / 2 ^ 13) % 2 := by omega

private theorem div27_mod2_eq (n : Nat) : (n / 2 ^ 27) % 2 = ((n / 2 ^ 27) % 4) % 2 := by omega

private theorem div28_mod2_eq (n : Nat) : (n / 2 ^ 28) % 2 = ((n / 2 ^ 27) % 4) / 2 := by omega

private theorem bigSigma1_low6_d_bits (u v : Word)
    (hlo9 : lowEq 9 v u) (hd9_flip : v.getLsbD 9 = !u.getLsbD 9)
    (hlo : lowEq 6 (bigSigma1 v) (bigSigma1 u)) :
    let d := v ^^^ u
    d.getLsbD 13 = d.getLsbD 27 ∧ d.getLsbD 14 = !d.getLsbD 28 := by
  dsimp only
  let d := v ^^^ u
  have hd_lo9 : ∀ i, i < 9 → d.getLsbD i = false := fun i hi => by
    simp only [d, BitVec.getLsbD_xor, hlo9 i hi, Bool.xor_self]
  have hd9 : d.getLsbD 9 = true := by
    simp only [d, BitVec.getLsbD_xor, hd9_flip]; cases u.getLsbD 9 <;> rfl
  have hS1d : ∀ i, i < 6 → (bigSigma1 d).getLsbD i = false := fun i hi => by
    simp only [d, bigSigma1_xor, BitVec.getLsbD_xor, hlo i hi, Bool.xor_self]
  have hrot : ∀ (w : Word) (r i : Nat), i < 32 →
      (BitVec.rotateRight w r).getLsbD i = w.getLsbD ((i + r) % 32) := by
    intro w r i hi
    rw [BitVec.getLsbD_rotateRight, decide_eq_true hi, Bool.true_and]
    by_cases h : i < 32 - r % 32 <;> simp only [h, ↓reduceIte] <;> congr 1 <;> omega
  have hS1_bit : ∀ i, i < 6 →
      (d.getLsbD (i + 6) ^^ d.getLsbD (i + 11) ^^ d.getLsbD (i + 25)) = false := by
    intro i hi
    have h := hS1d i hi
    simp only [bigSigma1, BitVec.getLsbD_xor, hrot d 6 i (by omega), hrot d 11 i (by omega),
      hrot d 25 i (by omega), Nat.mod_eq_of_lt (show i + 6 < 32 by omega),
      Nat.mod_eq_of_lt (show i + 11 < 32 by omega), Nat.mod_eq_of_lt (show i + 25 < 32 by omega)] at h
    exact h
  constructor
  · have h := hS1_bit 2 (by decide)
    rw [hd_lo9 8 (by decide), Bool.false_xor] at h
    cases h13 : d.getLsbD 13 <;> cases h27 : d.getLsbD 27 <;> rw [h13, h27] at h <;> first | rfl | cases h
  · have h := hS1_bit 3 (by decide)
    rw [hd9, Bool.true_xor] at h
    cases h14 : d.getLsbD 14 <;> cases h28 : d.getLsbD 28 <;> rw [h14, h28] at h <;> first | rfl | cases h

private theorem bit14_flip_forces_bit13_flip_sub512 (u v : Word)
    (h14_mod : v.toNat % 2 ^ 15 = (2 ^ 15 + u.toNat % 2 ^ 15 - 0x200) % 2 ^ 15)
    (h14_ne : (v ^^^ u).getLsbD 14 = true) (h13_eq : (v ^^^ u).getLsbD 13 = false) : False := by
  have htb : ∀ (w : Word) (i : Nat), i < 32 → w.getLsbD i = w.toNat.testBit i := fun w i hi => by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  have h14_tb : v.toNat.testBit 14 ≠ u.toNat.testBit 14 := by
    rw [BitVec.getLsbD_xor, htb v 14 (by decide), htb u 14 (by decide)] at h14_ne
    cases h1 : v.toNat.testBit 14 <;> cases h2 : u.toNat.testBit 14 <;> rw [h1, h2] at h14_ne <;> simp_all
  have h13_tb : v.toNat.testBit 13 = u.toNat.testBit 13 := by
    rw [BitVec.getLsbD_xor, htb v 13 (by decide), htb u 13 (by decide)] at h13_eq
    cases h1 : v.toNat.testBit 13 <;> cases h2 : u.toNat.testBit 13 <;> rw [h1, h2] at h13_eq <;> simp_all
  rw [nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, div14_mod2_eq v.toNat, div14_mod2_eq u.toNat, h14_mod] at h14_tb
  rw [nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, div13_mod2_eq v.toNat, div13_mod2_eq u.toNat, h14_mod] at h13_tb
  have hlt15 : u.toNat % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by decide)
  by_cases h1 : (u.toNat % 2 ^ 15) / 2 ^ 14 = 1
  · by_cases h2 : ((2 ^ 15 + u.toNat % 2 ^ 15 - 0x200) % 2 ^ 15) / 2 ^ 14 = 1
    · rw [decide_eq_true h1, decide_eq_true h2] at h14_tb; exact h14_tb rfl
    · have h3 : ((2 ^ 15 + u.toNat % 2 ^ 15 - 0x200) % 2 ^ 15 / 2 ^ 13) % 2 = 1 := by omega
      have h4 : ¬((u.toNat % 2 ^ 15 / 2 ^ 13) % 2 = 1) := by omega
      rw [decide_eq_true h3, decide_eq_false h4] at h13_tb; cases h13_tb
  · by_cases h2 : ((2 ^ 15 + u.toNat % 2 ^ 15 - 0x200) % 2 ^ 15) / 2 ^ 14 = 1
    · have h3 : ((2 ^ 15 + u.toNat % 2 ^ 15 - 0x200) % 2 ^ 15 / 2 ^ 13) % 2 = 1 := by omega
      have h4 : ¬((u.toNat % 2 ^ 15 / 2 ^ 13) % 2 = 1) := by omega
      rw [decide_eq_true h3, decide_eq_false h4] at h13_tb; cases h13_tb
    · rw [decide_eq_false h1, decide_eq_false h2] at h14_tb; exact h14_tb rfl

private theorem mod_pow15_sub_40200 (r : Nat) (hge : 0x40200 ≤ r) :
    (r - 0x40200) % 2 ^ 15 = (2 ^ 15 + r % 2 ^ 15 - 0x200) % 2 ^ 15 := by
  have hdiv : 2 ^ 15 * (r / 2 ^ 15) + r % 2 ^ 15 = r := Nat.div_add_mod r (2 ^ 15)
  have hlt : r % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt r (by decide)
  generalize r / 2 ^ 15 = q at hdiv
  generalize r % 2 ^ 15 = m at hdiv hlt ⊢
  by_cases h : m < 0x200
  · have hsub : r - 0x40200 = (q - 9) * 2 ^ 15 + (2 ^ 15 + m - 0x200) := by omega
    rw [hsub, Nat.mul_add_mod_self_right]
  · have hsub : r - 0x40200 = (q - 8) * 2 ^ 15 + (m - 0x200) := by omega
    have hadd : 2 ^ 15 + m - 0x200 = 1 * 2 ^ 15 + (m - 0x200) := by
      rw [Nat.one_mul, Nat.add_sub_assoc (Nat.le_of_not_lt h)]
    rw [hsub, hadd, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]

private theorem mod_pow15_add_3fe00 (r : Nat) :
    (r + 0x3fe00) % 2 ^ 15 = (2 ^ 15 + r % 2 ^ 15 - 0x200) % 2 ^ 15 := by
  have hdiv : 2 ^ 15 * (r / 2 ^ 15) + r % 2 ^ 15 = r := Nat.div_add_mod r (2 ^ 15)
  have hlt : r % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt r (by decide)
  generalize r / 2 ^ 15 = q at hdiv
  generalize r % 2 ^ 15 = m at hdiv hlt ⊢
  have hadd : r + 0x3fe00 = (q + 7) * 2 ^ 15 + (2 ^ 15 + m - 0x200) := by omega
  rw [hadd, Nat.mul_add_mod_self_right]

private theorem mul_pow27_eq_pow15 (k : Nat) : k * 2 ^ 27 = (k * 2 ^ 12) * 2 ^ 15 := by omega

private theorem nat_sub_20040200_props (u : Nat) (hu : u < 2 ^ 32) (hge : 0x40200 ≤ u % 2 ^ 27) :
    let v := (2 ^ 32 - 0x20040200 + u) % 2 ^ 32
    (v / 2 ^ 27) % 4 = (u / 2 ^ 27) % 4 ∧
    v % 2 ^ 15 = (2 ^ 15 + u % 2 ^ 15 - 0x200) % 2 ^ 15 := by
  dsimp only
  have hdiv : 2 ^ 27 * (u / 2 ^ 27) + u % 2 ^ 27 = u := Nat.div_add_mod u (2 ^ 27)
  have hr_lt : u % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt u (by decide)
  have hd15 : 2 ^ 15 ∣ 2 ^ 27 := ⟨2 ^ 12, by decide⟩
  have hr15 : (u % 2 ^ 27) % 2 ^ 15 = u % 2 ^ 15 := Nat.mod_mod_of_dvd u hd15
  rw [← hr15]
  generalize u / 2 ^ 27 = q at hdiv ⊢
  generalize u % 2 ^ 27 = r at hdiv hr_lt hge ⊢
  have hv_exact : (2 ^ 32 - 0x20040200 + u) % 2 ^ 32 =
      (if q < 4 then q + 28 else q - 4) * 2 ^ 27 + (r - 0x40200) := by
    by_cases hq4 : q < 4
    · simp only [hq4, ↓reduceIte]
      have h1 : 2 ^ 32 - 0x20040200 + u = (q + 28) * 2 ^ 27 + (r - 0x40200) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · simp only [hq4, ↓reduceIte]
      have h1 : 2 ^ 32 - 0x20040200 + u = 2 ^ 32 + ((q - 4) * 2 ^ 27 + (r - 0x40200)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hv_exact]
  constructor
  · rw [Nat.mul_comm _ (2 ^ 27), Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    split <;> omega
  · rw [mul_pow27_eq_pow15, Nat.mul_add_mod_self_right, mod_pow15_sub_40200 r hge]

private theorem nat_add_e003fe00_props (u : Nat) (hu : u < 2 ^ 32) (hlt : u % 2 ^ 27 < 2 ^ 27 - 0x3fe00) :
    ((0xe003fe00 + u) % 2 ^ 32 / 2 ^ 27) % 4 = (u / 2 ^ 27) % 4 ∧
    ((0xe003fe00 + u) % 2 ^ 32) % 2 ^ 15 = (2 ^ 15 + u % 2 ^ 15 - 0x200) % 2 ^ 15 := by
  have hdiv : 2 ^ 27 * (u / 2 ^ 27) + u % 2 ^ 27 = u := Nat.div_add_mod u (2 ^ 27)
  have hd15 : 2 ^ 15 ∣ 2 ^ 27 := ⟨2 ^ 12, by decide⟩
  have hr15 : (u % 2 ^ 27) % 2 ^ 15 = u % 2 ^ 15 := Nat.mod_mod_of_dvd u hd15
  rw [← hr15]
  generalize u / 2 ^ 27 = q at hdiv ⊢
  generalize u % 2 ^ 27 = r at hdiv hlt ⊢
  have hv_exact : (0xe003fe00 + u) % 2 ^ 32 =
      (if q < 4 then q + 28 else q - 4) * 2 ^ 27 + (r + 0x3fe00) := by
    by_cases hq4 : q < 4
    · simp only [hq4, ↓reduceIte]
      have h1 : 0xe003fe00 + u = (q + 28) * 2 ^ 27 + (r + 0x3fe00) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · simp only [hq4, ↓reduceIte]
      have h1 : 0xe003fe00 + u = 2 ^ 32 + ((q - 4) * 2 ^ 27 + (r + 0x3fe00)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hv_exact]
  constructor
  · rw [Nat.mul_comm _ (2 ^ 27), Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    split <;> omega
  · rw [mul_pow27_eq_pow15, Nat.mul_add_mod_self_right, mod_pow15_add_3fe00 r]

private theorem bigSigma1_shift_low6_zero_imp_u_range_a (u : Word)
    (hlo : lowEq 6 (bigSigma1 (u - 0x20040200#32)) (bigSigma1 u)) :
    u.toNat % 2 ^ 27 < 0x40200 := by
  let v := u - 0x20040200#32
  have hc0 : lowEq 9 (0x20040200#32 : Word) 0#32 := by
    intro j hj
    have hf : ∀ k : Fin 32, k.val < 9 → (0x20040200#32 : Word).getLsbD k.val = false := by decide
    rw [fin32_lt hf (by omega) hj, BitVec.getLsbD_zero]
  have hc9 : (0x20040200#32 : Word).getLsbD 9 = !(0#32 : Word).getLsbD 9 := by decide
  have hflip9 := sub_lowEq_flip_bit (by decide : 9 < 32) (lowEq_refl 10 u) hc0 hc9
  rw [BitVec.sub_zero] at hflip9
  have ⟨hb2, hb3⟩ := bigSigma1_low6_d_bits u v hflip9.1 hflip9.2 hlo
  apply Classical.byContradiction; intro hge
  have hge' : 0x40200 ≤ u.toNat % 2 ^ 27 := Nat.le_of_not_lt hge
  have hv_toNat : v.toNat = (2 ^ 32 - 0x20040200 + u.toNat) % 2 ^ 32 := by
    have hc : (0x20040200#32 : Word).toNat = 0x20040200 := by decide
    simp only [v, BitVec.toNat_sub, hc]
  have ⟨hv_div27, h14_mod⟩ := nat_sub_20040200_props u.toNat u.isLt hge'
  rw [← hv_toNat] at hv_div27 h14_mod
  have htb : ∀ (w : Word) (i : Nat), i < 32 → w.getLsbD i = w.toNat.testBit i := fun w i hi => by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  have hd27 : (v ^^^ u).getLsbD 27 = false := by
    rw [BitVec.getLsbD_xor, htb v 27 (by decide), htb u 27 (by decide),
      nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, div27_mod2_eq, div27_mod2_eq, hv_div27, Bool.xor_self]
  have hd28 : (v ^^^ u).getLsbD 28 = false := by
    rw [BitVec.getLsbD_xor, htb v 28 (by decide), htb u 28 (by decide),
      nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, div28_mod2_eq, div28_mod2_eq, hv_div27, Bool.xor_self]
  rw [hd27] at hb2; rw [hd28] at hb3
  exact bit14_flip_forces_bit13_flip_sub512 u v h14_mod hb3 hb2

private theorem bigSigma1_shift_low6_zero_imp_u_range_b (u : Word)
    (hlo : lowEq 6 (bigSigma1 (u + 0xe003fe00#32)) (bigSigma1 u)) :
    2 ^ 27 - 0x3fe00 ≤ u.toNat % 2 ^ 27 := by
  let v := u + 0xe003fe00#32
  have hc0 : lowEq 9 (0xe003fe00#32 : Word) 0#32 := by
    intro j hj
    have hf : ∀ k : Fin 32, k.val < 9 → (0xe003fe00#32 : Word).getLsbD k.val = false := by decide
    rw [fin32_lt hf (by omega) hj, BitVec.getLsbD_zero]
  have hc9 : (0xe003fe00#32 : Word).getLsbD 9 = !(0#32 : Word).getLsbD 9 := by decide
  have hflip9 := add_lowEq_flip_bit (by decide : 9 < 32) hc0 hc9 (lowEq_refl 10 u)
  rw [BitVec.add_comm, BitVec.zero_add] at hflip9
  have ⟨hb2, hb3⟩ := bigSigma1_low6_d_bits u v hflip9.1 hflip9.2 hlo
  apply Classical.byContradiction; intro hlt
  have hlt' : u.toNat % 2 ^ 27 < 2 ^ 27 - 0x3fe00 := Nat.lt_of_not_le hlt
  have hv_toNat : v.toNat = (0xe003fe00 + u.toNat) % 2 ^ 32 := by
    have hc : (0xe003fe00#32 : Word).toNat = 0xe003fe00 := by decide
    rw [show v = 0xe003fe00#32 + u from BitVec.add_comm u 0xe003fe00#32, BitVec.toNat_add, hc]
  have ⟨hv_div27, h14_mod⟩ := nat_add_e003fe00_props u.toNat u.isLt hlt'
  rw [← hv_toNat] at hv_div27 h14_mod
  have htb : ∀ (w : Word) (i : Nat), i < 32 → w.getLsbD i = w.toNat.testBit i := fun w i hi => by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  have hd27 : (v ^^^ u).getLsbD 27 = false := by
    rw [BitVec.getLsbD_xor, htb v 27 (by decide), htb u 27 (by decide),
      nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, div27_mod2_eq, div27_mod2_eq, hv_div27, Bool.xor_self]
  have hd28 : (v ^^^ u).getLsbD 28 = false := by
    rw [BitVec.getLsbD_xor, htb v 28 (by decide), htb u 28 (by decide),
      nat_testBit_eq_div_mod, nat_testBit_eq_div_mod, div28_mod2_eq, div28_mod2_eq, hv_div27, Bool.xor_self]
  rw [hd27] at hb2; rw [hd28] at hb3
  exact bit14_flip_forces_bit13_flip_sub512 u v h14_mod hb3 hb2

private theorem bigSigma0_eq_of_bits (x y : Word)
    (h : ∀ i : Fin 32,
      (x.getLsbD ((i.val + 2) % 32) ^^ x.getLsbD ((i.val + 13) % 32) ^^ x.getLsbD ((i.val + 22) % 32)) =
        y.getLsbD i.val) :
    bigSigma0 x = y := by
  have hrot : ∀ (w : Word) (r i : Nat), i < 32 →
      (BitVec.rotateRight w r).getLsbD i = w.getLsbD ((i + r) % 32) := by
    intro w r i hi
    rw [BitVec.getLsbD_rotateRight, decide_eq_true hi, Bool.true_and]
    by_cases hc : i < 32 - r % 32 <;> simp only [hc, ↓reduceIte] <;> congr 1 <;> omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bigSigma0, BitVec.getLsbD_xor, hrot x 2 i hi, hrot x 13 i hi, hrot x 22 i hi]
  exact h ⟨i, hi⟩

private theorem majority_eq_of_bits (a b c y : Word)
    (h : ∀ i : Fin 32,
      ((a.getLsbD i.val && b.getLsbD i.val) ^^ (a.getLsbD i.val && c.getLsbD i.val) ^^
        (b.getLsbD i.val && c.getLsbD i.val)) = y.getLsbD i.val) :
    majority a b c = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  exact h ⟨i, hi⟩

private theorem temp2_eq_of_bits (a b c s0 m y : Word)
    (hs0 : ∀ i : Fin 32,
      (a.getLsbD ((i.val + 2) % 32) ^^ a.getLsbD ((i.val + 13) % 32) ^^ a.getLsbD ((i.val + 22) % 32)) =
        s0.getLsbD i.val)
    (hm : ∀ i : Fin 32,
      ((a.getLsbD i.val && b.getLsbD i.val) ^^ (a.getLsbD i.val && c.getLsbD i.val) ^^
        (b.getLsbD i.val && c.getLsbD i.val)) = m.getLsbD i.val)
    (hsum : s0 + m = y) :
    temp2 a b c = y := by
  unfold temp2
  rw [bigSigma0_eq_of_bits a s0 hs0, majority_eq_of_bits a b c m hm, hsum]

private theorem bigSigma0_one_val : bigSigma0 1#32 = 0x40080400#32 :=
  bigSigma0_eq_of_bits 1#32 0x40080400#32 (by decide)

private theorem sub_toNat_mod_pow27 (a c : Word) :
    (a - c).toNat % 2 ^ 27 = (2 ^ 27 + a.toNat % 2 ^ 27 - c.toNat % 2 ^ 27) % 2 ^ 27 := by
  have h1 : (a - c).toNat = (2 ^ 32 - c.toNat + a.toNat) % 2 ^ 32 := BitVec.toNat_sub a c
  have ha := a.isLt; have hc := c.isLt
  have hd : 2 ^ 27 ∣ 2 ^ 32 := ⟨32, by decide⟩
  rw [h1, Nat.mod_mod_of_dvd _ hd]
  have hda : 2 ^ 27 * (a.toNat / 2 ^ 27) + a.toNat % 2 ^ 27 = a.toNat := Nat.div_add_mod _ _
  have hdc : 2 ^ 27 * (c.toNat / 2 ^ 27) + c.toNat % 2 ^ 27 = c.toNat := Nat.div_add_mod _ _
  have hma : a.toNat % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by decide)
  have hmc : c.toNat % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by decide)
  generalize a.toNat / 2 ^ 27 = qa at hda
  generalize a.toNat % 2 ^ 27 = ra at hda hma ⊢
  generalize c.toNat / 2 ^ 27 = qc at hdc
  generalize c.toNat % 2 ^ 27 = rc at hdc hmc ⊢
  have hq : 2 ^ 32 - c.toNat + a.toNat =
      (31 - qc + qa) * 2 ^ 27 + (2 ^ 27 + ra - rc) := by omega
  rw [hq, Nat.mul_add_mod_self_right]

private theorem sub_eq_of_mixedDiff_zero (a b c d : Word) (h : a - b - c + d = 0#32) :
    a - c = b - d := by
  apply (sub_eq_zero_iff _ _).mp
  rw [← h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem add_sub_shift_sub (x c1 c2 c3 : Word) (h : msb - c1 = -c2 - c3) :
    msb + (x - c1) = (x - c2) - c3 := by
  calc msb + (x - c1) = x + (msb - c1) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = x + (-c2 - c3) := by rw [h]
    _ = (x - c2) - c3 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem add_sub_shift_add (x c1 c2 c3 : Word) (h : msb - c1 = -c2 + c3) :
    msb + (x - c1) = (x - c2) + c3 := by
  calc msb + (x - c1) = x + (msb - c1) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = x + (-c2 + c3) := by rw [h]
    _ = (x - c2) + c3 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem w12_lo6_imp_bigSigma1_lo6 (k a12 a13 a10v a11_0 a9b : Word)
    (h1 : lowEq 6
      (impliedWord k ⟨a12, a11_0 + msb, a10v, a9b, msb, ~~~0xffffffff#32, 0xffffffff#32, 0#32⟩ a13)
      (impliedWord k ⟨a12, a11_0, a10v, a9b, 0#32, ~~~0xffffffff#32, 0xffffffff#32, 0#32⟩ a13)) :
    lowEq 6
      (bigSigma1 (msb + (a12 - temp2 (a11_0 + msb) a10v a9b)))
      (bigSigma1 (0#32 + (a12 - temp2 a11_0 a10v a9b))) := by
  let e1 := msb + (a12 - temp2 (a11_0 + msb) a10v a9b)
  let e0 := 0#32 + (a12 - temp2 a11_0 a10v a9b)
  have ha11_lo6 : lowEq 6 (a11_0 + msb) a11_0 := lowEq_mono (by decide) (lowEq31_add_msb a11_0)
  have hmsb_lo6 : lowEq 6 msb 0#32 := by
    have h := lowEq31_add_msb 0#32; rw [BitVec.zero_add] at h; exact lowEq_mono (by decide) h
  have hS0a11_lo6 : lowEq 6 (bigSigma0 (a11_0 + msb)) (bigSigma0 a11_0) :=
    lowEq_mono (by decide) (bigSigma0_add_msb_lowEq9 a11_0)
  have ht_e_lo6 : lowEq 6 (temp2 (a11_0 + msb) a10v a9b) (temp2 a11_0 a10v a9b) :=
    lowEq_add' hS0a11_lo6 (lowEq_majority ha11_lo6 (lowEq_refl 6 _) (lowEq_refl 6 _))
  have he_lo6 : lowEq 6 e1 e0 := lowEq_add' hmsb_lo6 (lowEq_sub' (lowEq_refl 6 _) ht_e_lo6)
  have htop_lo6 : lowEq 6 (a13 - temp2 a12 (a11_0 + msb) a10v) (a13 - temp2 a12 a11_0 a10v) :=
    lowEq_sub' (lowEq_refl 6 _) (lowEq_add' (lowEq_refl 6 _)
      (lowEq_majority (lowEq_refl 6 _) ha11_lo6 (lowEq_refl 6 _)))
  have hf_lo6 : lowEq 6 (~~~0xffffffff#32 + ((a11_0 + msb) - temp2 a10v a9b msb))
      (~~~0xffffffff#32 + (a11_0 - temp2 a10v a9b 0#32)) :=
    lowEq_add' (lowEq_refl 6 _) (lowEq_sub' ha11_lo6
      (lowEq_add' (lowEq_refl 6 _) (lowEq_majority (lowEq_refl 6 _) (lowEq_refl 6 _) hmsb_lo6)))
  have hg_lo6 : lowEq 6 (0xffffffff#32 + (a10v - temp2 a9b msb (~~~0xffffffff#32)))
      (0xffffffff#32 + (a10v - temp2 a9b 0#32 (~~~0xffffffff#32))) :=
    lowEq_add' (lowEq_refl 6 _) (lowEq_sub' (lowEq_refl 6 _)
      (lowEq_add' (lowEq_refl 6 _) (lowEq_majority (lowEq_refl 6 _) hmsb_lo6 (lowEq_refl 6 _))))
  have hh_lo6 : lowEq 6 (0#32 + (a9b - temp2 msb (~~~0xffffffff#32) 0xffffffff#32))
      (0#32 + (a9b - temp2 0#32 (~~~0xffffffff#32) 0xffffffff#32)) := by
    have hS0m : lowEq 6 (bigSigma0 msb) (bigSigma0 0#32) := by
      have h := bigSigma0_add_msb_lowEq9 0#32; rw [BitVec.zero_add] at h; exact lowEq_mono (by decide) h
    exact lowEq_add' (lowEq_refl 6 _) (lowEq_sub' (lowEq_refl 6 _)
      (lowEq_add' hS0m (lowEq_majority hmsb_lo6 (lowEq_refl 6 _) (lowEq_refl 6 _))))
  have hrest_lo6 : lowEq 6
      ((0#32 + (a9b - temp2 msb (~~~0xffffffff#32) 0xffffffff#32)) +
        choose e1 (~~~0xffffffff#32 + ((a11_0 + msb) - temp2 a10v a9b msb))
          (0xffffffff#32 + (a10v - temp2 a9b msb (~~~0xffffffff#32))) + k)
      ((0#32 + (a9b - temp2 0#32 (~~~0xffffffff#32) 0xffffffff#32)) +
        choose e0 (~~~0xffffffff#32 + (a11_0 - temp2 a10v a9b 0#32))
          (0xffffffff#32 + (a10v - temp2 a9b 0#32 (~~~0xffffffff#32))) + k) :=
    lowEq_add' (lowEq_add' hh_lo6 (lowEq_choose he_lo6 hf_lo6 hg_lo6)) (lowEq_refl 6 _)
  unfold impliedWord temp1Base stateOf at h1
  dsimp only at h1
  change lowEq 6 (bigSigma1 e1) (bigSigma1 e0)
  rw [extract_S_from_implied (a13 - temp2 a12 (a11_0 + msb) a10v)
        (0#32 + (a9b - temp2 msb (~~~0xffffffff#32) 0xffffffff#32)) (bigSigma1 e1)
        (choose e1 (~~~0xffffffff#32 + ((a11_0 + msb) - temp2 a10v a9b msb))
          (0xffffffff#32 + (a10v - temp2 a9b msb (~~~0xffffffff#32)))) k,
      extract_S_from_implied (a13 - temp2 a12 a11_0 a10v)
        (0#32 + (a9b - temp2 0#32 (~~~0xffffffff#32) 0xffffffff#32)) (bigSigma1 e0)
        (choose e0 (~~~0xffffffff#32 + (a11_0 - temp2 a10v a9b 0#32))
          (0xffffffff#32 + (a10v - temp2 a9b 0#32 (~~~0xffffffff#32)))) k]
  exact lowEq_sub' (lowEq_sub' htop_lo6 hrest_lo6) h1

private theorem shiftedB4_witness_A (s : ShiftedB4) (hc : s.c = 0xffffffff#32) (a12 a13 : Word) :
    s.a10 ⟨msb, 2#32, a12, a13⟩ = 0x80100801#32 ∧
    s.a10 ⟨0#32, 2#32, a12, a13⟩ = 0x80100801#32 ∧
    s.a11 ⟨0#32, 2#32, a12, a13⟩ = 0x60280480#32 ∧
    s.a11 ⟨msb, 2#32, a12, a13⟩ = 0xe0280480#32 ∧
    temp2 0x60280480#32 0x80100801#32 2#32 = 0x9c1b01e0#32 ∧
    temp2 0xe0280480#32 0x80100801#32 2#32 = 0x3c1f03e0#32 := by
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have ha10m : s.a10 ⟨msb, 2#32, a12, a13⟩ = 0x80100801#32 := by
    unfold a10; rw [hc, hnot,
      temp2_eq_of_bits 2#32 msb 0#32 0x80100800#32 0#32 0x80100800#32 (by decide) (by decide) (by decide)]; decide
  have ha10z : s.a10 ⟨0#32, 2#32, a12, a13⟩ = 0x80100801#32 := by
    unfold a10; rw [hc, hnot,
      temp2_eq_of_bits 2#32 0#32 0#32 0x80100800#32 0#32 0x80100800#32 (by decide) (by decide) (by decide)]; decide
  have ha11z : s.a11 ⟨0#32, 2#32, a12, a13⟩ = 0x60280480#32 := by
    unfold a11; rw [ha10z, hc, hnot,
      temp2_eq_of_bits 0x80100801#32 2#32 0#32 0x60280480#32 0#32 0x60280480#32 (by decide) (by decide) (by decide)]; decide
  have ha11m : s.a11 ⟨msb, 2#32, a12, a13⟩ = 0xe0280480#32 := by
    unfold a11; rw [ha10m, hc, hnot,
      temp2_eq_of_bits 0x80100801#32 2#32 msb 0x60280480#32 0x80000000#32 0xe0280480#32 (by decide) (by decide) (by decide)]; decide
  exact ⟨ha10m, ha10z, ha11z, ha11m,
    temp2_eq_of_bits 0x60280480#32 0x80100801#32 2#32 0x9c1b01e0#32 0#32 0x9c1b01e0#32 (by decide) (by decide) (by decide),
    temp2_eq_of_bits 0xe0280480#32 0x80100801#32 2#32 0xbc1f03e0#32 0x80000000#32 0x3c1f03e0#32 (by decide) (by decide) (by decide)⟩

private theorem shiftedB4_witness_B (s : ShiftedB4) (hc : s.c = 0xffffffff#32) (a12 a13 : Word) :
    s.a10 ⟨msb, 4096#32, a12, a13⟩ = 0x80400401#32 ∧
    s.a10 ⟨0#32, 4096#32, a12, a13⟩ = 0x80400401#32 ∧
    s.a11 ⟨0#32, 4096#32, a12, a13⟩ = 0x400c0501#32 ∧
    s.a11 ⟨msb, 4096#32, a12, a13⟩ = 0xc00c0501#32 ∧
    temp2 0x400c0501#32 0x80400401#32 4096#32 = 0x481d0821#32 ∧
    temp2 0xc00c0501#32 0x80400401#32 4096#32 = 0xe8190a21#32 := by
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have ha10m : s.a10 ⟨msb, 4096#32, a12, a13⟩ = 0x80400401#32 := by
    unfold a10; rw [hc, hnot,
      temp2_eq_of_bits 4096#32 msb 0#32 0x80400400#32 0#32 0x80400400#32 (by decide) (by decide) (by decide)]; decide
  have ha10z : s.a10 ⟨0#32, 4096#32, a12, a13⟩ = 0x80400401#32 := by
    unfold a10; rw [hc, hnot,
      temp2_eq_of_bits 4096#32 0#32 0#32 0x80400400#32 0#32 0x80400400#32 (by decide) (by decide) (by decide)]; decide
  have ha11z : s.a11 ⟨0#32, 4096#32, a12, a13⟩ = 0x400c0501#32 := by
    unfold a11; rw [ha10z, hc, hnot,
      temp2_eq_of_bits 0x80400401#32 4096#32 0#32 0x400c0501#32 0#32 0x400c0501#32 (by decide) (by decide) (by decide)]; decide
  have ha11m : s.a11 ⟨msb, 4096#32, a12, a13⟩ = 0xc00c0501#32 := by
    unfold a11; rw [ha10m, hc, hnot,
      temp2_eq_of_bits 0x80400401#32 4096#32 msb 0x400c0501#32 0x80000000#32 0xc00c0501#32 (by decide) (by decide) (by decide)]; decide
  exact ⟨ha10m, ha10z, ha11z, ha11m,
    temp2_eq_of_bits 0x400c0501#32 0x80400401#32 4096#32 0x481d0420#32 0x00000401#32 0x481d0821#32 (by decide) (by decide) (by decide),
    temp2_eq_of_bits 0xc00c0501#32 0x80400401#32 4096#32 0x68190620#32 0x80000401#32 0xe8190a21#32 (by decide) (by decide) (by decide)⟩

private theorem r19_a8_a9_contradiction (a12 : Word)
    (hloA : lowEq 6 (bigSigma1 (msb + (a12 - 0x3c1f03e0#32))) (bigSigma1 (0#32 + (a12 - 0x9c1b01e0#32))))
    (hloB : lowEq 6 (bigSigma1 (msb + (a12 - 0xe8190a21#32))) (bigSigma1 (0#32 + (a12 - 0x481d0821#32)))) :
    False := by
  rw [BitVec.zero_add] at hloA hloB
  rw [add_sub_shift_sub a12 0x3c1f03e0#32 0x9c1b01e0#32 0x20040200#32 (by decide)] at hloA
  rw [add_sub_shift_add a12 0xe8190a21#32 0x481d0821#32 0xe003fe00#32 (by decide)] at hloB
  have hrangeA := bigSigma1_shift_low6_zero_imp_u_range_a (a12 - 0x9c1b01e0#32) hloA
  have hrangeB := bigSigma1_shift_low6_zero_imp_u_range_b (a12 - 0x481d0821#32) hloB
  have hsubA : (a12 - 0x9c1b01e0#32).toNat % 2 ^ 27 = (2 ^ 27 + a12.toNat % 2 ^ 27 - 0x041b01e0) % 2 ^ 27 :=
    sub_toNat_mod_pow27 a12 0x9c1b01e0#32
  have hsubB : (a12 - 0x481d0821#32).toNat % 2 ^ 27 = (2 ^ 27 + a12.toNat % 2 ^ 27 - 0x001d0821) % 2 ^ 27 :=
    sub_toNat_mod_pow27 a12 0x481d0821#32
  rw [hsubA] at hrangeA
  rw [hsubB] at hrangeB
  have hlt27 : a12.toNat % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by decide)
  omega

private theorem w12_msb_0_lo6 (s : ShiftedB4) (hc : s.c = 0xffffffff#32) (a12 a13 : Word) :
    lowEq 6 (s.w L0 ⟨msb, 0#32, a12, a13⟩ 12) (s.w L0 ⟨0#32, 0#32, a12, a13⟩ 12) := by
  cases s with | mk coeff initial target c =>
  dsimp only at hc; subst hc
  have hk0 := a9_zero_o1_r18_and_w12_choose_kill coeff initial target 0#32 a12 a13 (by decide)
  have hkm := a9_zero_o1_r18_and_w12_choose_kill coeff initial target msb a12 a13 (by decide)
  rw [hk0.2.2.2, hkm.2.2.2]
  have hS0_lo6 : lowEq 6 (bigSigma0 msb) (bigSigma0 0#32) := by
    have h := bigSigma0_add_msb_lowEq9 0#32; rw [BitVec.zero_add] at h
    exact lowEq_mono (by decide) h
  have hmsb_lo6 : lowEq 6 msb 0#32 := by
    have h := lowEq31_add_msb 0#32; rw [BitVec.zero_add] at h
    exact lowEq_mono (by decide) h
  have hS1_lo6 : lowEq 6
      (bigSigma1 (msb + (a12 - temp2 (bigSigma0 1#32) 1#32 0#32)))
      (bigSigma1 (0#32 + (a12 - temp2 (bigSigma0 1#32) 1#32 0#32))) := by
    rw [BitVec.zero_add, BitVec.add_comm msb]
    exact (bigSigma1_add_msb_lowEq6_flip6 _).1
  exact lowEq_sub' (lowEq_sub' (lowEq_add' (lowEq_add' (lowEq_refl 6 _) hS0_lo6) hmsb_lo6) hS1_lo6)
    (lowEq_refl 6 _)

private theorem r19_couples_a8_a9_aux (s : ShiftedB4) (hc : s.c = 0xffffffff#32) (a13 : Word)
    (he17 : a13 + ((historyOf s.target).x4 - temp2 (historyOf s.target).x5 (historyOf s.target).x6 (historyOf s.target).x7) =
      0xffffffff#32) :
    ∃ a9b : Word,
      mixedDiff2 (fun a8 a9 => s.rightPart 19 ⟨a8, a9, a13, a13⟩) 0#32 msb 0#32 a9b ≠ 0#32 := by
  have hw17_indep_a11 : ∀ a10 a11 : Word,
      impliedWord (s.coeff 17) ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6,
          (historyOf s.target).x7, a13, a13, a11, a10⟩ (historyOf s.target).x3 =
        impliedWord (s.coeff 17) ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6,
          (historyOf s.target).x7, a13, a13, 0#32, a10⟩ (historyOf s.target).x3 := by
    intro a10 a11
    simp only [impliedWord, temp1Base, stateOf, he17, choose_allOnes_l]
    have hm : temp2 a13 a13 a11 = temp2 a13 a13 0#32 := by
      simp only [temp2, majority_same_left_l]
    rw [hm]
  have hred_w12 : ∀ a9b : Word,
      s.a10 ⟨msb, a9b, a13, a13⟩ = s.a10 ⟨0#32, a9b, a13, a13⟩ →
      mixedDiff2 (fun a8 a9 => s.rightPart 19 ⟨a8, a9, a13, a13⟩) 0#32 msb 0#32 a9b =
        -mixedDiff2 (fun a8 a9 => s.w L0 ⟨a8, a9, a13, a13⟩ 12) 0#32 msb 0#32 a9b := by
    intro a9b ha10_eq
    have ha10_0 : s.a10 ⟨msb, 0#32, a13, a13⟩ = s.a10 ⟨0#32, 0#32, a13, a13⟩ := by
      unfold a10
      have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
      rw [hc, hnot, temp2, temp2,
        majority_zero_left_l, majority_zero_left_l, BitVec.and_zero, BitVec.and_zero]
    have hw17_1 : s.w L0 ⟨msb, a9b, a13, a13⟩ 17 = s.w L0 ⟨0#32, a9b, a13, a13⟩ 17 := by
      rw [w17_eq, w17_eq]
      exact (hw17_indep_a11 _ _).trans (by rw [ha10_eq]; exact (hw17_indep_a11 _ _).symm)
    have hw17_0 : s.w L0 ⟨msb, 0#32, a13, a13⟩ 17 = s.w L0 ⟨0#32, 0#32, a13, a13⟩ 17 := by
      rw [w17_eq, w17_eq]
      exact (hw17_indep_a11 _ _).trans (by rw [ha10_0]; exact (hw17_indep_a11 _ _).symm)
    have hw19 : ∀ a8 a9 : Word, s.w L0 ⟨a8, a9, a13, a13⟩ 19 = s.w L0 ⟨0#32, 0#32, a13, a13⟩ 19 := fun _ _ => by
      rw [w19_eq, w19_eq]
    unfold mixedDiff2; dsimp only
    rw [rightPart_19_eq, rightPart_19_eq, rightPart_19_eq, rightPart_19_eq,
      hw19 msb a9b, hw19 msb 0#32, hw19 0#32 a9b, hw17_1, hw17_0]
    exact sub_add_mixedDiff_cancel ..
  have hw12_lo6_of_zero : ∀ a9b : Word,
      s.a10 ⟨msb, a9b, a13, a13⟩ = s.a10 ⟨0#32, a9b, a13, a13⟩ →
      s.a11 ⟨msb, a9b, a13, a13⟩ = s.a11 ⟨0#32, a9b, a13, a13⟩ + msb →
      mixedDiff2 (fun a8 a9 => s.w L0 ⟨a8, a9, a13, a13⟩ 12) 0#32 msb 0#32 a9b = 0#32 →
      lowEq 6
        (bigSigma1 (msb + (a13 - temp2 (s.a11 ⟨msb, a9b, a13, a13⟩) (s.a10 ⟨0#32, a9b, a13, a13⟩) a9b)))
        (bigSigma1 (0#32 + (a13 - temp2 (s.a11 ⟨0#32, a9b, a13, a13⟩) (s.a10 ⟨0#32, a9b, a13, a13⟩) a9b))) := by
    intro a9b ha10_eq ha11_msb hmd0
    have hw_lo6 : lowEq 6 (s.w L0 ⟨msb, a9b, a13, a13⟩ 12) (s.w L0 ⟨0#32, a9b, a13, a13⟩ 12) := by
      have hdiff0 : (s.w L0 ⟨msb, a9b, a13, a13⟩ 12 - s.w L0 ⟨0#32, a9b, a13, a13⟩ 12) =
          (s.w L0 ⟨msb, 0#32, a13, a13⟩ 12 - s.w L0 ⟨0#32, 0#32, a13, a13⟩ 12) :=
        sub_eq_of_mixedDiff_zero _ _ _ _ hmd0
      have h0 : lowEq 6 (s.w L0 ⟨msb, 0#32, a13, a13⟩ 12 - s.w L0 ⟨0#32, 0#32, a13, a13⟩ 12) 0#32 := by
        have h := lowEq_sub' (w12_msb_0_lo6 s hc a13 a13)
          (lowEq_refl 6 (s.w L0 ⟨0#32, 0#32, a13, a13⟩ 12))
        simpa only [BitVec.sub_self] using h
      rw [← hdiff0] at h0
      have h1 := lowEq_add' h0 (lowEq_refl 6 (s.w L0 ⟨0#32, a9b, a13, a13⟩ 12))
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h1
    rw [w12_eq, w12_eq, hc, ha10_eq, ha11_msb] at hw_lo6
    rw [ha11_msb]
    exact w12_lo6_imp_bigSigma1_lo6 (s.coeff 12) a13 a13 (s.a10 ⟨0#32, a9b, a13, a13⟩)
      (s.a11 ⟨0#32, a9b, a13, a13⟩) a9b hw_lo6
  by_cases hA : mixedDiff2 (fun a8 a9 => s.rightPart 19 ⟨a8, a9, a13, a13⟩) 0#32 msb 0#32 2#32 ≠ 0#32
  · exact ⟨2#32, hA⟩
  · refine ⟨4096#32, ?_⟩
    intro hB
    have hA0 : mixedDiff2 (fun a8 a9 => s.rightPart 19 ⟨a8, a9, a13, a13⟩) 0#32 msb 0#32 2#32 = 0#32 :=
      Classical.byContradiction hA
    have ⟨ha10Am, ha10Az, ha11Az, ha11Am, ht0A, ht1A⟩ := shiftedB4_witness_A s hc a13 a13
    have ⟨ha10Bm, ha10Bz, ha11Bz, ha11Bm, ht0B, ht1B⟩ := shiftedB4_witness_B s hc a13 a13
    have ha10A : s.a10 ⟨msb, 2#32, a13, a13⟩ = s.a10 ⟨0#32, 2#32, a13, a13⟩ := by rw [ha10Am, ha10Az]
    have ha11A : s.a11 ⟨msb, 2#32, a13, a13⟩ = s.a11 ⟨0#32, 2#32, a13, a13⟩ + msb := by rw [ha11Am, ha11Az]; decide
    have ha10B : s.a10 ⟨msb, 4096#32, a13, a13⟩ = s.a10 ⟨0#32, 4096#32, a13, a13⟩ := by rw [ha10Bm, ha10Bz]
    have ha11B : s.a11 ⟨msb, 4096#32, a13, a13⟩ = s.a11 ⟨0#32, 4096#32, a13, a13⟩ + msb := by rw [ha11Bm, ha11Bz]; decide
    rw [hred_w12 2#32 ha10A] at hA0
    rw [hred_w12 4096#32 ha10B] at hB
    have hmdA : mixedDiff2 (fun a8 a9 => s.w L0 ⟨a8, a9, a13, a13⟩ 12) 0#32 msb 0#32 2#32 = 0#32 := by
      have := congrArg Neg.neg hA0; rwa [BitVec.neg_neg, BitVec.neg_zero] at this
    have hmdB : mixedDiff2 (fun a8 a9 => s.w L0 ⟨a8, a9, a13, a13⟩ 12) 0#32 msb 0#32 4096#32 = 0#32 := by
      have := congrArg Neg.neg hB; rwa [BitVec.neg_neg, BitVec.neg_zero] at this
    have hloA := hw12_lo6_of_zero 2#32 ha10A ha11A hmdA
    have hloB := hw12_lo6_of_zero 4096#32 ha10B ha11B hmdB
    rw [ha11Am, ha11Az, ha10Az, ht1A, ht0A] at hloA
    rw [ha11Bm, ha11Bz, ha10Bz, ht1B, ht0B] at hloB
    exact r19_a8_a9_contradiction a13 hloA hloB

/-- **Spanning Tree Edge 2 (`(a8, a9)` in `R19`, All `2^256` IVs & Targets)**:
At `c = 0xffffffff`, `a13 = 0xffffffff - (t4 - temp2 t5 t6 t7)` (`e17 = 0xffffffff`), `a12 = a13`,
`W[17]` cancels identically for BOTH `a9 = 2#32` and `a9 = 1#32 <<< 12`, and the two `low6 = 0`
intervals for `a12 mod 2^27` are disjoint by `> 2^{25}`, forcing `mixedDiff2(R19, a8, a9) ≠ 0`! -/
theorem r19_couples_a8_a9 (coeff : Nat → Word) (initial target : State) :
    let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
    ∃ a9b a12 a13 : Word,
      mixedDiff2 (fun a8 a9 => s.rightPart 19 ⟨a8, a9, a12, a13⟩) 0#32 msb 0#32 a9b ≠ 0#32 := by
  let ht := historyOf target
  let a13 : Word := 0xffffffff#32 - (ht.x4 - temp2 ht.x5 ht.x6 ht.x7)
  have he17 : a13 + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = 0xffffffff#32 :=
    BitVec.sub_add_cancel 0xffffffff#32 _
  rcases r19_couples_a8_a9_aux ⟨coeff, initial, target, 0xffffffff#32⟩ rfl a13 he17 with ⟨a9b, hne⟩
  exact ⟨a9b, a13, a13, hne⟩

private theorem impliedWord_x5_msb_flip_l (k x0 x1 x2 x3 x4 x6 x7 nxt : Word) :
    let e := x4 + (x0 - temp2 x1 x2 x3)
    let flip := (x4.getLsbD 31 != x6.getLsbD 31) ^^
      (if e.getLsbD 31 then true else (x3.getLsbD 31 != x4.getLsbD 31))
    impliedWord k ⟨x0, x1, x2, x3, x4, msb, x6, x7⟩ nxt =
      if flip then impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ nxt ^^^ msb
      else impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ nxt := by
  dsimp only
  let e := x4 + (x0 - temp2 x1 x2 x3)
  have hf_eq : msb + (x1 - temp2 x2 x3 x4) = (0#32 + (x1 - temp2 x2 x3 x4)) ^^^ msb := by
    rw [BitVec.zero_add, BitVec.add_comm, add_msb_eq_xor_msb]
  have hm34 : majority x3 x4 msb =
      if (x3.getLsbD 31 != x4.getLsbD 31) then majority x3 x4 0#32 ^^^ msb else majority x3 x4 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31
      have hm1 : msb.getLsbD 31 = true := by decide
      cases h3 : x3.getLsbD 31 <;> cases h4 : x4.getLsbD 31
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h3, h4]; rfl
      · simp only [Bool.false_bne, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h3, h4]; rfl
      · simp only [Bool.true_bne, Bool.not_false, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h3, h4]; rfl
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h3, h4]; rfl
    · have hm0 : msb.getLsbD i = false := by
        have hf : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        exact fin32_lt hf hi (by omega)
      cases (x3.getLsbD 31 != x4.getLsbD 31) <;>
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
          hm0, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.xor_false]
  have hm46 : majority x4 msb x6 =
      if (x4.getLsbD 31 != x6.getLsbD 31) then majority x4 0#32 x6 ^^^ msb else majority x4 0#32 x6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31
      have hm1 : msb.getLsbD 31 = true := by decide
      cases h4 : x4.getLsbD 31 <;> cases h6 : x6.getLsbD 31
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h4, h6]; rfl
      · simp only [Bool.false_bne, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h4, h6]; rfl
      · simp only [Bool.true_bne, Bool.not_false, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h4, h6]; rfl
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, majority, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1, h4, h6]; rfl
    · have hm0 : msb.getLsbD i = false := by
        have hf : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        exact fin32_lt hf hi (by omega)
      cases (x4.getLsbD 31 != x6.getLsbD 31) <;>
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
          hm0, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.xor_false]
  have hch_eq : choose e (msb + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 msb)) =
      if (if e.getLsbD 31 then true else (x3.getLsbD 31 != x4.getLsbD 31)) then
        choose e (0#32 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 0#32)) ^^^ msb
      else choose e (0#32 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 0#32)) := by
    have hg_eq : x6 + (x2 - temp2 x3 x4 msb) =
        if (x3.getLsbD 31 != x4.getLsbD 31) then
          (x6 + (x2 - temp2 x3 x4 0#32)) ^^^ msb
        else (x6 + (x2 - temp2 x3 x4 0#32)) := by
      unfold temp2; rw [hm34]
      cases (x3.getLsbD 31 != x4.getLsbD 31)
      · rfl
      · simp only [↓reduceIte, ← add_msb_eq_xor_msb]
        have : ∀ a b c d : Word, a + (b - (c + (d + msb))) = (a + (b - (c + d))) + msb := fun a b c d => by
          have hnm : -msb = msb := by decide
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hnm]; ac_rfl
        exact this ..
    rw [hf_eq, hg_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31
      have hm1 : msb.getLsbD 31 = true := by decide
      cases he31 : e.getLsbD 31 <;> cases h34 : (x3.getLsbD 31 != x4.getLsbD 31) <;>
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
          decide_true, Bool.true_and, hm1, he31, Bool.false_eq_true, ↓reduceIte,
          Bool.not_true, Bool.not_false, Bool.false_and, Bool.xor_false, Bool.false_xor]
    · have hm0 : msb.getLsbD i = false := by
        have hf : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        exact fin32_lt hf hi (by omega)
      cases he31 : e.getLsbD 31 <;> cases h34 : (x3.getLsbD 31 != x4.getLsbD 31) <;>
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
          decide_true, Bool.true_and, hm0, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
  have hh_eq : x7 + (x3 - temp2 x4 msb x6) =
      if (x4.getLsbD 31 != x6.getLsbD 31) then (x7 + (x3 - temp2 x4 0#32 x6)) + msb
      else (x7 + (x3 - temp2 x4 0#32 x6)) := by
    unfold temp2; rw [hm46]
    cases (x4.getLsbD 31 != x6.getLsbD 31)
    · rfl
    · simp only [↓reduceIte, ← add_msb_eq_xor_msb]
      have hnm : -msb = msb := by decide
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hnm]; ac_rfl
  simp only [impliedWord, temp1Base, stateOf]
  change nxt - temp2 x0 x1 x2 -
      ((x7 + (x3 - temp2 x4 msb x6)) +
        (bigSigma1 e + choose e (msb + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 msb)) + k)) = _
  rw [hh_eq, hch_eq]
  have hmm : msb + msb = 0#32 := by decide
  have hnm : -msb = msb := by decide
  have h1m : ∀ T H S C : Word, T - (H + (S + (C + msb) + k)) = (T - (H + (S + C + k))) + msb := fun T H S C => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hnm]; ac_rfl
  have h2m : ∀ T H S C : Word, T - ((H + msb) + (S + C + k)) = (T - (H + (S + C + k))) + msb := fun T H S C => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hnm]; ac_rfl
  have h3m : ∀ T H S C : Word, T - ((H + msb) + (S + (C + msb) + k)) = T - (H + (S + C + k)) := fun T H S C => by
    rw [h1m, h2m, BitVec.add_assoc, hmm, BitVec.add_zero]
  cases (x4.getLsbD 31 != x6.getLsbD 31) <;>
    cases (if e.getLsbD 31 then true else (x3.getLsbD 31 != x4.getLsbD 31))
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, ← add_msb_eq_xor_msb]
    exact h1m ..
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, ← add_msb_eq_xor_msb]
    exact h2m ..
  · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true, ← add_msb_eq_xor_msb]
    exact h3m ..

private theorem smallSigma1_xor_msb_ne_l (x : Word) : smallSigma1 (x ^^^ msb) ≠ smallSigma1 x := by
  intro h
  have h1 := congrArg smallSigma1Inv h
  rw [inv_smallSigma1, inv_smallSigma1] at h1
  have hm := congrArg (fun z : Word => z ^^^ x) h1
  have hcancel : (x ^^^ msb) ^^^ x = msb := by
    calc (x ^^^ msb) ^^^ x = (x ^^^ x) ^^^ msb := by ac_rfl
      _ = msb := by rw [BitVec.xor_self, BitVec.zero_xor]
  rw [hcancel, BitVec.xor_self] at hm
  exact absurd hm (by decide)

private theorem smallSigma1_add_pow2_ne_l (x : Word) (m : Nat) (hm : m < 32) :
    smallSigma1 (x + ((1#32 : Word) <<< m)) ≠ smallSigma1 x := by
  intro h
  have h1 := congrArg smallSigma1Inv h
  rw [inv_smallSigma1, inv_smallSigma1] at h1
  have h0 : ((1#32 : Word) <<< m) = 0#32 := by
    have := congrArg (fun z : Word => z - x) h1
    simpa only [BitVec.add_comm x _, BitVec.add_sub_cancel, BitVec.sub_self] using this
  have hb := congrArg (fun z : Word => z.getLsbD m) h0
  rw [getLsbD_one_shl m m hm, BitVec.getLsbD_zero] at hb; simp at hb

private theorem maj_bit_shift_l (a b : Word) (m : Nat) (hm : m < 32) :
    majority a b ((1#32 : Word) <<< m) =
      if (a.getLsbD m != b.getLsbD m) then majority a b 0#32 + ((1#32 : Word) <<< m)
      else majority a b 0#32 := by
  have h0m : (majority a b 0#32).getLsbD m = (a.getLsbD m && b.getLsbD m) := by
    simp [majority]
  cases ha : a.getLsbD m <;> cases hb : b.getLsbD m
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl m i hi, BitVec.getLsbD_zero]
    by_cases him : i = m
    · subst him; simp [ha, hb]
    · simp [him]
  · simp only [Bool.false_bne, ↓reduceIte]
    have hxor : majority a b ((1#32 : Word) <<< m) = majority a b 0#32 ^^^ ((1#32 : Word) <<< m) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl m i hi, BitVec.getLsbD_zero]
      by_cases him : i = m
      · subst him; simp [ha, hb]
      · simp [him]
    rw [hxor, add_bit_flip_eq_xor _ m hm, h0m, ha, hb]; rfl
  · simp only [Bool.true_bne, Bool.not_false, ↓reduceIte]
    have hxor : majority a b ((1#32 : Word) <<< m) = majority a b 0#32 ^^^ ((1#32 : Word) <<< m) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl m i hi, BitVec.getLsbD_zero]
      by_cases him : i = m
      · subst him; simp [ha, hb]
      · simp [him]
    rw [hxor, add_bit_flip_eq_xor _ m hm, h0m, ha, hb]; rfl
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_one_shl m i hi, BitVec.getLsbD_zero]
    by_cases him : i = m
    · subst him; simp [ha, hb]
    · simp [him]

private theorem maj_mid_bit_shift_l (a c : Word) (m : Nat) (hm : m < 32) :
    majority a ((1#32 : Word) <<< m) c =
      if (a.getLsbD m != c.getLsbD m) then majority a 0#32 c + ((1#32 : Word) <<< m)
      else majority a 0#32 c := by
  have hcomm : ∀ x y z : Word, majority x y z = majority x z y := fun x y z => by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  rw [hcomm a ((1#32 : Word) <<< m) c, hcomm a 0#32 c]
  exact maj_bit_shift_l a c m hm

private theorem impliedWord_x5_bit_eAllOnes_l (k x0 x1 x2 x3 x4 x6 x7 nxt : Word)
    (m : Nat) (hm : m < 32) (he : x4 + (x0 - temp2 x1 x2 x3) = 0xffffffff#32) :
    impliedWord k ⟨x0, x1, x2, x3, x4, (1#32 : Word) <<< m, x6, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ nxt -
        (if (x4.getLsbD m != x6.getLsbD m) then 0#32 else ((1#32 : Word) <<< m)) := by
  simp only [impliedWord, temp1Base, stateOf, he, choose_allOnes_l]
  unfold temp2
  rw [maj_mid_bit_shift_l x4 x6 m hm]
  cases (x4.getLsbD m != x6.getLsbD m)
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  · simp only [↓reduceIte, BitVec.zero_add, BitVec.sub_zero]
    have hcan : ∀ T H0 B0 M0 B F d : Word,
        T - ((H0 + (B0 - (M0 + d))) + (B + (d + F) + k)) = T - ((H0 + (B0 - M0)) + (B + F + k)) := by
      intro T H0 B0 M0 B F d
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc T + (-H0 + (-B0 + (M0 + d)) + (-B + (-d + -F) + -k))
          = (d + -d) + (T + (-H0 + (-B0 + M0) + (-B + -F + -k))) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [← BitVec.add_assoc (bigSigma0 x4)]
    exact hcan (nxt - (bigSigma0 x0 + majority x0 x1 x2)) x7 x3 (bigSigma0 x4 + majority x4 0#32 x6)
      (bigSigma1 0xffffffff#32) (x1 - (bigSigma0 x2 + majority x2 x3 x4)) ((1#32 : Word) <<< m)

private theorem impliedWord_x5_bit_e0_l (k x0 x1 x2 x3 x4 x6 x7 nxt : Word)
    (m : Nat) (hm : m < 32) (he : x4 + (x0 - temp2 x1 x2 x3) = 0#32) :
    impliedWord k ⟨x0, x1, x2, x3, x4, (1#32 : Word) <<< m, x6, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ nxt +
        (if (x4.getLsbD m != x6.getLsbD m) then ((1#32 : Word) <<< m) else 0#32) +
        (if (x3.getLsbD m != x4.getLsbD m) then ((1#32 : Word) <<< m) else 0#32) := by
  simp only [impliedWord, temp1Base, stateOf, he, choose_zero_l]
  unfold temp2
  rw [maj_mid_bit_shift_l x4 x6 m hm, maj_bit_shift_l x3 x4 m hm]
  cases (x4.getLsbD m != x6.getLsbD m) <;> cases (x3.getLsbD m != x4.getLsbD m) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.neg_neg] <;> ac_rfl

private theorem impliedWord_x5_bit_ePow2_l (k x0 x1 x2 x3 x4 x6 x7 nxt : Word)
    (m : Nat) (hm : m < 2) (he : x4 + (x0 - temp2 x1 x2 x3) = ((1#32 : Word) <<< m))
    (hx3m : x3.getLsbD m = false) (hx4m : x4.getLsbD m = true) (hx6m : x6.getLsbD m = false)
    (hg0m : (x6 + (x2 - temp2 x3 x4 0#32)).getLsbD m = false) :
    impliedWord k ⟨x0, x1, x2, x3, x4, (1#32 : Word) <<< m, x6, x7⟩ nxt =
      impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ nxt +
        (if (0#32 + (x1 - temp2 x2 x3 x4)).getLsbD m
          then ((1#32 : Word) <<< (m + 2)) else ((1#32 : Word) <<< (m + 1))) := by
  have hm32 : m < 32 := by omega
  let f0 := 0#32 + (x1 - temp2 x2 x3 x4)
  let g0 := x6 + (x2 - temp2 x3 x4 0#32)
  have hf1 : ((1#32 : Word) <<< m) + (x1 - temp2 x2 x3 x4) = f0 + ((1#32 : Word) <<< m) := by
    simp only [f0, BitVec.zero_add]; ac_rfl
  have hg1 : x6 + (x2 - temp2 x3 x4 ((1#32 : Word) <<< m)) = g0 - ((1#32 : Word) <<< m) := by
    simp only [g0, temp2, maj_bit_shift_l x3 x4 m hm32, hx3m, hx4m, Bool.false_bne, ↓reduceIte,
      BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hh1 : x7 + (x3 - temp2 x4 ((1#32 : Word) <<< m) x6) =
      (x7 + (x3 - temp2 x4 0#32 x6)) - ((1#32 : Word) <<< m) := by
    simp only [temp2, maj_mid_bit_shift_l x4 x6 m hm32, hx4m, hx6m, Bool.true_bne, Bool.not_false,
      ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  -- Compare `choose (1<<<m) (f0 + (1<<<m)) (g0 - (1<<<m))` vs `choose (1<<<m) f0 g0`:
  -- On bits `≠ m`, `choose` picks `g`, and since `g0[m] = false`, `g0 - (1<<<m)` borrows out of bit `m`
  -- so `g0 - (1<<<m)` differs from `g0` on bits `≠ m` by `-2*(1<<<m)`!
  -- Specifically: `(g0 - (1<<<m)) = (g0 ^^^ (1<<<m)) - 2*(1<<<m)`!
  have hg_borrow : ∀ i : Nat, i < 32 → i ≠ m →
      (g0 - ((1#32 : Word) <<< m)).getLsbD i = (g0 - ((1#32 : Word) <<< (m + 1))).getLsbD i := by
    intro i hi hne
    have hge_eq : g0 - ((1#32 : Word) <<< m) = (g0 - ((1#32 : Word) <<< (m + 1))) ^^^ ((1#32 : Word) <<< m) := by
      have h2m : ((1#32 : Word) <<< (m + 1)) = ((1#32 : Word) <<< m) + ((1#32 : Word) <<< m) := by
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl <;> decide
      have hg_m : (g0 - ((1#32 : Word) <<< (m + 1))).getLsbD m = false := by
        have hlo : lowEq (m + 1) ((1#32 : Word) <<< (m + 1)) 0#32 := by
          intro j hj; rw [getLsbD_one_shl (m + 1) j (by omega), BitVec.getLsbD_zero]
          simp [show j ≠ m + 1 by omega]
        have hsub := lowEq_sub' (lowEq_refl (m + 1) g0) hlo
        rw [BitVec.sub_zero] at hsub
        exact (hsub m (by omega)).trans hg0m
      rw [add_bit_flip_eq_xor _ m hm32, hg_m]; simp only [Bool.false_eq_true, ↓reduceIte, h2m]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc g0 + -((1#32 : Word) <<< m) = (((1#32 : Word) <<< m) + -((1#32 : Word) <<< m)) +
              (g0 + -((1#32 : Word) <<< m)) := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [hge_eq, BitVec.getLsbD_xor, getLsbD_one_shl m i hi, decide_eq_false hne, Bool.xor_false]
  have hch_eq : choose ((1#32 : Word) <<< m) (f0 + ((1#32 : Word) <<< m)) (g0 - ((1#32 : Word) <<< m)) =
      choose ((1#32 : Word) <<< m) f0 g0 - ((1#32 : Word) <<< (m + 1)) +
        (if f0.getLsbD m then -((1#32 : Word) <<< m) else ((1#32 : Word) <<< m)) := by
    have hch_sub : choose ((1#32 : Word) <<< m) (f0 + ((1#32 : Word) <<< m)) (g0 - ((1#32 : Word) <<< m)) =
        (choose ((1#32 : Word) <<< m) f0 g0 - ((1#32 : Word) <<< (m + 1))) ^^^ ((1#32 : Word) <<< m) := by
      have hlo_sub : lowEq (m + 1) (choose ((1#32 : Word) <<< m) f0 g0 - ((1#32 : Word) <<< (m + 1)))
          (choose ((1#32 : Word) <<< m) f0 g0) := by
        have hlo : lowEq (m + 1) ((1#32 : Word) <<< (m + 1)) 0#32 := by
          intro j hj; rw [getLsbD_one_shl (m + 1) j (by omega), BitVec.getLsbD_zero]
          simp [show j ≠ m + 1 by omega]
        simpa only [BitVec.sub_zero] using lowEq_sub' (lowEq_refl (m + 1) _) hlo
      have hch_m : (choose ((1#32 : Word) <<< m) f0 g0).getLsbD m = f0.getLsbD m := by
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hm32,
          decide_true, Bool.true_and, getLsbD_one_shl m m hm32, Bool.true_and, Bool.not_true,
          Bool.false_and, Bool.xor_false]
      have hf1_m : (f0 + ((1#32 : Word) <<< m)).getLsbD m = !f0.getLsbD m := by
        have hlo : lowEq m ((1#32 : Word) <<< m) 0#32 := by
          intro j hj; rw [getLsbD_one_shl m j (by omega), BitVec.getLsbD_zero]
          simp [show j ≠ m by omega]
        have hflip : ((1#32 : Word) <<< m).getLsbD m = !(0#32 : Word).getLsbD m := by
          rw [getLsbD_one_shl m m hm32, BitVec.getLsbD_zero]; simp
        have h := (add_lowEq_flip_bit hm32 hlo hflip (lowEq_refl (m + 1) f0)).2
        simpa only [BitVec.add_comm _ f0, BitVec.add_zero] using h
      -- Also `choose (1<<<m) f0 g0` agrees with `g0` on all bits `≠ m`, and shifting by `-(1<<<(m+1))`
      -- has identical carries above `m+1` because bits `0..m` of `1<<<(m+1)` are `0`!
      have hsub_ge : ∀ i : Nat, i < 32 → m < i →
          (choose ((1#32 : Word) <<< m) f0 g0 - ((1#32 : Word) <<< (m + 1))).getLsbD i =
            (g0 - ((1#32 : Word) <<< (m + 1))).getLsbD i := by
        intro i hi hmi
        have hge_agree : ∀ j : Nat, m + 1 ≤ j → j < 32 →
            (choose ((1#32 : Word) <<< m) f0 g0).getLsbD j = g0.getLsbD j := by
          intro j hj1 hj2
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hj2,
            decide_true, Bool.true_and, getLsbD_one_shl m j hj2, show j ≠ m by omega,
            decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
        have hneg_lo : ∀ j : Nat, j < m + 1 → (-((1#32 : Word) <<< (m + 1))).getLsbD j = false := by
          intro j hj
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl
          · have : j = 0 := by omega
            subst this; decide
          · have : j = 0 ∨ j = 1 := by omega
            rcases this with rfl | rfl <;> decide
        have hcarry_lo : ∀ (w : Word) (n : Nat), n ≤ m + 1 →
            BitVec.carry n w (-((1#32 : Word) <<< (m + 1))) false = false := by
          intro w n hn
          induction n with
          | zero => simp only [BitVec.carry_zero]
          | succ k ih =>
            rw [BitVec.carry_succ, ih (by omega), hneg_lo k (by omega)]
            cases w.getLsbD k <;> rfl
        have hcarry_eq : ∀ n : Nat, n ≤ 32 →
            BitVec.carry n (choose ((1#32 : Word) <<< m) f0 g0) (-((1#32 : Word) <<< (m + 1))) false =
              BitVec.carry n g0 (-((1#32 : Word) <<< (m + 1))) false := by
          intro n hn
          induction n with
          | zero => simp only [BitVec.carry_zero]
          | succ k ih =>
            by_cases hkm : k < m + 1
            · rw [hcarry_lo _ (k + 1) (by omega), hcarry_lo _ (k + 1) (by omega)]
            · rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), hge_agree k (by omega) (by omega)]
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.getLsbD_add hi, BitVec.getLsbD_add hi,
          hge_agree i (by omega) hi, hcarry_eq i (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases him : i = m
      · rw [him, BitVec.getLsbD_xor, getLsbD_one_shl m m hm32, decide_eq_true rfl, Bool.xor_true,
          hlo_sub m (by omega), hch_m]
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hm32,
          decide_true, Bool.true_and, getLsbD_one_shl m m hm32, Bool.true_and, Bool.not_true,
          Bool.false_and, Bool.xor_false, hf1_m]
      · rw [BitVec.getLsbD_xor, getLsbD_one_shl m i hi, decide_eq_false him, Bool.xor_false]
        by_cases hlt : i < m
        · have hlo_g : lowEq (m + 1) (g0 - ((1#32 : Word) <<< (m + 1))) g0 := by
            have hlo : lowEq (m + 1) ((1#32 : Word) <<< (m + 1)) 0#32 := by
              intro j hj; rw [getLsbD_one_shl (m + 1) j (by omega), BitVec.getLsbD_zero]
              simp [show j ≠ m + 1 by omega]
            simpa only [BitVec.sub_zero] using lowEq_sub' (lowEq_refl (m + 1) g0) hlo
          rw [hlo_sub i (by omega)]
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
            decide_true, Bool.true_and, getLsbD_one_shl m i hi, decide_eq_false him,
            Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
          rw [hg_borrow i hi him, hlo_g i (by omega)]
        · rw [hsub_ge i hi (by omega)]
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
            decide_true, Bool.true_and, getLsbD_one_shl m i hi, decide_eq_false him,
            Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
          exact hg_borrow i hi him
    have hch_sub_m : (choose ((1#32 : Word) <<< m) f0 g0 - ((1#32 : Word) <<< (m + 1))).getLsbD m = f0.getLsbD m := by
      have hlo : lowEq (m + 1) ((1#32 : Word) <<< (m + 1)) 0#32 := by
        intro j hj; rw [getLsbD_one_shl (m + 1) j (by omega), BitVec.getLsbD_zero]
        simp [show j ≠ m + 1 by omega]
      have h1 := lowEq_sub' (lowEq_refl (m + 1) (choose ((1#32 : Word) <<< m) f0 g0)) hlo m (by omega)
      rw [BitVec.sub_zero] at h1
      rw [h1]
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hm32,
        decide_true, Bool.true_and, getLsbD_one_shl m m hm32, Bool.true_and, Bool.not_true,
        Bool.false_and, Bool.xor_false]
    rw [hch_sub, add_bit_flip_eq_xor _ m hm32, hch_sub_m]
  simp only [impliedWord, temp1Base, stateOf, he]
  change nxt - temp2 x0 x1 x2 -
      ((x7 + (x3 - temp2 x4 ((1#32 : Word) <<< m) x6)) +
        (bigSigma1 ((1#32 : Word) <<< m) +
          choose ((1#32 : Word) <<< m) (((1#32 : Word) <<< m) + (x1 - temp2 x2 x3 x4))
            (x6 + (x2 - temp2 x3 x4 ((1#32 : Word) <<< m))) + k)) = _
  rw [hh1, hf1, hg1, hch_eq]
  have h2m : ((1#32 : Word) <<< (m + 1)) = ((1#32 : Word) <<< m) + ((1#32 : Word) <<< m) := by
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h4m : ((1#32 : Word) <<< (m + 2)) = ((1#32 : Word) <<< (m + 1)) + ((1#32 : Word) <<< (m + 1)) := by
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h_f : ∀ T H B C d d2 : Word,
      T - ((H - d) + (B + (C - d2 + d) + k)) = (T - (H + (B + C + k))) + d2 := fun T H B C d d2 => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc T + (-H + d + (-B + (-C + d2 + -d) + -k))
        = (d + -d) + (T + (-H + (-B + -C + -k)) + d2) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have h_t : ∀ T H B C d d2 : Word,
      T - ((H - d) + (B + (C - d2 + -d) + k)) = (T - (H + (B + C + k))) + (d2 + (d + d)) := fun T H B C d d2 => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  cases f0.getLsbD m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h_f (nxt - temp2 x0 x1 x2) (x7 + (x3 - temp2 x4 0#32 x6)) (bigSigma1 ((1#32 : Word) <<< m))
      (choose ((1#32 : Word) <<< m) f0 g0) ((1#32 : Word) <<< m) ((1#32 : Word) <<< (m + 1))
  · simp only [↓reduceIte, h4m, h2m]
    exact h_t (nxt - temp2 x0 x1 x2) (x7 + (x3 - temp2 x4 0#32 x6)) (bigSigma1 ((1#32 : Word) <<< m))
      (choose ((1#32 : Word) <<< m) f0 g0) ((1#32 : Word) <<< m) (((1#32 : Word) <<< m) + ((1#32 : Word) <<< m))

/-- **Spanning Tree Edge 3 (`(a12, a13)` in `R19`, All `2^256` IVs & Targets)**:
At `c = 0xffffffff, a9 = 0` (`a8 ∈ {0, 1#32}`), `W[19]` is linear `-a12` and `W[12]` is linear `+a13`,
so `mixedDiff2(R19, a12, a13) = -mixedDiff2(s1(W[17]), a12, a13) ≠ 0` across ALL `2^256` targets! -/
theorem r19_couples_a12_a13 (coeff : Nat → Word) (initial target : State) :
    let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
    ∃ a8 a12a a12b a13a a13b : Word,
      mixedDiff2 (fun a12 a13 => s.rightPart 19 ⟨a8, 0#32, a12, a13⟩) a12a a12b a13a a13b ≠ 0#32 := by
  dsimp only
  let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
  let ht := historyOf target
  have ha10 : ∀ a8 a12 a13 : Word, s.a10 ⟨a8, 0#32, a12, a13⟩ = 1#32 := fun a8 a12 a13 => by
    change temp2 0#32 a8 (~~~0xffffffff#32) - 0xffffffff#32 = 1#32
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    have hS0 : bigSigma0 0#32 = 0#32 := by decide
    rw [hnot, temp2, hS0, majority_zero_left_l, BitVec.and_zero]; decide
  have ha11_0 : ∀ a12 a13 : Word, s.a11 ⟨0#32, 0#32, a12, a13⟩ = bigSigma0 1#32 := fun a12 a13 =>
    (a9_zero_o1_r18_and_w12_choose_kill coeff initial target 0#32 a12 a13 (by decide)).2.1
  have ha11_1 : ∀ a12 a13 : Word, s.a11 ⟨1#32, 0#32, a12, a13⟩ = bigSigma0 1#32 + 1#32 := fun a12 a13 => by
    change temp2 (s.a10 ⟨1#32, 0#32, a12, a13⟩) 0#32 1#32 - ~~~0xffffffff#32 = bigSigma0 1#32 + 1#32
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    have hm : majority 1#32 0#32 1#32 = 1#32 := majority_eq_of_bits 1#32 0#32 1#32 1#32 (by decide)
    rw [ha10, temp2, hm, hnot, BitVec.sub_zero]
  have hmix : ∀ a8 a12a a12b a13a a13b : Word,
      (∀ x y, s.a11 ⟨a8, 0#32, x, y⟩ = s.a11 ⟨a8, 0#32, 0#32, 0#32⟩) →
      mixedDiff2 (fun a12 a13 => s.rightPart 19 ⟨a8, 0#32, a12, a13⟩) a12a a12b a13a a13b =
        -mixedDiff2 (fun a12 a13 => smallSigma1 (s.w L0 ⟨a8, 0#32, a12, a13⟩ 17)) a12a a12b a13a a13b := by
    intro a8 a12a a12b a13a a13b ha11c
    have hfun : (fun a12 a13 => s.rightPart 19 ⟨a8, 0#32, a12, a13⟩) =
        fun a12 a13 =>
          ((s.w L0 ⟨a8, 0#32, 0#32, a13⟩ 19 - a13) +
            (-a12 - s.w L0 ⟨a8, 0#32, a12, 0#32⟩ 12)) -
          smallSigma1 (s.w L0 ⟨a8, 0#32, a12, a13⟩ 17) := by
      funext a12 a13
      have hw19 : s.w L0 ⟨a8, 0#32, a12, a13⟩ 19 = s.w L0 ⟨a8, 0#32, 0#32, a13⟩ 19 - a12 := by
        rw [w19_eq, w19_eq]
        exact impliedWord_oldest_l (coeff 19) ⟨ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a13, 0#32⟩ ht.x1 a12
      have hw12 : s.w L0 ⟨a8, 0#32, a12, a13⟩ 12 = a13 + s.w L0 ⟨a8, 0#32, a12, 0#32⟩ 12 := by
        rw [w12_eq, w12_eq, ha10, ha10, ha11c a12 a13, ha11c a12 0#32]
        exact impliedWord_next_add_l (coeff 12) _ a13
      rw [rightPart_19_eq, hw19, hw12]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hfun, mixedDiff2_sub_l, mixedDiff2_add_l, mixedDiff2_right_only_l, mixedDiff2_left_only_l,
      BitVec.add_zero, BitVec.zero_sub]
  have ha11c0 : ∀ x y, s.a11 ⟨0#32, 0#32, x, y⟩ = s.a11 ⟨0#32, 0#32, 0#32, 0#32⟩ := fun x y => by
    rw [ha11_0, ha11_0]
  have ha11c1 : ∀ x y, s.a11 ⟨1#32, 0#32, x, y⟩ = s.a11 ⟨1#32, 0#32, 0#32, 0#32⟩ := fun x y => by
    rw [ha11_1, ha11_1]
  let z : Word := temp2 ht.x5 ht.x6 ht.x7 - ht.x4
  have he_add : ∀ d : Word, (z + d) + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = d := by
    intro d; simp only [z, BitVec.sub_eq_add_neg]
    calc temp2 ht.x5 ht.x6 ht.x7 + -ht.x4 + d + (ht.x4 + -temp2 ht.x5 ht.x6 ht.x7)
        = (temp2 ht.x5 ht.x6 ht.x7 + -temp2 ht.x5 ht.x6 ht.x7) + (-ht.x4 + ht.x4) + d := by ac_rfl
      _ = d := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  let flipB (a13 : Word) : Bool :=
    let e := a13 + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7)
    (a13.getLsbD 31 != (bigSigma0 1#32).getLsbD 31) ^^
      (if e.getLsbD 31 then true else (ht.x7.getLsbD 31 != a13.getLsbD 31))
  have hS01_31 : (bigSigma0 1#32).getLsbD 31 = false := by rw [bigSigma0_one_val]; decide
  have hfinish_msb : ∀ a13a a13b : Word, flipB a13b ≠ flipB a13a →
      mixedDiff2 (fun a12 a13 => s.rightPart 19 ⟨0#32, 0#32, a12, a13⟩) 0#32 msb a13a a13b ≠ 0#32 := by
    intro a13a a13b hne
    rw [hmix 0#32 0#32 msb a13a a13b ha11c0]
    apply neg_ne_zero_of_ne
    have hw17 : ∀ a13 : Word, s.w L0 ⟨0#32, 0#32, msb, a13⟩ 17 =
        if flipB a13 then s.w L0 ⟨0#32, 0#32, 0#32, a13⟩ 17 ^^^ msb
        else s.w L0 ⟨0#32, 0#32, 0#32, a13⟩ 17 := by
      intro a13
      rw [w17_eq, w17_eq, ha10, ha10, ha11_0, ha11_0]
      exact impliedWord_x5_msb_flip_l (coeff 17) ht.x4 ht.x5 ht.x6 ht.x7 a13 (bigSigma0 1#32) 1#32 ht.x3
    unfold mixedDiff2; dsimp only
    rw [hw17 a13b, hw17 a13a]
    cases hfb : flipB a13b <;> cases hfa : flipB a13a
    · exact absurd (hfb.trans hfa.symm) hne
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h0
      have h1 : smallSigma1 (s.w L0 ⟨0#32, 0#32, 0#32, a13a⟩ 17 ^^^ msb) =
          smallSigma1 (s.w L0 ⟨0#32, 0#32, 0#32, a13a⟩ 17) := by
        apply (sub_eq_zero_iff _ _).mp
        have hre : ∀ A B C : Word, A - B - A + C = 0#32 → B - C = 0#32 := fun A B C h => by
          have : -(B - C) = A - B - A + C := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            calc -B + C = (A + -A) + (-B + C) := by rw [BitVec.add_right_neg, BitVec.zero_add]
              _ = _ := by ac_rfl
          have hneg : -(B - C) = 0#32 := this.trans h
          have := congrArg Neg.neg hneg; rwa [BitVec.neg_neg, BitVec.neg_zero] at this
        exact hre _ _ _ h0
      exact smallSigma1_xor_msb_ne_l _ h1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h0
      have h1 : smallSigma1 (s.w L0 ⟨0#32, 0#32, 0#32, a13b⟩ 17 ^^^ msb) =
          smallSigma1 (s.w L0 ⟨0#32, 0#32, 0#32, a13b⟩ 17) := by
        apply (sub_eq_zero_iff _ _).mp
        have hre : ∀ A B C : Word, A - C - B + C = 0#32 → A - B = 0#32 := fun A B C h => by
          rw [← h]; simp only [BitVec.sub_eq_add_neg]
          calc A + -B = (-C + C) + (A + -B) := by rw [BitVec.add_left_neg, BitVec.zero_add]
            _ = _ := by ac_rfl
        exact hre _ _ _ h0
      exact smallSigma1_xor_msb_ne_l _ h1
    · exact absurd (hfb.trans hfa.symm) hne
  by_cases hz31 : z.getLsbD 31 ≠ ht.x7.getLsbD 31
  · refine ⟨0#32, 0#32, msb, z, z + msb, hfinish_msb z (z + msb) ?_⟩
    simp only [flipB, hS01_31]
    rw [show z + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = 0#32 by simpa only [BitVec.add_zero] using he_add 0#32,
      he_add msb, add_msb_eq_xor_msb, BitVec.getLsbD_xor]
    have h0 : (0#32 : Word).getLsbD 31 = false := by decide
    have h1 : msb.getLsbD 31 = true := by decide
    rw [h0, h1]
    cases hz : z.getLsbD 31 <;> cases hx : ht.x7.getLsbD 31 <;>
      rw [hz, hx] at hz31 <;> first | exact absurd rfl hz31 | decide
  · by_cases hznon : z ≠ 0#32 ∧ z ≠ msb
    · refine ⟨0#32, 0#32, msb, z + 0xffffffff#32, z + msb, hfinish_msb (z + 0xffffffff#32) (z + msb) ?_⟩
      have hsub1_31 : (z + 0xffffffff#32).getLsbD 31 = z.getLsbD 31 := by
        have hto : (z + 0xffffffff#32).toNat = z.toNat - 1 := by
          rw [BitVec.toNat_add]
          have hff : (0xffffffff#32 : Word).toNat = 2 ^ 32 - 1 := by decide
          have hzpos : 0 < z.toNat := Nat.pos_of_ne_zero fun h0 => hznon.1 (BitVec.eq_of_toNat_eq h0)
          have hzlt : z.toNat < 2 ^ 32 := z.isLt
          rw [hff]; omega
        have hzne_msb : z.toNat ≠ 2 ^ 31 := fun h => hznon.2 (BitVec.eq_of_toNat_eq h)
        have htb31 : ∀ w : Word, w.getLsbD 31 = decide (2 ^ 31 ≤ w.toNat) := fun w => by
          rw [BitVec.getLsbD_eq_getElem (by decide : 31 < 32), BitVec.getElem_eq_testBit_toNat,
            nat_testBit_eq_div_mod]
          have hw := w.isLt
          by_cases h : 2 ^ 31 ≤ w.toNat
          · have : (w.toNat / 2 ^ 31) % 2 = 1 := by omega
            simp [h, this]
          · have : (w.toNat / 2 ^ 31) % 2 = 0 := by omega
            simp [h, this]
        rw [htb31, htb31, hto]
        have hzpos : 0 < z.toNat := Nat.pos_of_ne_zero fun h0 => hznon.1 (BitVec.eq_of_toNat_eq h0)
        by_cases h : 2 ^ 31 ≤ z.toNat <;> simp [h, show 2 ^ 31 ≤ z.toNat - 1 ↔ 2 ^ 31 ≤ z.toNat by omega]
      simp only [flipB, hS01_31]
      rw [he_add 0xffffffff#32, he_add msb, add_msb_eq_xor_msb, BitVec.getLsbD_xor, hsub1_31]
      have h1 : msb.getLsbD 31 = true := by decide
      have hff : (0xffffffff#32 : Word).getLsbD 31 = true := by decide
      rw [h1, hff]; simp only [↓reduceIte]; cases z.getLsbD 31 <;> decide
    · -- Degenerate case `z = 0#32 ∨ z = msb` using `a8 ∈ {0#32, 1#32}` (`a11 = S0(1)` vs `S0(1) + 1`)!
      have hz_or : z = 0#32 ∨ z = msb := by
        apply Classical.byContradiction; intro h
        exact hznon ⟨fun h0 => h (Or.inl h0), fun hm => h (Or.inr hm)⟩
      have he0 : z + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = 0#32 := by
        simpa only [BitVec.add_zero] using he_add 0#32
      have hzm_01 : ∀ m, m < 2 → z.getLsbD m = false := fun m hm => by
        rcases hz_or with h | h <;> rw [h]
        · have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> decide
        · have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> decide
      have hzm_ff : ∀ m, m < 2 → (z + 0xffffffff#32).getLsbD m = true := fun m hm => by
        rcases hz_or with h | h <;> rw [h]
        · have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> decide
        · have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> decide
      have hS01_01 : ∀ m, m < 2 → (bigSigma0 1#32).getLsbD m = false := fun m hm => by
        rw [bigSigma0_one_val]
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl <;> decide
      have hcase_ht : ∀ m, m < 2 → ht.x7.getLsbD m = true →
          mixedDiff2 (fun a12 a13 => s.rightPart 19 ⟨0#32, 0#32, a12, a13⟩)
            0#32 ((1#32 : Word) <<< m) z (z + 0xffffffff#32) ≠ 0#32 := by
        intro m hm hxm
        rw [hmix 0#32 0#32 ((1#32 : Word) <<< m) z (z + 0xffffffff#32) ha11c0]
        apply neg_ne_zero_of_ne
        have hw_ff : s.w L0 ⟨0#32, 0#32, (1#32 : Word) <<< m, z + 0xffffffff#32⟩ 17 =
            s.w L0 ⟨0#32, 0#32, 0#32, z + 0xffffffff#32⟩ 17 := by
          rw [w17_eq, w17_eq, ha10, ha10, ha11_0, ha11_0]
          have h := impliedWord_x5_bit_eAllOnes_l (coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
            (z + 0xffffffff#32) (bigSigma0 1#32) 1#32 ht.x3 m (by omega) (he_add 0xffffffff#32)
          rw [hzm_ff m hm, hS01_01 m hm] at h
          simpa only [Bool.true_bne, Bool.not_false, ↓reduceIte, BitVec.sub_zero] using h
        have hw_0 : s.w L0 ⟨0#32, 0#32, (1#32 : Word) <<< m, z⟩ 17 =
            s.w L0 ⟨0#32, 0#32, 0#32, z⟩ 17 + ((1#32 : Word) <<< m) := by
          rw [w17_eq, w17_eq, ha10, ha10, ha11_0, ha11_0]
          have h := impliedWord_x5_bit_e0_l (coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
            z (bigSigma0 1#32) 1#32 ht.x3 m (by omega) he0
          rw [hzm_01 m hm, hxm, hS01_01 m hm] at h
          simpa only [bne_self_eq_false, Bool.false_eq_true, Bool.true_bne, Bool.not_false,
            ↓reduceIte, BitVec.add_zero] using h
        unfold mixedDiff2; dsimp only
        rw [hw_ff, hw_0]
        intro h0
        have h1 : smallSigma1 (s.w L0 ⟨0#32, 0#32, 0#32, z⟩ 17 + ((1#32 : Word) <<< m)) =
            smallSigma1 (s.w L0 ⟨0#32, 0#32, 0#32, z⟩ 17) := by
          apply (sub_eq_zero_iff _ _).mp
          have hre : ∀ A B C : Word, A - B - A + C = 0#32 → B - C = 0#32 := fun A B C h => by
            have : -(B - C) = A - B - A + C := by
              simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
              calc -B + C = (A + -A) + (-B + C) := by rw [BitVec.add_right_neg, BitVec.zero_add]
                _ = _ := by ac_rfl
            have hneg : -(B - C) = 0#32 := this.trans h
            have := congrArg Neg.neg hneg; rwa [BitVec.neg_neg, BitVec.neg_zero] at this
          exact hre _ _ _ h0
        exact smallSigma1_add_pow2_ne_l _ m (by omega) h1
      cases hx0 : ht.x7.getLsbD 0
      · cases hx1 : ht.x7.getLsbD 1
        · have hcase_pow2 : ∀ (m : Nat) (hm : m < 2) (a8 a11v : Word),
              (∀ x y, s.a11 ⟨a8, 0#32, x, y⟩ = a11v) →
              a11v.getLsbD m = false →
              (a11v + (ht.x6 - temp2 ht.x7 (z + ((1#32 : Word) <<< m)) 0#32)).getLsbD m = false →
              mixedDiff2 (fun a12 a13 => s.rightPart 19 ⟨a8, 0#32, a12, a13⟩)
                0#32 ((1#32 : Word) <<< m) z (z + ((1#32 : Word) <<< m)) ≠ 0#32 := by
            intro m hm a8 a11v ha11v ha11m hg0m
            rw [hmix a8 0#32 ((1#32 : Word) <<< m) z (z + ((1#32 : Word) <<< m)) (fun x y => by rw [ha11v, ha11v])]
            apply neg_ne_zero_of_ne
            have hxm : ht.x7.getLsbD m = false := by
              have : m = 0 ∨ m = 1 := by omega
              rcases this with rfl | rfl <;> assumption
            have hzm1 : (z + ((1#32 : Word) <<< m)).getLsbD m = true := by
              rcases hz_or with h | h <;> rw [h]
              · have : m = 0 ∨ m = 1 := by omega
                rcases this with rfl | rfl <;> decide
              · have : m = 0 ∨ m = 1 := by omega
                rcases this with rfl | rfl <;> decide
            have hw_0 : s.w L0 ⟨a8, 0#32, (1#32 : Word) <<< m, z⟩ 17 = s.w L0 ⟨a8, 0#32, 0#32, z⟩ 17 := by
              rw [w17_eq, w17_eq, ha10, ha10, ha11v, ha11v]
              have h := impliedWord_x5_bit_e0_l (coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
                z a11v 1#32 ht.x3 m (by omega) he0
              rw [hzm_01 m hm, ha11m, hxm] at h
              simpa only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] using h
            have hw_p : s.w L0 ⟨a8, 0#32, (1#32 : Word) <<< m, z + ((1#32 : Word) <<< m)⟩ 17 =
                s.w L0 ⟨a8, 0#32, 0#32, z + ((1#32 : Word) <<< m)⟩ 17 +
                  (if (0#32 + (ht.x5 - temp2 ht.x6 ht.x7 (z + ((1#32 : Word) <<< m)))).getLsbD m
                    then ((1#32 : Word) <<< (m + 2)) else ((1#32 : Word) <<< (m + 1))) := by
              rw [w17_eq, w17_eq, ha10, ha10, ha11v, ha11v]
              exact impliedWord_x5_bit_ePow2_l (coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
                (z + ((1#32 : Word) <<< m)) a11v 1#32 ht.x3 m hm (he_add ((1#32 : Word) <<< m))
                hxm hzm1 ha11m hg0m
            unfold mixedDiff2; dsimp only
            rw [hw_0, hw_p]
            intro h0
            let d : Word := if (0#32 + (ht.x5 - temp2 ht.x6 ht.x7 (z + ((1#32 : Word) <<< m)))).getLsbD m
              then ((1#32 : Word) <<< (m + 2)) else ((1#32 : Word) <<< (m + 1))
            have h1 : smallSigma1 (s.w L0 ⟨a8, 0#32, 0#32, z + ((1#32 : Word) <<< m)⟩ 17 + d) =
                smallSigma1 (s.w L0 ⟨a8, 0#32, 0#32, z + ((1#32 : Word) <<< m)⟩ 17) := by
              apply (sub_eq_zero_iff _ _).mp
              have hre : ∀ A B C : Word, A - C - B + C = 0#32 → A - B = 0#32 := fun A B C h => by
                rw [← h]; simp only [BitVec.sub_eq_add_neg]
                calc A + -B = (-C + C) + (A + -B) := by rw [BitVec.add_left_neg, BitVec.zero_add]
                  _ = _ := by ac_rfl
              exact hre _ _ _ h0
            cases hf0m : (0#32 + (ht.x5 - temp2 ht.x6 ht.x7 (z + ((1#32 : Word) <<< m)))).getLsbD m
            · simp only [d, hf0m, Bool.false_eq_true, ↓reduceIte] at h1
              exact smallSigma1_add_pow2_ne_l _ (m + 1) (by omega) h1
            · simp only [d, hf0m, ↓reduceIte] at h1
              exact smallSigma1_add_pow2_ne_l _ (m + 2) (by omega) h1
          let G0 := bigSigma0 1#32 + (ht.x6 - temp2 ht.x7 (z + 1#32) 0#32)
          cases hG0 : G0.getLsbD 0
          · exact ⟨0#32, 0#32, (1#32 : Word) <<< 0, z, z + ((1#32 : Word) <<< 0),
              hcase_pow2 0 (by decide) 0#32 (bigSigma0 1#32) ha11_0 (by rw [bigSigma0_one_val]; decide)
                (by simpa only [show ((1#32 : Word) <<< 0) = 1#32 by decide] using hG0)⟩
          · let G1 := bigSigma0 1#32 + (ht.x6 - temp2 ht.x7 (z + 2#32) 0#32)
            have hG1_0 : G1.getLsbD 0 = true := by
              have hmaj_eq : ∀ u : Word, (majority ht.x7 u 0#32).getLsbD 0 = false := by
                intro u; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
                  BitVec.getLsbD_zero, hx0]; cases u.getLsbD 0 <;> rfl
              have hlow1 : lowEq 1 (temp2 ht.x7 (z + 2#32) 0#32) (temp2 ht.x7 (z + 1#32) 0#32) := by
                intro i hi; rw [show i = 0 by omega]
                unfold temp2
                rw [BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide),
                  BitVec.carry_zero, BitVec.carry_zero, hmaj_eq, hmaj_eq]
              have hsub := lowEq_add' (lowEq_refl 1 (bigSigma0 1#32)) (lowEq_sub' (lowEq_refl 1 ht.x6) hlow1)
              exact (hsub 0 (by decide)).trans hG0
            cases hG1 : G1.getLsbD 1
            · exact ⟨0#32, 0#32, (1#32 : Word) <<< 1, z, z + ((1#32 : Word) <<< 1),
                hcase_pow2 1 (by decide) 0#32 (bigSigma0 1#32) ha11_0 (by rw [bigSigma0_one_val]; decide)
                  (by simpa only [show ((1#32 : Word) <<< 1) = 2#32 by decide] using hG1)⟩
            · exact ⟨1#32, 0#32, (1#32 : Word) <<< 1, z, z + ((1#32 : Word) <<< 1),
                hcase_pow2 1 (by decide) 1#32 (bigSigma0 1#32 + 1#32) ha11_1 (by rw [bigSigma0_one_val]; decide) (by
                  have hrew : bigSigma0 1#32 + 1#32 + (ht.x6 - temp2 ht.x7 (z + ((1#32 : Word) <<< 1)) 0#32) =
                      1#32 + G1 := by
                    simp only [G1, show ((1#32 : Word) <<< 1) = 2#32 by decide]; ac_rfl
                  rw [hrew, BitVec.getLsbD_add (by decide), BitVec.carry_succ, BitVec.carry_zero]
                  have h10 : (1#32 : Word).getLsbD 0 = true := by decide
                  have h11 : (1#32 : Word).getLsbD 1 = false := by decide
                  rw [h10, h11, hG1_0, hG1]; rfl)⟩
        · exact ⟨0#32, 0#32, (1#32 : Word) <<< 1, z, z + 0xffffffff#32, hcase_ht 1 (by decide) hx1⟩
      · exact ⟨0#32, 0#32, (1#32 : Word) <<< 0, z, z + 0xffffffff#32, hcase_ht 0 (by decide) hx0⟩

/-- **MASTER `ShiftedB4` RIGHT NON-SEPARABILITY THEOREM (ALL 7 NONTRIVIAL BIPARTITIONS OF `{a8, a9, a12, a13}`)**:
Across ALL `2^256` IVs and ALL `2^256` targets, NO nontrivial bipartition `side : Fin 4 → Bool` of
`{a8, a9, a12, a13}` can additively separate `R19` of `ShiftedB4` at `c = 0xffffffff#32` (certified
by the 4-vertex path spanning tree `a9 — a8 — a12 — a13`)! -/
theorem no_nontrivial_right_bipartition_r19 (coeff : Nat → Word) (initial target : State)
    (side : Fin 4 → Bool) (h0 : ∃ i, side i = false) (h1 : ∃ j, side j = true) :
    let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
    ¬∃ (F G : ShiftedB4Right → Word),
      (∀ R1 R2 : ShiftedB4Right,
        (side 0 = false → R1.a8 = R2.a8) → (side 1 = false → R1.a9 = R2.a9) →
        (side 2 = false → R1.a12 = R2.a12) → (side 3 = false → R1.a13 = R2.a13) →
        F R1 = F R2) ∧
      (∀ R1 R2 : ShiftedB4Right,
        (side 0 = true → R1.a8 = R2.a8) → (side 1 = true → R1.a9 = R2.a9) →
        (side 2 = true → R1.a12 = R2.a12) → (side 3 = true → R1.a13 = R2.a13) →
        G R1 = G R2) ∧
      (∀ R : ShiftedB4Right, s.rightPart 19 R = F R + G R) := by
  dsimp only
  let s : ShiftedB4 := ⟨coeff, initial, target, 0xffffffff#32⟩
  rintro ⟨F, G, hF, hG, hsep⟩
  have hcut : side 0 ≠ side 2 ∨ side 0 ≠ side 1 ∨ side 2 ≠ side 3 := by
    apply Classical.byContradiction; intro hno
    have h02 : side 0 = side 2 := Classical.byContradiction fun h => hno (Or.inl h)
    have h01 : side 0 = side 1 := Classical.byContradiction fun h => hno (Or.inr (Or.inl h))
    have h23 : side 2 = side 3 := Classical.byContradiction fun h => hno (Or.inr (Or.inr h))
    have hall : ∀ k : Fin 4, side k = side 0 := fun ⟨k, hk⟩ => by
      match k with
      | 0 => rfl | 1 => exact h01.symm | 2 => exact h02.symm | 3 => exact (h02.trans h23).symm
      | _ + 4 => omega
    rcases h0 with ⟨i, hi⟩; rcases h1 with ⟨j, hj⟩
    rw [hall i] at hi; rw [hall j] at hj; rw [hi] at hj; cases hj
  rcases hcut with h02 | h01 | h23
  · -- Cut `(a8, a12)`
    have hne := r19_couples_a8_a12 coeff initial target 0#32
    dsimp only at hne
    apply hne
    have h2 : ∀ a8 a12 : Word, s.rightPart 19 ⟨a8, 0#32, a12, 0#32⟩ =
        (if side 0 then G ⟨a8, 0#32, 0#32, 0#32⟩ else F ⟨a8, 0#32, 0#32, 0#32⟩) +
        (if side 0 then F ⟨0#32, 0#32, a12, 0#32⟩ else G ⟨0#32, 0#32, a12, 0#32⟩) := by
      intro a8 a12
      rw [hsep ⟨a8, 0#32, a12, 0#32⟩]
      cases hs0 : side 0 <;> cases hs2 : side 2
      · exact absurd (hs0.trans hs2.symm) h02
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hF ⟨a8, 0#32, a12, 0#32⟩ ⟨a8, 0#32, 0#32, 0#32⟩ (fun _ => rfl) (fun _ => rfl) (fun h => by rw [hs2] at h; cases h) (fun _ => rfl),
          hG ⟨a8, 0#32, a12, 0#32⟩ ⟨0#32, 0#32, a12, 0#32⟩ (fun h => by rw [hs0] at h; cases h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
      · simp only [↓reduceIte]
        rw [BitVec.add_comm,
          hG ⟨a8, 0#32, a12, 0#32⟩ ⟨a8, 0#32, 0#32, 0#32⟩ (fun _ => rfl) (fun _ => rfl) (fun h => by rw [hs2] at h; cases h) (fun _ => rfl),
          hF ⟨a8, 0#32, a12, 0#32⟩ ⟨0#32, 0#32, a12, 0#32⟩ (fun h => by rw [hs0] at h; cases h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
      · exact absurd (hs0.trans hs2.symm) h02
    exact mixedDiff2_eq_zero_of_add_sep ⟨_, _, h2⟩ 0#32 msb 0#32 msb
  · -- Cut `(a8, a9)`
    rcases r19_couples_a8_a9 coeff initial target with ⟨a9b, a12, a13, hne⟩
    apply hne
    have h2 : ∀ a8 a9 : Word, s.rightPart 19 ⟨a8, a9, a12, a13⟩ =
        (if side 0 then G ⟨a8, 0#32, a12, a13⟩ else F ⟨a8, 0#32, a12, a13⟩) +
        (if side 0 then F ⟨0#32, a9, a12, a13⟩ else G ⟨0#32, a9, a12, a13⟩) := by
      intro a8 a9
      rw [hsep ⟨a8, a9, a12, a13⟩]
      cases hs0 : side 0 <;> cases hs1 : side 1
      · exact absurd (hs0.trans hs1.symm) h01
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hF ⟨a8, a9, a12, a13⟩ ⟨a8, 0#32, a12, a13⟩ (fun _ => rfl) (fun h => by rw [hs1] at h; cases h) (fun _ => rfl) (fun _ => rfl),
          hG ⟨a8, a9, a12, a13⟩ ⟨0#32, a9, a12, a13⟩ (fun h => by rw [hs0] at h; cases h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
      · simp only [↓reduceIte]
        rw [BitVec.add_comm,
          hG ⟨a8, a9, a12, a13⟩ ⟨a8, 0#32, a12, a13⟩ (fun _ => rfl) (fun h => by rw [hs1] at h; cases h) (fun _ => rfl) (fun _ => rfl),
          hF ⟨a8, a9, a12, a13⟩ ⟨0#32, a9, a12, a13⟩ (fun h => by rw [hs0] at h; cases h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
      · exact absurd (hs0.trans hs1.symm) h01
    exact mixedDiff2_eq_zero_of_add_sep ⟨_, _, h2⟩ 0#32 msb 0#32 a9b
  · -- Cut `(a12, a13)`
    rcases r19_couples_a12_a13 coeff initial target with ⟨a8, a12a, a12b, a13a, a13b, hne⟩
    apply hne
    have h2 : ∀ a12 a13 : Word, s.rightPart 19 ⟨a8, 0#32, a12, a13⟩ =
        (if side 2 then G ⟨a8, 0#32, a12, 0#32⟩ else F ⟨a8, 0#32, a12, 0#32⟩) +
        (if side 2 then F ⟨a8, 0#32, 0#32, a13⟩ else G ⟨a8, 0#32, 0#32, a13⟩) := by
      intro a12 a13
      rw [hsep ⟨a8, 0#32, a12, a13⟩]
      cases hs2 : side 2 <;> cases hs3 : side 3
      · exact absurd (hs2.trans hs3.symm) h23
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hF ⟨a8, 0#32, a12, a13⟩ ⟨a8, 0#32, a12, 0#32⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => by rw [hs3] at h; cases h),
          hG ⟨a8, 0#32, a12, a13⟩ ⟨a8, 0#32, 0#32, a13⟩ (fun _ => rfl) (fun _ => rfl) (fun h => by rw [hs2] at h; cases h) (fun _ => rfl)]
      · simp only [↓reduceIte]
        rw [BitVec.add_comm,
          hG ⟨a8, 0#32, a12, a13⟩ ⟨a8, 0#32, a12, 0#32⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => by rw [hs3] at h; cases h),
          hF ⟨a8, 0#32, a12, a13⟩ ⟨a8, 0#32, 0#32, a13⟩ (fun _ => rfl) (fun _ => rfl) (fun h => by rw [hs2] at h; cases h) (fun _ => rfl)]
      · exact absurd (hs2.trans hs3.symm) h23
    exact mixedDiff2_eq_zero_of_add_sep ⟨_, _, h2⟩ a12a a12b a13a a13b

/-- **Universal `ShiftedB4` `L17` `(a4, a5)` Coupling Obstruction (All `2^256` IVs/Targets & All `c`)**:
`L17` universally couples `a4` and `a5` via `majority s.c a5 a4` (`mixedDiff2 = -(~~~s.c - s.c)`
is always odd, hence nonzero for EVERY `s.c : Word`), blocking 3-equation `O(1)` LEFT elimination
on `(L17, L18, L19)`! -/
theorem l17_couples_a4_a5_universal (s : ShiftedB4) (a1 a2 a3 : Word) :
    mixedDiff2 (fun a5 a4 => s.leftPart 17 ⟨a1, a2, a3, a4, a5⟩) s.c (~~~s.c) s.c (~~~s.c) ≠ 0#32 := by
  have heval : ∀ a5 a4 : Word,
      s.leftPart 17 ⟨a1, a2, a3, a4, a5⟩ =
        ((-(bigSigma0 s.c + bigSigma0 (~~~s.c) - a3 + smallSigma0 (s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2) +
          s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 1) - a5) + a4) - majority s.c a5 a4 := by
    intro a5 a4
    have hw2 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 2 = s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2 := rfl
    have hw1 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 1 = s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 1 := rfl
    unfold leftPart w10Left temp2
    rw [show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw2, hw1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a5 a4 => s.leftPart 17 ⟨a1, a2, a3, a4, a5⟩) =
      fun a5 a4 =>
        ((-(bigSigma0 s.c + bigSigma0 (~~~s.c) - a3 + smallSigma0 (s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2) +
          s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 1) - a5) + a4) - majority s.c a5 a4 :=
    funext fun a5 => funext fun a4 => heval a5 a4
  rw [hfun, mixedDiff2_sub_l, mixedDiff2_add_l, mixedDiff2_left_only_l, mixedDiff2_right_only_l,
    BitVec.add_zero, BitVec.zero_sub]
  apply neg_ne_zero_of_ne
  unfold mixedDiff2
  have hmc : majority s.c (~~~s.c) s.c = s.c := by
    have hcomm : majority s.c (~~~s.c) s.c = majority s.c s.c (~~~s.c) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases s.c.getLsbD i <;> cases (~~~s.c).getLsbD i <;> rfl
    rw [hcomm, majority_same_left_l]
  rw [majority_same_right_l, hmc, majority_same_left_l, majority_same_left_l]
  have hsimp : ~~~s.c - s.c - s.c + s.c = ~~~s.c - s.c := by
    simp only [BitVec.sub_eq_add_neg]
    calc ~~~s.c + -s.c + -s.c + s.c = (~~~s.c + -s.c) + (-s.c + s.c) := by ac_rfl
      _ = ~~~s.c + -s.c := by rw [BitVec.add_left_neg, BitVec.add_zero]
  rw [hsimp]
  intro hz
  have hbit0 := congrArg (fun w : Word => w.getLsbD 0) hz
  have hsub0 : (~~~s.c - s.c).getLsbD 0 = true := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.getLsbD_add (by decide : 0 < 32),
      BitVec.getLsbD_add (by decide : 0 < 32)]
    simp
  rw [hsub0] at hbit0; cases hbit0

end ShiftedB4

end Target3R21ShiftedBridge4

end WordRecurrences.StepLeanFirstR20CarryWindowAndShiftedB4

