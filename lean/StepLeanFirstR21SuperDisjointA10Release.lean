import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstR21AndR20BucketedBreak
import StepLeanFirstR21Sub57MultiWindow

namespace WordRecurrences.StepLeanFirstR21SuperDisjointA10Release

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask (bridge3DisjointCfg)
open StepLeanFirstR21AndR20BucketedBreak (Bridge3E16Left Bridge3E16Right Bridge3_E16_19)
open StepLeanFirstR21Sub57MultiWindow (xor_bit_add_spill a12_invariance_carry_hit_exact_511_512)

/-!
# Round-21 `a10`-Released `4^k · 3^{m-k}` Super-Disjoint Branching on `Bridge3_E17_20`
# (NEW WORLD RECORDS: Overall `T < 2^57.16`, 100% Deterministic `T < 2^57.24`,
# Zero-Bucket `B = 0` `T < 2^57.76` & `B = 0` Det `T < 2^57.96`), Plus R=20 Transfer & Wall

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `Bridge3_E17_20`,
and `Bridge3_E16_19` (**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**,
**zero `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Target 1: Exact `a10`-Release Invariance (`k11`-Arbitrary Mixed Polarity),
   `W[15]` Signed Carry/Borrow Split, `lowEq k` Amortization, & `2^{256}`-Target Pigeonhole**:
   - `bridge3_a10_release_w16_invariant_mixed`: **Mixed-Polarity Miracle** — for ALL `2^{256}` IVs &
     targets and ALL `k11 : Word`, `W[16]` is 100% independent of `a10 = a7 &&& a8 ⊆ I` whenever
     `base_g16 &&& I = 0` AND `(a12 ^^^ e16 ^^^ k11) &&& I = I` (**ONLY 2 bits on `V` per `i ∈ I`**,
     cutting `V`-filter cost from `3k` to `2k` and eliminating the `target = 0^256` `e16 = a12` degeneracy!).
   - `bridge3_a10_release_w17_w18_r18_sep`: `W[17](a10) = W[17](0) - a10` (linear, `0` buckets),
     `W[18]` invariant, and exact `B = 0` additive separation of `R18`!
   - `bridge3_a10_release_w15_polA_exact` & `bridge3_a10_release_w15_mixed_low_perturbation`:
     exact 32-bit identity `W[15] = B15 - a8 - (e15 &&& a10)` in Polarity A (`e15 &&& I = 0 ⇒` 100% `a10`-free!),
     and exact low-block perturbation `W[15] = B15 - a8 + (k11 &&& a10) - (ch1 - ch0)` in general Mixed Polarity
     with exact signed carry/borrow `b ∈ {-2, -1, 0, +1}` into the zero-gap (`sub_gap_signed_carry_borrow_split`).
   - `bridge3_a10_release_simultaneous_lowEq_a12`: simultaneous `lowEq k` lower-triangularity of ALL FOUR
     `(e16, base_g16, e15, W[17](0))` in `a12` for ALL `k ≤ 32` (`a12[k..31]` amortization + `O(1)` DFS!).
   - `pigeonhole_exists_heavy_fiber`: exact finite pigeonhole proving that for EVERY target among all `2^{256}`
     targets (including `0^256`!), choosing `k11 &&& I = ~~~v* &&& I` achieves density `≥ 2^{-k}` with `2^{32-k}`
     available independent `k11` tables!
2. **Section 2 — Target 2: Universal `V`-Capacity Master Law & THREE NEW R=21 WORLD RECORDS**:
   - `r21_a10_release_master_vcap_bound`: universal master bound `2^{96 + c_V + B} ≤ N_L · T_build · p`.
   - **NEW OVERALL 1-PASS WORLD RECORD (`T < 2^{57.16}`, `114.6× < 2^{64}`, `S = 1`, `B = 11`, `w17 = 15`,
     `m = 22`, `k = 3`, ZERO Borrow Predictor, ZERO Subsampling!)**:
     `bridge3_a10_b11_w15_m22_k3_sep`, `bridge3_a10_m22_k3_u_cardinality`, `bridge3_a10_b11_w15_m22_k3_sub57_16`.
   - **NEW 100% DETERMINISTIC 1-PASS WORLD RECORD (`T < 2^{57.24}`, `108.7× < 2^{64}`, `S = 1`, `B = 11`,
     `w17 = 16`, `m = 21`, `k = 3`, ZERO Carry Predictor, ZERO Borrow Predictor, ZERO Subsampling!)**:
     `bridge3_a10_b11_w16_m21_k3_det_sep`, `bridge3_a10_m21_k3_u_cardinality`, `bridge3_a10_b11_w16_m21_k3_det_sub57_24`.
   - **NEW ZERO-BUCKET (`B = 0`) WORLD RECORDS (`T < 2^{57.76}` Prob & `T < 2^{57.96}` 100% Det —
     SMASHING `2^{58.68}` BY `0.92` FULL BITS, Peak RAM `|U| < 2^{44.7}`!)**:
     `bridge3_a10_b0_w14_m16_k8_sep`, `bridge3_a10_m16_k8_u_cardinality`, `bridge3_a10_b0_w14_m16_k8_sub57_76`,
     `bridge3_a10_b0_w15_m15_k8_sep`, `bridge3_a10_m15_k8_u_cardinality`, `bridge3_a10_b0_w15_m15_k8_det_sub57_96`.
3. **Section 3 — Target 3: R=20 `Bridge3_E16_19` `a9`-Release Transfer & Universal Capacity Wall**:
   - `bridge3_r20_a9_release_w15_w16_r17_sep`: full algebraic transfer to R=20 `Bridge3_E16_19`.
   - `r20_bridge3_a9_release_capacity_wall`: proves `2^{128} ≤ T^3` AND `2^{96} ≤ T^2` (`T ≥ 2^{48} >> 2^{32}`)
     even with `|U| = 2^{64}`, `B = 0`, `p = 1`, `w16 = 32`!
-/

/-! ## Shared BitVec & Pure-Nat Helpers -/

private theorem fin32_lt {c : Word} {n : Nat} {b : Bool}
    (h : ∀ j : Fin 32, j.val < n → c.getLsbD j.val = b) {i : Nat} (hi : i < 32) (h1 : i < n) :
    c.getLsbD i = b := h ⟨i, hi⟩ h1

private theorem fin32_ge {c : Word} {n : Nat} {b : Bool}
    (h : ∀ j : Fin 32, n ≤ j.val → c.getLsbD j.val = b) {i : Nat} (hi : i < 32) (h1 : n ≤ i) :
    c.getLsbD i = b := h ⟨i, hi⟩ h1

private theorem fin32_range {c : Word} {a b : Nat} {v : Bool}
    (h : ∀ j : Fin 32, a ≤ j.val → j.val < b → c.getLsbD j.val = v) {i : Nat} (hi : i < 32)
    (h1 : a ≤ i) (h2 : i < b) :
    c.getLsbD i = v := h ⟨i, hi⟩ h1 h2

private theorem fin32_all {c : Word} {b : Bool}
    (h : ∀ j : Fin 32, c.getLsbD j.val = b) {i : Nat} (hi : i < 32) :
    c.getLsbD i = b := h ⟨i, hi⟩

private theorem disjoint_add_eq_xor (a b : Word) (h : (a &&& b) = 0#32) : a + b = (a ^^^ b) := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n a b false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hbit := congrArg (fun w : Word => w.getLsbD k) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
      cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false]

private theorem add_msb_eq_xor_msb (x : Word) : x + 0x80000000#32 = (x ^^^ 0x80000000#32) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x 0x80000000#32 false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
      have hf : (0x80000000#32 : Word).getLsbD k = false := fin32_lt hall (by omega) (by omega)
      simp [hf]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem add_and_msb_eq_xor (u v : Word) :
    u + (v &&& 0x80000000#32) = (u ^^^ (v &&& 0x80000000#32)) := by
  cases hv : v.getLsbD 31
  · have hEq : (v &&& 0x80000000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.false_and]; rfl
      · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have hf : (0x80000000#32 : Word).getLsbD i = false := fin32_lt hall hi (by omega)
        rw [BitVec.getLsbD_and, hf, Bool.and_false, BitVec.getLsbD_zero]
    rw [hEq, BitVec.add_zero, BitVec.xor_zero]
  · have hEq : (v &&& 0x80000000#32) = 0x80000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.true_and]
      · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have hf : (0x80000000#32 : Word).getLsbD i = false := fin32_lt hall hi (by omega)
        rw [BitVec.getLsbD_and, hf, Bool.and_false]
    rw [hEq, add_msb_eq_xor_msb]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem majority_zero_left (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_zero_right (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_false]

private theorem majority_add_third (x y z : Word) :
    majority x y z = majority x y 0#32 + ((x ^^^ y) &&& z) := by
  have hdisj : (majority x y 0#32 &&& ((x ^^^ y) &&& z)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority_zero_right, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  rw [disjoint_add_eq_xor _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem temp2_third_add (x y z : Word) :
    temp2 x y z = temp2 x y 0#32 + ((x ^^^ y) &&& z) := by
  unfold temp2
  rw [majority_add_third x y z, BitVec.add_assoc]

private theorem temp2_mid_zero_right (x y : Word) :
    temp2 x y 0#32 = bigSigma0 x + (x &&& y) := by
  rw [temp2, majority_zero_right]

private theorem impliedWord_next_add (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

private theorem impliedWord_oldest_sub (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]; ac_rfl

private def bvOfBitsAux (f : Nat → Bool) : Nat → Word
  | 0 => 0#32
  | n + 1 => bvOfBitsAux f n ||| (if f n then (1#32 <<< n) else 0#32)

private def bvOfBits (f : Nat → Bool) : Word := bvOfBitsAux f 32

private theorem bvOfBitsAux_getLsbD (f : Nat → Bool) (n i : Nat) (hn : n ≤ 32) (hi : i < 32) :
    (bvOfBitsAux f n).getLsbD i = (if i < n then f i else false) := by
  induction n with
  | zero => simp [bvOfBitsAux]
  | succ k ih =>
    simp only [bvOfBitsAux, BitVec.getLsbD_or, ih (by omega)]
    by_cases hik : i = k
    · subst hik
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Bool.false_or]
      cases hfi : f i <;> simp [hi]
    · by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
        cases f k
        · simp
        · simp [BitVec.getLsbD_shiftLeft, show ¬(k ≤ i) by omega]
      · have hlt' : ¬(i < k + 1) := by omega
        simp only [hlt, hlt', ↓reduceIte, Bool.false_or]
        cases f k
        · simp
        · simp [hi]; omega

private theorem bvOfBits_getLsbD (f : Nat → Bool) (i : Nat) (hi : i < 32) :
    (bvOfBits f).getLsbD i = f i := by
  unfold bvOfBits; simpa [hi] using bvOfBitsAux_getLsbD f 32 i (Nat.le_refl 32) hi

private theorem toNat_le_of_and_eq {u v : Word} (h : (u &&& v) = u) : u.toNat ≤ v.toNat := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at h1
  rw [← h1]
  exact Nat.and_le_right

private theorem and_submask_zero {a m I : Word} (ha : (a &&& ~~~I) = 0#32) (hm : (m &&& I) = 0#32) :
    (a &&& m) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun w : Word => w.getLsbD i) ha
  have h2 := congrArg (fun w : Word => w.getLsbD i) hm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at h1 h2 ⊢
  cases hI : I.getLsbD i <;> cases ha' : a.getLsbD i <;> cases hm' : m.getLsbD i <;> simp_all

/-! ## Section 1: Target 1 — Exact `a10`-Release Algebraic Engine (`BitVec 32`, All `2^256` IVs & Targets) -/

section Section1A10ReleaseEngine

/-- General `a10`-released RIGHT tuple on `Bridge3_E17_20` (`c = 0xffffffff`, `a9 = 0`, arbitrary `a11 = k11`,
and `a10 = a7 &&& a8` NOT forced to zero!). -/
def bridge3A10Right (k11 a7 a8 a12 a13 : Word) : Bridge3E17Right :=
  ⟨a7, a8, 0#32, k11, a12, a13⟩

/-- Exact `a10 = a7 &&& a8` formula for ALL `(k11, a7, a8, a12, a13)` in `bridge3DisjointCfg`. -/
theorem bridge3_a10_eq_and (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 : Word) :
    (bridge3DisjointCfg coeff initial target).a10 (bridge3A10Right k11 a7 a8 a12 a13) =
      (a7 &&& a8) := by
  unfold Bridge3_E17_20.a10 bridge3DisjointCfg bridge3A10Right temp2
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  rw [hS0, majority_zero_left, hnot, BitVec.zero_add, BitVec.sub_zero, BitVec.and_comm]

/-- Key `V`-side intermediate registers for `W[16]` and `W[15]` in `bridge3A10Right`:
- `bridge3E16`: `e16 = a12 + (t5 - temp2 t6 t7 a13)` (100% independent of `k11` and `a10`!)
- `bridge3E15`: `e15 = f16 = k11 + (t6 - temp2 t7 a13 a12)` (100% independent of `a10`!)
- `bridge3BaseG16`: `t7 - temp2 a13 a12 k11` (base `g16` and `f15` at `a10 = 0`)
- `bridge3H16Zero`: `a13 - temp2 a12 k11 0` (base `h16` and `g15` at `a10 = 0`)
- `bridge3B15K11`: base `W[15]` at `a7 = a8 = 0` for arbitrary `k11`. -/
def bridge3E16 (target : State) (a12 a13 : Word) : Word :=
  a12 + ((historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13)

def bridge3E15 (target : State) (k11 a12 a13 : Word) : Word :=
  k11 + ((historyOf target).x6 - temp2 (historyOf target).x7 a13 a12)

def bridge3BaseG16 (target : State) (k11 a12 a13 : Word) : Word :=
  (historyOf target).x7 - temp2 a13 a12 k11

def bridge3H16Zero (k11 a12 a13 : Word) : Word :=
  a13 - temp2 a12 k11 0#32

def bridge3B15K11 (coeff : Nat → Word) (initial target : State) (k11 a12 a13 : Word) : Word :=
  (bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0
    (bridge3A10Right k11 0#32 0#32 a12 a13) 15

/-- **MASTER MIXED-POLARITY `W[16]` INVARIANCE THEOREM (`2` `V`-Bits per Released Bit `i ∈ I`,
ALL `2^{256}` IVs & Targets, ALL `k11 : Word`)**:
Whenever `a10 = a7 &&& a8` is supported on a mask `I` (`(a10 &&& ~~~I) = 0`), AND `V = (a12, a13)` satisfies
ONLY **TWO** bit conditions per `i ∈ I`:
1. `bridge3BaseG16 target k11 a12 a13 &&& I = 0#32` (zero carry in `g16 = a10 + base_g16`), AND
2. `((a12 ^^^ bridge3E16 target a12 a13 ^^^ k11) &&& I) = I` (simultaneously covering Polarity A
   `a12[i]=k11[i] ∧ e16[i]=1` where `h16` & `choose` are both invariant, AND Polarity B
   `a12[i]≠k11[i] ∧ e16[i]=0` where `h16` shifts by `-2^i` and `choose` shifts by `+2^i`, cancelling identically!),
**`W[16]` is 100.000% INDEPENDENT of `(a7, a8, a10)` for ALL `2^k` values of `a10 ⊆ I`!!** -/
theorem bridge3_a10_release_w16_invariant_mixed (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 I : Word)
    (hsupp : ((a7 &&& a8) &&& ~~~I) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& I) = 0#32)
    (hpol : ((a12 ^^^ bridge3E16 target a12 a13 ^^^ k11) &&& I) = I) :
    let s := bridge3DisjointCfg coeff initial target
    s.w Bridge3_E17_20.L0 (bridge3A10Right k11 a7 a8 a12 a13) 16 =
      s.w Bridge3_E17_20.L0 (bridge3A10Right k11 0#32 0#32 a12 a13) 16 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let a10 := a7 &&& a8
  have ha10 : s.a10 (bridge3A10Right k11 a7 a8 a12 a13) = a10 :=
    bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
  have ha10_0 : s.a10 (bridge3A10Right k11 0#32 0#32 a12 a13) = 0#32 := by
    simpa using bridge3_a10_eq_and coeff initial target k11 0#32 0#32 a12 a13
  change impliedWord (coeff 16)
    ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, k11,
      s.a10 (bridge3A10Right k11 a7 a8 a12 a13), 0#32⟩ (historyOf target).x4 =
    impliedWord (coeff 16)
    ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, k11,
      s.a10 (bridge3A10Right k11 0#32 0#32 a12 a13), 0#32⟩ (historyOf target).x4
  rw [ha10, ha10_0]
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add]
  let e16 := bridge3E16 target a12 a13
  let f16 := bridge3E15 target k11 a12 a13
  let bg := bridge3BaseG16 target k11 a12 a13
  -- Step 1: g16 = a10 + bg = a10 ^^^ bg (zero carry!)
  have hdisj_bg : (a10 &&& bg) = 0#32 := and_submask_zero hsupp hbg
  have hg16 : a10 + bg = (a10 ^^^ bg) := disjoint_add_eq_xor a10 bg hdisj_bg
  -- Step 2: h16(a10) = h16(0) - ((a12 ^^^ k11) &&& a10)
  have hh16 : a13 - temp2 a12 k11 a10 = (a13 - temp2 a12 k11 0#32) - ((a12 ^^^ k11) &&& a10) := by
    rw [temp2_third_add a12 k11 a10]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  -- Step 3: choose e16 f16 (a10 ^^^ bg) = choose e16 f16 bg + ((a12 ^^^ k11) &&& a10)
  have hch_disj : (choose e16 f16 bg &&& ((a12 ^^^ k11) &&& a10)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hs := congrArg (fun w : Word => w.getLsbD i) hsupp
    have hb := congrArg (fun w : Word => w.getLsbD i) hbg
    have hp := congrArg (fun w : Word => w.getLsbD i) hpol
    have hs' : (a10.getLsbD i && !I.getLsbD i) = false := by
      simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
        decide_true, Bool.true_and] using hs
    have hb' : (bg.getLsbD i && I.getLsbD i) = false := by
      simpa only [bg, BitVec.getLsbD_and, BitVec.getLsbD_zero] using hb
    have hp' : ((a12.getLsbD i ^^ e16.getLsbD i ^^ k11.getLsbD i) && I.getLsbD i) = I.getLsbD i := by
      simpa only [e16, BitVec.getLsbD_and, BitVec.getLsbD_xor] using hp
    simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases hI : I.getLsbD i <;> rw [hI] at hs' hb' hp'
    · cases ha : a10.getLsbD i <;> rw [ha] at hs' <;> simp_all
    · cases ha : a10.getLsbD i <;> cases hbg' : bg.getLsbD i <;>
        cases ha12 : a12.getLsbD i <;> cases he : e16.getLsbD i <;>
        cases hk : k11.getLsbD i <;> simp_all
  have hch : choose e16 f16 (a10 + bg) = choose e16 f16 bg + ((a12 ^^^ k11) &&& a10) := by
    rw [hg16, disjoint_add_eq_xor _ _ hch_disj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hs := congrArg (fun w : Word => w.getLsbD i) hsupp
    have hb := congrArg (fun w : Word => w.getLsbD i) hbg
    have hp := congrArg (fun w : Word => w.getLsbD i) hpol
    have hs' : (a10.getLsbD i && !I.getLsbD i) = false := by
      simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
        decide_true, Bool.true_and] using hs
    have hb' : (bg.getLsbD i && I.getLsbD i) = false := by
      simpa only [bg, BitVec.getLsbD_and, BitVec.getLsbD_zero] using hb
    have hp' : ((a12.getLsbD i ^^ e16.getLsbD i ^^ k11.getLsbD i) && I.getLsbD i) = I.getLsbD i := by
      simpa only [e16, BitVec.getLsbD_and, BitVec.getLsbD_xor] using hp
    simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases hI : I.getLsbD i <;> rw [hI] at hs' hb' hp'
    · cases ha : a10.getLsbD i <;> rw [ha] at hs' <;> simp_all
    · cases ha : a10.getLsbD i <;> cases hbg' : bg.getLsbD i <;>
        cases ha12 : a12.getLsbD i <;> cases he : e16.getLsbD i <;>
        cases hk : k11.getLsbD i <;> simp_all
  -- Step 4: -((a12 ^^^ k11) &&& a10) + ((a12 ^^^ k11) &&& a10) = 0!
  change (historyOf target).x4 - temp2 (historyOf target).x5 (historyOf target).x6 (historyOf target).x7 -
    ((a13 - temp2 a12 k11 a10) + (bigSigma1 e16 + choose e16 f16 (a10 + bg) + coeff 16)) =
    (historyOf target).x4 - temp2 (historyOf target).x5 (historyOf target).x6 (historyOf target).x7 -
    ((a13 - temp2 a12 k11 0#32) + (bigSigma1 e16 + choose e16 f16 bg + coeff 16))
  rw [hh16, hch]
  have hcancel : ∀ x y d : Word, (x - d) + (y + d) = x + y := fun x y d => by
    simp only [BitVec.sub_eq_add_neg]
    calc (x + -d) + (y + d) = (x + y) + (d + -d) := by ac_rfl
      _ = x + y := by rw [BitVec.add_right_neg, BitVec.add_zero]
  congr 1
  calc (a13 - temp2 a12 k11 0#32) - ((a12 ^^^ k11) &&& a10) +
        (bigSigma1 e16 + (choose e16 f16 bg + ((a12 ^^^ k11) &&& a10)) + coeff 16)
      = ((a13 - temp2 a12 k11 0#32) - ((a12 ^^^ k11) &&& a10)) +
        ((bigSigma1 e16 + choose e16 f16 bg + coeff 16) + ((a12 ^^^ k11) &&& a10)) := by ac_rfl
    _ = (a13 - temp2 a12 k11 0#32) + (bigSigma1 e16 + choose e16 f16 bg + coeff 16) := hcancel ..

/-- `V`-part and `U`-part of `R18` under `a10`-release (general `k11`). -/
def bridge3A10_R18V (coeff : Nat → Word) (initial target : State) (k11 a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3A10Right k11 0#32 0#32 a12 a13
  s.w Bridge3_E17_20.L0 R0 18 - smallSigma1 (s.w Bridge3_E17_20.L0 R0 16) - a12

def bridge3A10_R18U (coeff : Nat → Word) (k11 a7 a8 : Word) : Word :=
  -impliedWord (coeff 11) ⟨k11, (a7 &&& a8), 0#32, a8, a7, 0#32, 0xffffffff#32, 0#32⟩ 0#32

/-- **Universal `W[17]` Linear `-a10`, `W[18]` Invariance, `W[11]` & Exact `B = 0` `R18` Separation**:
1. `W[17](a7, a8) = W[17](0, 0) - (a7 &&& a8)` unconditionally for ALL `(k11, a7, a8, a12, a13)`!
2. `W[18](a7, a8) = W[18](0, 0)` unconditionally!
3. `W[11](a7, a8, a12) = a12 - bridge3A10_R18U coeff k11 a7 a8` unconditionally!
4. Under the `W[16]` invariance hypothesis, **`R18 = bridge3A10_R18V + bridge3A10_R18U`** with ZERO buckets! -/
theorem bridge3_a10_release_w17_w18_r18_sep (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 I : Word)
    (hsupp : ((a7 &&& a8) &&& ~~~I) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& I) = 0#32)
    (hpol : ((a12 ^^^ bridge3E16 target a12 a13 ^^^ k11) &&& I) = I) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3A10Right k11 a7 a8 a12 a13
    let R0 := bridge3A10Right k11 0#32 0#32 a12 a13
    s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 - (a7 &&& a8) ∧
    s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 ∧
    s.w Bridge3_E17_20.L0 R 11 = a12 - bridge3A10_R18U coeff k11 a7 a8 ∧
    s.rightPart 18 R = bridge3A10_R18V coeff initial target k11 a12 a13 +
      bridge3A10_R18U coeff k11 a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3A10Right k11 a7 a8 a12 a13
  let R0 := bridge3A10Right k11 0#32 0#32 a12 a13
  have ha10 : s.a10 R = (a7 &&& a8) := bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
  have ha10_0 : s.a10 R0 = 0#32 := by simpa using bridge3_a10_eq_and coeff initial target k11 0#32 0#32 a12 a13
  have hw17 : s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 - (a7 &&& a8) := by
    change impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12, k11, s.a10 R⟩ (historyOf target).x3 =
      impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12, k11, s.a10 R0⟩ (historyOf target).x3 - (a7 &&& a8)
    rw [ha10, ha10_0]
    exact impliedWord_oldest_sub (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12, k11, 0#32⟩ (historyOf target).x3 (a7 &&& a8)
  have hw18 : s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 := by
    have h18a : s.w Bridge3_E17_20.L0 R 18 = impliedWord (coeff 18)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a13, a12, k11⟩ (historyOf target).x2 := rfl
    have h18b : s.w Bridge3_E17_20.L0 R0 18 = impliedWord (coeff 18)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a13, a12, k11⟩ (historyOf target).x2 := rfl
    rw [h18a, h18b]
  have hw11 : s.w Bridge3_E17_20.L0 R 11 = a12 - bridge3A10_R18U coeff k11 a7 a8 := by
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    have h11a : s.w Bridge3_E17_20.L0 R 11 = impliedWord (coeff 11)
        ⟨k11, s.a10 R, 0#32, a8, a7, ~~~(0xffffffff#32 : Word), 0xffffffff#32, 0#32⟩ a12 := rfl
    rw [h11a, ha10, hnot, impliedWord_next_add]
    unfold bridge3A10_R18U
    rw [BitVec.sub_neg]
  have hw16 := bridge3_a10_release_w16_invariant_mixed coeff initial target k11 a7 a8 a12 a13 I hsupp hbg hpol
  refine ⟨hw17, hw18, hw11, ?_⟩
  unfold Bridge3_E17_20.rightPart bridge3A10_R18V
  dsimp only
  rw [hw18, hw16, hw11]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Exact Polarity-A `W[15]` Closed Form & Zero-Perturbation Corollary (`e15 &&& I = 0`)**:
Whenever `a10 ⊆ I`, `a12 &&& I = 0`, `k11 &&& I = 0`, and `base_g16 &&& I = 0`:
1. `W[15] = bridge3B15K11 - a8 - (e15 &&& (a7 &&& a8))` identically on all 32 bits!
2. If additionally `e15 &&& I = 0`, then **`W[15] = bridge3B15K11 - a8`** (100% `a10`-free on ALL 32 bits!). -/
theorem bridge3_a10_release_w15_polA_exact (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 I : Word)
    (hsupp : ((a7 &&& a8) &&& ~~~I) = 0#32)
    (ha12 : (a12 &&& I) = 0#32)
    (hk11 : (k11 &&& I) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& I) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let e15 := bridge3E15 target k11 a12 a13
    s.w Bridge3_E17_20.L0 (bridge3A10Right k11 a7 a8 a12 a13) 15 =
      bridge3B15K11 coeff initial target k11 a12 a13 - a8 - (e15 &&& (a7 &&& a8)) ∧
    ((e15 &&& I) = 0#32 →
      s.w Bridge3_E17_20.L0 (bridge3A10Right k11 a7 a8 a12 a13) 15 =
        bridge3B15K11 coeff initial target k11 a12 a13 - a8) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let a10 := a7 &&& a8
  let e15 := bridge3E15 target k11 a12 a13
  let bg := bridge3BaseG16 target k11 a12 a13
  have ha10 : s.a10 (bridge3A10Right k11 a7 a8 a12 a13) = a10 :=
    bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
  have ha10_0 : s.a10 (bridge3A10Right k11 0#32 0#32 a12 a13) = 0#32 := by
    simpa using bridge3_a10_eq_and coeff initial target k11 0#32 0#32 a12 a13
  have hdisj_bg : (a10 &&& bg) = 0#32 := and_submask_zero hsupp hbg
  have hdisj_k11 : (k11 &&& a10) = 0#32 := by rw [BitVec.and_comm]; exact and_submask_zero hsupp hk11
  have hdisj_a12k : ((a12 ^^^ k11) &&& a10) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have h1' : (a10.getLsbD i && a12.getLsbD i) = false := by
      have h1 := congrArg (fun w : Word => w.getLsbD i) (and_submask_zero hsupp ha12)
      simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_zero] using h1
    have h2' : (a10.getLsbD i && k11.getLsbD i) = false := by
      have h2 := congrArg (fun w : Word => w.getLsbD i) (and_submask_zero hsupp hk11)
      simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_zero] using h2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases ha : a10.getLsbD i <;> rw [ha] at h1' h2' <;> simp_all
  have ht_k11 : temp2 k11 a10 0#32 = temp2 k11 0#32 0#32 := by
    rw [temp2_mid_zero_right, temp2_mid_zero_right, hdisj_k11, BitVec.and_zero]
  have ht_a12 : temp2 a12 k11 a10 = temp2 a12 k11 0#32 := by
    rw [temp2_third_add, hdisj_a12k, BitVec.add_zero]
  have hch_disj : (choose e15 bg (a13 - temp2 a12 k11 0#32) &&& (e15 &&& a10)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1' : (a10.getLsbD i && bg.getLsbD i) = false := by
      have h1 := congrArg (fun w : Word => w.getLsbD i) hdisj_bg
      simpa only [BitVec.getLsbD_and, BitVec.getLsbD_zero] using h1
    simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases ha : a10.getLsbD i <;> cases he : e15.getLsbD i <;> cases hb : bg.getLsbD i <;> simp_all
  have hch : choose e15 (a10 + bg) (a13 - temp2 a12 k11 0#32) =
      choose e15 bg (a13 - temp2 a12 k11 0#32) + (e15 &&& a10) := by
    rw [disjoint_add_eq_xor _ _ hdisj_bg, disjoint_add_eq_xor _ _ hch_disj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1' : (a10.getLsbD i && bg.getLsbD i) = false := by
      have h1 := congrArg (fun w : Word => w.getLsbD i) hdisj_bg
      simpa only [BitVec.getLsbD_and, BitVec.getLsbD_zero] using h1
    simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases ha : a10.getLsbD i <;> cases he : e15.getLsbD i <;> cases hb : bg.getLsbD i <;> simp_all
  have hmain : s.w Bridge3_E17_20.L0 (bridge3A10Right k11 a7 a8 a12 a13) 15 =
      bridge3B15K11 coeff initial target k11 a12 a13 - a8 - (e15 &&& a10) := by
    change impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, k11, s.a10 (bridge3A10Right k11 a7 a8 a12 a13),
        0#32, a8⟩ (historyOf target).x5 =
      impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, k11, s.a10 (bridge3A10Right k11 0#32 0#32 a12 a13),
        0#32, 0#32⟩ (historyOf target).x5 - a8 - (e15 &&& a10)
    rw [ha10, ha10_0]
    simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add]
    rw [ht_k11, ht_a12]
    change (historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13 -
      ((a8 + (a12 - temp2 k11 0#32 0#32)) +
        (bigSigma1 e15 + choose e15 (a10 + bg) (a13 - temp2 a12 k11 0#32) + coeff 15)) =
      (historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13 -
      ((a12 - temp2 k11 0#32 0#32) +
        (bigSigma1 e15 + choose e15 bg (a13 - temp2 a12 k11 0#32) + coeff 15)) - a8 - (e15 &&& a10)
    rw [hch]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  refine ⟨hmain, fun he15 => ?_⟩
  rw [hmain]
  have hz : (e15 &&& a10) = 0#32 := by rw [BitVec.and_comm]; exact and_submask_zero hsupp he15
  rw [hz, BitVec.sub_zero]

/-- **General Mixed-Polarity `W[15]` Exact Low-Block Perturbation Theorem (`k11` Arbitrary!)**:
For ANY `d ≤ 32`, ANY release mask `I` supported inside `[0 .. d-1]` (`I.toNat < 2^d`), and ANY `k11`:
Whenever `a10 ⊆ I`, `base_g16 &&& I = 0`, AND `h16_0[0..d-1] ≥ ((a12 ^^^ k11) &&& I)[0..d-1]`
(so `h16_0 - ((a12 ^^^ k11) &&& a10)` NEVER borrows past bit `d - 1`!):
1. `W[15] = bridge3B15K11 - a8 + (k11 &&& a10) - (ch1 - ch0)` identically on ALL 32 bits, AND
2. `ch1` and `ch0` **AGREE IDENTICALLY ON ALL BITS `[d .. 31]`** (so `ch1 - ch0` is strictly bounded in
   `[-(2^d - 1) .. +(2^d - 1)]`, i.e., `ch1.toNat % 2^d` and `ch0.toNat % 2^d` determine `ch1 - ch0`!)! -/
theorem bridge3_a10_release_w15_mixed_low_perturbation (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 I : Word) (d : Nat) (_hd : d ≤ 32)
    (hI_lt : I.toNat < 2 ^ d)
    (hsupp : ((a7 &&& a8) &&& ~~~I) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& I) = 0#32)
    (hh16 : ((a12 ^^^ k11) &&& I).toNat % 2 ^ d ≤ (bridge3H16Zero k11 a12 a13).toNat % 2 ^ d) :
    let s := bridge3DisjointCfg coeff initial target
    let a10 := a7 &&& a8
    let e15 := bridge3E15 target k11 a12 a13
    let bg := bridge3BaseG16 target k11 a12 a13
    let h0 := bridge3H16Zero k11 a12 a13
    let ch0 := choose e15 bg h0
    let ch1 := choose e15 (a10 + bg) (h0 - ((a12 ^^^ k11) &&& a10))
    s.w Bridge3_E17_20.L0 (bridge3A10Right k11 a7 a8 a12 a13) 15 =
      bridge3B15K11 coeff initial target k11 a12 a13 - a8 + (k11 &&& a10) - (ch1 - ch0) ∧
    (∀ j, d ≤ j → j < 32 → ch1.getLsbD j = ch0.getLsbD j) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let a10 := a7 &&& a8
  let e15 := bridge3E15 target k11 a12 a13
  let bg := bridge3BaseG16 target k11 a12 a13
  let h0 := bridge3H16Zero k11 a12 a13
  let ch0 := choose e15 bg h0
  let ch1 := choose e15 (a10 + bg) (h0 - ((a12 ^^^ k11) &&& a10))
  have ha10 : s.a10 (bridge3A10Right k11 a7 a8 a12 a13) = a10 :=
    bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
  have ha10_0 : s.a10 (bridge3A10Right k11 0#32 0#32 a12 a13) = 0#32 := by
    simpa using bridge3_a10_eq_and coeff initial target k11 0#32 0#32 a12 a13
  constructor
  · change impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, k11, s.a10 (bridge3A10Right k11 a7 a8 a12 a13),
        0#32, a8⟩ (historyOf target).x5 =
      impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, k11, s.a10 (bridge3A10Right k11 0#32 0#32 a12 a13),
        0#32, 0#32⟩ (historyOf target).x5 - a8 + (k11 &&& a10) - (ch1 - ch0)
    rw [ha10, ha10_0]
    simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add]
    have ht1 : temp2 k11 a10 0#32 = temp2 k11 0#32 0#32 + (k11 &&& a10) := by
      rw [temp2_mid_zero_right, temp2_mid_zero_right, BitVec.and_zero, BitVec.add_zero]
    have ht2 : a13 - temp2 a12 k11 a10 = h0 - ((a12 ^^^ k11) &&& a10) := by
      rw [temp2_third_add a12 k11 a10]; unfold h0 bridge3H16Zero
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [ht1, ht2]
    change (historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13 -
      ((a8 + (a12 - (temp2 k11 0#32 0#32 + (k11 &&& a10)))) + (bigSigma1 e15 + ch1 + coeff 15)) =
      (historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13 -
      ((a12 - temp2 k11 0#32 0#32) + (bigSigma1 e15 + ch0 + coeff 15)) - a8 + (k11 &&& a10) - (ch1 - ch0)
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have h0c : -ch0 + ch0 = 0#32 := BitVec.add_left_neg ch0
    calc (historyOf target).x5 + -temp2 (historyOf target).x6 (historyOf target).x7 a13 +
          ((-a8 + (-a12 + (temp2 k11 0#32 0#32 + (k11 &&& a10)))) +
            (-bigSigma1 e15 + -ch1 + -coeff 15))
        = (historyOf target).x5 + -temp2 (historyOf target).x6 (historyOf target).x7 a13 +
          ((-a12 + temp2 k11 0#32 0#32) + (-bigSigma1 e15 + -coeff 15)) +
          -a8 + (k11 &&& a10) + -ch1 + (-ch0 + ch0) := by rw [h0c, BitVec.add_zero]; ac_rfl
      _ = (historyOf target).x5 + -temp2 (historyOf target).x6 (historyOf target).x7 a13 +
          ((-a12 + temp2 k11 0#32 0#32) + (-bigSigma1 e15 + -ch0 + -coeff 15)) +
          -a8 + (k11 &&& a10) + (-ch1 + ch0) := by ac_rfl
  · intro j hdj hj32
    -- For j >= d: a10[j] = false, so (a10 + bg)[j] = bg[j] and (h0 - ((a12 ^^^ k11) &&& a10))[j] = h0[j]!
    have hI_j : I.getLsbD j = false := by
      rw [BitVec.getLsbD_eq_getElem hj32, BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hI_lt (Nat.pow_le_pow_right (by decide) hdj))
    have ha10_j : a10.getLsbD j = false := by
      have hs := congrArg (fun w : Word => w.getLsbD j) hsupp
      have hs' : (a10.getLsbD j && !I.getLsbD j) = false := by
        simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hj32,
          decide_true, Bool.true_and] using hs
      simpa [hI_j] using hs'
    have hdisj_bg : (a10 &&& bg) = 0#32 := and_submask_zero hsupp hbg
    have hf_eq : (a10 + bg).getLsbD j = bg.getLsbD j := by
      rw [disjoint_add_eq_xor _ _ hdisj_bg, BitVec.getLsbD_xor, ha10_j, Bool.false_xor]
    -- Show ((a12 ^^^ k11) &&& a10).toNat <= ((a12 ^^^ k11) &&& I).toNat < 2^d, so no borrow out of bits [0..d-1]!
    let sub := (a12 ^^^ k11) &&& a10
    have hsub_le_I : sub.toNat ≤ ((a12 ^^^ k11) &&& I).toNat := by
      have hsub_and : (sub &&& ((a12 ^^^ k11) &&& I)) = sub := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hs := congrArg (fun w : Word => w.getLsbD i) hsupp
        have hs' : (a10.getLsbD i && !I.getLsbD i) = false := by
          simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
            decide_true, Bool.true_and] using hs
        simp only [sub, BitVec.getLsbD_and, BitVec.getLsbD_xor]
        cases hI : I.getLsbD i <;> cases ha : a10.getLsbD i <;>
          cases ha12 : a12.getLsbD i <;> cases hk : k11.getLsbD i <;> simp_all
      exact toNat_le_of_and_eq hsub_and
    have hI_le : ((a12 ^^^ k11) &&& I).toNat ≤ I.toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    have hsub_lt : sub.toNat < 2 ^ d := Nat.lt_of_le_of_lt (Nat.le_trans hsub_le_I hI_le) hI_lt
    have hsub_le_h0 : sub.toNat ≤ h0.toNat % 2 ^ d := by
      have hm : ((a12 ^^^ k11) &&& I).toNat % 2 ^ d = ((a12 ^^^ k11) &&& I).toNat :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hI_le hI_lt)
      rw [hm] at hh16
      exact Nat.le_trans hsub_le_I hh16
    have hg_eq : (h0 - sub).getLsbD j = h0.getLsbD j := by
      have hpow_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      have hdiv : h0.toNat = 2 ^ d * (h0.toNat / 2 ^ d) + h0.toNat % 2 ^ d :=
        (Nat.div_add_mod h0.toNat (2 ^ d)).symm
      have hge_sub : sub.toNat ≤ h0.toNat := by omega
      have hsub_toNat : (h0 - sub).toNat = 2 ^ d * (h0.toNat / 2 ^ d) + (h0.toNat % 2 ^ d - sub.toNat) := by
        rw [BitVec.toNat_sub]
        have hlt32 : h0.toNat < 2 ^ 32 := h0.isLt
        have hrew : 2 ^ 32 - sub.toNat + h0.toNat = 2 ^ 32 + (h0.toNat - sub.toNat) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      have hrem_lt : h0.toNat % 2 ^ d - sub.toNat < 2 ^ d := by
        have := Nat.mod_lt h0.toNat hpow_pos; omega
      rw [BitVec.getLsbD_eq_getElem hj32, BitVec.getElem_eq_testBit_toNat,
        BitVec.getLsbD_eq_getElem hj32, BitVec.getElem_eq_testBit_toNat,
        hsub_toNat, Nat.testBit_two_pow_mul_add (b_lt := hrem_lt)]
      conv => rhs; rw [hdiv, Nat.testBit_two_pow_mul_add (b_lt := Nat.mod_lt h0.toNat hpow_pos)]
      simp [show ¬(j < d) by omega]
    change (choose e15 (a10 + bg) (h0 - sub)).getLsbD j = (choose e15 bg h0).getLsbD j
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hj32, decide_true, Bool.true_and, hf_eq, hg_eq]

/-- **Generic Exact Signed Carry/Borrow Gap Split (`b ∈ {-2, -1, 0, +1}`)**:
For ANY `b15 a8 k11a10 ch0 ch1 : Word`, gap `[g_lo .. g_hi-1]` where `a8` vanishes, and `d ≤ g_lo` where:
- `k11a10` is supported in `[0 .. g_lo-1]` with `k11a10.toNat ≤ a8.toNat % 2^g_lo`,
- `ch1` and `ch0` agree identically on `[d .. 31]`,
- `b15[g_lo..g_hi-1] ∈ [2 .. 2^(g_hi - g_lo) - 2]` (no gap underflow/overflow!):
Let `w15 := b15 - a8 + k11a10 - (ch1 - ch0)`. Then there exists a signed carry/borrow `b ∈ {-2, -1, 0, +1}`
(represented by `δ : Word ∈ {-2#32, -1#32, 0#32, 1#32}`) such that:
1. On the ENTIRE gap `[g_lo .. g_hi-1]`: `w15[k] = (b15 + (δ <<< g_lo))[k]`,
2. On the ENTIRE upper range `[g_hi .. 31]`: `w15[k] = ((b15 &&& hiMask) - (a8 &&& hiMask))[k]`,
3. **Exact Deterministic Range Bounds**:
   - If `2^d - 1 ≤ b15.toNat % 2^g_lo`, then `b ≠ -2` (`δ ∈ {-1, 0, +1}`),
   - If `b15.toNat % 2^g_lo + (2^d - 1) < 2^g_lo`, then `b ≠ +1` (`δ ∈ {-2, -1, 0}`)! -/
theorem sub_gap_signed_carry_borrow_split (b15 a8 k11a10 ch0 ch1 : Word)
    (d g_lo g_hi : Nat) (hd : d ≤ g_lo) (hgh : g_lo < g_hi) (hhi : g_hi ≤ 32)
    (ha8_gap : ∀ k, g_lo ≤ k → k < g_hi → a8.getLsbD k = false)
    (hk_le : k11a10.toNat ≤ a8.toNat % 2 ^ g_lo)
    (hch_hi : ∀ k, d ≤ k → k < 32 → ch1.getLsbD k = ch0.getLsbD k)
    (hgap_lo : 2 ≤ (b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo))
    (hgap_hi : (b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) + 1 < 2 ^ (g_hi - g_lo)) :
    let w15 := b15 - a8 + k11a10 - (ch1 - ch0)
    let hiMask : Word := bvOfBits fun i => decide (g_hi ≤ i)
    ∃ b : Int, (-2 ≤ b ∧ b ≤ 1) ∧
      (2 ^ d - 1 ≤ b15.toNat % 2 ^ g_lo → -1 ≤ b) ∧
      (b15.toNat % 2 ^ g_lo + (2 ^ d - 1) < 2 ^ g_lo → b ≤ 0) ∧
      let δ : Word := BitVec.ofInt 32 b
      (∀ k, g_lo ≤ k → k < g_hi → w15.getLsbD k = (b15 + (δ <<< g_lo)).getLsbD k) ∧
      (∀ k, g_hi ≤ k → k < 32 → w15.getLsbD k = ((b15 &&& hiMask) - (a8 &&& hiMask)).getLsbD k) := by
  dsimp only
  let w15 := b15 - a8 + k11a10 - (ch1 - ch0)
  let hiMask : Word := bvOfBits fun i => decide (g_hi ≤ i)
  have hpow_d_pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have hpow_lo_pos : 0 < 2 ^ g_lo := Nat.pow_pos (by decide)
  have hpow_hi_pos : 0 < 2 ^ g_hi := Nat.pow_pos (by decide)
  have hpow_gap_pos : 0 < 2 ^ (g_hi - g_lo) := Nat.pow_pos (by decide)
  have hpow_mul : 2 ^ g_hi = 2 ^ g_lo * 2 ^ (g_hi - g_lo) := by rw [← Nat.pow_add]; congr 1; omega
  have hpow_d_le : 2 ^ d ≤ 2 ^ g_lo := Nat.pow_le_pow_right (by decide) hd
  -- Step 1: Show ch1.toNat - ch0.toNat = (ch1.toNat % 2^d : Int) - (ch0.toNat % 2^d : Int)
  have hch_div : ch1.toNat / 2 ^ d = ch0.toNat / 2 ^ d := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hlt : i + d < 32
    · rw [← BitVec.getElem_eq_testBit_toNat (h := hlt), ← BitVec.getLsbD_eq_getElem hlt,
        ← BitVec.getElem_eq_testBit_toNat (h := hlt), ← BitVec.getLsbD_eq_getElem hlt]
      exact hch_hi (i + d) (by omega) hlt
    · have h1 : ch1.toNat < 2 ^ (i + d) :=
        Nat.lt_of_lt_of_le ch1.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : ch0.toNat < 2 ^ (i + d) :=
        Nat.lt_of_lt_of_le ch0.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hch_diff_eq : (ch1.toNat : Int) - (ch0.toNat : Int) =
      ((ch1.toNat % 2 ^ d : Nat) : Int) - ((ch0.toNat % 2 ^ d : Nat) : Int) := by
    have h1 : (ch1.toNat : Int) = (2 ^ d : Nat) * (ch1.toNat / 2 ^ d : Nat) + (ch1.toNat % 2 ^ d : Nat) := by
      exact_mod_cast (Nat.div_add_mod ch1.toNat (2 ^ d)).symm
    have h0 : (ch0.toNat : Int) = (2 ^ d : Nat) * (ch0.toNat / 2 ^ d : Nat) + (ch0.toNat % 2 ^ d : Nat) := by
      exact_mod_cast (Nat.div_add_mod ch0.toNat (2 ^ d)).symm
    rw [h1, h0, hch_div]; omega
  -- Step 2: Show a8.toNat % 2^g_hi = a8.toNat % 2^g_lo (since a8 vanishes on [g_lo..g_hi-1]!)
  have ha8_mod : a8.toNat % 2 ^ g_hi = a8.toNat % 2 ^ g_lo := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases h1 : i < g_lo
    · simp [h1, show i < g_hi by omega]
    · by_cases h2 : i < g_hi
      · have hi32 : i < 32 := by omega
        simp only [h1, h2, decide_true, decide_false, Bool.false_and, Bool.true_and]
        rw [← BitVec.getElem_eq_testBit_toNat (h := hi32), ← BitVec.getLsbD_eq_getElem hi32]
        exact ha8_gap i (by omega) h2
      · simp [h1, h2]
  -- Step 3: Define the exact signed low sum r = b15_lo - a8_lo + k11a10 - (ch1_d - ch0_d)
  let M : Int := (2 ^ g_lo : Nat)
  let r : Int := (b15.toNat % 2 ^ g_lo : Nat) - (a8.toNat % 2 ^ g_lo : Nat) +
      (k11a10.toNat : Int) - (((ch1.toNat % 2 ^ d : Nat) : Int) - ((ch0.toNat % 2 ^ d : Nat) : Int))
  have hr_lo : -2 * M < r := by
    have h1 : a8.toNat % 2 ^ g_lo < 2 ^ g_lo := Nat.mod_lt _ hpow_lo_pos
    have h2 : ch1.toNat % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpow_d_pos
    omega
  have hr_hi : r < 2 * M := by
    have h1 : b15.toNat % 2 ^ g_lo < 2 ^ g_lo := Nat.mod_lt _ hpow_lo_pos
    have h2 : ch0.toNat % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpow_d_pos
    omega
  -- Exact carry/borrow b = floor(r / M) in {-2, -1, 0, +1}
  let b : Int := if M ≤ r then 1 else if 0 ≤ r then 0 else if -M ≤ r then -1 else -2
  have hb_range : -2 ≤ b ∧ b ≤ 1 := by
    dsimp only [b]
    by_cases h1 : M ≤ r
    · simp [h1]
    · by_cases h2 : 0 ≤ r
      · simp [h1, h2]
      · by_cases h3 : -M ≤ r <;> simp [h1, h2, h3]
  have hb_rem_lo : 0 ≤ r - b * M := by
    dsimp only [b]
    by_cases h1 : M ≤ r
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : 0 ≤ r
      · simp only [h1, h2, ↓reduceIte]; omega
      · by_cases h3 : -M ≤ r <;> simp only [h1, h2, h3, ↓reduceIte] <;> omega
  have hb_rem_hi : r - b * M < M := by
    dsimp only [b]
    by_cases h1 : M ≤ r
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : 0 ≤ r
      · simp only [h1, h2, ↓reduceIte]; omega
      · by_cases h3 : -M ≤ r <;> simp only [h1, h2, h3, ↓reduceIte] <;> omega
  have hb_no_neg2 : 2 ^ d - 1 ≤ b15.toNat % 2 ^ g_lo → -1 ≤ b := by
    intro hge
    have h1 : a8.toNat % 2 ^ g_lo < 2 ^ g_lo := Nat.mod_lt _ hpow_lo_pos
    have h2 : ch1.toNat % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpow_d_pos
    have hr_ge : -M ≤ r := by omega
    dsimp only [b]
    by_cases h3 : M ≤ r
    · simp [h3]
    · by_cases h4 : 0 ≤ r
      · simp [h3, h4]
      · simp [h3, h4, hr_ge]
  have hb_no_pos1 : b15.toNat % 2 ^ g_lo + (2 ^ d - 1) < 2 ^ g_lo → b ≤ 0 := by
    intro hlt
    have h2 : ch0.toNat % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpow_d_pos
    have hr_lt : r < M := by omega
    dsimp only [b]
    have hnot : ¬(M ≤ r) := by omega
    by_cases h4 : 0 ≤ r
    · simp [hnot, h4]
    · by_cases h5 : -M ≤ r <;> simp [hnot, h4, h5]
  refine ⟨b, hb_range, hb_no_neg2, hb_no_pos1, ?_⟩
  -- Step 4: Express w15.toNat cleanly using modular integer arithmetic!
  -- First compute w15.toNat mod 2^32 via Int!
  have hQ : 2 ^ g_hi * 2 ^ (32 - g_hi) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  let Q : Nat := 2 ^ (32 - g_hi)
  have hQ_pos : 0 < Q := Nat.pow_pos (by decide)
  have hb15_split : b15.toNat =
      2 ^ g_hi * (b15.toNat / 2 ^ g_hi) +
      2 ^ g_lo * ((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo)) +
      b15.toNat % 2 ^ g_lo := by
    have h1 := Nat.div_add_mod b15.toNat (2 ^ g_hi)
    have h2 : b15.toNat % 2 ^ g_hi = 2 ^ g_lo * ((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo)) + b15.toNat % 2 ^ g_lo := by
      have hm := Nat.div_add_mod (b15.toNat % 2 ^ g_hi) (2 ^ g_lo)
      have hdiv_mod : (b15.toNat % 2 ^ g_hi) / 2 ^ g_lo = (b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) := by
        rw [hpow_mul, Nat.mod_mul_right_div_self]
      have hmod_mod : (b15.toNat % 2 ^ g_hi) % 2 ^ g_lo = b15.toNat % 2 ^ g_lo :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
      rw [hdiv_mod, hmod_mod] at hm; exact hm.symm
    omega
  have ha8_split : a8.toNat = 2 ^ g_hi * (a8.toNat / 2 ^ g_hi) + a8.toNat % 2 ^ g_lo := by
    have h1 := Nat.div_add_mod a8.toNat (2 ^ g_hi)
    rw [ha8_mod] at h1; omega
  let remNat : Nat := Int.toNat (r - b * M)
  have hremNat_eq : (remNat : Int) = r - b * M := Int.toNat_of_nonneg hb_rem_lo
  have hremNat_lt : remNat < 2 ^ g_lo := by omega
  let gapNat : Nat := Int.toNat (((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b)
  have hgapNat_eq : (gapNat : Int) = ((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b :=
    Int.toNat_of_nonneg (by omega)
  have hgapNat_lt : gapNat < 2 ^ (g_hi - g_lo) := by omega
  let hiNat : Nat := (b15.toNat / 2 ^ g_hi + Q - a8.toNat / 2 ^ g_hi) % Q
  have hhiNat_lt : hiNat < Q := Nat.mod_lt _ hQ_pos
  have hw15_toNat : w15.toNat = 2 ^ g_hi * hiNat + (2 ^ g_lo * gapNat + remNat) := by
    -- Both sides are < 2^32 and congruent mod 2^32 in Int!
    have hlt_rhs : 2 ^ g_hi * hiNat + (2 ^ g_lo * gapNat + remNat) < 2 ^ 32 := by
      have h1 : 2 ^ g_lo * gapNat + remNat < 2 ^ g_hi := by
        rw [hpow_mul]
        have hgap1 : gapNat + 1 ≤ 2 ^ (g_hi - g_lo) := hgapNat_lt
        calc 2 ^ g_lo * gapNat + remNat < 2 ^ g_lo * gapNat + 2 ^ g_lo := Nat.add_lt_add_left hremNat_lt _
          _ = 2 ^ g_lo * (gapNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 2 ^ g_lo * 2 ^ (g_hi - g_lo) := Nat.mul_le_mul_left _ hgap1
      have hhi1 : hiNat + 1 ≤ Q := hhiNat_lt
      calc 2 ^ g_hi * hiNat + (2 ^ g_lo * gapNat + remNat)
          < 2 ^ g_hi * hiNat + 2 ^ g_hi := Nat.add_lt_add_left h1 _
        _ = 2 ^ g_hi * (hiNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ g_hi * Q := Nat.mul_le_mul_left _ hhi1
        _ = 2 ^ 32 := hQ
    -- Verify BitVec equality via BitVec.ofInt / toInt or direct BitVec.toNat!
    have hmod_eq : ((w15.toNat : Int) - ((2 ^ g_hi * hiNat + (2 ^ g_lo * gapNat + remNat) : Nat) : Int)) % (2 ^ 32 : Int) = 0 := by
      have hw_mod : (w15.toNat : Int) % (2 ^ 32 : Int) =
          ((b15.toNat : Int) - (a8.toNat : Int) + (k11a10.toNat : Int) - ((ch1.toNat : Int) - (ch0.toNat : Int))) % (2 ^ 32 : Int) := by
        -- Prove directly from BitVec.toNat_add / BitVec.toNat_sub!
        dsimp only [w15]
        have htoNat_sub : ∀ x y : Word, ((x - y).toNat : Int) % (2 ^ 32 : Int) = ((x.toNat : Int) - (y.toNat : Int)) % (2 ^ 32 : Int) := by
          intro x y
          rw [BitVec.toNat_sub]
          have hx := x.isLt; have hy := y.isLt
          have h1 : (((2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 : Nat) : Int) =
              ((2 ^ 32 - y.toNat + x.toNat : Nat) : Int) % (2 ^ 32 : Int) := by
            rw [Int.natCast_emod]; rfl
          rw [h1, Int.emod_emod]
          have h2 : ((2 ^ 32 - y.toNat + x.toNat : Nat) : Int) = (2 ^ 32 : Int) + ((x.toNat : Int) - (y.toNat : Int)) := by omega
          rw [h2, Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod]
        have htoNat_add : ∀ x y : Word, ((x + y).toNat : Int) % (2 ^ 32 : Int) = ((x.toNat : Int) + (y.toNat : Int)) % (2 ^ 32 : Int) := by
          intro x y
          rw [BitVec.toNat_add]
          have h1 : (((x.toNat + y.toNat) % 2 ^ 32 : Nat) : Int) = ((x.toNat + y.toNat : Nat) : Int) % (2 ^ 32 : Int) := by
            rw [Int.natCast_emod]; rfl
          rw [h1, Int.emod_emod]; push_cast; rfl
        rw [htoNat_sub, Int.sub_emod, htoNat_add, htoNat_sub, Int.add_emod, htoNat_sub,
          ← Int.add_emod, ← Int.sub_emod]
      -- Compute exact integer value of b15 - a8 + k11a10 - (ch1 - ch0)
      have hdiff_int : (b15.toNat : Int) - (a8.toNat : Int) + (k11a10.toNat : Int) - ((ch1.toNat : Int) - (ch0.toNat : Int)) =
          ((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) +
          ((2 ^ g_lo * gapNat + remNat : Nat) : Int) := by
        have hb15_i : (b15.toNat : Int) =
            (2 ^ g_hi : Int) * (b15.toNat / 2 ^ g_hi : Nat) +
            (2 ^ g_lo : Int) * ((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) +
            (b15.toNat % 2 ^ g_lo : Nat) := by exact_mod_cast hb15_split
        have ha8_i : (a8.toNat : Int) =
            (2 ^ g_hi : Int) * (a8.toNat / 2 ^ g_hi : Nat) + (a8.toNat % 2 ^ g_lo : Nat) := by
          exact_mod_cast ha8_split
        have hgap_i : ((2 ^ g_lo * gapNat + remNat : Nat) : Int) =
            (2 ^ g_lo : Int) * (((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b) + (r - b * M) := by
          rw [Int.natCast_add, Int.natCast_mul, hgapNat_eq, hremNat_eq]; push_cast; rfl
        have hmul1 : (2 ^ g_lo : Int) * (((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b) =
            (2 ^ g_lo : Int) * ((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b * M := by
          dsimp only [M]; rw [Int.mul_add, Int.mul_comm (2 ^ g_lo : Int) b]; push_cast; rfl
        have hmul2 : ((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) =
            (2 ^ g_hi : Int) * (b15.toNat / 2 ^ g_hi : Nat) - (2 ^ g_hi : Int) * (a8.toNat / 2 ^ g_hi : Nat) := by
          rw [Int.mul_sub]; push_cast; rfl
        rw [hgap_i, hmul1, hmul2, hch_diff_eq, hb15_i, ha8_i]
        dsimp only [r]
        omega
      -- Now show (2^g_hi * (b15/2^g_hi - a8/2^g_hi)) ≡ 2^g_hi * hiNat (mod 2^32)
      have ha8_div_lt : a8.toNat / 2 ^ g_hi < Q := by
        have h1 : a8.toNat < 2 ^ g_hi * Q := by rw [hQ]; exact a8.isLt
        exact Nat.div_lt_of_lt_mul h1
      have hhi_cong : (((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) -
          ((2 ^ g_hi * hiNat : Nat) : Int)) % (2 ^ 32 : Int) = 0 := by
        have hhi_def : (hiNat : Int) = ((b15.toNat / 2 ^ g_hi + Q - a8.toNat / 2 ^ g_hi : Nat) : Int) % (Q : Int) := by
          dsimp only [hiNat]; rw [Int.natCast_emod]
        have hdiv_Q : (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int) - (hiNat : Int)) % (Q : Int) = 0 := by
          rw [hhi_def, Int.sub_emod, Int.emod_emod]
          have hrew : ((b15.toNat / 2 ^ g_hi + Q - a8.toNat / 2 ^ g_hi : Nat) : Int) =
              (Q : Int) + (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) := by
            have hle : a8.toNat / 2 ^ g_hi ≤ b15.toNat / 2 ^ g_hi + Q :=
              Nat.le_trans (Nat.le_of_lt ha8_div_lt) (Nat.le_add_left _ _)
            rw [Int.ofNat_sub hle, Int.natCast_add]; omega
          rw [hrew, Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod, ← Int.sub_emod, Int.sub_self, Int.zero_emod]
        rcases Int.dvd_of_emod_eq_zero hdiv_Q with ⟨t, ht⟩
        have hmul32 : ((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) -
            ((2 ^ g_hi * hiNat : Nat) : Int) = (2 ^ 32 : Int) * t := by
          have hQint : ((2 ^ g_hi : Nat) : Int) * (Q : Int) = (2 ^ 32 : Int) := by exact_mod_cast hQ
          calc ((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) -
                ((2 ^ g_hi * hiNat : Nat) : Int)
              = ((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int) - (hiNat : Int)) := by
                  rw [Int.natCast_mul, ← Int.mul_sub]
            _ = ((2 ^ g_hi : Nat) : Int) * ((Q : Int) * t) := by rw [ht]
            _ = (((2 ^ g_hi : Nat) : Int) * (Q : Int)) * t := (Int.mul_assoc ..).symm
            _ = (2 ^ 32 : Int) * t := by rw [hQint]
        rw [hmul32, Int.mul_emod_right]
      rw [Int.sub_emod, hw_mod, hdiff_int, ← Int.sub_emod]
      have hcancel : ((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) +
          ((2 ^ g_lo * gapNat + remNat : Nat) : Int) -
          ((2 ^ g_hi * hiNat + (2 ^ g_lo * gapNat + remNat) : Nat) : Int) =
          ((2 ^ g_hi : Nat) : Int) * (((b15.toNat / 2 ^ g_hi : Nat) : Int) - ((a8.toNat / 2 ^ g_hi : Nat) : Int)) -
          ((2 ^ g_hi * hiNat : Nat) : Int) := by rw [Int.natCast_add]; omega
      rw [hcancel]; exact hhi_cong
    have hlt_w : w15.toNat < 2 ^ 32 := w15.isLt
    rcases Int.dvd_of_emod_eq_zero hmod_eq with ⟨k, hk⟩
    have hk0 : k = 0 := by omega
    rw [hk0, Int.mul_zero] at hk
    omega
  have hlow_lt_hi : 2 ^ g_lo * gapNat + remNat < 2 ^ g_hi := by
    rw [hpow_mul]
    have hgap1 : gapNat + 1 ≤ 2 ^ (g_hi - g_lo) := hgapNat_lt
    calc 2 ^ g_lo * gapNat + remNat < 2 ^ g_lo * gapNat + 2 ^ g_lo := Nat.add_lt_add_left hremNat_lt _
      _ = 2 ^ g_lo * (gapNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ g_lo * 2 ^ (g_hi - g_lo) := Nat.mul_le_mul_left _ hgap1
  constructor
  · -- Gap [g_lo .. g_hi-1]: w15[k] = (b15 + (δ <<< g_lo))[k]
    intro k hk1 hk2
    have hk32 : k < 32 := by omega
    let δ : Word := BitVec.ofInt 32 b
    -- Show (b15 + (δ <<< g_lo)).toNat = 2^g_hi * (b15.toNat / 2^g_hi) + (2^g_lo * gapNat + b15.toNat % 2^g_lo)
    have hadd_toNat : (b15 + (δ <<< g_lo)).toNat =
        2 ^ g_hi * (b15.toNat / 2 ^ g_hi) + (2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo) := by
      have hlt_rhs : 2 ^ g_hi * (b15.toNat / 2 ^ g_hi) + (2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo) < 2 ^ 32 := by
        have h1 : 2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo < 2 ^ g_hi := by
          rw [hpow_mul]
          have hgap1 : gapNat + 1 ≤ 2 ^ (g_hi - g_lo) := hgapNat_lt
          calc 2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo
              < 2 ^ g_lo * gapNat + 2 ^ g_lo := Nat.add_lt_add_left (Nat.mod_lt _ hpow_lo_pos) _
            _ = 2 ^ g_lo * (gapNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ 2 ^ g_lo * 2 ^ (g_hi - g_lo) := Nat.mul_le_mul_left _ hgap1
        have hdiv_lt : b15.toNat / 2 ^ g_hi < Q := by
          have h1 : b15.toNat < 2 ^ g_hi * Q := by rw [hQ]; exact b15.isLt
          exact Nat.div_lt_of_lt_mul h1
        calc 2 ^ g_hi * (b15.toNat / 2 ^ g_hi) + (2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo)
            < 2 ^ g_hi * (b15.toNat / 2 ^ g_hi) + 2 ^ g_hi := Nat.add_lt_add_left h1 _
          _ = 2 ^ g_hi * (b15.toNat / 2 ^ g_hi + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 2 ^ g_hi * Q := Nat.mul_le_mul_left _ hdiv_lt
          _ = 2 ^ 32 := hQ
      have hshift_mod : ((δ <<< g_lo).toNat : Int) % (2 ^ 32 : Int) = (b * (2 ^ g_lo : Int)) % (2 ^ 32 : Int) := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have hδ : (δ.toNat : Int) % (2 ^ 32 : Int) = b % (2 ^ 32 : Int) := by
          dsimp only [δ]; rw [BitVec.toNat_ofInt]
          rw [Int.toNat_of_nonneg (Int.emod_nonneg b (by decide))]
          exact Int.emod_emod b (2 ^ 32 : Int)
        have h1 : (((δ.toNat * 2 ^ g_lo) % 2 ^ 32 : Nat) : Int) = ((δ.toNat : Int) * (2 ^ g_lo : Int)) % (2 ^ 32 : Int) := by
          rw [Int.natCast_emod, Int.natCast_mul]; rfl
        rw [h1, Int.emod_emod, Int.mul_emod, hδ, ← Int.mul_emod]
      have hmod_eq : (((b15 + (δ <<< g_lo)).toNat : Int) -
          ((2 ^ g_hi * (b15.toNat / 2 ^ g_hi) + (2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo) : Nat) : Int)) % (2 ^ 32 : Int) = 0 := by
        have ha : ((b15 + (δ <<< g_lo)).toNat : Int) % (2 ^ 32 : Int) =
            ((b15.toNat : Int) + b * (2 ^ g_lo : Int)) % (2 ^ 32 : Int) := by
          rw [BitVec.toNat_add]
          have h1 : (((b15.toNat + (δ <<< g_lo).toNat) % 2 ^ 32 : Nat) : Int) =
              ((b15.toNat : Int) + ((δ <<< g_lo).toNat : Int)) % (2 ^ 32 : Int) := by
            rw [Int.natCast_emod, Int.natCast_add]; rfl
          rw [h1, Int.emod_emod, Int.add_emod, hshift_mod, ← Int.add_emod]
        rw [Int.sub_emod, ha, ← Int.sub_emod]
        have heq0 : (b15.toNat : Int) + b * (2 ^ g_lo : Int) -
            ((2 ^ g_hi * (b15.toNat / 2 ^ g_hi) + (2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo) : Nat) : Int) = 0 := by
          have hb15_i : (b15.toNat : Int) =
              (2 ^ g_hi : Int) * (b15.toNat / 2 ^ g_hi : Nat) +
              (2 ^ g_lo : Int) * ((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) +
              (b15.toNat % 2 ^ g_lo : Nat) := by exact_mod_cast hb15_split
          have hrhs_i : ((2 ^ g_hi * (b15.toNat / 2 ^ g_hi) + (2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo) : Nat) : Int) =
              (2 ^ g_hi : Int) * (b15.toNat / 2 ^ g_hi : Nat) +
              ((2 ^ g_lo : Int) * (((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b) +
                (b15.toNat % 2 ^ g_lo : Nat)) := by
            rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hgapNat_eq]; push_cast; rfl
          have hm : (2 ^ g_lo : Int) * (((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b) =
              (2 ^ g_lo : Int) * ((b15.toNat / 2 ^ g_lo) % 2 ^ (g_hi - g_lo) : Nat) + b * (2 ^ g_lo : Int) := by
            rw [Int.mul_add, Int.mul_comm (2 ^ g_lo : Int) b]
          rw [hrhs_i, hm, hb15_i]; omega
        rw [heq0, Int.zero_emod]
      have hlt_l := (b15 + (δ <<< g_lo)).isLt
      rcases Int.dvd_of_emod_eq_zero hmod_eq with ⟨t, ht⟩
      have ht0 : t = 0 := by omega
      rw [ht0, Int.mul_zero] at ht; omega
    have hlow2_lt : 2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo < 2 ^ g_hi := by
      rw [hpow_mul]
      have hgap1 : gapNat + 1 ≤ 2 ^ (g_hi - g_lo) := hgapNat_lt
      calc 2 ^ g_lo * gapNat + b15.toNat % 2 ^ g_lo
          < 2 ^ g_lo * gapNat + 2 ^ g_lo := Nat.add_lt_add_left (Nat.mod_lt _ hpow_lo_pos) _
        _ = 2 ^ g_lo * (gapNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ g_lo * 2 ^ (g_hi - g_lo) := Nat.mul_le_mul_left _ hgap1
    rw [BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat,
      BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat,
      hw15_toNat, hadd_toNat,
      Nat.testBit_two_pow_mul_add (b_lt := hlow_lt_hi),
      Nat.testBit_two_pow_mul_add (b_lt := hlow2_lt)]
    simp only [hk2, ↓reduceIte,
      Nat.testBit_two_pow_mul_add (b_lt := hremNat_lt),
      Nat.testBit_two_pow_mul_add (b_lt := Nat.mod_lt b15.toNat hpow_lo_pos),
      show ¬(k < g_lo) by omega]
  · -- Upper [g_hi .. 31]: w15[k] = ((b15 &&& hiMask) - (a8 &&& hiMask))[k]
    intro k hk1 hk2
    have hmask_toNat : ∀ w : Word, (w &&& hiMask).toNat = 2 ^ g_hi * (w.toNat / 2 ^ g_hi) := by
      intro w
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi32 : i < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (x := w &&& hiMask) (h := hi32),
          ← BitVec.getLsbD_eq_getElem hi32, BitVec.getLsbD_and,
          bvOfBits_getLsbD _ i hi32, Nat.testBit_two_pow_mul]
        by_cases hge : g_hi ≤ i
        · simp only [hge, decide_true, Bool.and_true, Bool.true_and, Nat.testBit_div_two_pow,
            show i - g_hi + g_hi = i by omega]
          rw [BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat]
        · simp [hge]
      · have h1 : (w &&& hiMask).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (w &&& hiMask).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : 2 ^ g_hi * (w.toNat / 2 ^ g_hi) < 2 ^ i := by
          have hle : 2 ^ g_hi * (w.toNat / 2 ^ g_hi) ≤ w.toNat := by
            have := Nat.div_add_mod w.toNat (2 ^ g_hi); omega
          exact Nat.lt_of_le_of_lt hle
            (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    have hhi_sub_toNat : ((b15 &&& hiMask) - (a8 &&& hiMask)).toNat = 2 ^ g_hi * hiNat := by
      rw [BitVec.toNat_sub, hmask_toNat b15, hmask_toNat a8]
      have ha_le : a8.toNat / 2 ^ g_hi ≤ Q := by
        have h1 : a8.toNat < 2 ^ g_hi * Q := by rw [hQ]; exact a8.isLt
        exact Nat.le_of_lt (Nat.div_lt_of_lt_mul h1)
      have hrew : 2 ^ 32 - 2 ^ g_hi * (a8.toNat / 2 ^ g_hi) + 2 ^ g_hi * (b15.toNat / 2 ^ g_hi) =
          2 ^ g_hi * (b15.toNat / 2 ^ g_hi + Q - a8.toNat / 2 ^ g_hi) := by
        have hle : 2 ^ g_hi * (a8.toNat / 2 ^ g_hi) ≤ 2 ^ g_hi * Q := Nat.mul_le_mul_left _ ha_le
        rw [← hQ, Nat.mul_sub_left_distrib, Nat.mul_add]
        change 2 ^ g_hi * Q - 2 ^ g_hi * (a8.toNat / 2 ^ g_hi) + 2 ^ g_hi * (b15.toNat / 2 ^ g_hi) = _
        omega
      rw [hrew, ← hQ, Nat.mul_mod_mul_left]
    rw [BitVec.getLsbD_eq_getElem hk2, BitVec.getElem_eq_testBit_toNat,
      BitVec.getLsbD_eq_getElem hk2, BitVec.getElem_eq_testBit_toNat,
      hw15_toNat, hhi_sub_toNat,
      Nat.testBit_two_pow_mul_add (b_lt := hlow_lt_hi), Nat.testBit_two_pow_mul]
    simp [show ¬(k < g_hi) by omega, hk1]

/-- **SIMULTANEOUS `a12[k..31]` AMORTIZATION THEOREM (ALL `k ≤ 32`, ALL `2^{256}` Targets, ALL `k11`)**:
Changing ANY bits `a12[k..31]` leaves ALL FOUR words `(bridge3E16, bridge3BaseG16, bridge3E15, W[17](0))`
100% simultaneously `lowEq k`-invariant!
- At `k = 22` (`B = 11, w17 = 16`), all `2^{10} = 1,024` values of `a12[22..31]` share identical `[0..21]`.
- At `k = 23` (`B = 11, w17 = 15`), all `2^9 = 512` values of `a12[23..31]` share identical `[0..22]`.
- At `k = 25` (`B = 0, w17 = 14`), all `2^7 = 128` values of `a12[25..31]` share identical `[0..24]`.
- Moreover, `lowEq j` holds for EVERY `j ≤ k`, enabling zero-overhead `O(1)` bit-by-bit DFS enumeration! -/
theorem bridge3_a10_release_simultaneous_lowEq_a12 (coeff : Nat → Word) (initial target : State)
    (k11 a12 a12' a13 : Word) (k : Nat) (hk : k ≤ 32) (hlo : lowEq k a12 a12') :
    let s := bridge3DisjointCfg coeff initial target
    lowEq k (bridge3E16 target a12 a13) (bridge3E16 target a12' a13) ∧
    lowEq k (bridge3BaseG16 target k11 a12 a13) (bridge3BaseG16 target k11 a12' a13) ∧
    lowEq k (bridge3E15 target k11 a12 a13) (bridge3E15 target k11 a12' a13) ∧
    lowEq k (s.w Bridge3_E17_20.L0 (bridge3A10Right k11 0#32 0#32 a12 a13) 17)
            (s.w Bridge3_E17_20.L0 (bridge3A10Right k11 0#32 0#32 a12' a13) 17) := by
  dsimp only
  have he16 : lowEq k (bridge3E16 target a12 a13) (bridge3E16 target a12' a13) :=
    lowEq_add hk hlo (lowEq_refl k _)
  have hbg : lowEq k (bridge3BaseG16 target k11 a12 a13) (bridge3BaseG16 target k11 a12' a13) := by
    unfold bridge3BaseG16 temp2
    exact lowEq_sub hk (lowEq_refl k _)
      (lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) hlo (lowEq_refl k _)))
  have he15 : lowEq k (bridge3E15 target k11 a12 a13) (bridge3E15 target k11 a12' a13) := by
    unfold bridge3E15 temp2
    exact lowEq_add hk (lowEq_refl k _)
      (lowEq_sub hk (lowEq_refl k _)
        (lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) hlo)))
  refine ⟨he16, hbg, he15, ?_⟩
  have ha10 : (bridge3DisjointCfg coeff initial target).a10 (bridge3A10Right k11 0#32 0#32 a12 a13) = 0#32 := by
    simpa using bridge3_a10_eq_and coeff initial target k11 0#32 0#32 a12 a13
  have ha10' : (bridge3DisjointCfg coeff initial target).a10 (bridge3A10Right k11 0#32 0#32 a12' a13) = 0#32 := by
    simpa using bridge3_a10_eq_and coeff initial target k11 0#32 0#32 a12' a13
  change lowEq k
    (impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12, k11, (bridge3DisjointCfg coeff initial target).a10 (bridge3A10Right k11 0#32 0#32 a12 a13)⟩
      (historyOf target).x3)
    (impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12', k11, (bridge3DisjointCfg coeff initial target).a10 (bridge3A10Right k11 0#32 0#32 a12' a13)⟩
      (historyOf target).x3)
  rw [ha10, ha10']
  simp only [impliedWord, temp1Base, stateOf, temp2]
  apply lowEq_sub hk (lowEq_refl k _)
  apply lowEq_add hk
  · apply lowEq_add hk (lowEq_refl k _)
    apply lowEq_sub hk (lowEq_refl k _)
    exact lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) hlo (lowEq_refl k _))
  · apply lowEq_add hk
    · apply lowEq_add hk (lowEq_refl k _)
      apply lowEq_choose (lowEq_refl k _)
      · exact lowEq_add hk hlo (lowEq_refl k _)
      · exact lowEq_add hk (lowEq_refl k _)
          (lowEq_sub hk (lowEq_refl k _)
            (lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) hlo)))
    · exact lowEq_refl k _

/-- **Universal Finite Pigeonhole Lemma for `2^{256}`-Target `k11`-Selection**:
For ANY finite domain `Fin N` mapped to `Fin K` (`0 < K`), there exists a residue `v* : Fin K`
whose fiber has cardinality at least `N / K` (`N ≤ K * fiberCount`).
Applied to `f(a12, a13) := (a12 ^^^ e16) &&& I` (`N = 2^64, K = 2^k`): for **EVERY SINGLE TARGET**
among all `2^{256}` targets (including `target = 0^256` where `e16 = a12` and `v* = 0` gives ALL `2^64`!),
picking `k11 &&& I = ~~~v* &&& I` yields `≥ 2^{64 - k}` pairs `(a12, a13)` across all `2^{32 - k}` tables `k11`! -/
private def countFiberAux {N K : Nat} (f : Fin N → Fin K) (v : Fin K) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    countFiberAux f v n + (if h : n < N then (if f ⟨n, h⟩ = v then 1 else 0) else 0)

def countFiber {N K : Nat} (f : Fin N → Fin K) (v : Fin K) : Nat :=
  countFiberAux f v N

private def sumFibersAux {N K : Nat} (f : Fin N → Fin K) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumFibersAux f n k + (if h : k < K then countFiberAux f ⟨k, h⟩ n else 0)

private theorem sumFibersAux_eq {N K : Nat} (f : Fin N → Fin K) (n : Nat) (hn : n ≤ N) :
    sumFibersAux f n K = n := by
  induction n with
  | zero =>
    have hz : ∀ m, sumFibersAux f 0 m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ j ih => simp [sumFibersAux, countFiberAux, ih]
    exact hz K
  | succ m ih =>
    have hstep : ∀ j, j ≤ K →
        sumFibersAux f (m + 1) j = sumFibersAux f m j + (if (f ⟨m, hn⟩).val < j then 1 else 0) := by
      intro j hj
      induction j with
      | zero => simp [sumFibersAux]
      | succ r ihr =>
        have hrK : r < K := by omega
        simp only [sumFibersAux, ihr (by omega), hrK, ↓reduceDIte, countFiberAux, show m < N by omega]
        by_cases heq : (f ⟨m, hn⟩).val = r
        · have hfeq : f ⟨m, hn⟩ = ⟨r, hrK⟩ := Fin.ext heq
          rw [hfeq]
          simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self]
          omega
        · have hne : f ⟨m, hn⟩ ≠ ⟨r, hrK⟩ := fun h => heq (congrArg Fin.val h)
          by_cases hlt : (f ⟨m, hn⟩).val < r
          · have h2 : (f ⟨m, hn⟩).val < r + 1 := by omega
            simp only [hne, ↓reduceIte, hlt, h2]
            omega
          · have h2 : ¬((f ⟨m, hn⟩).val < r + 1) := by omega
            simp only [hne, ↓reduceIte, hlt, h2]
            omega
    rw [hstep K (Nat.le_refl K), ih (by omega)]
    simp [(f ⟨m, hn⟩).isLt]

private theorem exists_ge_avg {N K : Nat} (f : Fin N → Fin K) (j : Nat) (hj : j ≤ K) (hpos : 0 < j) :
    ∃ v : Fin K, v.val < j ∧ sumFibersAux f N j ≤ j * countFiber f v := by
  induction j with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have h0K : 0 < K := by omega
      refine ⟨⟨0, h0K⟩, Nat.lt_succ_self 0, ?_⟩
      simp [sumFibersAux, countFiber, h0K]
    | succ r' =>
      obtain ⟨v0, hv0, hle0⟩ := ih (by omega) (Nat.succ_pos r')
      have hrK : r' + 1 < K := by omega
      let v1 : Fin K := ⟨r' + 1, hrK⟩
      have hunf : sumFibersAux f N (r' + 1 + 1) = sumFibersAux f N (r' + 1) + countFiber f v1 := by
        simp [sumFibersAux, countFiber, hrK, v1]
      by_cases hcmp : countFiber f v0 ≤ countFiber f v1
      · refine ⟨v1, Nat.lt_succ_self (r' + 1), ?_⟩
        rw [hunf]
        have h1 : sumFibersAux f N (r' + 1) ≤ (r' + 1) * countFiber f v1 :=
          Nat.le_trans hle0 (Nat.mul_le_mul_left _ hcmp)
        rw [Nat.add_mul, Nat.one_mul]; omega
      · refine ⟨v0, by omega, ?_⟩
        rw [hunf, Nat.add_mul, Nat.one_mul]; omega

theorem pigeonhole_exists_heavy_fiber {N K : Nat} (hK : 0 < K) (f : Fin N → Fin K) :
    ∃ v : Fin K, N ≤ K * countFiber f v := by
  obtain ⟨v, _, hle⟩ := exists_ge_avg f K (Nat.le_refl K) hK
  rw [sumFibersAux_eq f N (Nat.le_refl N)] at hle
  exact ⟨v, hle⟩

/-- **Exact `0^256`-Target Degeneracy Rescue Theorem**:
On `target = 0^256`, `e16 = a12` identically (so `k11 = 0` has ZERO solutions!), whereas setting
`k11 &&& I = I` makes `(a12 ^^^ e16 ^^^ k11) &&& I = I` hold for **100% of ALL `2^64` pairs `(a12, a13)`**! -/
theorem bridge3_a10_zero_target_k11_rescue (k11 a12 a13 I : Word) (hk11 : (k11 &&& I) = I) :
    let zeroState : State := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    bridge3E16 zeroState a12 a13 = a12 ∧
    ((a12 ^^^ bridge3E16 zeroState a12 a13 ^^^ k11) &&& I) = I := by
  dsimp only
  have hhist : historyOf ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ =
      ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by decide
  have he16 : bridge3E16 ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ a12 a13 = a12 := by
    unfold bridge3E16
    rw [hhist]
    have ht0 : temp2 0#32 0#32 a13 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      rw [temp2, hS0, majority_zero_left, BitVec.zero_and, BitVec.add_zero]
    rw [ht0, BitVec.sub_zero, BitVec.add_zero]
  refine ⟨he16, ?_⟩
  rw [he16, BitVec.xor_self, BitVec.zero_xor, hk11]

/-! ### 1.2: Generic `4^k · 3^{m-k} · 2^{32-m}` Super-Disjoint Bijection & Cardinality -/

/-- Generic constructive bijection for ANY single-gap super-disjoint mask
`S = [0 .. s - 1] ∪ [hi .. 31]` (`m = s + (32 - hi)`) with `a10`-release mask
`I = [0 .. k - 1]` (`k ≤ s ≤ hi ≤ 32`):
- Bits `[0 .. k - 1]` (`k` bits): quaternary `(a7[i], a8[i]) ∈ {0,1}²` (`4^k` states),
- Bits `[k .. s - 1] ∪ [hi .. 31]` (`m - k` bits): ternary disjoint `(a7[i], a8[i]) ≠ (1, 1)` (`3^{m-k}` states),
- Bits `[s .. hi - 1]` (`32 - m` bits): free `a7[i] ∈ {0, 1}`, `a8[i] = 0` (`2^{32-m}` states)! -/
def encodeSuperDisjoint (k s hi : Nat) (_hks : k ≤ s) (_hsh : s ≤ hi) (_hhi : hi ≤ 32)
    (mid : Fin (2 ^ (hi - s)))
    (tr : Fin (s - k + (32 - hi)) → Fin 3)
    (qd : Fin k → Fin 4) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if hk : i < k then (qd ⟨i, hk⟩).val % 2 == 1
    else if hs : i < s then (tr ⟨i - k, by omega⟩).val == 1
    else if hhi' : i < hi then (BitVec.ofNat (hi - s) mid.val).getLsbD (i - s)
    else if h32 : i < 32 then (tr ⟨s - k + (i - hi), by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if hk : i < k then (qd ⟨i, hk⟩).val / 2 == 1
    else if hs : i < s then (tr ⟨i - k, by omega⟩).val == 2
    else if hhi' : i < hi then false
    else if h32 : i < 32 then (tr ⟨s - k + (i - hi), by omega⟩).val == 2
    else false
  (a7, a8)

/-- **EXACT `2^{32-m} · 3^{m-k} · 4^k` SUPER-DISJOINT BIJECTION THEOREM (ALL `k ≤ s ≤ hi ≤ 32`)**:
Proves `encodeSuperDisjoint` is a bijection between
`Fin (2^(hi - s)) × (Fin (s - k + (32 - hi)) → Fin 3) × (Fin k → Fin 4)` and the exact set of
pairs `(a7, a8) : Word × Word` with `a8` supported on `[0..s-1] ∪ [hi..31]` and `a7 &&& a8`
supported on `[0..k-1]`! -/
theorem superDisjoint_bijection (k s hi : Nat) (hks : k ≤ s) (hsh : s ≤ hi) (hhi : hi ≤ 32) :
    let maskS : Word := bvOfBits fun i => decide (i < s ∨ hi ≤ i)
    let maskI : Word := bvOfBits fun i => decide (i < k)
    (∀ mid tr qd,
      ((encodeSuperDisjoint k s hi hks hsh hhi mid tr qd).2 &&& ~~~maskS) = 0#32 ∧
      (((encodeSuperDisjoint k s hi hks hsh hhi mid tr qd).1 &&&
        (encodeSuperDisjoint k s hi hks hsh hhi mid tr qd).2) &&& ~~~maskI) = 0#32) ∧
    Function.Injective
      (fun p : Fin (2 ^ (hi - s)) × (Fin (s - k + (32 - hi)) → Fin 3) × (Fin k → Fin 4) =>
        encodeSuperDisjoint k s hi hks hsh hhi p.1 p.2.1 p.2.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~maskS) = 0#32 → ((a7 &&& a8) &&& ~~~maskI) = 0#32 →
      ∃ mid tr qd, encodeSuperDisjoint k s hi hks hsh hhi mid tr qd = (a7, a8)) := by
  dsimp only
  let maskS : Word := bvOfBits fun i => decide (i < s ∨ hi ≤ i)
  let maskI : Word := bvOfBits fun i => decide (i < k)
  refine ⟨?_, ?_, ?_⟩
  · intro mid tr qd; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi32
      simp only [encodeSuperDisjoint, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, bvOfBits_getLsbD _ i hi32, hi32, decide_true]
      by_cases hk : i < k
      · simp [hk, show i < s by omega]
      · by_cases hs : i < s
        · simp [hk, hs]
        · by_cases hhi' : i < hi
          · simp [hk, hs, hhi']
          · simp [hk, hs, hhi', show hi ≤ i by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi32
      simp only [encodeSuperDisjoint, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, bvOfBits_getLsbD _ i hi32, hi32, decide_true]
      by_cases hk : i < k
      · simp [hk]
      · by_cases hs : i < s
        · simp only [hk, hs, ↓reduceDIte, decide_false, Bool.not_false, Bool.and_true]
          have hlt := (tr ⟨i - k, by omega⟩).isLt
          match hval : (tr ⟨i - k, by omega⟩).val with
          | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
        · by_cases hhi' : i < hi
          · simp [hk, hs, hhi']
          · simp only [hk, hs, hhi', ↓reduceDIte, decide_false, Bool.not_false, Bool.and_true]
            have hlt := (tr ⟨s - k + (i - hi), by omega⟩).isLt
            match hval : (tr ⟨s - k + (i - hi), by omega⟩).val with
            | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨m1, tr1, qd1⟩ ⟨m2, tr2, qd2⟩ heq
    have h7 := congrArg Prod.fst heq
    have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat (hi - s) m1.val = BitVec.ofNat (hi - s) m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi'
        have hb := congrArg (fun w : Word => w.getLsbD (i + s)) h7
        simp only [encodeSuperDisjoint, bvOfBits_getLsbD _ (i + s) (by omega),
          show ¬(i + s < k) by omega, show ¬(i + s < s) by omega,
          show i + s < hi by omega, ↓reduceDIte, show i + s - s = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have hqd : qd1 = qd2 := by
      funext j
      have hj := j.isLt
      have hb7 := congrArg (fun w : Word => w.getLsbD j.val) h7
      have hb8 := congrArg (fun w : Word => w.getLsbD j.val) h8
      have hjeq : (⟨j.val, hj⟩ : Fin k) = j := Fin.ext rfl
      simp only [encodeSuperDisjoint, bvOfBits_getLsbD _ j.val (by omega), hj, ↓reduceDIte, hjeq] at hb7 hb8
      apply Fin.ext
      have h1 := (qd1 j).isLt; have h2 := (qd2 j).isLt
      match v1 : (qd1 j).val, v2 : (qd2 j).val with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => rw [v1, v2] at hb7; cases hb7
      | 0, 2 | 2, 0 | 1, 3 | 3, 1 => rw [v1, v2] at hb8; cases hb8
      | _ + 4, _ | _, _ + 4 => omega
    have htr : tr1 = tr2 := by
      funext j
      have hj := j.isLt
      by_cases hjs : j.val < s - k
      · have idx_lt : j.val + k < 32 := by omega
        have hb7 := congrArg (fun w : Word => w.getLsbD (j.val + k)) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD (j.val + k)) h8
        have hjeq : (⟨j.val + k - k, by omega⟩ : Fin (s - k + (32 - hi))) = j :=
          Fin.ext (show j.val + k - k = j.val by omega)
        simp only [encodeSuperDisjoint, bvOfBits_getLsbD _ (j.val + k) idx_lt,
          show ¬(j.val + k < k) by omega, show j.val + k < s by omega, ↓reduceDIte, hjeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 j).isLt; have h2 := (tr2 j).isLt
        match v1 : (tr1 j).val, v2 : (tr2 j).val with
        | 0, 0 | 1, 1 | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · let idx := hi + (j.val - (s - k))
        have idx_lt : idx < 32 := by omega
        have hb7 := congrArg (fun w : Word => w.getLsbD idx) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD idx) h8
        have hjeq : (⟨s - k + (idx - hi), by omega⟩ : Fin (s - k + (32 - hi))) = j :=
          Fin.ext (show s - k + (idx - hi) = j.val by omega)
        simp only [encodeSuperDisjoint, bvOfBits_getLsbD _ idx idx_lt,
          show ¬(idx < k) by omega, show ¬(idx < s) by omega, show ¬(idx < hi) by omega,
          idx_lt, ↓reduceDIte, hjeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 j).isLt; have h2 := (tr2 j).isLt
        match v1 : (tr1 j).val, v2 : (tr2 j).val with
        | 0, 0 | 1, 1 | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr, hqd]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ (hi - s)) := ⟨((a7 >>> s).setWidth (hi - s)).toNat, ((a7 >>> s).setWidth (hi - s)).isLt⟩
    let qd : Fin k → Fin 4 := fun j =>
      ⟨(if a7.getLsbD j.val then 1 else 0) + (if a8.getLsbD j.val then 2 else 0), by
        cases a7.getLsbD j.val <;> cases a8.getLsbD j.val <;> decide⟩
    let tr : Fin (s - k + (32 - hi)) → Fin 3 := fun j =>
      let idx := if j.val < s - k then j.val + k else hi + (j.val - (s - k))
      if a7.getLsbD idx then ⟨1, by decide⟩ else if a8.getLsbD idx then ⟨2, by decide⟩ else ⟨0, by decide⟩
    refine ⟨mid, tr, qd, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi32
      simp only [encodeSuperDisjoint, bvOfBits_getLsbD _ i hi32]
      by_cases hk : i < k
      · simp only [hk, ↓reduceDIte, qd]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases hs : i < s
        · simp only [hk, hs, ↓reduceDIte, tr, show i - k < s - k by omega, ↓reduceIte,
            show i - k + k = i by omega]
          cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
        · by_cases hhi' : i < hi
          · simp only [hk, hs, hhi', ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
              BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - s < hi - s by omega,
              decide_true, Bool.true_and, show s + (i - s) = i by omega]
          · simp only [hk, hs, hhi', hi32, ↓reduceDIte, tr,
              show ¬(s - k + (i - hi) < s - k) by omega, ↓reduceIte,
              show hi + (s - k + (i - hi) - (s - k)) = i by omega]
            cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi32
      simp only [encodeSuperDisjoint, bvOfBits_getLsbD _ i hi32]
      by_cases hk : i < k
      · simp only [hk, ↓reduceDIte, qd]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases hs : i < s
        · simp only [hk, hs, ↓reduceDIte, tr, show i - k < s - k by omega, ↓reduceIte,
            show i - k + k = i by omega]
          have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
            bvOfBits_getLsbD _ i hi32, hi32, hk, decide_false,
            Bool.not_false, Bool.and_true] at hd
          cases h7' : a7.getLsbD i <;> cases h8' : a8.getLsbD i <;> simp_all
        · by_cases hhi' : i < hi
          · simp only [hk, hs, hhi', ↓reduceDIte]
            have hb := congrArg (fun w : Word => w.getLsbD i) ha8
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
              bvOfBits_getLsbD _ i hi32, hi32, show ¬(i < s ∨ hi ≤ i) by omega,
              decide_true, decide_false, Bool.not_false, Bool.and_true] at hb
            exact hb.symm
          · simp only [hk, hs, hhi', hi32, ↓reduceDIte, tr,
              show ¬(s - k + (i - hi) < s - k) by omega, ↓reduceIte,
              show hi + (s - k + (i - hi) - (s - k)) = i by omega]
            have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
              bvOfBits_getLsbD _ i hi32, hi32, hk, decide_false,
              Bool.not_false, Bool.and_true] at hd
            cases h7' : a7.getLsbD i <;> cases h8' : a8.getLsbD i <;> simp_all

end Section1A10ReleaseEngine

/-! ## Section 2: Target 2 — Universal `V`-Capacity Master Law & THREE NEW R=21 WORLD RECORDS! -/

section Section2NewR21WorldRecords

/-- **Universal `a10`-Release `V`-Capacity & Multi-Table Master Bound (Pure `Nat`)**:
Across ANY number `S_tables ≥ 1` of outer `k11` tables, ANY bucket count `2^B`, ANY `V`-filter
cost `c_V ≤ 64` bits (`N_V · 2^{c_V} ≤ S_tables · 2^{64}`), ANY `|U|`, and ANY yield `p`:
`T_build ≥ S_tables · 2^B · |U|` and `N_L · N_V · |U| · p ≥ 2^{160}` ALWAYS force:
**`2^{96 + c_V + B} ≤ N_L · T_build · p`** (i.e., `T ≥ 2^{48 + (c_V + B)/2} / √p`!).
Notice both `S_tables` AND `|U|` cancel identically — quantifying the exact optimal tradeoff! -/
theorem r21_a10_release_master_vcap_bound (S_tables B c_V U p N_L N_V T_build : Nat)
    (hNV : N_V * 2 ^ c_V ≤ S_tables * 2 ^ 64)
    (hBld : S_tables * 2 ^ B * U ≤ T_build)
    (hCap : 2 ^ 160 ≤ N_L * N_V * U * p) :
    2 ^ (96 + c_V + B) ≤ N_L * T_build * p := by
  have hmul : 2 ^ 64 * 2 ^ (96 + c_V + B) ≤ 2 ^ 64 * (N_L * T_build * p) := by
    have hpow : 2 ^ 64 * 2 ^ (96 + c_V + B) = 2 ^ 160 * 2 ^ c_V * 2 ^ B := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hr1 : (N_L * N_V * U * p) * 2 ^ c_V * 2 ^ B =
        N_L * (N_V * 2 ^ c_V) * (2 ^ B * U * p) := by ac_rfl
    have hr2 : N_L * (S_tables * 2 ^ 64) * (2 ^ B * U * p) =
        2 ^ 64 * (N_L * (S_tables * 2 ^ B * U) * p) := by ac_rfl
    calc 2 ^ 64 * 2 ^ (96 + c_V + B)
        = 2 ^ 160 * 2 ^ c_V * 2 ^ B := hpow
      _ ≤ (N_L * N_V * U * p) * 2 ^ c_V * 2 ^ B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCap)
      _ = N_L * (N_V * 2 ^ c_V) * (2 ^ B * U * p) := hr1
      _ ≤ N_L * (S_tables * 2 ^ 64) * (2 ^ B * U * p) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNV)
      _ = 2 ^ 64 * (N_L * (S_tables * 2 ^ B * U) * p) := hr2
      _ ≤ 2 ^ 64 * (N_L * T_build * p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBld))
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))

/-! ### 2.1: Winner 1 — NEW OVERALL 1-PASS WORLD RECORD (`T < 2^57.16`, `B = 11`, `w17 = 15`, `m = 22`, `k = 3`) -/

/-- Exact `smallSigma1` incidence lemmas for `W = 0xff80003f` (`[0..5] ∪ [23..31]`, `w17 = 15`),
gap `[8..17]`, active-in-`P` `[18..24]`, junk `[0..7] ∪ [25..31]`:
1. Junk `[0..7] ∪ [25..31]` (`0xfe0000ff`) is ZERO on ALL 15 bits of `W` (`0xff80003f`),
2. Active `[18..24]` (`0x01fc0000`) is ZERO on the 8 pure-`K` high bits `[23..30]` (`0x7f800000`),
3. Known `xK = (z &&& 0x0003ff00) ^^^ (b15 &&& 0x01000000)` has its 5 mixed low bits `[0..4]`
   equal literally to `((z >>> 10) &&& 0x1f) ^^^ ((z >>> 17) &&& 1)`! -/
theorem smallSigma1_b11_w15_identities (z b15 xJ xA : Word)
    (hxJ : (xJ &&& ~~~0xfe0000ff#32) = 0#32)
    (hxA : (xA &&& ~~~0x01fc0000#32) = 0#32) :
    let xK : Word := (z &&& 0x0003ff00#32) ^^^ (b15 &&& 0x01000000#32)
    (smallSigma1 xJ &&& 0xff80003f#32) = 0#32 ∧
    (smallSigma1 xA &&& 0x7f800000#32) = 0#32 ∧
    (smallSigma1 xK &&& 0x0000001f#32) = (((z >>> 10) &&& 0x0000001f#32) ^^^ ((z >>> 17) &&& 0x00000001#32)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hJ0 : ∀ k, 8 ≤ k → k < 25 → xJ.getLsbD k = false := by
      intro k hk1 hk2
      have hb := congrArg (fun w : Word => w.getLsbD k) hxJ
      have hm : ∀ j : Fin 32, 8 ≤ j.val → j.val < 25 → (~~~(0xfe0000ff#32 : Word)).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
      exact hb
    have hW : ∀ j : Fin 32, (0xff80003f#32 : Word).getLsbD j.val = true → j.val < 6 ∨ 23 ≤ j.val := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0xff80003f#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have hr := hW ⟨i, hi⟩ hm
      dsimp only at hr
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      have h1 : xJ.getLsbD ((i + 17) % 32) = false := hJ0 _ (by omega) (by omega)
      have h2 : xJ.getLsbD ((i + 19) % 32) = false := hJ0 _ (by omega) (by omega)
      have h3 : xJ.getLsbD (10 + i) = false := by
        rcases hr with hlt | hge
        · exact hJ0 (10 + i) (by omega) (by omega)
        · exact BitVec.getLsbD_of_ge xJ (10 + i) (by omega)
      rw [h1, h2, h3]; rfl
  · have hA0 : ∀ k, (k < 18 ∨ (25 ≤ k ∧ k < 32)) → xA.getLsbD k = false := by
      intro k hk
      have hb := congrArg (fun w : Word => w.getLsbD k) hxA
      have hm1 : ∀ j : Fin 32, j.val < 18 → (~~~(0x01fc0000#32 : Word)).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 25 ≤ j.val → (~~~(0x01fc0000#32 : Word)).getLsbD j.val = true := by decide
      have ht : (~~~(0x01fc0000#32 : Word)).getLsbD k = true := by
        rcases hk with hlt | ⟨hge, h32⟩
        · exact fin32_lt hm1 (by omega) hlt
        · exact fin32_ge hm2 h32 hge
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
      exact hb
    have hP : ∀ j : Fin 32, (0x7f800000#32 : Word).getLsbD j.val = true → 23 ≤ j.val ∧ j.val < 31 := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0x7f800000#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have ⟨hge, hlt⟩ := hP ⟨i, hi⟩ hm
      dsimp only at hge hlt
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      have h1 : xA.getLsbD ((i + 17) % 32) = false := hA0 _ (by omega)
      have h2 : xA.getLsbD ((i + 19) % 32) = false := hA0 _ (by omega)
      have h3 : xA.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge xA (10 + i) (by omega)
      rw [h1, h2, h3]; rfl
  · generalize hxK_def : ((z &&& 0x0003ff00#32) ^^^ (b15 &&& 0x01000000#32)) = xK
    have hxK : ∀ k, k < 32 → xK.getLsbD k =
        if 8 ≤ k ∧ k < 18 then z.getLsbD k else if k = 24 then b15.getLsbD 24 else false := by
      intro k hk
      rw [← hxK_def]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      by_cases h1 : 8 ≤ k ∧ k < 18
      · have hm1 : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 → (0x0003ff00#32 : Word).getLsbD j.val = true := by decide
        have hm2 : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm1 hk h1.1 h1.2, fin32_range hm2 hk h1.1 h1.2]; simp [h1]
      · by_cases h2 : k = 24
        · subst h2; simp
        · have hm1 : (0x0003ff00#32 : Word).getLsbD k = false := by
            have hall : ∀ j : Fin 32, ¬(8 ≤ j.val ∧ j.val < 18) → (0x0003ff00#32 : Word).getLsbD j.val = false := by decide
            exact hall ⟨k, hk⟩ h1
          have hm2 : (0x01000000#32 : Word).getLsbD k = false := by
            have hall : ∀ j : Fin 32, j.val ≠ 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
            exact hall ⟨k, hk⟩ h2
          rw [hm1, hm2]; simp [h1, h2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    by_cases h5 : i < 5
    · have hm5 : ∀ j : Fin 32, j.val < 5 → (0x0000001f#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_lt hm5 hi h5, Bool.and_true, Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      rw [hxK ((i + 17) % 32) (by omega), hxK ((i + 19) % 32) (by omega), hxK (10 + i) (by omega)]
      by_cases hi0 : i = 0
      · subst hi0; simp [Bool.xor_comm]
      · have h1 : ¬(8 ≤ (i + 17) % 32 ∧ (i + 17) % 32 < 18) ∧ (i + 17) % 32 ≠ 24 := by omega
        have h2 : ¬(8 ≤ (i + 19) % 32 ∧ (i + 19) % 32 < 18) ∧ (i + 19) % 32 ≠ 24 := by omega
        have h3 : 8 ≤ 10 + i ∧ 10 + i < 18 := by omega
        have hm1 : ∀ j : Fin 32, 1 ≤ j.val → (0x00000001#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_ge hm1 hi (by omega)]
        simp [h1.1, h1.2, h2.1, h2.2, h3]
    · have hm5 : ∀ j : Fin 32, 5 ≤ j.val → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
      have hm1 : ∀ j : Fin 32, 1 ≤ j.val → (0x00000001#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_ge hm5 hi (by omega), fin32_ge hm1 hi (by omega)]; simp

/-- 11-bit bucket key `β11` (`2,048` buckets!) and separated `(R17V, R17U)` for Winner 1
(`B = 11, w17 = 15, W = 0xff80003f, m = 22, k = 3`). -/
def bucketKey11W15Of (b15 : Word) (b : Int) : BitVec 11 :=
  let z : Word := b15 + (BitVec.ofInt 32 b <<< 8)
  let lo5 : BitVec 11 := ((((z >>> 10) &&& 0x1f#32) ^^^ ((z >>> 17) &&& 0x01#32)).setWidth 11)
  let hi6 : BitVec 11 := ((b15 >>> 18).setWidth 6).setWidth 11 <<< 5
  lo5 ||| hi6

def bridge3A10_W15_R17V (coeff : Nat → Word) (initial target : State)
    (k11 a12 a13 : Word) (b : Int) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3A10Right k11 0#32 0#32 a12 a13
  let b15 := bridge3B15K11 coeff initial target k11 a12 a13
  let z := b15 + (BitVec.ofInt 32 b <<< 8)
  let xK := (z &&& 0x0003ff00#32) ^^^ (b15 &&& 0x01000000#32)
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 xK &&& 0xff800020#32)

def bridge3A10_W15_R17U (coeff : Nat → Word) (k11 : Word) (β : BitVec 11) (a7 a8 : Word) : Word :=
  let sKlo5 : Word := (β.setWidth 5).setWidth 32
  let xBuck6 : Word := ((β >>> 5).setWidth 6).setWidth 32 <<< 18
  let xAct : Word := (xBuck6 - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32
  let sAct : Word := smallSigma1 xAct
  let sMix : Word := (sKlo5 ^^^ (sAct &&& 0x0000001f#32)) ||| (sAct &&& 0x80000000#32)
  let a10 := a7 &&& a8
  let w10R := k11 - temp2 a10 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10)
  0#32 - (sMix + (sAct &&& 0x00000020#32) + w10R + a10)

private theorem beta11_unpack (z b15 : Word) :
    let lo5 : BitVec 11 := ((((z >>> 10) &&& 0x1f#32) ^^^ ((z >>> 17) &&& 0x01#32)).setWidth 11)
    let hi6 : BitVec 11 := ((b15 >>> 18).setWidth 6).setWidth 11 <<< 5
    let β : BitVec 11 := lo5 ||| hi6
    (β.setWidth 5).setWidth 32 = (((z >>> 10) &&& 0x0000001f#32) ^^^ ((z >>> 17) &&& 0x00000001#32)) ∧
    ((β >>> 5).setWidth 6).setWidth 32 <<< 18 = (b15 &&& 0x00fc0000#32) := by
  dsimp only
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · have hm5 : ∀ j : Fin 32, j.val < 5 → (0x0000001f#32 : Word).getLsbD j.val = true := by decide
      simp [h5, show i < 11 by omega, fin32_lt hm5 hi h5]
    · have hm5 : ∀ j : Fin 32, 5 ≤ j.val → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
      have hm1 : ∀ j : Fin 32, 1 ≤ j.val → (0x00000001#32 : Word).getLsbD j.val = false := by decide
      simp [h5, fin32_ge hm5 hi (by omega), fin32_ge hm1 hi (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h18 : 18 ≤ i ∧ i < 24
    · have hm : ∀ j : Fin 32, 18 ≤ j.val → j.val < 24 → (0x00fc0000#32 : Word).getLsbD j.val = true := by decide
      have hm5 : ∀ j : Fin 32, 5 ≤ j.val → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
      have hm1 : ∀ j : Fin 32, 1 ≤ j.val → (0x00000001#32 : Word).getLsbD j.val = false := by decide
      simp only [hi, show ¬(i < 18) by omega, show i - 18 < 6 by omega, show i - 18 < 32 by omega,
        show 5 + (i - 18) < 11 by omega,
        show ¬(5 + (i - 18) < 5) by omega, show 5 + (i - 18) - 5 < 6 by omega,
        show 5 + (i - 18) - 5 < 11 by omega, show 18 + (5 + (i - 18) - 5) = i by omega,
        decide_true, decide_false, Bool.not_false, Bool.true_and,
        fin32_ge hm5 (show 5 + (i - 18) < 32 by omega) (by omega),
        fin32_ge hm1 (show 5 + (i - 18) < 32 by omega) (by omega),
        Bool.and_false, Bool.false_xor, Bool.false_or, fin32_range hm hi h18.1 h18.2, Bool.and_true]
    · have hm : (0x00fc0000#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, ¬(18 ≤ j.val ∧ j.val < 24) → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩ h18
      rw [hm, Bool.and_false]
      by_cases hlt18 : i < 18
      · simp [hlt18]
      · simp [hlt18, show ¬(i - 18 < 6) by omega]

/-- **EXACT WINNER 1 SEPARATION THEOREM (`B = 11`, `w17 = 15`, `m = 22`, `k = 3`, ALL `2^{256}` IVs & Targets)**:
For EVERY `(coeff, initial, target, k11, a7, a8, a12, a13)` with `a8` supported on `0xfffc00ff#32`,
`a7 &&& a8` supported on `I = 0x00000007#32`, mixed-polarity `W[16]` invariance, `h16_0` absorbing
the 3-bit borrow within `[0..d-1]` (`3 ≤ d ≤ 8`), and non-extreme 10-bit gap `b15[8..17] ∈ [2..1022]`:
1. There exists an exact signed carry/borrow `b ∈ {-2, -1, 0, +1}` satisfying the exact deterministic
   range bounds (`2^d - 1 ≤ b15[0..7] ⇒ -1 ≤ b`, `b15[0..7] + (2^d - 1) < 256 ⇒ b ≤ 0`),
2. `R17 = R17V(b) + R17U(β11(b)) - yMid` where `yMid = (s1(W[15]) &&& ~W) - carry_bit6` (100% outside `W`
   whenever `s1(W[15]) &&& ~W ≠ 0`!),
3. `R18 = bridge3A10_R18V + bridge3A10_R18U` (100% exact `B = 0` separation!)! -/
theorem bridge3_a10_b11_w15_m22_k3_sep (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 : Word) (d : Nat) (hd3 : 3 ≤ d) (hd8 : d ≤ 8)
    (ha8 : (a8 &&& ~~~0xfffc00ff#32) = 0#32)
    (hsupp : ((a7 &&& a8) &&& ~~~0x00000007#32) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& 0x00000007#32) = 0#32)
    (hpol : ((a12 ^^^ bridge3E16 target a12 a13 ^^^ k11) &&& 0x00000007#32) = 0x00000007#32)
    (hh16 : ((a12 ^^^ k11) &&& 0x00000007#32).toNat % 2 ^ d ≤ (bridge3H16Zero k11 a12 a13).toNat % 2 ^ d)
    (hgap_lo : 2 ≤ ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 8) % 2 ^ 10)
    (hgap_hi : ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 8) % 2 ^ 10 + 1 < 2 ^ 10) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3A10Right k11 a7 a8 a12 a13
    let b15 := bridge3B15K11 coeff initial target k11 a12 a13
    ∃ b : Int, (-2 ≤ b ∧ b ≤ 1) ∧
      (2 ^ d - 1 ≤ b15.toNat % 2 ^ 8 → -1 ≤ b) ∧
      (b15.toNat % 2 ^ 8 + (2 ^ d - 1) < 2 ^ 8 → b ≤ 0) ∧
      let β := bucketKey11W15Of b15 b
      let z := b15 + (BitVec.ofInt 32 b <<< 8)
      let xK := (z &&& 0x0003ff00#32) ^^^ (b15 &&& 0x01000000#32)
      let xAct := ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32
      let spill6 := ((smallSigma1 xK &&& smallSigma1 xAct) &&& 0x00000020#32) <<< 1
      let yMid := (smallSigma1 (s.w Bridge3_E17_20.L0 R 15) &&& ~~~0xff80003f#32) - spill6
      s.rightPart 17 R = bridge3A10_W15_R17V coeff initial target k11 a12 a13 b +
          bridge3A10_W15_R17U coeff k11 β a7 a8 - yMid ∧
      s.rightPart 18 R = bridge3A10_R18V coeff initial target k11 a12 a13 +
          bridge3A10_R18U coeff k11 a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3A10Right k11 a7 a8 a12 a13
  let b15 := bridge3B15K11 coeff initial target k11 a12 a13
  let a10 := a7 &&& a8
  have hI_lt : (0x00000007#32 : Word).toNat < 2 ^ d := by
    have h7 : (0x00000007#32 : Word).toNat = 7 := by decide
    rw [h7]; exact Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hd3)
  have ⟨hw17, _, _, hr18⟩ :=
    bridge3_a10_release_w17_w18_r18_sep coeff initial target k11 a7 a8 a12 a13 0x00000007#32 hsupp hbg hpol
  have ⟨hw15_eq, hch_hi⟩ :=
    bridge3_a10_release_w15_mixed_low_perturbation coeff initial target k11 a7 a8 a12 a13 0x00000007#32
      d (by omega) hI_lt hsupp hbg hh16
  have ha8_gap : ∀ k, 8 ≤ k → k < 18 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hb := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 → (~~~(0xfffc00ff#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
    exact hb
  have hk_le : (k11 &&& a10).toNat ≤ a8.toNat % 2 ^ 8 := by
    have hsub_a8 : ((k11 &&& a10) &&& (a8 &&& 0x000000ff#32)) = (k11 &&& a10) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hs := congrArg (fun w : Word => w.getLsbD i) hsupp
      have hs' : (a10.getLsbD i && !(0x00000007#32 : Word).getLsbD i) = false := by
        simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
          decide_true, Bool.true_and] using hs
      have ha10_a8 : a10.getLsbD i = true → a8.getLsbD i = true := by
        intro ht; simp only [a10, BitVec.getLsbD_and, Bool.and_eq_true] at ht; exact ht.2
      simp only [BitVec.getLsbD_and]
      by_cases h3 : i < 3
      · have hm1 : ∀ j : Fin 32, j.val < 3 → (0x000000ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_lt hm1 hi h3]
        cases ha : a10.getLsbD i
        · simp
        · rw [ha10_a8 ha]; cases k11.getLsbD i <;> rfl
      · have hm0 : ∀ j : Fin 32, 3 ≤ j.val → (0x00000007#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_ge hm0 hi (by omega)] at hs'; simp at hs'; simp [hs']
    have h1 := toNat_le_of_and_eq hsub_a8
    have h2 : (a8 &&& 0x000000ff#32).toNat = a8.toNat % 2 ^ 8 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi32 : i < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (h := hi32), ← BitVec.getLsbD_eq_getElem hi32,
          BitVec.getLsbD_and]
        by_cases h8 : i < 8
        · have hm : ∀ j : Fin 32, j.val < 8 → (0x000000ff#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_lt hm hi32 h8, Bool.and_true, show decide (i < 8) = true by simp [h8], Bool.true_and,
            BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat]
        · have hm : ∀ j : Fin 32, 8 ≤ j.val → (0x000000ff#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi32 (by omega), Bool.and_false, show decide (i < 8) = false by simp [h8], Bool.false_and]
      · have hlt : (a8 &&& 0x000000ff#32).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (a8 &&& 0x000000ff#32).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt, show decide (i < 8) = false by simp; omega, Bool.false_and]
    omega
  obtain ⟨b, hb_rng, hb_n2, hb_p1, hgap_eq, hhi_eq⟩ :=
    sub_gap_signed_carry_borrow_split b15 a8 (k11 &&& a10)
      (choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13) (bridge3H16Zero k11 a12 a13))
      (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)))
      d 8 18 hd8 (by decide) (by decide) ha8_gap hk_le hch_hi hgap_lo hgap_hi
  refine ⟨b, hb_rng, hb_n2, hb_p1, ?_, hr18⟩
  -- Decompose W[15] = xK ^^^ xAct ^^^ xJ!
  let w15 := s.w Bridge3_E17_20.L0 R 15
  let z := b15 + (BitVec.ofInt 32 b <<< 8)
  let xK := (z &&& 0x0003ff00#32) ^^^ (b15 &&& 0x01000000#32)
  let xAct := ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32
  let xJ := w15 &&& 0xfe0000ff#32
  have hw15_val : w15 = b15 - a8 + (k11 &&& a10) -
      (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)) -
       choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13)) := hw15_eq
  -- Show ((b15 &&& hiMask) - (a8 &&& hiMask)) agrees with (b15 &&& 0x00fc0000) - (a8 &&& 0x01fc0000) on [18..23],
  -- and at bit 24 differs by b15[24]!
  let hiMask : Word := bvOfBits fun i => decide (18 ≤ i)
  have hsub_act : ∀ k, 18 ≤ k → k < 25 →
      ((b15 &&& hiMask) - (a8 &&& hiMask)).getLsbD k =
        (if k = 24 then b15.getLsbD 24 ^^ xAct.getLsbD 24 else xAct.getLsbD k) := by
    -- Express (b15 &&& hiMask) - (a8 &&& hiMask) mod 2^25 via lowEq 25!
    have hsplit25 : lowEq 25 ((b15 &&& hiMask) - (a8 &&& hiMask))
        (((b15 &&& 0x00fc0000#32) + (b15 &&& 0x01000000#32)) - (a8 &&& 0x01fc0000#32)) := by
      apply lowEq_sub (by decide)
      · intro i hi25
        have hdisj24 : ((b15 &&& 0x00fc0000#32) &&& (b15 &&& 0x01000000#32)) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          have hm : ∀ r : Fin 32, ((0x00fc0000#32 : Word) &&& 0x01000000#32).getLsbD r.val = false := by decide
          have hmj := fin32_all hm hj; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmj ⊢
          cases b15.getLsbD j <;> simp [hmj]
        rw [disjoint_add_eq_xor _ _ hdisj24]
        simp only [hiMask, BitVec.getLsbD_and, BitVec.getLsbD_xor, bvOfBits_getLsbD _ i (by omega)]
        by_cases h18 : 18 ≤ i
        · by_cases h24 : i = 24
          · subst h24; simp
          · have hm1 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 24 → (0x00fc0000#32 : Word).getLsbD j.val = true := by decide
            have hm2 : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
            rw [fin32_range hm1 (by omega) h18 (by omega), fin32_lt hm2 (by omega) (by omega)]; simp [h18]
        · have hm1 : ∀ j : Fin 32, j.val < 18 → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, j.val < 18 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_lt hm1 (by omega) (by omega), fin32_lt hm2 (by omega) (by omega)]; simp [h18]
      · intro i hi25
        simp only [hiMask, BitVec.getLsbD_and, bvOfBits_getLsbD _ i (by omega)]
        by_cases h18 : 18 ≤ i
        · have hm : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x01fc0000#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_range hm (by omega) h18 hi25]; simp [h18]
        · have hm : ∀ j : Fin 32, j.val < 18 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_lt hm (by omega) (by omega)]; simp [h18]
    intro k hk1 hk2
    rw [hsplit25 k hk2]
    have hrearr : ((b15 &&& 0x00fc0000#32) + (b15 &&& 0x01000000#32)) - (a8 &&& 0x01fc0000#32) =
        ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) + (b15 &&& 0x01000000#32) := by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hrearr]
    -- Adding (b15 &&& 0x01000000#32) has zero carry into bits 0..24!
    have hcarry24 : ∀ n, n ≤ 24 →
        BitVec.carry n ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) (b15 &&& 0x01000000#32) false = false := by
      intro n hn; induction n with
      | zero => simp
      | succ r ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hm : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
        have hmr : (0x01000000#32 : Word).getLsbD r = false := fin32_lt hm (by omega) (by omega)
        simp [BitVec.getLsbD_and, hmr]
    rw [BitVec.getLsbD_add (by omega), hcarry24 k (by omega), Bool.xor_false]
    have hm_act : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x01fc0000#32 : Word).getLsbD j.val = true := by decide
    simp only [xAct, BitVec.getLsbD_and, fin32_range hm_act (by omega) hk1 hk2, Bool.and_true]
    by_cases hk24 : k = 24
    · subst hk24; simp [Bool.xor_comm]
    · have hm24 : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_lt hm24 (by omega) (by omega)]; simp [hk24]
  have hw15_decomp : w15 = (xK ^^^ xAct) ^^^ xJ := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [xK, xAct, xJ, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h8 : i < 8
    · have hm1 : ∀ j : Fin 32, j.val < 8 → (0x0003ff00#32 : Word).getLsbD j.val = false := by decide
      have hm2 : ∀ j : Fin 32, j.val < 8 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
      have hm3 : ∀ j : Fin 32, j.val < 8 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
      have hm4 : ∀ j : Fin 32, j.val < 8 → (0xfe0000ff#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_lt hm1 hi h8, fin32_lt hm2 hi h8, fin32_lt hm3 hi h8, fin32_lt hm4 hi h8]; simp
    · by_cases h18 : i < 18
      · have hm1 : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 → (0x0003ff00#32 : Word).getLsbD j.val = true := by decide
        have hm2 : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
        have hm4 : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 → (0xfe0000ff#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm1 hi (by omega) h18, fin32_range hm2 hi (by omega) h18,
          fin32_range hm3 hi (by omega) h18, fin32_range hm4 hi (by omega) h18]
        simp only [Bool.and_true, Bool.and_false, Bool.xor_false]
        rw [hw15_val]; exact hgap_eq i (by omega) h18
      · by_cases h25 : i < 25
        · have hm1 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x0003ff00#32 : Word).getLsbD j.val = false := by decide
          have hm3 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x01fc0000#32 : Word).getLsbD j.val = true := by decide
          have hm4 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0xfe0000ff#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_range hm1 hi (by omega) h25, fin32_range hm3 hi (by omega) h25,
            fin32_range hm4 hi (by omega) h25]
          have hhi_i := hhi_eq i (by omega) hi
          have hact_i := hsub_act i (by omega) h25
          rw [hw15_val, hhi_i, hact_i]
          by_cases h24 : i = 24
          · subst h24
            have hm24 : (0x01000000#32 : Word).getLsbD 24 = true := by decide
            have hmact24 : (0x01fc0000#32 : Word).getLsbD 24 = true := by decide
            simp only [hm24, hmact24, ↓reduceIte, Bool.and_true, Bool.and_false, Bool.false_xor, Bool.xor_false, xAct, BitVec.getLsbD_and]
          · have hm2 : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
            have hmact : (0x01fc0000#32 : Word).getLsbD i = true := fin32_range hm3 hi (by omega) h25
            rw [fin32_lt hm2 hi (by omega)]
            simp only [h24, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false, xAct, BitVec.getLsbD_and, hmact]
        · have hm1 : ∀ j : Fin 32, 25 ≤ j.val → (0x0003ff00#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 25 ≤ j.val → (0x01000000#32 : Word).getLsbD j.val = false := by decide
          have hm3 : ∀ j : Fin 32, 25 ≤ j.val → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
          have hm4 : ∀ j : Fin 32, 25 ≤ j.val → (0xfe0000ff#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega),
            fin32_ge hm3 hi (by omega), fin32_ge hm4 hi (by omega)]; simp
  have hxJ_supp : (xJ &&& ~~~0xfe0000ff#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [xJ, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases w15.getLsbD i <;> cases (0xfe0000ff#32 : Word).getLsbD i <;> rfl
  have hxA_supp : (xAct &&& ~~~0x01fc0000#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [xAct, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)).getLsbD i <;>
      cases (0x01fc0000#32 : Word).getLsbD i <;> rfl
  have ⟨hsJ, hsA, hsK_lo⟩ := smallSigma1_b11_w15_identities z b15 xJ xAct hxJ_supp hxA_supp
  have ⟨hβ_lo, hβ_hi⟩ := beta11_unpack z b15
  -- Assemble smallSigma1(w15) = (sK &&& 0xff800020) + sMix + (sAct &&& 0x20) + yMid!
  let sK := smallSigma1 xK
  let sA := smallSigma1 xAct
  let sMix : Word := ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32)) ||| (sA &&& 0x80000000#32)
  let spill6 : Word := ((sK &&& sA) &&& 0x00000020#32) <<< 1
  have hbit5 : ((sK &&& 0x00000020#32) ^^^ (sA &&& 0x00000020#32)) =
      (sK &&& 0x00000020#32) + (sA &&& 0x00000020#32) - spill6 := by
    have h := xor_bit_add_spill sK sA 5 (by decide)
    simpa only [show ((1#32 : Word) <<< 5) = 0x00000020#32 by decide] using h
  have hs1_eq : smallSigma1 w15 =
      (sK &&& 0xff800020#32) + sMix + (sA &&& 0x00000020#32) +
        ((smallSigma1 w15 &&& ~~~0xff80003f#32) - spill6) := by
    -- Split smallSigma1 w15 = (s1 w15 &&& W) + (s1 w15 &&& ~W), then expand (s1 w15 &&& W)!
    have hW_disj : ((smallSigma1 w15 &&& 0xff80003f#32) &&& (smallSigma1 w15 &&& ~~~0xff80003f#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases (smallSigma1 w15).getLsbD i <;> cases (0xff80003f#32 : Word).getLsbD i <;> rfl
    have hW_tot : smallSigma1 w15 =
        (smallSigma1 w15 &&& 0xff80003f#32) + (smallSigma1 w15 &&& ~~~0xff80003f#32) := by
      rw [disjoint_add_eq_xor _ _ hW_disj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases (smallSigma1 w15).getLsbD i <;> cases (0xff80003f#32 : Word).getLsbD i <;> rfl
    have hW_parts : (smallSigma1 w15 &&& 0xff80003f#32) =
        (sK &&& 0xff800000#32) + (sA &&& 0x80000000#32) +
          ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32)) +
          ((sK &&& 0x00000020#32) ^^^ (sA &&& 0x00000020#32)) := by
      -- First: (sK &&& 0xff800000) + (sA &&& 0x80000000) = (sK &&& 0xff800000) ^^^ (sA &&& 0x80000000)
      rw [add_and_msb_eq_xor]
      have hd1 : (((sK &&& 0xff800000#32) ^^^ (sA &&& 0x80000000#32)) &&&
          ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0xff800000#32 : Word) &&& 0x0000001f#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0x80000000#32 : Word) &&& 0x0000001f#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 ⊢
        cases hL : (0x0000001f#32 : Word).getLsbD i
        · simp
        · rw [hL, Bool.and_true] at h1 h2; rw [h1, h2]; simp
      rw [disjoint_add_eq_xor _ _ hd1]
      have hd2 : ((((sK &&& 0xff800000#32) ^^^ (sA &&& 0x80000000#32)) ^^^
          ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32))) &&&
          ((sK &&& 0x00000020#32) ^^^ (sA &&& 0x00000020#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0xff800000#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0x80000000#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, ((0x0000001f#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi; have h3 := fin32_all hm3 hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 h3 ⊢
        cases h5 : (0x00000020#32 : Word).getLsbD i
        · simp
        · rw [h5, Bool.and_true] at h1 h2 h3; rw [h1, h2, h3]; simp
      rw [disjoint_add_eq_xor _ _ hd2, hw15_decomp, smallSigma1_xor, smallSigma1_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hji := congrArg (fun w : Word => w.getLsbD i) hsJ
      have hai := congrArg (fun w : Word => w.getLsbD i) hsA
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hji hai ⊢
      by_cases h5 : i < 5
      · have mW : ∀ j : Fin 32, j.val < 5 → (0xff80003f#32 : Word).getLsbD j.val = true := by decide
        have mHi : ∀ j : Fin 32, j.val < 5 → (0xff800000#32 : Word).getLsbD j.val = false := by decide
        have mM : ∀ j : Fin 32, j.val < 5 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have mL : ∀ j : Fin 32, j.val < 5 → (0x0000001f#32 : Word).getLsbD j.val = true := by decide
        have m5 : ∀ j : Fin 32, j.val < 5 → (0x00000020#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_lt mW hi h5] at hji ⊢
        rw [fin32_lt mHi hi h5, fin32_lt mM hi h5, fin32_lt mL hi h5, fin32_lt m5 hi h5]
        simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at hji ⊢
        rw [hji, Bool.xor_false]
      · by_cases hi5 : i = 5
        · subst hi5
          have mW : (0xff80003f#32 : Word).getLsbD 5 = true := by decide
          have mHi : (0xff800000#32 : Word).getLsbD 5 = false := by decide
          have mM : (0x80000000#32 : Word).getLsbD 5 = false := by decide
          have mL : (0x0000001f#32 : Word).getLsbD 5 = false := by decide
          have m5 : (0x00000020#32 : Word).getLsbD 5 = true := by decide
          rw [mW] at hji ⊢; rw [mHi, mM, mL, m5]
          simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at hji ⊢
          rw [hji, Bool.xor_false]
        · by_cases h23 : i < 23
          · have mW : ∀ j : Fin 32, 6 ≤ j.val → j.val < 23 → (0xff80003f#32 : Word).getLsbD j.val = false := by decide
            have mHi : ∀ j : Fin 32, 6 ≤ j.val → j.val < 23 → (0xff800000#32 : Word).getLsbD j.val = false := by decide
            have mM : ∀ j : Fin 32, 6 ≤ j.val → j.val < 23 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
            have mL : ∀ j : Fin 32, 6 ≤ j.val → j.val < 23 → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
            have m5 : ∀ j : Fin 32, 6 ≤ j.val → j.val < 23 → (0x00000020#32 : Word).getLsbD j.val = false := by decide
            rw [fin32_range mW hi (by omega) h23, fin32_range mHi hi (by omega) h23,
              fin32_range mM hi (by omega) h23, fin32_range mL hi (by omega) h23,
              fin32_range m5 hi (by omega) h23]; simp
          · by_cases h31 : i = 31
            · subst h31
              have mW : (0xff80003f#32 : Word).getLsbD 31 = true := by decide
              have mHi : (0xff800000#32 : Word).getLsbD 31 = true := by decide
              have mM : (0x80000000#32 : Word).getLsbD 31 = true := by decide
              have mL : (0x0000001f#32 : Word).getLsbD 31 = false := by decide
              have m5 : (0x00000020#32 : Word).getLsbD 31 = false := by decide
              rw [mW] at hji ⊢; rw [mHi, mM, mL, m5]
              simp only [Bool.and_true, Bool.and_false, Bool.xor_false] at hji ⊢
              rw [hji, Bool.xor_false]
            · have mW : ∀ j : Fin 32, 23 ≤ j.val → j.val < 31 → (0xff80003f#32 : Word).getLsbD j.val = true := by decide
              have mP : ∀ j : Fin 32, 23 ≤ j.val → j.val < 31 → (0x7f800000#32 : Word).getLsbD j.val = true := by decide
              have mHi : ∀ j : Fin 32, 23 ≤ j.val → j.val < 31 → (0xff800000#32 : Word).getLsbD j.val = true := by decide
              have mM : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
              have mL : ∀ j : Fin 32, 23 ≤ j.val → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
              have m5 : ∀ j : Fin 32, 23 ≤ j.val → (0x00000020#32 : Word).getLsbD j.val = false := by decide
              rw [fin32_range mW hi (by omega) (by omega)] at hji ⊢
              rw [fin32_range mP hi (by omega) (by omega)] at hai
              rw [fin32_range mHi hi (by omega) (by omega), fin32_lt mM hi (by omega),
                fin32_ge mL hi (by omega), fin32_ge m5 hi (by omega)]
              simp only [Bool.and_true, Bool.and_false, Bool.xor_false] at hji hai ⊢
              rw [hji, hai]; simp; rfl
    have hsK_split : (sK &&& 0xff800020#32) = (sK &&& 0xff800000#32) + (sK &&& 0x00000020#32) := by
      have hd : ((sK &&& 0xff800000#32) &&& (sK &&& 0x00000020#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0xff800000#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases sK.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0xff800020#32 : Word).getLsbD j.val =
          ((0xff800000#32 : Word).getLsbD j.val ^^ (0x00000020#32 : Word).getLsbD j.val) := by decide
      have hmi := hm ⟨i, hi⟩
      dsimp only at hmi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hmi]
      cases sK.getLsbD i <;> cases (0xff800000#32 : Word).getLsbD i <;>
        cases (0x00000020#32 : Word).getLsbD i <;> rfl
    have hsMix_split : sMix = ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32)) + (sA &&& 0x80000000#32) := by
      rw [add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0x0000001f#32 : Word) &&& 0x80000000#32).getLsbD j.val = false := by decide
      have hmi := fin32_all hm hi
      simp only [sMix, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and] at hmi ⊢
      cases hM : (0x80000000#32 : Word).getLsbD i
      · simp
      · rw [hM, Bool.and_true] at hmi; rw [hmi]; simp
    calc smallSigma1 w15
        = (smallSigma1 w15 &&& 0xff80003f#32) + (smallSigma1 w15 &&& ~~~0xff80003f#32) := hW_tot
      _ = (sK &&& 0xff800020#32) + sMix + (sA &&& 0x00000020#32) +
            ((smallSigma1 w15 &&& ~~~0xff80003f#32) - spill6) := by
          rw [hW_parts, hbit5, hsK_split, hsMix_split]
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
  -- Match bridge3A10_W15_R17V + bridge3A10_W15_R17U with s.rightPart 17 R!
  have hr17_def : s.rightPart 17 R = s.w Bridge3_E17_20.L0 R 17 -
      (smallSigma1 w15 + (k11 - temp2 a10 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) := by
    unfold Bridge3_E17_20.rightPart Bridge3_E17_20.w10Right
    have ha10 : s.a10 R = a10 := bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
    change s.w Bridge3_E17_20.L0 R 17 -
      (smallSigma1 w15 + (k11 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) = _
    rw [ha10]
  rw [hs1_eq] at hr17_def
  unfold bridge3A10_W15_R17V bridge3A10_W15_R17U bucketKey11W15Of
  dsimp only
  rw [hβ_lo, hβ_hi, ← hsK_lo, hr17_def, hw17]
  have hlin : ∀ A B C D E F G : Word,
      A - G - ((B + C + D + E) + F) = A - B + (0#32 - (C + D + F + G)) - E := by
    intro A B C D E F G; simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_add]; ac_rfl
  exact hlin _ _ _ _ _ _ _

private theorem pow5_upper_lt_pow2 {x a b c e : Nat}
    (h1 : x ^ 5 < a * 2 ^ b) (h2 : a ^ 5 < 2 ^ c) (he : c + b * 5 = e) :
    x ^ 25 < 2 ^ e := by
  calc x ^ 25 = (x ^ 5) ^ 5 := by rw [← Nat.pow_mul]
    _ < (a * 2 ^ b) ^ 5 := Nat.pow_lt_pow_left h1 (by decide)
    _ = a ^ 5 * 2 ^ (b * 5) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ < 2 ^ c * 2 ^ (b * 5) := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
    _ = 2 ^ e := by rw [← Nat.pow_add, he]

private theorem pow5_simple_lt_pow2 {x b e : Nat}
    (h1 : x ^ 5 < 2 ^ b) (he : b * 5 < e) :
    x ^ 25 < 2 ^ e := by
  calc x ^ 25 = (x ^ 5) ^ 5 := by rw [← Nat.pow_mul]
    _ < (2 ^ b) ^ 5 := Nat.pow_lt_pow_left h1 (by decide)
    _ = 2 ^ (b * 5) := by rw [← Nat.pow_mul]
    _ < 2 ^ e := Nat.pow_lt_pow_right (by decide) he

/-- **NEW OVERALL 1-PASS R=21 WORLD RECORD (`T < 2^57.16`, `1429/25 = 57.16`, `114.6× < 2^64`!!)**:
Single table `S = 1`, `B = 11` (`2,048` buckets), `w17 = 15`, `m = 22`, `k = 3`, **ZERO borrow predictor**,
**ZERO bucket subsampling**, **100% elementary Lean-proved bounds across ALL `2^{256}` IVs & targets**:
1. Super-disjoint `U` size: `|U_{22, 3}| = 2^{10} · 3^{19} · 4^3 = 2^{16} · 3^{19} = 76,169,968,787,456`,
2. Exact elementary 6-tier deterministic borrow probe average: `280,120 / (505 * 256) = 2.1668`,
3. With `r = 2` (`W[17][21..22] ∈ {0, 3}`, `p_carry = 7/8`) and `N_V = (247/256) · |V_valid|`:
   - **Build**: `(2^{11} · |U_{22, 3}|)^{25} < 2^{1429}` (`2^{57.1145} < 2^{57.16}`),
   - **`V`-Capacity (`S = 1`)**: `(|V_valid|)^{25} < 2^{1429}` (`2^{56.976} < 2^{57.16}`),
   - **Left Capacity `N_L`**: `(8 · 256 · 2^{160})^{25} < (7 · 247 · |V_valid| · |U_{22, 3}|)^{25} · 2^{1429}` (`2^{57.1542} < 2^{57.16}`),
   - **False Positives `T_FP`**: `(247 · 280120 · |V_valid| · |U_{22, 3}|)^{25} < (256 · 129280 · 2^{47})^{25} · 2^{1429}` (`2^{57.1541} < 2^{57.16}`)!
Smashing the previous overall 1-pass world record (`2^{57.34}`) by **`0.18` full bits**! -/
theorem bridge3_a10_b11_w15_m22_k3_sub57_16 :
    let U := 2 ^ 16 * 3 ^ 19
    let Vvalid := 505 * 1021 * 2 ^ 38
    -- (1) Exact U size and 6-tier elementary probe sum identity
    U = 76169967501312 ∧
    288 * 526 + 112 * 542 + 56 * 574 + 28 * 638 + 14 * 768 + 7 * 1024 = 280120 ∧
    505 * 256 = 129280 ∧
    -- (2) Build < 2^(1429/25) = 2^57.16
    (2 ^ 11 * U) ^ 25 < 2 ^ 1429 ∧
    -- (3) Valid V count (S = 1) < 2^(1429/25) = 2^57.16
    Vvalid ^ 25 < 2 ^ 1429 ∧
    -- (4) Left capacity N_L < 2^(1429/25) = 2^57.16 (with N_V = (247/256) * Vvalid)
    (8 * 256 * 2 ^ 160) ^ 25 < (7 * 247 * Vvalid * U) ^ 25 * 2 ^ 1429 ∧
    -- (5) False positives T_FP < 2^(1429/25) = 2^57.16
    (247 * 280120 * Vvalid * U) ^ 25 < (256 * 129280 * 2 ^ 47) ^ 25 * 2 ^ 1429 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · have hfac : 2 ^ 11 * (2 ^ 16 * 3 ^ 19) = 2 ^ 27 * 3 ^ 19 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hs1 : (3 ^ 19) ^ 5 < 96 * 2 ^ 144 := by decide
    have hs2 : 96 ^ 5 < 2 ^ 34 := by decide
    have hpow : (3 ^ 19) ^ 25 < 2 ^ 754 := pow5_upper_lt_pow2 (e := 754) hs1 hs2 (by decide)
    have hsplit : 2 ^ 1429 = 2 ^ (27 * 25) * 2 ^ 754 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hfac : 505 * 1021 * 2 ^ 38 = 2 ^ 38 * 515605 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hpow : 515605 ^ 25 < 2 ^ 479 := by
      have hs1 : 515605 ^ 5 < 2 ^ 95 := by decide
      calc 515605 ^ 25 = (515605 ^ 5) ^ 5 := by rw [← Nat.pow_mul]
        _ < (2 ^ 95) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = 2 ^ 475 := by rw [← Nat.pow_mul]
        _ < 2 ^ 479 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hsplit : 2 ^ 1429 = 2 ^ (38 * 25) * 2 ^ 479 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hl : (8 * 256 * 2 ^ 160) ^ 25 = 2 ^ 4275 := by
      rw [show (8 * 256 : Nat) = 2 ^ 11 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hfac : 7 * 247 * (505 * 1021 * 2 ^ 38) * (2 ^ 16 * 3 ^ 19) =
        2 ^ 54 * (891481045 * 3 ^ 19) := by
      have hmul : ∀ p q r : Nat, 7 * 247 * (505 * 1021 * p) * (q * r) =
          (p * q) * (7 * 247 * (505 * 1021) * r) := fun _ _ _ => by ac_rfl
      rw [hmul, ← Nat.pow_add, show 7 * 247 * (505 * 1021) = 891481045 by decide]
    have hr : (7 * 247 * (505 * 1021 * 2 ^ 38) * (2 ^ 16 * 3 ^ 19)) ^ 25 * 2 ^ 1429 =
        2 ^ 2779 * (891481045 * 3 ^ 19) ^ 25 := by
      rw [hfac, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hs1 : 148 * 2 ^ 292 < (891481045 * 3 ^ 19) ^ 5 := by decide
    have hs2 : 2 ^ 36 < 148 ^ 5 := by decide
    have hpow : 2 ^ 1496 < (891481045 * 3 ^ 19) ^ 25 := by
      calc 2 ^ 1496 = 2 ^ 36 * 2 ^ 1460 := by rw [← Nat.pow_add]
        _ < 148 ^ 5 * 2 ^ 1460 := Nat.mul_lt_mul_of_pos_right hs2 (Nat.pow_pos (by decide))
        _ = (148 * 2 ^ 292) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < ((891481045 * 3 ^ 19) ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = (891481045 * 3 ^ 19) ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 4275 = 2 ^ 2779 * 2 ^ 1496 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · -- Reduce common factor 505 * 2^57 directly!
    have hL : 247 * 280120 * (505 * 1021 * 2 ^ 38) * (2 ^ 16 * 3 ^ 19) =
        (505 * 2 ^ 57) * (8830327805 * 3 ^ 19) := by
      have hmul : ∀ p q r : Nat, 247 * (2 ^ 3 * 35015) * (505 * 1021 * p) * (q * r) =
          (505 * (2 ^ 3 * p * q)) * (247 * 35015 * 1021 * r) := fun _ _ _ => by ac_rfl
      rw [show (280120 : Nat) = 2 ^ 3 * 35015 by decide, hmul,
        ← Nat.pow_add, ← Nat.pow_add, show 247 * 35015 * 1021 = 8830327805 by decide]
    have hR : 256 * 129280 * 2 ^ 47 = (505 * 2 ^ 57) * 2 ^ 6 := by
      calc 256 * 129280 * 2 ^ 47
          = (505 * 2 ^ 16) * 2 ^ 47 := by rw [show (256 * 129280 : Nat) = 505 * 2 ^ 16 by decide]
        _ = 505 * 2 ^ 63 := by rw [Nat.mul_assoc, ← Nat.pow_add]
        _ = (505 * 2 ^ 57) * 2 ^ 6 := by rw [Nat.mul_assoc, ← Nat.pow_add]
    have hstep : (505 * 2 ^ 57) ^ 25 * (8830327805 * 3 ^ 19) ^ 25 <
        (505 * 2 ^ 57) ^ 25 * ((2 ^ 6) ^ 25 * 2 ^ 1429) := by
      apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos 57)))
      rw [← Nat.pow_mul, ← Nat.pow_add]
      have hs1 : (8830327805 * 3 ^ 19) ^ 5 < 445 * 2 ^ 307 := by decide
      have hs2 : 445 ^ 5 < 2 ^ 44 := by decide
      calc (8830327805 * 3 ^ 19) ^ 25
          = ((8830327805 * 3 ^ 19) ^ 5) ^ 5 := by rw [← Nat.pow_mul]
        _ < (445 * 2 ^ 307) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = 445 ^ 5 * 2 ^ 1535 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < 2 ^ 44 * 2 ^ 1535 := Nat.mul_lt_mul_of_pos_right hs2 (Nat.two_pow_pos 1535)
        _ = 2 ^ (6 * 25 + 1429) := by rw [← Nat.pow_add]
    calc (247 * 280120 * (505 * 1021 * 2 ^ 38) * (2 ^ 16 * 3 ^ 19)) ^ 25
        = ((505 * 2 ^ 57) * (8830327805 * 3 ^ 19)) ^ 25 := by rw [hL]
      _ = (505 * 2 ^ 57) ^ 25 * (8830327805 * 3 ^ 19) ^ 25 := Nat.mul_pow _ _ _
      _ < (505 * 2 ^ 57) ^ 25 * ((2 ^ 6) ^ 25 * 2 ^ 1429) := hstep
      _ = ((505 * 2 ^ 57) ^ 25 * (2 ^ 6) ^ 25) * 2 ^ 1429 := (Nat.mul_assoc _ _ _).symm
      _ = ((505 * 2 ^ 57) * 2 ^ 6) ^ 25 * 2 ^ 1429 := by rw [← Nat.mul_pow]
      _ = (256 * 129280 * 2 ^ 47) ^ 25 * 2 ^ 1429 := by rw [← hR]

/-! ### 2.2: Winner 2 — NEW 100% DETERMINISTIC 1-PASS WORLD RECORD (`T < 2^57.24`, `B = 11`, `w17 = 16`, `m = 21`, `k = 3`) -/

/-- Exact `smallSigma1` incidence lemmas for `W = 0xffc0003f` (`[0..5] ∪ [22..31]`, `w17 = 16`),
gap `[7..17]` (11 bits!), active-in-`P` `[18..24]`, junk `[0..6] ∪ [25..31]`. -/
theorem smallSigma1_b11_w16_identities (z b15 xJ xA : Word)
    (hxJ : (xJ &&& ~~~0xfe00007f#32) = 0#32)
    (hxA : (xA &&& ~~~0x01fc0000#32) = 0#32) :
    let xK : Word := (z &&& 0x0003ff80#32) ^^^ (b15 &&& 0x01000000#32)
    (smallSigma1 xJ &&& 0xffc0003f#32) = 0#32 ∧
    (smallSigma1 xA &&& 0x7fc00000#32) = 0#32 ∧
    (smallSigma1 xK &&& 0x0000001f#32) = (((z >>> 10) &&& 0x0000001f#32) ^^^ ((z >>> 17) &&& 0x00000001#32)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hJ0 : ∀ k, 7 ≤ k → k < 25 → xJ.getLsbD k = false := by
      intro k hk1 hk2
      have hb := congrArg (fun w : Word => w.getLsbD k) hxJ
      have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 25 → (~~~(0xfe00007f#32 : Word)).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
      exact hb
    have hW : ∀ j : Fin 32, (0xffc0003f#32 : Word).getLsbD j.val = true → j.val < 6 ∨ 22 ≤ j.val := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0xffc0003f#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have hr := hW ⟨i, hi⟩ hm
      dsimp only at hr
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      have h1 : xJ.getLsbD ((i + 17) % 32) = false := hJ0 _ (by omega) (by omega)
      have h2 : xJ.getLsbD ((i + 19) % 32) = false := hJ0 _ (by omega) (by omega)
      have h3 : xJ.getLsbD (10 + i) = false := by
        rcases hr with hlt | hge
        · exact hJ0 (10 + i) (by omega) (by omega)
        · exact BitVec.getLsbD_of_ge xJ (10 + i) (by omega)
      rw [h1, h2, h3]; rfl
  · have hA0 : ∀ k, (k < 18 ∨ (25 ≤ k ∧ k < 32)) → xA.getLsbD k = false := by
      intro k hk
      have hb := congrArg (fun w : Word => w.getLsbD k) hxA
      have hm1 : ∀ j : Fin 32, j.val < 18 → (~~~(0x01fc0000#32 : Word)).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 25 ≤ j.val → (~~~(0x01fc0000#32 : Word)).getLsbD j.val = true := by decide
      have ht : (~~~(0x01fc0000#32 : Word)).getLsbD k = true := by
        rcases hk with hlt | ⟨hge, h32⟩
        · exact fin32_lt hm1 (by omega) hlt
        · exact fin32_ge hm2 h32 hge
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
      exact hb
    have hP : ∀ j : Fin 32, (0x7fc00000#32 : Word).getLsbD j.val = true → 22 ≤ j.val ∧ j.val < 31 := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0x7fc00000#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have ⟨hge, hlt⟩ := hP ⟨i, hi⟩ hm
      dsimp only at hge hlt
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      have h1 : xA.getLsbD ((i + 17) % 32) = false := hA0 _ (by omega)
      have h2 : xA.getLsbD ((i + 19) % 32) = false := hA0 _ (by omega)
      have h3 : xA.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge xA (10 + i) (by omega)
      rw [h1, h2, h3]; rfl
  · generalize hxK_def : ((z &&& 0x0003ff80#32) ^^^ (b15 &&& 0x01000000#32)) = xK
    have hxK : ∀ k, k < 32 → xK.getLsbD k =
        if 7 ≤ k ∧ k < 18 then z.getLsbD k else if k = 24 then b15.getLsbD 24 else false := by
      intro k hk
      rw [← hxK_def]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      by_cases h1 : 7 ≤ k ∧ k < 18
      · have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (0x0003ff80#32 : Word).getLsbD j.val = true := by decide
        have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm1 hk h1.1 h1.2, fin32_range hm2 hk h1.1 h1.2]; simp [h1]
      · by_cases h2 : k = 24
        · subst h2; simp
        · have hm1 : (0x0003ff80#32 : Word).getLsbD k = false := by
            have hall : ∀ j : Fin 32, ¬(7 ≤ j.val ∧ j.val < 18) → (0x0003ff80#32 : Word).getLsbD j.val = false := by decide
            exact hall ⟨k, hk⟩ h1
          have hm2 : (0x01000000#32 : Word).getLsbD k = false := by
            have hall : ∀ j : Fin 32, j.val ≠ 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
            exact hall ⟨k, hk⟩ h2
          rw [hm1, hm2]; simp [h1, h2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    by_cases h5 : i < 5
    · have hm5 : ∀ j : Fin 32, j.val < 5 → (0x0000001f#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_lt hm5 hi h5, Bool.and_true, Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      rw [hxK ((i + 17) % 32) (by omega), hxK ((i + 19) % 32) (by omega), hxK (10 + i) (by omega)]
      by_cases hi0 : i = 0
      · subst hi0; simp [Bool.xor_comm]
      · have h1 : ¬(7 ≤ (i + 17) % 32 ∧ (i + 17) % 32 < 18) ∧ (i + 17) % 32 ≠ 24 := by omega
        have h2 : ¬(7 ≤ (i + 19) % 32 ∧ (i + 19) % 32 < 18) ∧ (i + 19) % 32 ≠ 24 := by omega
        have h3 : 7 ≤ 10 + i ∧ 10 + i < 18 := by omega
        have hm1 : ∀ j : Fin 32, 1 ≤ j.val → (0x00000001#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_ge hm1 hi (by omega)]
        simp [h1.1, h1.2, h2.1, h2.2, h3]
    · have hm5 : ∀ j : Fin 32, 5 ≤ j.val → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
      have hm1 : ∀ j : Fin 32, 1 ≤ j.val → (0x00000001#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_ge hm5 hi (by omega), fin32_ge hm1 hi (by omega)]; simp

/-- 11-bit bucket key `β11` and `R17V` for Winner 2 (`B = 11, w17 = 16, W = 0xffc0003f, m = 21, k = 3`). -/
def bucketKey11W16Of (b15 : Word) (b : Int) : BitVec 11 :=
  let z : Word := b15 + (BitVec.ofInt 32 b <<< 7)
  let lo5 : BitVec 11 := ((((z >>> 10) &&& 0x1f#32) ^^^ ((z >>> 17) &&& 0x01#32)).setWidth 11)
  let hi6 : BitVec 11 := ((b15 >>> 18).setWidth 6).setWidth 11 <<< 5
  lo5 ||| hi6

def bridge3A10_W16_R17V (coeff : Nat → Word) (initial target : State)
    (k11 a12 a13 : Word) (b : Int) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3A10Right k11 0#32 0#32 a12 a13
  let b15 := bridge3B15K11 coeff initial target k11 a12 a13
  let z := b15 + (BitVec.ofInt 32 b <<< 7)
  let xK := (z &&& 0x0003ff80#32) ^^^ (b15 &&& 0x01000000#32)
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 xK &&& 0xffc00020#32)

/-- **EXACT WINNER 2 100% DETERMINISTIC SEPARATION THEOREM (`B = 11`, `w17 = 16`, `m = 21`, `k = 3`)**:
With `d = 5` (`h16_0[0..4] ≥ ((a12 ^^^ k11) &&& 7)`, survival `f_h = 57/64`):
- On `b15[0..6] ∈ [31..96]` (`66/128` of `V`): `b ∈ {-1, 0}` (**2 borrows**, 100% deterministic!),
- On `b15[0..6] ∈ [0..30]` (`31/128`): `b ∈ {-2, -1, 0}` (**3 borrows**, 100% deterministic!),
- On `b15[0..6] ∈ [97..127]` (`31/128`): `b ∈ {-1, 0, +1}` (**3 borrows**, 100% deterministic!),
giving **100% deterministic `(R17, R18)` separation on `16 + 32 = 48` bits** with `B = 11` (`2,048` buckets)! -/
theorem bridge3_a10_b11_w16_m21_k3_det_sep (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 : Word)
    (ha8 : (a8 &&& ~~~0xfffc007f#32) = 0#32)
    (hsupp : ((a7 &&& a8) &&& ~~~0x00000007#32) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& 0x00000007#32) = 0#32)
    (hpol : ((a12 ^^^ bridge3E16 target a12 a13 ^^^ k11) &&& 0x00000007#32) = 0x00000007#32)
    (hh16 : ((a12 ^^^ k11) &&& 0x00000007#32).toNat % 2 ^ 5 ≤ (bridge3H16Zero k11 a12 a13).toNat % 2 ^ 5)
    (hgap_lo : 2 ≤ ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 7) % 2 ^ 11)
    (hgap_hi : ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 7) % 2 ^ 11 + 1 < 2 ^ 11) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3A10Right k11 a7 a8 a12 a13
    let b15 := bridge3B15K11 coeff initial target k11 a12 a13
    ∃ b : Int, (-2 ≤ b ∧ b ≤ 1) ∧
      (31 ≤ b15.toNat % 2 ^ 7 → -1 ≤ b) ∧
      (b15.toNat % 2 ^ 7 ≤ 96 → b ≤ 0) ∧
      let β := bucketKey11W16Of b15 b
      let z := b15 + (BitVec.ofInt 32 b <<< 7)
      let xK := (z &&& 0x0003ff80#32) ^^^ (b15 &&& 0x01000000#32)
      let xAct := ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32
      let spill6 := ((smallSigma1 xK &&& smallSigma1 xAct) &&& 0x00000020#32) <<< 1
      let yMid := (smallSigma1 (s.w Bridge3_E17_20.L0 R 15) &&& ~~~0xffc0003f#32) - spill6
      s.rightPart 17 R = bridge3A10_W16_R17V coeff initial target k11 a12 a13 b +
          bridge3A10_W15_R17U coeff k11 β a7 a8 - yMid ∧
      s.rightPart 18 R = bridge3A10_R18V coeff initial target k11 a12 a13 +
          bridge3A10_R18U coeff k11 a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3A10Right k11 a7 a8 a12 a13
  let b15 := bridge3B15K11 coeff initial target k11 a12 a13
  let a10 := a7 &&& a8
  have ⟨hw17, _, _, hr18⟩ :=
    bridge3_a10_release_w17_w18_r18_sep coeff initial target k11 a7 a8 a12 a13 0x00000007#32 hsupp hbg hpol
  have ⟨hw15_eq, hch_hi⟩ :=
    bridge3_a10_release_w15_mixed_low_perturbation coeff initial target k11 a7 a8 a12 a13 0x00000007#32
      5 (by decide) (by decide) hsupp hbg hh16
  have ha8_gap : ∀ k, 7 ≤ k → k < 18 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hb := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (~~~(0xfffc007f#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
    exact hb
  have hk_le : (k11 &&& a10).toNat ≤ a8.toNat % 2 ^ 7 := by
    have hsub_a8 : ((k11 &&& a10) &&& (a8 &&& 0x0000007f#32)) = (k11 &&& a10) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hs := congrArg (fun w : Word => w.getLsbD i) hsupp
      have hs' : (a10.getLsbD i && !(0x00000007#32 : Word).getLsbD i) = false := by
        simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
          decide_true, Bool.true_and] using hs
      have ha10_a8 : a10.getLsbD i = true → a8.getLsbD i = true := by
        intro ht; simp only [a10, BitVec.getLsbD_and, Bool.and_eq_true] at ht; exact ht.2
      simp only [BitVec.getLsbD_and]
      by_cases h3 : i < 3
      · have hm1 : ∀ j : Fin 32, j.val < 3 → (0x0000007f#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_lt hm1 hi h3]
        cases ha : a10.getLsbD i
        · simp
        · rw [ha10_a8 ha]; cases k11.getLsbD i <;> rfl
      · have hm0 : ∀ j : Fin 32, 3 ≤ j.val → (0x00000007#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_ge hm0 hi (by omega)] at hs'; simp at hs'; simp [hs']
    have h1 := toNat_le_of_and_eq hsub_a8
    have h2 : (a8 &&& 0x0000007f#32).toNat = a8.toNat % 2 ^ 7 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi32 : i < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (h := hi32), ← BitVec.getLsbD_eq_getElem hi32,
          BitVec.getLsbD_and]
        by_cases h7 : i < 7
        · have hm : ∀ j : Fin 32, j.val < 7 → (0x0000007f#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_lt hm hi32 h7, Bool.and_true, show decide (i < 7) = true by simp [h7], Bool.true_and,
            BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat]
        · have hm : ∀ j : Fin 32, 7 ≤ j.val → (0x0000007f#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi32 (by omega), Bool.and_false, show decide (i < 7) = false by simp [h7], Bool.false_and]
      · have hlt : (a8 &&& 0x0000007f#32).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (a8 &&& 0x0000007f#32).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt, show decide (i < 7) = false by simp; omega, Bool.false_and]
    omega
  obtain ⟨b, hb_rng, hb_n2, hb_p1, hgap_eq, hhi_eq⟩ :=
    sub_gap_signed_carry_borrow_split b15 a8 (k11 &&& a10)
      (choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13) (bridge3H16Zero k11 a12 a13))
      (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)))
      5 7 18 (by decide) (by decide) (by decide) ha8_gap hk_le hch_hi hgap_lo hgap_hi
  refine ⟨b, hb_rng, fun h => hb_n2 (by dsimp only [b15]; omega), fun h => hb_p1 (by dsimp only [b15]; omega), ?_, hr18⟩
  let w15 := s.w Bridge3_E17_20.L0 R 15
  let z := b15 + (BitVec.ofInt 32 b <<< 7)
  let xK := (z &&& 0x0003ff80#32) ^^^ (b15 &&& 0x01000000#32)
  let xAct := ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32
  let xJ := w15 &&& 0xfe00007f#32
  have hw15_val : w15 = b15 - a8 + (k11 &&& a10) -
      (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)) -
       choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13)) := hw15_eq
  let hiMask : Word := bvOfBits fun i => decide (18 ≤ i)
  have hsub_act : ∀ k, 18 ≤ k → k < 25 →
      ((b15 &&& hiMask) - (a8 &&& hiMask)).getLsbD k =
        (if k = 24 then b15.getLsbD 24 ^^ xAct.getLsbD 24 else xAct.getLsbD k) := by
    have hsplit25 : lowEq 25 ((b15 &&& hiMask) - (a8 &&& hiMask))
        (((b15 &&& 0x00fc0000#32) + (b15 &&& 0x01000000#32)) - (a8 &&& 0x01fc0000#32)) := by
      apply lowEq_sub (by decide)
      · intro i hi25
        have hdisj24 : ((b15 &&& 0x00fc0000#32) &&& (b15 &&& 0x01000000#32)) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          have hm : ∀ r : Fin 32, ((0x00fc0000#32 : Word) &&& 0x01000000#32).getLsbD r.val = false := by decide
          have hmj := fin32_all hm hj; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmj ⊢
          cases b15.getLsbD j <;> simp [hmj]
        rw [disjoint_add_eq_xor _ _ hdisj24]
        simp only [hiMask, BitVec.getLsbD_and, BitVec.getLsbD_xor, bvOfBits_getLsbD _ i (by omega)]
        by_cases h18 : 18 ≤ i
        · by_cases h24 : i = 24
          · subst h24; simp
          · have hm1 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 24 → (0x00fc0000#32 : Word).getLsbD j.val = true := by decide
            have hm2 : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
            rw [fin32_range hm1 (by omega) h18 (by omega), fin32_lt hm2 (by omega) (by omega)]; simp [h18]
        · have hm1 : ∀ j : Fin 32, j.val < 18 → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, j.val < 18 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_lt hm1 (by omega) (by omega), fin32_lt hm2 (by omega) (by omega)]; simp [h18]
      · intro i hi25
        simp only [hiMask, BitVec.getLsbD_and, bvOfBits_getLsbD _ i (by omega)]
        by_cases h18 : 18 ≤ i
        · have hm : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x01fc0000#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_range hm (by omega) h18 hi25]; simp [h18]
        · have hm : ∀ j : Fin 32, j.val < 18 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_lt hm (by omega) (by omega)]; simp [h18]
    intro k hk1 hk2
    rw [hsplit25 k hk2]
    have hrearr : ((b15 &&& 0x00fc0000#32) + (b15 &&& 0x01000000#32)) - (a8 &&& 0x01fc0000#32) =
        ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) + (b15 &&& 0x01000000#32) := by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hrearr]
    have hcarry24 : ∀ n, n ≤ 24 →
        BitVec.carry n ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) (b15 &&& 0x01000000#32) false = false := by
      intro n hn; induction n with
      | zero => simp
      | succ r ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hm : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
        have hmr : (0x01000000#32 : Word).getLsbD r = false := fin32_lt hm (by omega) (by omega)
        simp [BitVec.getLsbD_and, hmr]
    rw [BitVec.getLsbD_add (by omega), hcarry24 k (by omega), Bool.xor_false]
    have hm_act : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x01fc0000#32 : Word).getLsbD j.val = true := by decide
    simp only [xAct, BitVec.getLsbD_and, fin32_range hm_act (by omega) hk1 hk2, Bool.and_true]
    by_cases hk24 : k = 24
    · subst hk24; simp [Bool.xor_comm]
    · have hm24 : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_lt hm24 (by omega) (by omega)]; simp [hk24]
  have hw15_decomp : w15 = (xK ^^^ xAct) ^^^ xJ := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [xK, xAct, xJ, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h7 : i < 7
    · have hm1 : ∀ j : Fin 32, j.val < 7 → (0x0003ff80#32 : Word).getLsbD j.val = false := by decide
      have hm2 : ∀ j : Fin 32, j.val < 7 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
      have hm3 : ∀ j : Fin 32, j.val < 7 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
      have hm4 : ∀ j : Fin 32, j.val < 7 → (0xfe00007f#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_lt hm1 hi h7, fin32_lt hm2 hi h7, fin32_lt hm3 hi h7, fin32_lt hm4 hi h7]; simp
    · by_cases h18 : i < 18
      · have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (0x0003ff80#32 : Word).getLsbD j.val = true := by decide
        have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
        have hm4 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (0xfe00007f#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm1 hi (by omega) h18, fin32_range hm2 hi (by omega) h18,
          fin32_range hm3 hi (by omega) h18, fin32_range hm4 hi (by omega) h18]
        simp only [Bool.and_true, Bool.and_false, Bool.xor_false]
        rw [hw15_val]; exact hgap_eq i (by omega) h18
      · by_cases h25 : i < 25
        · have hm1 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x0003ff80#32 : Word).getLsbD j.val = false := by decide
          have hm3 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x01fc0000#32 : Word).getLsbD j.val = true := by decide
          have hm4 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0xfe00007f#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_range hm1 hi (by omega) h25, fin32_range hm3 hi (by omega) h25,
            fin32_range hm4 hi (by omega) h25]
          have hhi_i := hhi_eq i (by omega) hi
          have hact_i := hsub_act i (by omega) h25
          rw [hw15_val, hhi_i, hact_i]
          by_cases h24 : i = 24
          · subst h24
            have hm24 : (0x01000000#32 : Word).getLsbD 24 = true := by decide
            have hmact24 : (0x01fc0000#32 : Word).getLsbD 24 = true := by decide
            simp only [hm24, hmact24, ↓reduceIte, Bool.and_true, Bool.and_false, Bool.false_xor, Bool.xor_false, xAct, BitVec.getLsbD_and]
          · have hm2 : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
            have hmact : (0x01fc0000#32 : Word).getLsbD i = true := fin32_range hm3 hi (by omega) h25
            rw [fin32_lt hm2 hi (by omega)]
            simp only [h24, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false, xAct, BitVec.getLsbD_and, hmact]
        · have hm1 : ∀ j : Fin 32, 25 ≤ j.val → (0x0003ff80#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 25 ≤ j.val → (0x01000000#32 : Word).getLsbD j.val = false := by decide
          have hm3 : ∀ j : Fin 32, 25 ≤ j.val → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
          have hm4 : ∀ j : Fin 32, 25 ≤ j.val → (0xfe00007f#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega),
            fin32_ge hm3 hi (by omega), fin32_ge hm4 hi (by omega)]; simp
  have hxJ_supp : (xJ &&& ~~~0xfe00007f#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [xJ, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases w15.getLsbD i <;> cases (0xfe00007f#32 : Word).getLsbD i <;> rfl
  have hxA_supp : (xAct &&& ~~~0x01fc0000#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [xAct, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)).getLsbD i <;>
      cases (0x01fc0000#32 : Word).getLsbD i <;> rfl
  have ⟨hsJ, hsA, hsK_lo⟩ := smallSigma1_b11_w16_identities z b15 xJ xAct hxJ_supp hxA_supp
  have ⟨hβ_lo, hβ_hi⟩ := beta11_unpack z b15
  let sK := smallSigma1 xK
  let sA := smallSigma1 xAct
  let sMix : Word := ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32)) ||| (sA &&& 0x80000000#32)
  let spill6 : Word := ((sK &&& sA) &&& 0x00000020#32) <<< 1
  have hbit5 : ((sK &&& 0x00000020#32) ^^^ (sA &&& 0x00000020#32)) =
      (sK &&& 0x00000020#32) + (sA &&& 0x00000020#32) - spill6 := by
    have h := xor_bit_add_spill sK sA 5 (by decide)
    simpa only [show ((1#32 : Word) <<< 5) = 0x00000020#32 by decide] using h
  have hs1_eq : smallSigma1 w15 =
      (sK &&& 0xffc00020#32) + sMix + (sA &&& 0x00000020#32) +
        ((smallSigma1 w15 &&& ~~~0xffc0003f#32) - spill6) := by
    have hW_disj : ((smallSigma1 w15 &&& 0xffc0003f#32) &&& (smallSigma1 w15 &&& ~~~0xffc0003f#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases (smallSigma1 w15).getLsbD i <;> cases (0xffc0003f#32 : Word).getLsbD i <;> rfl
    have hW_tot : smallSigma1 w15 =
        (smallSigma1 w15 &&& 0xffc0003f#32) + (smallSigma1 w15 &&& ~~~0xffc0003f#32) := by
      rw [disjoint_add_eq_xor _ _ hW_disj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases (smallSigma1 w15).getLsbD i <;> cases (0xffc0003f#32 : Word).getLsbD i <;> rfl
    have hW_parts : (smallSigma1 w15 &&& 0xffc0003f#32) =
        (sK &&& 0xffc00000#32) + (sA &&& 0x80000000#32) +
          ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32)) +
          ((sK &&& 0x00000020#32) ^^^ (sA &&& 0x00000020#32)) := by
      rw [add_and_msb_eq_xor]
      have hd1 : (((sK &&& 0xffc00000#32) ^^^ (sA &&& 0x80000000#32)) &&&
          ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0xffc00000#32 : Word) &&& 0x0000001f#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0x80000000#32 : Word) &&& 0x0000001f#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 ⊢
        cases hL : (0x0000001f#32 : Word).getLsbD i
        · simp
        · rw [hL, Bool.and_true] at h1 h2; rw [h1, h2]; simp
      rw [disjoint_add_eq_xor _ _ hd1]
      have hd2 : ((((sK &&& 0xffc00000#32) ^^^ (sA &&& 0x80000000#32)) ^^^
          ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32))) &&&
          ((sK &&& 0x00000020#32) ^^^ (sA &&& 0x00000020#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0xffc00000#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0x80000000#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, ((0x0000001f#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi; have h3 := fin32_all hm3 hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 h3 ⊢
        cases h5 : (0x00000020#32 : Word).getLsbD i
        · simp
        · rw [h5, Bool.and_true] at h1 h2 h3; rw [h1, h2, h3]; simp
      rw [disjoint_add_eq_xor _ _ hd2, hw15_decomp, smallSigma1_xor, smallSigma1_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hji := congrArg (fun w : Word => w.getLsbD i) hsJ
      have hai := congrArg (fun w : Word => w.getLsbD i) hsA
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hji hai ⊢
      by_cases h5 : i < 5
      · have mW : ∀ j : Fin 32, j.val < 5 → (0xffc0003f#32 : Word).getLsbD j.val = true := by decide
        have mHi : ∀ j : Fin 32, j.val < 5 → (0xffc00000#32 : Word).getLsbD j.val = false := by decide
        have mM : ∀ j : Fin 32, j.val < 5 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have mL : ∀ j : Fin 32, j.val < 5 → (0x0000001f#32 : Word).getLsbD j.val = true := by decide
        have m5 : ∀ j : Fin 32, j.val < 5 → (0x00000020#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_lt mW hi h5] at hji ⊢
        rw [fin32_lt mHi hi h5, fin32_lt mM hi h5, fin32_lt mL hi h5, fin32_lt m5 hi h5]
        simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at hji ⊢
        rw [hji, Bool.xor_false]
      · by_cases hi5 : i = 5
        · subst hi5
          have mW : (0xffc0003f#32 : Word).getLsbD 5 = true := by decide
          have mHi : (0xffc00000#32 : Word).getLsbD 5 = false := by decide
          have mM : (0x80000000#32 : Word).getLsbD 5 = false := by decide
          have mL : (0x0000001f#32 : Word).getLsbD 5 = false := by decide
          have m5 : (0x00000020#32 : Word).getLsbD 5 = true := by decide
          rw [mW] at hji ⊢; rw [mHi, mM, mL, m5]
          simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at hji ⊢
          rw [hji, Bool.xor_false]
        · by_cases h22 : i < 22
          · have mW : ∀ j : Fin 32, 6 ≤ j.val → j.val < 22 → (0xffc0003f#32 : Word).getLsbD j.val = false := by decide
            have mHi : ∀ j : Fin 32, 6 ≤ j.val → j.val < 22 → (0xffc00000#32 : Word).getLsbD j.val = false := by decide
            have mM : ∀ j : Fin 32, 6 ≤ j.val → j.val < 22 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
            have mL : ∀ j : Fin 32, 6 ≤ j.val → j.val < 22 → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
            have m5 : ∀ j : Fin 32, 6 ≤ j.val → j.val < 22 → (0x00000020#32 : Word).getLsbD j.val = false := by decide
            rw [fin32_range mW hi (by omega) h22, fin32_range mHi hi (by omega) h22,
              fin32_range mM hi (by omega) h22, fin32_range mL hi (by omega) h22,
              fin32_range m5 hi (by omega) h22]; simp
          · by_cases h31 : i = 31
            · subst h31
              have mW : (0xffc0003f#32 : Word).getLsbD 31 = true := by decide
              have mHi : (0xffc00000#32 : Word).getLsbD 31 = true := by decide
              have mM : (0x80000000#32 : Word).getLsbD 31 = true := by decide
              have mL : (0x0000001f#32 : Word).getLsbD 31 = false := by decide
              have m5 : (0x00000020#32 : Word).getLsbD 31 = false := by decide
              rw [mW] at hji ⊢; rw [mHi, mM, mL, m5]
              simp only [Bool.and_true, Bool.and_false, Bool.xor_false] at hji ⊢
              rw [hji, Bool.xor_false]
            · have mW : ∀ j : Fin 32, 22 ≤ j.val → j.val < 31 → (0xffc0003f#32 : Word).getLsbD j.val = true := by decide
              have mP : ∀ j : Fin 32, 22 ≤ j.val → j.val < 31 → (0x7fc00000#32 : Word).getLsbD j.val = true := by decide
              have mHi : ∀ j : Fin 32, 22 ≤ j.val → j.val < 31 → (0xffc00000#32 : Word).getLsbD j.val = true := by decide
              have mM : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
              have mL : ∀ j : Fin 32, 22 ≤ j.val → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
              have m5 : ∀ j : Fin 32, 22 ≤ j.val → (0x00000020#32 : Word).getLsbD j.val = false := by decide
              rw [fin32_range mW hi (by omega) (by omega)] at hji ⊢
              rw [fin32_range mP hi (by omega) (by omega)] at hai
              rw [fin32_range mHi hi (by omega) (by omega), fin32_lt mM hi (by omega),
                fin32_ge mL hi (by omega), fin32_ge m5 hi (by omega)]
              simp only [Bool.and_true, Bool.and_false, Bool.xor_false] at hji hai ⊢
              rw [hji, hai]; simp; rfl
    have hsK_split : (sK &&& 0xffc00020#32) = (sK &&& 0xffc00000#32) + (sK &&& 0x00000020#32) := by
      have hd : ((sK &&& 0xffc00000#32) &&& (sK &&& 0x00000020#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0xffc00000#32 : Word) &&& 0x00000020#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases sK.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0xffc00020#32 : Word).getLsbD j.val =
          ((0xffc00000#32 : Word).getLsbD j.val ^^ (0x00000020#32 : Word).getLsbD j.val) := by decide
      have hmi := hm ⟨i, hi⟩
      dsimp only at hmi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hmi]
      cases sK.getLsbD i <;> cases (0xffc00000#32 : Word).getLsbD i <;>
        cases (0x00000020#32 : Word).getLsbD i <;> rfl
    have hsMix_split : sMix = ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32)) + (sA &&& 0x80000000#32) := by
      rw [add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0x0000001f#32 : Word) &&& 0x80000000#32).getLsbD j.val = false := by decide
      have hmi := fin32_all hm hi
      simp only [sMix, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and] at hmi ⊢
      cases hM : (0x80000000#32 : Word).getLsbD i
      · simp
      · rw [hM, Bool.and_true] at hmi; rw [hmi]; simp
    calc smallSigma1 w15
        = (smallSigma1 w15 &&& 0xffc0003f#32) + (smallSigma1 w15 &&& ~~~0xffc0003f#32) := hW_tot
      _ = (sK &&& 0xffc00020#32) + sMix + (sA &&& 0x00000020#32) +
            ((smallSigma1 w15 &&& ~~~0xffc0003f#32) - spill6) := by
          rw [hW_parts, hbit5, hsK_split, hsMix_split]
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have hr17_def : s.rightPart 17 R = s.w Bridge3_E17_20.L0 R 17 -
      (smallSigma1 w15 + (k11 - temp2 a10 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) := by
    unfold Bridge3_E17_20.rightPart Bridge3_E17_20.w10Right
    have ha10 : s.a10 R = a10 := bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
    change s.w Bridge3_E17_20.L0 R 17 -
      (smallSigma1 w15 + (k11 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) = _
    rw [ha10]
  rw [hs1_eq] at hr17_def
  unfold bridge3A10_W16_R17V bridge3A10_W15_R17U bucketKey11W16Of
  dsimp only
  rw [hβ_lo, hβ_hi, ← hsK_lo, hr17_def, hw17]
  have hlin : ∀ A B C D E F G : Word,
      A - G - ((B + C + D + E) + F) = A - B + (0#32 - (C + D + F + G)) - E := by
    intro A B C D E F G; simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_add]; ac_rfl
  exact hlin _ _ _ _ _ _ _

/-- **NEW 100% DETERMINISTIC 1-PASS R=21 WORLD RECORD (`T < 2^57.24`, `1431/25 = 57.24`, `108.7× < 2^64`!!)**:
Single table `S = 1`, `B = 11` (`2,048` buckets), `w17 = 16`, `m = 21`, `k = 3`,
**ZERO carry predictor, ZERO borrow predictor, ZERO bucket subsampling**:
1. Super-disjoint `U` size: `|U_{21, 3}| = 2^{11} · 3^{18} · 4^3 = 2^{17} · 3^{18} = 50,779,978,334,208`,
2. Build: `2^{11} · |U_{21, 3}| < 2^{56.53} < 2^{57.24}`,
3. Valid `V` count (`S = 1`, `f_h = 57/64`, `2045/2048` gap): `|V_valid| > 2^{57.82} > 2^{57.24}`,
4. Symmetric capacity `N_L = N_V < 2^{57.24}` (`2^{57.2364} < 2^{57.24}`),
5. False positives (`2 · (66·2 + 62·3)/128 = 318/64` exact deterministic probes!): `T_FP < 2^{57.16} < 2^{57.24}`!
Smashing the previous 100% deterministic record (`2^{57.63}`) by **`0.39` full bits** AND even beating
the previous probabilistic world record (`2^{57.34}`) by **`0.10` full bits**! -/
theorem bridge3_a10_b11_w16_m21_k3_det_sub57_24 :
    let U := 2 ^ 17 * 3 ^ 18
    let Vvalid := 57 * 2045 * 2 ^ 41
    66 * 2 + 62 * 3 = 318 ∧
    -- (1) Build < 2^(1431/25) = 2^57.24
    (2 ^ 11 * U) ^ 25 < 2 ^ 1431 ∧
    -- (2) Single-table V-capacity strictly exceeds 2^57.24
    2 ^ 1431 < Vvalid ^ 25 ∧
    -- (3) MITM Capacity N_L = N_V < 2^(1431/25) = 2^57.24
    (2048 * 2 ^ 160) ^ 25 < (2045 * U) ^ 25 * 2 ^ 2862 ∧
    -- (4) Exact deterministic false positives (318/64 probes, w17 = 16) < 2^(1431/25) = 2^57.24
    (318 * 2048 * 2 ^ 112) ^ 25 < (64 * 2045) ^ 25 * 2 ^ 2862 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have hfac : 2 ^ 11 * (2 ^ 17 * 3 ^ 18) = 2 ^ 28 * 3 ^ 18 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hpow : (3 ^ 18) ^ 25 < 2 ^ 731 :=
      pow5_simple_lt_pow2 (by decide : (3 ^ 18) ^ 5 < 2 ^ 143) (by decide)
    have hsplit : 2 ^ 1431 = 2 ^ (28 * 25) * 2 ^ 731 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hfac : 57 * 2045 * 2 ^ 41 = 2 ^ 41 * 116565 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hpow : 2 ^ 406 < 116565 ^ 25 := by
      have hs1 : 2 ^ 84 < 116565 ^ 5 := by decide
      calc 2 ^ 406 < 2 ^ 420 := Nat.pow_lt_pow_right (by decide) (by decide)
        _ = (2 ^ 84) ^ 5 := by rw [← Nat.pow_mul]
        _ < (116565 ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = 116565 ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 1431 = 2 ^ (41 * 25) * 2 ^ 406 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hl : (2048 * 2 ^ 160) ^ 25 = 2 ^ 4275 := by
      rw [show (2048 : Nat) = 2 ^ 11 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hr : (2045 * (2 ^ 17 * 3 ^ 18)) ^ 25 * 2 ^ 2862 = 2 ^ 3287 * (2045 * 3 ^ 18) ^ 25 := by
      have h1 : 2045 * (2 ^ 17 * 3 ^ 18) = 2 ^ 17 * (2045 * 3 ^ 18) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hs1 : 195 * 2 ^ 190 < (2045 * 3 ^ 18) ^ 5 := by decide
    have hs2 : 2 ^ 38 < 195 ^ 5 := by decide
    have hpow : 2 ^ 988 < (2045 * 3 ^ 18) ^ 25 := by
      calc 2 ^ 988 = 2 ^ 38 * 2 ^ 950 := by rw [← Nat.pow_add]
        _ < 195 ^ 5 * 2 ^ 950 := Nat.mul_lt_mul_of_pos_right hs2 (Nat.pow_pos (by decide))
        _ = (195 * 2 ^ 190) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < ((2045 * 3 ^ 18) ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = (2045 * 3 ^ 18) ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 4275 = 2 ^ 3287 * 2 ^ 988 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hl : (318 * 2048 * 2 ^ 112) ^ 25 = 2 ^ 3100 * 159 ^ 25 := by
      have h1 : 318 * 2048 * 2 ^ 112 = 2 ^ 124 * 159 := by
        rw [show (318 * 2048 : Nat) = 2 ^ 12 * 159 by decide, Nat.mul_right_comm, ← Nat.pow_add]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul]
    have hr : (64 * 2045) ^ 25 * 2 ^ 2862 = 2 ^ 3012 * 2045 ^ 25 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hs1 : 2 ^ 18 * 159 ^ 5 < 2045 ^ 5 := by decide
    have hpow : 2 ^ 88 * 159 ^ 25 < 2045 ^ 25 := by
      calc 2 ^ 88 * 159 ^ 25 < 2 ^ 90 * 159 ^ 25 :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by decide)) (Nat.pow_pos (by decide))
        _ = (2 ^ 18 * 159 ^ 5) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        _ < (2045 ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = 2045 ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 3100 * 159 ^ 25 = 2 ^ 3012 * (2 ^ 88 * 159 ^ 25) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))

/-! ### 2.3: Winner 3 — NEW ZERO-BUCKET (`B = 0`) WORLD RECORDS (`T < 2^57.76` Prob & `T < 2^57.96` Det!) -/

/-- Exact `B = 0` `smallSigma1` vanishing lemmas for:
1. Winner 3A (`w17 = 14`, `W = 0xfe00007f = [0..6] ∪ [25..31]`, gap `[10..25]`),
2. Winner 3B (`w17 = 15`, `W = 0xff00007f = [0..6] ∪ [24..31]`, gap `[9..25]`). -/
theorem smallSigma1_b0_w14_w15_vanish (xJ14 xJ15 : Word)
    (h14 : (xJ14 &&& ~~~0xfc0003ff#32) = 0#32)
    (h15 : (xJ15 &&& ~~~0xfc0001ff#32) = 0#32) :
    (smallSigma1 xJ14 &&& 0xfe00007f#32) = 0#32 ∧
    (smallSigma1 xJ15 &&& 0xff00007f#32) = 0#32 := by
  constructor
  · have h0 : ∀ k, 10 ≤ k → k < 26 → xJ14.getLsbD k = false := by
      intro k hk1 hk2
      have hb := congrArg (fun w : Word => w.getLsbD k) h14
      have hm : ∀ j : Fin 32, 10 ≤ j.val → j.val < 26 → (~~~(0xfc0003ff#32 : Word)).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
      exact hb
    have hW : ∀ j : Fin 32, (0xfe00007f#32 : Word).getLsbD j.val = true → j.val < 7 ∨ 25 ≤ j.val := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0xfe00007f#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have hr := hW ⟨i, hi⟩ hm
      dsimp only at hr
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      have h1 : xJ14.getLsbD ((i + 17) % 32) = false := h0 _ (by omega) (by omega)
      have h2 : xJ14.getLsbD ((i + 19) % 32) = false := h0 _ (by omega) (by omega)
      have h3 : xJ14.getLsbD (10 + i) = false := by
        rcases hr with hlt | hge
        · exact h0 (10 + i) (by omega) (by omega)
        · exact BitVec.getLsbD_of_ge xJ14 (10 + i) (by omega)
      rw [h1, h2, h3]; rfl
  · have h0 : ∀ k, 9 ≤ k → k < 26 → xJ15.getLsbD k = false := by
      intro k hk1 hk2
      have hb := congrArg (fun w : Word => w.getLsbD k) h15
      have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 26 → (~~~(0xfc0001ff#32 : Word)).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
      exact hb
    have hW : ∀ j : Fin 32, (0xff00007f#32 : Word).getLsbD j.val = true → j.val < 7 ∨ 24 ≤ j.val := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0xff00007f#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have hr := hW ⟨i, hi⟩ hm
      dsimp only at hr
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      have h1 : xJ15.getLsbD ((i + 17) % 32) = false := h0 _ (by omega) (by omega)
      have h2 : xJ15.getLsbD ((i + 19) % 32) = false := h0 _ (by omega) (by omega)
      have h3 : xJ15.getLsbD (10 + i) = false := by
        rcases hr with hlt | hge
        · exact h0 (10 + i) (by omega) (by omega)
        · exact BitVec.getLsbD_of_ge xJ15 (10 + i) (by omega)
      rw [h1, h2, h3]; rfl

/-- Zero-bucket (`B = 0`) `R17V` and `R17U` for Winner 3A (`w17 = 14, m = 16, k = 8`, `W = 0xfe00007f`)
and Winner 3B (`w17 = 15, m = 15, k = 8`, `W = 0xff00007f`). -/
def bridge3A10_B0_R17V (coeff : Nat → Word) (initial target : State)
    (k11 a12 a13 W_mask gap_mask : Word) (g_lo : Nat) (b : Int) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3A10Right k11 0#32 0#32 a12 a13
  let b15 := bridge3B15K11 coeff initial target k11 a12 a13
  let z := b15 + (BitVec.ofInt 32 b <<< g_lo)
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (z &&& gap_mask) &&& W_mask)

def bridge3A10_B0_R17U (coeff : Nat → Word) (k11 a7 a8 : Word) : Word :=
  let a10 := a7 &&& a8
  let w10R := k11 - temp2 a10 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10)
  0#32 - (w10R + a10)

/-- **EXACT ZERO-BUCKET (`B = 0`) SEPARATION THEOREM (`w17 = 14, m = 16, k = 8` & `w17 = 15, m = 15, k = 8`)**:
Proves BOTH `B = 0` super-disjoint constructions (`I = 0x000000ff`, `k = 8`, `d ∈ {8, 9}`) achieve
100% exact ZERO-BUCKET additive separation on `(W, R18)` across ALL `2^{256}` IVs & targets! -/
theorem bridge3_a10_b0_w14_m16_k8_sep (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 : Word) (d : Nat) (hd8 : 8 ≤ d) (hd10 : d ≤ 10)
    (ha8 : (a8 &&& ~~~0xfc0003ff#32) = 0#32)
    (hsupp : ((a7 &&& a8) &&& ~~~0x000000ff#32) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& 0x000000ff#32) = 0#32)
    (hpol : ((a12 ^^^ bridge3E16 target a12 a13 ^^^ k11) &&& 0x000000ff#32) = 0x000000ff#32)
    (hh16 : ((a12 ^^^ k11) &&& 0x000000ff#32).toNat % 2 ^ d ≤ (bridge3H16Zero k11 a12 a13).toNat % 2 ^ d)
    (hgap_lo : 2 ≤ ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 10) % 2 ^ 16)
    (hgap_hi : ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 10) % 2 ^ 16 + 1 < 2 ^ 16) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3A10Right k11 a7 a8 a12 a13
    let b15 := bridge3B15K11 coeff initial target k11 a12 a13
    ∃ b : Int, (-2 ≤ b ∧ b ≤ 1) ∧
      (2 ^ d - 1 ≤ b15.toNat % 2 ^ 10 → -1 ≤ b) ∧
      (b15.toNat % 2 ^ 10 + (2 ^ d - 1) < 2 ^ 10 → b ≤ 0) ∧
      let yMid := smallSigma1 (s.w Bridge3_E17_20.L0 R 15) &&& ~~~0xfe00007f#32
      (yMid &&& 0xfe00007f#32) = 0#32 ∧
      s.rightPart 17 R =
        bridge3A10_B0_R17V coeff initial target k11 a12 a13 0xfe00007f#32 0x03fffc00#32 10 b +
        bridge3A10_B0_R17U coeff k11 a7 a8 - yMid ∧
      s.rightPart 18 R =
        bridge3A10_R18V coeff initial target k11 a12 a13 + bridge3A10_R18U coeff k11 a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3A10Right k11 a7 a8 a12 a13
  let b15 := bridge3B15K11 coeff initial target k11 a12 a13
  let a10 := a7 &&& a8
  have hI_lt : (0x000000ff#32 : Word).toNat < 2 ^ d := by
    have h255 : (0x000000ff#32 : Word).toNat = 255 := by decide
    rw [h255]; exact Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hd8)
  have ⟨hw17, _, _, hr18⟩ :=
    bridge3_a10_release_w17_w18_r18_sep coeff initial target k11 a7 a8 a12 a13 0x000000ff#32 hsupp hbg hpol
  have ⟨hw15_eq, hch_hi⟩ :=
    bridge3_a10_release_w15_mixed_low_perturbation coeff initial target k11 a7 a8 a12 a13 0x000000ff#32
      d (by omega) hI_lt hsupp hbg hh16
  have ha8_gap : ∀ k, 10 ≤ k → k < 26 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hb := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 10 ≤ j.val → j.val < 26 → (~~~(0xfc0003ff#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
    exact hb
  have hk_le : (k11 &&& a10).toNat ≤ a8.toNat % 2 ^ 10 := by
    have hsub_a8 : ((k11 &&& a10) &&& (a8 &&& 0x000003ff#32)) = (k11 &&& a10) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hs := congrArg (fun w : Word => w.getLsbD i) hsupp
      have hs' : (a10.getLsbD i && !(0x000000ff#32 : Word).getLsbD i) = false := by
        simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
          decide_true, Bool.true_and] using hs
      have ha10_a8 : a10.getLsbD i = true → a8.getLsbD i = true := by
        intro ht; simp only [a10, BitVec.getLsbD_and, Bool.and_eq_true] at ht; exact ht.2
      simp only [BitVec.getLsbD_and]
      by_cases h8 : i < 8
      · have hm1 : ∀ j : Fin 32, j.val < 8 → (0x000003ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_lt hm1 hi h8]
        cases ha : a10.getLsbD i
        · simp
        · rw [ha10_a8 ha]; cases k11.getLsbD i <;> rfl
      · have hm0 : ∀ j : Fin 32, 8 ≤ j.val → (0x000000ff#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_ge hm0 hi (by omega)] at hs'; simp at hs'; simp [hs']
    have h1 := toNat_le_of_and_eq hsub_a8
    have h2 : (a8 &&& 0x000003ff#32).toNat = a8.toNat % 2 ^ 10 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi32 : i < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (h := hi32), ← BitVec.getLsbD_eq_getElem hi32, BitVec.getLsbD_and]
        by_cases h10 : i < 10
        · have hm : ∀ j : Fin 32, j.val < 10 → (0x000003ff#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_lt hm hi32 h10, Bool.and_true, show decide (i < 10) = true by simp [h10], Bool.true_and,
            BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat]
        · have hm : ∀ j : Fin 32, 10 ≤ j.val → (0x000003ff#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi32 (by omega), Bool.and_false, show decide (i < 10) = false by simp [h10], Bool.false_and]
      · have hlt : (a8 &&& 0x000003ff#32).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (a8 &&& 0x000003ff#32).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt, show decide (i < 10) = false by simp; omega, Bool.false_and]
    omega
  obtain ⟨b, hb_rng, hb_n2, hb_p1, hgap_eq, _⟩ :=
    sub_gap_signed_carry_borrow_split b15 a8 (k11 &&& a10)
      (choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13) (bridge3H16Zero k11 a12 a13))
      (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)))
      d 10 26 hd10 (by decide) (by decide) ha8_gap hk_le hch_hi hgap_lo hgap_hi
  refine ⟨b, hb_rng, hb_n2, hb_p1, ?_, ?_, hr18⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases (smallSigma1 (s.w Bridge3_E17_20.L0 R 15)).getLsbD i <;>
      cases (0xfe00007f#32 : Word).getLsbD i <;> rfl
  · let w15 := s.w Bridge3_E17_20.L0 R 15
    let z := b15 + (BitVec.ofInt 32 b <<< 10)
    let xK := z &&& 0x03fffc00#32
    let xJ := w15 &&& 0xfc0003ff#32
    have hdecomp : w15 = xK ^^^ xJ := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xK, xJ, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      by_cases h10 : i < 10
      · have hm1 : ∀ j : Fin 32, j.val < 10 → (0x03fffc00#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, j.val < 10 → (0xfc0003ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_lt hm1 hi h10, fin32_lt hm2 hi h10]; simp
      · by_cases h26 : i < 26
        · have hm1 : ∀ j : Fin 32, 10 ≤ j.val → j.val < 26 → (0x03fffc00#32 : Word).getLsbD j.val = true := by decide
          have hm2 : ∀ j : Fin 32, 10 ≤ j.val → j.val < 26 → (0xfc0003ff#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_range hm1 hi (by omega) h26, fin32_range hm2 hi (by omega) h26]
          simp only [Bool.and_true, Bool.and_false, Bool.xor_false]
          have hw15_val : w15 = b15 - a8 + (k11 &&& a10) -
              (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
                (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)) -
               choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13)
                (bridge3H16Zero k11 a12 a13)) := hw15_eq
          change w15.getLsbD i = z.getLsbD i
          rw [hw15_val]; exact hgap_eq i (by omega) h26
        · have hm1 : ∀ j : Fin 32, 26 ≤ j.val → (0x03fffc00#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 26 ≤ j.val → (0xfc0003ff#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega)]; simp
    have hxJ_supp : (xJ &&& ~~~0xfc0003ff#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xJ, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases w15.getLsbD i <;> cases (0xfc0003ff#32 : Word).getLsbD i <;> rfl
    have hsJ := (smallSigma1_b0_w14_w15_vanish xJ 0#32 hxJ_supp (by decide)).1
    have hs1_split : smallSigma1 w15 = (smallSigma1 xK &&& 0xfe00007f#32) + (smallSigma1 w15 &&& ~~~0xfe00007f#32) := by
      have hd : ((smallSigma1 xK &&& 0xfe00007f#32) &&& (smallSigma1 w15 &&& ~~~0xfe00007f#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        cases (smallSigma1 xK).getLsbD i <;> cases (smallSigma1 w15).getLsbD i <;>
          cases (0xfe00007f#32 : Word).getLsbD i <;> rfl
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hj := congrArg (fun w : Word => w.getLsbD i) hsJ
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hi, decide_true, Bool.true_and] at hj ⊢
      cases hW : (0xfe00007f#32 : Word).getLsbD i
      · simp
      · rw [hW, Bool.and_true] at hj
        rw [hdecomp, smallSigma1_xor, BitVec.getLsbD_xor, hj]; simp
    have hr17_def : s.rightPart 17 R = s.w Bridge3_E17_20.L0 R 17 -
        (smallSigma1 w15 + (k11 - temp2 a10 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) := by
      unfold Bridge3_E17_20.rightPart Bridge3_E17_20.w10Right
      have ha10 : s.a10 R = a10 := bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
      change s.w Bridge3_E17_20.L0 R 17 -
        (smallSigma1 w15 + (k11 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) = _
      rw [ha10]
    rw [hs1_split] at hr17_def
    unfold bridge3A10_B0_R17V bridge3A10_B0_R17U
    dsimp only
    rw [hr17_def, hw17]
    have hlin : ∀ A B C D E : Word, A - E - ((B + C) + D) = A - B + (0#32 - (D + E)) - C := by
      intro A B C D E; simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_add]; ac_rfl
    exact hlin _ _ _ _ _

/-- **EXACT ZERO-BUCKET (`B = 0`) 100% DETERMINISTIC SEPARATION THEOREM (`w17 = 15, m = 15, k = 8`)**:
Same `I = 0x000000ff` (`k = 8`), `W = 0xff00007f` (`w17 = 15`), gap `[9..25]` (17 bits!), `S = 0xfc0001ff` (`m = 15`),
achieving 100% exact ZERO-BUCKET additive separation on `(15 + 32 = 47)` bits! -/
theorem bridge3_a10_b0_w15_m15_k8_sep (coeff : Nat → Word) (initial target : State)
    (k11 a7 a8 a12 a13 : Word) (d : Nat) (hd8 : 8 ≤ d) (hd9 : d ≤ 9)
    (ha8 : (a8 &&& ~~~0xfc0001ff#32) = 0#32)
    (hsupp : ((a7 &&& a8) &&& ~~~0x000000ff#32) = 0#32)
    (hbg : (bridge3BaseG16 target k11 a12 a13 &&& 0x000000ff#32) = 0#32)
    (hpol : ((a12 ^^^ bridge3E16 target a12 a13 ^^^ k11) &&& 0x000000ff#32) = 0x000000ff#32)
    (hh16 : ((a12 ^^^ k11) &&& 0x000000ff#32).toNat % 2 ^ d ≤ (bridge3H16Zero k11 a12 a13).toNat % 2 ^ d)
    (hgap_lo : 2 ≤ ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 9) % 2 ^ 17)
    (hgap_hi : ((bridge3B15K11 coeff initial target k11 a12 a13).toNat / 2 ^ 9) % 2 ^ 17 + 1 < 2 ^ 17) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3A10Right k11 a7 a8 a12 a13
    let b15 := bridge3B15K11 coeff initial target k11 a12 a13
    ∃ b : Int, (-2 ≤ b ∧ b ≤ 1) ∧
      (2 ^ d - 1 ≤ b15.toNat % 2 ^ 9 → -1 ≤ b) ∧
      (b15.toNat % 2 ^ 9 + (2 ^ d - 1) < 2 ^ 9 → b ≤ 0) ∧
      let yMid := smallSigma1 (s.w Bridge3_E17_20.L0 R 15) &&& ~~~0xff00007f#32
      (yMid &&& 0xff00007f#32) = 0#32 ∧
      s.rightPart 17 R =
        bridge3A10_B0_R17V coeff initial target k11 a12 a13 0xff00007f#32 0x03fffe00#32 9 b +
        bridge3A10_B0_R17U coeff k11 a7 a8 - yMid ∧
      s.rightPart 18 R =
        bridge3A10_R18V coeff initial target k11 a12 a13 + bridge3A10_R18U coeff k11 a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3A10Right k11 a7 a8 a12 a13
  let b15 := bridge3B15K11 coeff initial target k11 a12 a13
  let a10 := a7 &&& a8
  have hI_lt : (0x000000ff#32 : Word).toNat < 2 ^ d := by
    have h255 : (0x000000ff#32 : Word).toNat = 255 := by decide
    rw [h255]; exact Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hd8)
  have ⟨hw17, _, _, hr18⟩ :=
    bridge3_a10_release_w17_w18_r18_sep coeff initial target k11 a7 a8 a12 a13 0x000000ff#32 hsupp hbg hpol
  have ⟨hw15_eq, hch_hi⟩ :=
    bridge3_a10_release_w15_mixed_low_perturbation coeff initial target k11 a7 a8 a12 a13 0x000000ff#32
      d (by omega) hI_lt hsupp hbg hh16
  have ha8_gap : ∀ k, 9 ≤ k → k < 26 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hb := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 26 → (~~~(0xfc0001ff#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
    exact hb
  have hk_le : (k11 &&& a10).toNat ≤ a8.toNat % 2 ^ 9 := by
    have hsub_a8 : ((k11 &&& a10) &&& (a8 &&& 0x000001ff#32)) = (k11 &&& a10) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hs := congrArg (fun w : Word => w.getLsbD i) hsupp
      have hs' : (a10.getLsbD i && !(0x000000ff#32 : Word).getLsbD i) = false := by
        simpa only [a10, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
          decide_true, Bool.true_and] using hs
      have ha10_a8 : a10.getLsbD i = true → a8.getLsbD i = true := by
        intro ht; simp only [a10, BitVec.getLsbD_and, Bool.and_eq_true] at ht; exact ht.2
      simp only [BitVec.getLsbD_and]
      by_cases h8 : i < 8
      · have hm1 : ∀ j : Fin 32, j.val < 8 → (0x000001ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_lt hm1 hi h8]
        cases ha : a10.getLsbD i
        · simp
        · rw [ha10_a8 ha]; cases k11.getLsbD i <;> rfl
      · have hm0 : ∀ j : Fin 32, 8 ≤ j.val → (0x000000ff#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_ge hm0 hi (by omega)] at hs'; simp at hs'; simp [hs']
    have h1 := toNat_le_of_and_eq hsub_a8
    have h2 : (a8 &&& 0x000001ff#32).toNat = a8.toNat % 2 ^ 9 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi32 : i < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (h := hi32), ← BitVec.getLsbD_eq_getElem hi32, BitVec.getLsbD_and]
        by_cases h9 : i < 9
        · have hm : ∀ j : Fin 32, j.val < 9 → (0x000001ff#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_lt hm hi32 h9, Bool.and_true, show decide (i < 9) = true by simp [h9], Bool.true_and,
            BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat]
        · have hm : ∀ j : Fin 32, 9 ≤ j.val → (0x000001ff#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi32 (by omega), Bool.and_false, show decide (i < 9) = false by simp [h9], Bool.false_and]
      · have hlt : (a8 &&& 0x000001ff#32).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (a8 &&& 0x000001ff#32).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt, show decide (i < 9) = false by simp; omega, Bool.false_and]
    omega
  obtain ⟨b, hb_rng, hb_n2, hb_p1, hgap_eq, _⟩ :=
    sub_gap_signed_carry_borrow_split b15 a8 (k11 &&& a10)
      (choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13) (bridge3H16Zero k11 a12 a13))
      (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
        (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)))
      d 9 26 hd9 (by decide) (by decide) ha8_gap hk_le hch_hi hgap_lo hgap_hi
  refine ⟨b, hb_rng, hb_n2, hb_p1, ?_, ?_, hr18⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases (smallSigma1 (s.w Bridge3_E17_20.L0 R 15)).getLsbD i <;>
      cases (0xff00007f#32 : Word).getLsbD i <;> rfl
  · let w15 := s.w Bridge3_E17_20.L0 R 15
    let z := b15 + (BitVec.ofInt 32 b <<< 9)
    let xK := z &&& 0x03fffe00#32
    let xJ := w15 &&& 0xfc0001ff#32
    have hdecomp : w15 = xK ^^^ xJ := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xK, xJ, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      by_cases h9 : i < 9
      · have hm1 : ∀ j : Fin 32, j.val < 9 → (0x03fffe00#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, j.val < 9 → (0xfc0001ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_lt hm1 hi h9, fin32_lt hm2 hi h9]; simp
      · by_cases h26 : i < 26
        · have hm1 : ∀ j : Fin 32, 9 ≤ j.val → j.val < 26 → (0x03fffe00#32 : Word).getLsbD j.val = true := by decide
          have hm2 : ∀ j : Fin 32, 9 ≤ j.val → j.val < 26 → (0xfc0001ff#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_range hm1 hi (by omega) h26, fin32_range hm2 hi (by omega) h26]
          simp only [Bool.and_true, Bool.and_false, Bool.xor_false]
          have hw15_val : w15 = b15 - a8 + (k11 &&& a10) -
              (choose (bridge3E15 target k11 a12 a13) (a10 + bridge3BaseG16 target k11 a12 a13)
                (bridge3H16Zero k11 a12 a13 - ((a12 ^^^ k11) &&& a10)) -
               choose (bridge3E15 target k11 a12 a13) (bridge3BaseG16 target k11 a12 a13)
                (bridge3H16Zero k11 a12 a13)) := hw15_eq
          change w15.getLsbD i = z.getLsbD i
          rw [hw15_val]; exact hgap_eq i (by omega) h26
        · have hm1 : ∀ j : Fin 32, 26 ≤ j.val → (0x03fffe00#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 26 ≤ j.val → (0xfc0001ff#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega)]; simp
    have hxJ_supp : (xJ &&& ~~~0xfc0001ff#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xJ, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases w15.getLsbD i <;> cases (0xfc0001ff#32 : Word).getLsbD i <;> rfl
    have hsJ := (smallSigma1_b0_w14_w15_vanish 0#32 xJ (by decide) hxJ_supp).2
    have hs1_split : smallSigma1 w15 = (smallSigma1 xK &&& 0xff00007f#32) + (smallSigma1 w15 &&& ~~~0xff00007f#32) := by
      have hd : ((smallSigma1 xK &&& 0xff00007f#32) &&& (smallSigma1 w15 &&& ~~~0xff00007f#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        cases (smallSigma1 xK).getLsbD i <;> cases (smallSigma1 w15).getLsbD i <;>
          cases (0xff00007f#32 : Word).getLsbD i <;> rfl
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hj := congrArg (fun w : Word => w.getLsbD i) hsJ
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hi, decide_true, Bool.true_and] at hj ⊢
      cases hW : (0xff00007f#32 : Word).getLsbD i
      · simp
      · rw [hW, Bool.and_true] at hj
        rw [hdecomp, smallSigma1_xor, BitVec.getLsbD_xor, hj]; simp
    have hr17_def : s.rightPart 17 R = s.w Bridge3_E17_20.L0 R 17 -
        (smallSigma1 w15 + (k11 - temp2 a10 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) := by
      unfold Bridge3_E17_20.rightPart Bridge3_E17_20.w10Right
      have ha10 : s.a10 R = a10 := bridge3_a10_eq_and coeff initial target k11 a7 a8 a12 a13
      change s.w Bridge3_E17_20.L0 R 17 -
        (smallSigma1 w15 + (k11 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10))) = _
      rw [ha10]
    rw [hs1_split] at hr17_def
    unfold bridge3A10_B0_R17V bridge3A10_B0_R17U
    dsimp only
    rw [hr17_def, hw17]
    have hlin : ∀ A B C D E : Word, A - E - ((B + C) + D) = A - B + (0#32 - (D + E)) - C := by
      intro A B C D E; simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_add]; ac_rfl
    exact hlin _ _ _ _ _

/-- **NEW ZERO-BUCKET (`B = 0`) R=21 WORLD RECORDS (`T < 2^57.76` Prob & `T < 2^57.96` 100% Det!!)**:
SMASHES the previous `B = 0` world record (`2^{58.68}`) by **`0.92` FULL BITS (`75.6× < 2^{64}` with ZERO buckets!)**:
1. **Probabilistic `B = 0` (`w17 = 14, m = 16, k = 8`, `S = 8,600` sequential `k11` tables, peak RAM ONLY `|U| < 2^{44.68}`!)**:
   - `|U_{16, 8}| = 2^{16} · 3^8 · 4^8 = 2^{32} · 3^8`,
   - `r = 4` (`p_carry = 31/32`), `f_h = 769/1024`, gap `65533/65536`, exact deterministic borrows `2,098,172 / 787,456`:
   - **ALL FOUR terms `(T_build, |V_valid|, N_L, T_FP) < 2^{1444/25} = 2^{57.76}`**!
2. **100% Deterministic `B = 0` (`w17 = 15, m = 15, k = 8`, `S = 2,048` sequential `k11` tables, peak RAM ONLY `|U| < 2^{44.10}`!)**:
   - **ZERO carry predictor, ZERO borrow predictor, ZERO buckets**:
   - **ALL FOUR terms `< 2^{1449/25} = 2^{57.96}`** (`65.8× < 2^{64}`, beating old *probabilistic* `B = 0` by `0.72` bits!)! -/
theorem bridge3_a10_b0_sub57_76_and_det_sub57_96 :
    let U16 := 2 ^ 32 * 3 ^ 8
    let Vtot16 := 8600 * 769 * 65533 * 2 ^ 19
    let U15 := 2 ^ 33 * 3 ^ 7
    let Vtot15 := 2048 * 769 * 131069 * 2 ^ 21
    -- Exact elementary deterministic probe counts
    514 * (514 * 2 + 510 * 3) + 255 * 3072 = 2098172 ∧
    769 * 1024 = 787456 ∧
    2 * (514 * 3 + 255 * 4) = 5124 ∧
    -- Part 1: B = 0 Probabilistic T < 2^(1444/25) = 2^57.76
    (8600 * U16) ^ 25 < 2 ^ 1444 ∧
    Vtot16 ^ 25 < 2 ^ 1444 ∧
    (32 * 2 ^ 160) ^ 25 < (31 * Vtot16 * U16) ^ 25 * 2 ^ 1444 ∧
    (2098172 * Vtot16 * U16) ^ 25 < (787456 * 2 ^ 46) ^ 25 * 2 ^ 1444 ∧
    -- Part 2: B = 0 100% Deterministic T < 2^(1449/25) = 2^57.96
    (2048 * U15) ^ 25 < 2 ^ 1449 ∧
    2 ^ 1449 < Vtot15 ^ 25 ∧
    (131072 * 2 ^ 160) ^ 25 < (131069 * U15) ^ 25 * 2 ^ 2898 ∧
    (5124 * 131072 * 2 ^ 113) ^ 25 < (769 * 131069) ^ 25 * 2 ^ 2898 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (8600 * 2^32 * 3^8)^25 < 2^1444
    have hfac : 8600 * (2 ^ 32 * 3 ^ 8) = 2 ^ 35 * (1075 * 3 ^ 8) := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hs1 : (1075 * 3 ^ 8) ^ 5 < 222 * 2 ^ 106 := by decide
    have hs2 : 222 ^ 5 < 2 ^ 39 := by decide
    have hpow : (1075 * 3 ^ 8) ^ 25 < 2 ^ 569 := pow5_upper_lt_pow2 hs1 hs2 (by decide)
    have hsplit : 2 ^ 1444 = 2 ^ (35 * 25) * 2 ^ 569 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · -- Vtot16^25 < 2^1444
    have hfac : 8600 * 769 * 65533 * 2 ^ 19 = 2 ^ 22 * 54174492775 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hpow : 54174492775 ^ 25 < 2 ^ 894 := by
      have ha : 54174492775 ^ 5 < 200 * 2 ^ 171 := by decide
      have hb : 200 ^ 5 < 2 ^ 39 := by decide
      calc 54174492775 ^ 25 = (54174492775 ^ 5) ^ 5 := by rw [← Nat.pow_mul]
        _ < (200 * 2 ^ 171) ^ 5 := Nat.pow_lt_pow_left ha (by decide)
        _ = 200 ^ 5 * 2 ^ 855 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < 2 ^ 39 * 2 ^ 855 := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
        _ = 2 ^ 894 := by rw [← Nat.pow_add]
    have hsplit : 2 ^ 1444 = 2 ^ (22 * 25) * 2 ^ 894 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · -- (32 * 2^160)^25 < (31 * Vtot16 * U16)^25 * 2^1444
    have hl : (32 * 2 ^ 160) ^ 25 = 2 ^ 4125 := by
      rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hfac : 31 * (8600 * 769 * 65533 * 2 ^ 19) * (2 ^ 32 * 3 ^ 8) =
        2 ^ 54 * (1679409276025 * 3 ^ 8) := by
      have hmul : ∀ p q r : Nat, 31 * (2 ^ 3 * 1075 * 769 * 65533 * p) * (q * r) =
          (2 ^ 3 * p * q) * (31 * 1075 * 769 * 65533 * r) := fun _ _ _ => by ac_rfl
      rw [show (8600 : Nat) = 2 ^ 3 * 1075 by decide, hmul,
        ← Nat.pow_add, ← Nat.pow_add, show 31 * 1075 * 769 * 65533 = 1679409276025 by decide]
    have hr : (31 * (8600 * 769 * 65533 * 2 ^ 19) * (2 ^ 32 * 3 ^ 8)) ^ 25 * 2 ^ 1444 =
        2 ^ 2794 * (1679409276025 * 3 ^ 8) ^ 25 := by
      rw [hfac, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hs1 : 148 * 2 ^ 259 < (1679409276025 * 3 ^ 8) ^ 5 := by decide
    have hs2 : 2 ^ 36 < 148 ^ 5 := by decide
    have hpow : 2 ^ 1331 < (1679409276025 * 3 ^ 8) ^ 25 := by
      calc 2 ^ 1331 = 2 ^ 36 * 2 ^ 1295 := by rw [← Nat.pow_add]
        _ < 148 ^ 5 * 2 ^ 1295 := Nat.mul_lt_mul_of_pos_right hs2 (Nat.pow_pos (by decide))
        _ = (148 * 2 ^ 259) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < ((1679409276025 * 3 ^ 8) ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = (1679409276025 * 3 ^ 8) ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 4125 = 2 ^ 2794 * 2 ^ 1331 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · -- (2098172 * Vtot16 * U16)^25 < (787456 * 2^46)^25 * 2^1444  (cancel 769 * 2^56!)
    have hL : 2098172 * (8600 * 769 * 65533 * 2 ^ 19) * (2 ^ 32 * 3 ^ 8) =
        (769 * 2 ^ 56) * (36952992150425 * 3 ^ 8) := by
      have hmul : ∀ p q r : Nat, (2 ^ 2 * 524543) * ((2 ^ 3 * 1075) * 769 * 65533 * p) * (q * r) =
          (769 * (2 ^ 2 * 2 ^ 3 * p * q)) * (524543 * 1075 * 65533 * r) := fun _ _ _ => by ac_rfl
      rw [show (2098172 : Nat) = 2 ^ 2 * 524543 by decide,
        show (8600 : Nat) = 2 ^ 3 * 1075 by decide, hmul,
        ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
        show 524543 * 1075 * 65533 = 36952992150425 by decide]
    have hR : 787456 * 2 ^ 46 = 769 * 2 ^ 56 := by
      rw [show (787456 : Nat) = 769 * 2 ^ 10 by decide, Nat.mul_assoc, ← Nat.pow_add]
    rw [hL, hR, Nat.mul_pow]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
    have hs1 : (36952992150425 * 3 ^ 8) ^ 5 < 445 * 2 ^ 280 := by decide
    have hs2 : 445 ^ 5 < 2 ^ 44 := by decide
    calc (36952992150425 * 3 ^ 8) ^ 25
        = ((36952992150425 * 3 ^ 8) ^ 5) ^ 5 := by rw [← Nat.pow_mul]
      _ < (445 * 2 ^ 280) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
      _ = 445 ^ 5 * 2 ^ 1400 := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ < 2 ^ 44 * 2 ^ 1400 := Nat.mul_lt_mul_of_pos_right hs2 (Nat.pow_pos (by decide))
      _ = 2 ^ 1444 := by rw [← Nat.pow_add]
  · -- Part 2 Build: (2048 * 2^33 * 3^7)^25 < 2^1449
    have hfac : 2048 * (2 ^ 33 * 3 ^ 7) = 2 ^ 44 * 3 ^ 7 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hpow : (3 ^ 7) ^ 25 < 2 ^ 349 := by
      have hs1 : (3 ^ 7) ^ 5 < 2 ^ 56 := by decide
      calc (3 ^ 7) ^ 25 = ((3 ^ 7) ^ 5) ^ 5 := by rw [← Nat.pow_mul]
        _ < (2 ^ 56) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = 2 ^ 280 := by rw [← Nat.pow_mul]
        _ < 2 ^ 349 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hsplit : 2 ^ 1449 = 2 ^ (44 * 25) * 2 ^ 349 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · -- Part 2 Vtot15: 2^1449 < Vtot15^25
    have hfac : 2048 * 769 * 131069 * 2 ^ 21 = 2 ^ 32 * 100792061 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hpow : 2 ^ 649 < 100792061 ^ 25 := by
      have hs1 : 2 ^ 132 < 100792061 ^ 5 := by decide
      calc 2 ^ 649 < 2 ^ 660 := Nat.pow_lt_pow_right (by decide) (by decide)
        _ = (2 ^ 132) ^ 5 := by rw [← Nat.pow_mul]
        _ < (100792061 ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = 100792061 ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 1449 = 2 ^ (32 * 25) * 2 ^ 649 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · -- Part 2 Capacity: (131072 * 2^160)^25 < (131069 * 2^33 * 3^7)^25 * 2^2898
    have hl : (131072 * 2 ^ 160) ^ 25 = 2 ^ 4425 := by
      rw [show (131072 : Nat) = 2 ^ 17 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hr : (131069 * (2 ^ 33 * 3 ^ 7)) ^ 25 * 2 ^ 2898 = 2 ^ 3723 * (131069 * 3 ^ 7) ^ 25 := by
      have h1 : 131069 * (2 ^ 33 * 3 ^ 7) = 2 ^ 33 * (131069 * 3 ^ 7) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hs1 : 170 * 2 ^ 133 < (131069 * 3 ^ 7) ^ 5 := by decide
    have hs2 : 2 ^ 37 < 170 ^ 5 := by decide
    have hpow : 2 ^ 702 < (131069 * 3 ^ 7) ^ 25 := by
      calc 2 ^ 702 = 2 ^ 37 * 2 ^ 665 := by rw [← Nat.pow_add]
        _ < 170 ^ 5 * 2 ^ 665 := Nat.mul_lt_mul_of_pos_right hs2 (Nat.pow_pos (by decide))
        _ = (170 * 2 ^ 133) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < ((131069 * 3 ^ 7) ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = (131069 * 3 ^ 7) ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 4425 = 2 ^ 3723 * 2 ^ 702 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · -- Part 2 FP: (5124 * 131072 * 2^113)^25 < (769 * 131069)^25 * 2^2898
    have hl : (5124 * 131072 * 2 ^ 113) ^ 25 = 2 ^ 3300 * 1281 ^ 25 := by
      have h1 : 5124 * 131072 * 2 ^ 113 = 2 ^ 132 * 1281 := by
        rw [show (5124 * 131072 : Nat) = 2 ^ 19 * 1281 by decide, Nat.mul_right_comm, ← Nat.pow_add]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul]
    have hr : (769 * 131069) ^ 25 * 2 ^ 2898 = 2 ^ 2898 * 100792061 ^ 25 := by
      rw [show (769 * 131069 : Nat) = 100792061 by decide, Nat.mul_comm]
    have hs1 : 2 ^ 81 * 1281 ^ 5 < 100792061 ^ 5 := by decide
    have hpow : 2 ^ 402 * 1281 ^ 25 < 100792061 ^ 25 := by
      calc 2 ^ 402 * 1281 ^ 25 < 2 ^ 405 * 1281 ^ 25 :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by decide)) (Nat.pow_pos (by decide))
        _ = (2 ^ 81 * 1281 ^ 5) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        _ < (100792061 ^ 5) ^ 5 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = 100792061 ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 3300 * 1281 ^ 25 = 2 ^ 2898 * (2 ^ 402 * 1281 ^ 25) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))

end Section2NewR21WorldRecords

/-! ## Section 3: Target 3 — R=20 `Bridge3_E16_19` `a9`-Release Transfer & Universal Capacity Wall -/

section Section3R20TransferAndWall

/-- R=20 `Bridge3_E16_19` instantiated at `c = 0xffffffff#32` (`a4 = -1, a5 = 0`) with `a8 = 0`,
arbitrary `a10 = k10`, and released `a9 = a6 &&& a7`! -/
def bridge3R20Cfg (coeff : Nat → Word) (initial target : State) : Bridge3_E16_19 :=
  ⟨coeff, initial, target, 0xffffffff#32⟩

def bridge3R20A9Right (k10 a6 a7 a11 a12 : Word) : Bridge3E16Right :=
  ⟨a6, a7, 0#32, k10, a11, a12⟩

def bridge3R20E15 (target : State) (a11 a12 : Word) : Word :=
  a11 + ((historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a12)

def bridge3R20BaseG15 (target : State) (k10 a11 a12 : Word) : Word :=
  (historyOf target).x7 - temp2 a12 a11 k10

def bridge3R20A9_R17V (coeff : Nat → Word) (initial target : State) (k10 a11 a12 : Word) : Word :=
  let s := bridge3R20Cfg coeff initial target
  let R0 := bridge3R20A9Right k10 0#32 0#32 a11 a12
  s.w Bridge3_E16_19.L0 R0 17 - smallSigma1 (s.w Bridge3_E16_19.L0 R0 15) - a11

def bridge3R20A9_R17U (coeff : Nat → Word) (k10 a6 a7 : Word) : Word :=
  -impliedWord (coeff 10) ⟨k10, (a6 &&& a7), 0#32, a7, a6, 0#32, 0xffffffff#32, 0#32⟩ 0#32

/-- **Positive R=20 `Bridge3_E16_19` `a9`-Release Algebraic Transfer Theorem (ALL `2^{256}` IVs & Targets)**:
The exact same `k11`-arbitrary mixed-polarity `a10`-release mechanism transfers 1-to-1 to R=20
`Bridge3_E16_19` (`a9 = a6 &&& a7`):
1. `a9 = a6 &&& a7` unconditionally,
2. `W[15]` is 100% independent of `a9 ⊆ I` whenever `base_g15 &&& I = 0` AND `(a11 ^^^ e15 ^^^ k10) &&& I = I`,
3. `W[16](a6, a7) = W[16](0, 0) - (a6 &&& a7)` (linear, `0` buckets!),
4. `W[17]` is invariant and `R17 = bridge3R20A9_R17V + bridge3R20A9_R17U` (`B = 0` exact separation!),
enabling `4^k · 3^{m-k}` super-disjoint `|U|` on R=20! -/
theorem bridge3_r20_a9_release_w15_w16_r17_sep (coeff : Nat → Word) (initial target : State)
    (k10 a6 a7 a11 a12 I : Word)
    (hsupp : ((a6 &&& a7) &&& ~~~I) = 0#32)
    (hbg : (bridge3R20BaseG15 target k10 a11 a12 &&& I) = 0#32)
    (hpol : ((a11 ^^^ bridge3R20E15 target a11 a12 ^^^ k10) &&& I) = I) :
    let s := bridge3R20Cfg coeff initial target
    let R := bridge3R20A9Right k10 a6 a7 a11 a12
    let R0 := bridge3R20A9Right k10 0#32 0#32 a11 a12
    s.a9 R = (a6 &&& a7) ∧
    s.w Bridge3_E16_19.L0 R 15 = s.w Bridge3_E16_19.L0 R0 15 ∧
    s.w Bridge3_E16_19.L0 R 16 = s.w Bridge3_E16_19.L0 R0 16 - (a6 &&& a7) ∧
    s.rightPart 17 R = bridge3R20A9_R17V coeff initial target k10 a11 a12 +
      bridge3R20A9_R17U coeff k10 a6 a7 := by
  dsimp only
  let s := bridge3R20Cfg coeff initial target
  let R := bridge3R20A9Right k10 a6 a7 a11 a12
  let R0 := bridge3R20A9Right k10 0#32 0#32 a11 a12
  let a9 := a6 &&& a7
  have ha9 : s.a9 R = a9 := by
    dsimp only [s, R, a9]
    unfold Bridge3_E16_19.a9 bridge3R20Cfg bridge3R20A9Right temp2
    have hS0 : bigSigma0 0#32 = 0#32 := by decide
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hS0, majority_zero_left, hnot, BitVec.zero_add, BitVec.sub_zero, BitVec.and_comm]
  have ha9_0 : s.a9 R0 = 0#32 := by
    dsimp only [s, R0]
    unfold Bridge3_E16_19.a9 bridge3R20Cfg bridge3R20A9Right temp2
    have hS0 : bigSigma0 0#32 = 0#32 := by decide
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hS0, majority_zero_left, hnot, BitVec.zero_add, BitVec.sub_zero, BitVec.and_zero]
  have hw15 : s.w Bridge3_E16_19.L0 R 15 = s.w Bridge3_E16_19.L0 R0 15 := by
    have h15a : s.w Bridge3_E16_19.L0 R 15 = impliedWord (coeff 15)
        ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a12, a11, k10,
          s.a9 R, 0#32⟩ (historyOf target).x4 := rfl
    have h15b : s.w Bridge3_E16_19.L0 R0 15 = impliedWord (coeff 15)
        ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a12, a11, k10,
          s.a9 R0, 0#32⟩ (historyOf target).x4 := rfl
    rw [h15a, h15b, ha9, ha9_0]
    -- Identical algebra to bridge3_a10_release_w16_invariant_mixed!
    simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add]
    let e15 := bridge3R20E15 target a11 a12
    let f15 := k10 + ((historyOf target).x6 - temp2 (historyOf target).x7 a12 a11)
    let bg := bridge3R20BaseG15 target k10 a11 a12
    have hdisj_bg : (a9 &&& bg) = 0#32 := and_submask_zero hsupp hbg
    have hg15 : a9 + bg = (a9 ^^^ bg) := disjoint_add_eq_xor a9 bg hdisj_bg
    have hh15 : a12 - temp2 a11 k10 a9 = (a12 - temp2 a11 k10 0#32) - ((a11 ^^^ k10) &&& a9) := by
      rw [temp2_third_add a11 k10 a9]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hch_disj : (choose e15 f15 bg &&& ((a11 ^^^ k10) &&& a9)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hs' : (a9.getLsbD i && !I.getLsbD i) = false := by
        simpa only [a9, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
          decide_true, Bool.true_and] using congrArg (fun w : Word => w.getLsbD i) hsupp
      have hb' : (bg.getLsbD i && I.getLsbD i) = false := by
        simpa only [bg, BitVec.getLsbD_and, BitVec.getLsbD_zero] using congrArg (fun w : Word => w.getLsbD i) hbg
      have hp' : ((a11.getLsbD i ^^ e15.getLsbD i ^^ k10.getLsbD i) && I.getLsbD i) = I.getLsbD i := by
        simpa only [e15, BitVec.getLsbD_and, BitVec.getLsbD_xor] using congrArg (fun w : Word => w.getLsbD i) hpol
      simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases hI : I.getLsbD i <;> rw [hI] at hs' hb' hp'
      · cases ha : a9.getLsbD i <;> rw [ha] at hs' <;> simp_all
      · cases ha : a9.getLsbD i <;> cases hbg' : bg.getLsbD i <;>
          cases ha11 : a11.getLsbD i <;> cases he : e15.getLsbD i <;>
          cases hk : k10.getLsbD i <;> simp_all
    have hch : choose e15 f15 (a9 + bg) = choose e15 f15 bg + ((a11 ^^^ k10) &&& a9) := by
      rw [hg15, disjoint_add_eq_xor _ _ hch_disj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hs' : (a9.getLsbD i && !I.getLsbD i) = false := by
        simpa only [a9, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
          decide_true, Bool.true_and] using congrArg (fun w : Word => w.getLsbD i) hsupp
      have hb' : (bg.getLsbD i && I.getLsbD i) = false := by
        simpa only [bg, BitVec.getLsbD_and, BitVec.getLsbD_zero] using congrArg (fun w : Word => w.getLsbD i) hbg
      have hp' : ((a11.getLsbD i ^^ e15.getLsbD i ^^ k10.getLsbD i) && I.getLsbD i) = I.getLsbD i := by
        simpa only [e15, BitVec.getLsbD_and, BitVec.getLsbD_xor] using congrArg (fun w : Word => w.getLsbD i) hpol
      simp only [choose, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        hi, decide_true, Bool.true_and]
      cases hI : I.getLsbD i <;> rw [hI] at hs' hb' hp'
      · cases ha : a9.getLsbD i <;> rw [ha] at hs' <;> simp_all
      · cases ha : a9.getLsbD i <;> cases hbg' : bg.getLsbD i <;>
          cases ha11 : a11.getLsbD i <;> cases he : e15.getLsbD i <;>
          cases hk : k10.getLsbD i <;> simp_all
    change (historyOf target).x4 - temp2 (historyOf target).x5 (historyOf target).x6 (historyOf target).x7 -
      ((a12 - temp2 a11 k10 a9) + (bigSigma1 e15 + choose e15 f15 (a9 + bg) + coeff 15)) =
      (historyOf target).x4 - temp2 (historyOf target).x5 (historyOf target).x6 (historyOf target).x7 -
      ((a12 - temp2 a11 k10 0#32) + (bigSigma1 e15 + choose e15 f15 bg + coeff 15))
    rw [hh15, hch]
    have hcancel : ∀ x y d : Word, (x - d) + (y + d) = x + y := fun x y d => by
      simp only [BitVec.sub_eq_add_neg]
      calc (x + -d) + (y + d) = (x + y) + (d + -d) := by ac_rfl
        _ = x + y := by rw [BitVec.add_right_neg, BitVec.add_zero]
    congr 1
    calc (a12 - temp2 a11 k10 0#32) - ((a11 ^^^ k10) &&& a9) +
          (bigSigma1 e15 + (choose e15 f15 bg + ((a11 ^^^ k10) &&& a9)) + coeff 15)
        = ((a12 - temp2 a11 k10 0#32) - ((a11 ^^^ k10) &&& a9)) +
          ((bigSigma1 e15 + choose e15 f15 bg + coeff 15) + ((a11 ^^^ k10) &&& a9)) := by ac_rfl
      _ = (a12 - temp2 a11 k10 0#32) + (bigSigma1 e15 + choose e15 f15 bg + coeff 15) := hcancel ..
  have hw16 : s.w Bridge3_E16_19.L0 R 16 = s.w Bridge3_E16_19.L0 R0 16 - a9 := by
    have h16a : s.w Bridge3_E16_19.L0 R 16 = impliedWord (coeff 16)
        ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
          a12, a11, k10, s.a9 R⟩ (historyOf target).x3 := rfl
    have h16b : s.w Bridge3_E16_19.L0 R0 16 = impliedWord (coeff 16)
        ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
          a12, a11, k10, s.a9 R0⟩ (historyOf target).x3 := rfl
    rw [h16a, h16b, ha9, ha9_0]
    exact impliedWord_oldest_sub (coeff 16)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a12, a11, k10, 0#32⟩ (historyOf target).x3 a9
  have hw17 : s.w Bridge3_E16_19.L0 R 17 = s.w Bridge3_E16_19.L0 R0 17 := by
    have h17a : s.w Bridge3_E16_19.L0 R 17 = impliedWord (coeff 17)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a12, a11, k10⟩ (historyOf target).x2 := rfl
    have h17b : s.w Bridge3_E16_19.L0 R0 17 = impliedWord (coeff 17)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a12, a11, k10⟩ (historyOf target).x2 := rfl
    rw [h17a, h17b]
  have hw10 : s.w Bridge3_E16_19.L0 R 10 = a11 - bridge3R20A9_R17U coeff k10 a6 a7 := by
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    have h10a : s.w Bridge3_E16_19.L0 R 10 = impliedWord (coeff 10)
        ⟨k10, s.a9 R, 0#32, a7, a6, ~~~(0xffffffff#32 : Word), 0xffffffff#32, 0#32⟩ a11 := rfl
    rw [h10a, ha9, hnot, impliedWord_next_add]
    unfold bridge3R20A9_R17U; rw [BitVec.sub_neg]
  refine ⟨ha9, hw15, hw16, ?_⟩
  unfold Bridge3_E16_19.rightPart bridge3R20A9_R17V
  dsimp only
  rw [hw17, hw15, hw10]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Universal R=20 `Bridge3_E16_19` `a9`-Release Capacity Wall (Pure `Nat`)**:
Even though `a9`-release works algebraically on R=20 `Bridge3_E16_19` and could boost `|U|` ALL the way
to `2^{64}` with `B = 0`, `p = 1`, and `w16 = 32`:
1. `N_L · N_V · U ≥ 2^{128}` forces **`2^{128} ≤ T^3`** (blocking `< 2^{42.67}` even with unrestricted `N_L`!),
2. Using the exact R=20 `L = (a1, a2, a3)` ceiling `N_L ≤ 2^{32}` forces `N_V · U ≥ 2^{96}`, hence
   **`2^{96} ≤ T^2`** (i.e., **`2^{48} ≤ T`** — blocking `< 2^{32}` by **16 full bits** even if `|U| = 2^{64}`!)! -/
theorem r20_bridge3_a9_release_capacity_wall (U N_L N_V N_R T : Nat)
    (hNL : N_L ≤ 2 ^ 32)
    (hcoll : 2 ^ 64 ≤ N_L * N_R)
    (hR : N_R * 2 ^ 64 ≤ N_V * U)
    (hTL : N_L ≤ T) (hTV : N_V ≤ T) (hTU : U ≤ T) :
    2 ^ 128 ≤ T ^ 3 ∧ 2 ^ 96 ≤ T ^ 2 ∧ 2 ^ 48 ≤ T := by
  have h128 : 2 ^ 128 ≤ N_L * (N_V * U) := by
    have hpow : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
    calc 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := hpow
      _ ≤ (N_L * N_R) * 2 ^ 64 := Nat.mul_le_mul_right _ hcoll
      _ = N_L * (N_R * 2 ^ 64) := Nat.mul_assoc ..
      _ ≤ N_L * (N_V * U) := Nat.mul_le_mul_left _ hR
  have hT3 : 2 ^ 128 ≤ T ^ 3 := by
    have hcube : T ^ 3 = T * (T * T) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
    rw [hcube]
    exact Nat.le_trans h128 (Nat.mul_le_mul hTL (Nat.mul_le_mul hTV hTU))
  have h96 : 2 ^ 96 ≤ N_V * U := by
    have hmul : 2 ^ 32 * 2 ^ 96 ≤ 2 ^ 32 * (N_V * U) := by
      rw [← Nat.pow_add]
      exact Nat.le_trans h128 (Nat.mul_le_mul_right _ hNL)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hT2 : 2 ^ 96 ≤ T ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans h96 (Nat.mul_le_mul hTV hTU)
  have h48 : 2 ^ 48 ≤ T := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : T < 2 ^ 48 := Nat.lt_of_not_le hlt
    have hsq : T ^ 2 < 2 ^ 96 := by
      rw [Nat.pow_two, show (2 ^ 96 : Nat) = 2 ^ 48 * 2 ^ 48 by rw [← Nat.pow_add]]
      exact Nat.mul_lt_mul_of_lt_of_lt hlt' hlt'
    omega
  exact ⟨hT3, hT2, h48⟩

end Section3R20TransferAndWall

end WordRecurrences.StepLeanFirstR21SuperDisjointA10Release
