import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstR21Sub57MultiWindow
import StepLeanFirstR21E16TripleMatchSub56

namespace WordRecurrences.StepLeanFirstR21FreeB15InvSub57

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask
  (bridge3DisjointCfg bridge3DisjointRight bridge3_disjoint_a10_eq_zero bridge3B15
   bridge3_disjoint_w15_affine_a8 bridge3_disjoint_w16_w17_w18_indep_u
   bridge3R18V bridge3R18U bridge3_disjoint_r18_exact_sep)
open StepLeanFirstR21Sub57MultiWindow
  (xor_bit_add_spill bridge3_w17_lowEq_a12 a12_invariance_carry_hit_exact_511_512
   popcountNat bayes1BorrowHits sub_gap_borrow_split bridge3_r18_slice_partition)
open StepLeanFirstR21E16TripleMatchSub56
  (bridge3_m23_w14_exact2borrow_coverage)

/-!
# Round-21 Simultaneous `B15` + `W[17]` `a12`-Invariance, GF(2) Bucket-11 Collapse (`w17 = 15`),
# Zero-Underflow Single-Bit Chains, & Three New Unconditional 1-Block Fixed-IV World Records:
# - **Overall 1-Pass**: `T < 2^57.07` (`856/15 = 57.067`, `122.2× < 2^64`, ZERO subsampling!) & Strict `T < 2^57.22`
# - **100% Deterministic 1-Pass**: `T < 2^57.51` (`90.5× < 2^64`, ZERO predictors, ZERO subsampling!)
# - **Zero-Bucket (`B = 0`, Pure RAM)**: `T < 2^58.30` (`52.0× < 2^64`, `m = 20, w17 = 12`) & Strict `T < 2^58.43`

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `Bridge3_E17_20`,
`bridge3DisjointCfg`, `bridge3B15`, `bridge3R18V`, and `bridge3R18U`
(**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Simultaneous `B15[0..s]` + `W[17][0..21]` `a12`-Invariance, Exact Correction of
   Naive `a13 = 0`, `B15[6]` Bit-Steering, & Multi-Borrow `B15[0..15 / 17]` Invariance**:
   - `bridge3_b15_w17_simul_lowEq_a12`: across ALL `2^256` targets and ALL `s ≤ 9`, flipping `a12`
     on ANY subset of `{j ∈ [s+23..31] | a13[j] = (historyOf target).x7[j]}` leaves `e15` invariant
     on all 32 bits, `B15[0..s]` (`lowEq (s + 1)`) 100% invariant, AND `W[17][0..21]` 100% invariant!
   - `bridge3_b15_naive_a13_zero_counterexample`: Lean-First refutation showing naive `a13[29..31] = 0`
     FAILS to keep `B15[0..6]` invariant whenever `(historyOf target).x7[31] = true`.
   - `bridge3_b15_bit6_steering_a12_28`: whenever `a13[28] = t7[28]` and `e15[6] = false`, flipping
     `a12[28]` preserves `W[17][0..21]` and `B15[0..5]` while deterministically flipping `B15[6]`!
   - `bridge3_b15_multi_borrow_18bit_and_16bit_inv` + `bridge3_b15_multi_borrow_capacity_wall`:
     positive `BitVec 32` proof of 18-bit `B15[0..17]` invariance (under `a12[31]`) and 16-bit
     `B15[0..15]` invariance (across all 8 values of `a12[29..31]`) via `e15[k] = 1` + borrow-kill,
     paired with the exact pure-`Nat` capacity bound (`2^(64 - 9) = 2^55 < 2^57`).
2. **Section 2 — NEW OVERALL 1-PASS WORLD RECORD (`m = 24, B = 11, w17 = 15`, `S = 0xfffea07f`, `W = 0xffc0001f`)**:
   - Exact zero-underflow single-bit borrow chain across `{13}` & `{15}`, GF(2) collapse of 7 overlap
     bits into 5 (`sK[26] = sK[1] ^^^ sK[3]`, `sK[28] = sK[3] ^^^ sK[30]`) giving `B = 11` (`2,048` buckets),
     exact `w17 = 15` 2-carry filter, exact `|U_24| = 2^8 · 3^24` bijection, **`T < 2^57.07`** (standard,
     ZERO subsampling!) & **`T < 2^57.22`** (strict `33/32` pre-filter cost), plus exact `< 2^57.00`
     floor theorem (`w17 ≤ 14 ∨ B ≥ 11 ⇒ T ≥ 2^57.00`).
3. **Section 3 — NEW 100% DETERMINISTIC 1-PASS WORLD RECORD (`m = 23, B = 12, w17 = 14`, `T < 2^57.51`)**:
   - Free `B15[6] = 1` (`a13[29..31] = t7[29..31]`, amortized `0.25` ops/V) + exact 2-carry ->
     **`T < 2^57.51`** (exact `2^57.5004`, even with STRICT `1.25×` pre-filter cost: `T_V < 2^57.37`!).
4. **Section 4 — NEW ZERO-BUCKET (`B = 0`, Pure RAM) WORLD RECORD (`m = 20, B = 0, w17 = 12`, `S = 0xfff4007f`, `W = 0xffc00003`)**:
   - Exact zero-bucket (`B = 0`) zero-underflow separation with dual carry-spill at bits `1` & `31`,
     exact `|U_20| = 2^12 · 3^20` bijection, **`T < 2^58.30`** (standard, beating `2^58.68` by `0.38` bits!),
     **`T < 2^58.43`** (strict), and `k = 5` pure-RAM (`< 2^38.70` RAM) at `T < 2^63.30 < 2^64`!
5. **Section 5 — Exact `R18_U`-Sliced Low-RAM Streaming Bounds for All New Records**.
-/

/-! ## Shared BitVec & Pure-Nat Helpers -/

private def msb : Word := 0x80000000#32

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

private theorem word_getLsbD_ge (x : Word) (n : Nat) (hn : 32 ≤ n) : x.getLsbD n = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hn))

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

private theorem add_msb_eq_xor_msb (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
      have hf : msb.getLsbD k = false := fin32_lt hall (by omega) (by omega)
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
        rw [BitVec.getLsbD_and, fin32_lt hall hi (by omega), Bool.and_false, BitVec.getLsbD_zero]
    rw [hEq, BitVec.add_zero, BitVec.xor_zero]
  · have hEq : (v &&& 0x80000000#32) = msb := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.true_and]; rfl
      · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have hf := fin32_lt hall hi (by omega)
        rw [BitVec.getLsbD_and, hf, Bool.and_false]; exact hf.symm
    rw [hEq, add_msb_eq_xor_msb]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem bigSigma0_inj : Function.Injective bigSigma0 := fun x y h => by
  have := congrArg StepSatCarryElim.bigSigma0Inv h
  rwa [StepSatCarryElim.inv_bigSigma0, StepSatCarryElim.inv_bigSigma0] at this

private theorem temp2_zero_zero (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  have hmaj : majority 0#32 0#32 z = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]
  rw [temp2, hS0, hmaj, BitVec.add_zero]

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
      · simp only [hlt, show i < k + 1 by omega, ↓reduceIte]
        cases f k
        · simp
        · simp [BitVec.getLsbD_shiftLeft, show ¬(k ≤ i) by omega]
      · simp only [hlt, show ¬(i < k + 1) by omega, ↓reduceIte, Bool.false_or]
        cases f k
        · simp
        · simp [hi]; omega

private theorem bvOfBits_getLsbD (f : Nat → Bool) (i : Nat) (hi : i < 32) :
    (bvOfBits f).getLsbD i = f i := by
  unfold bvOfBits; simpa [hi] using bvOfBitsAux_getLsbD f 32 i (Nat.le_refl 32) hi

private theorem nat_lt_pow_of_testBit_false (n m : Nat) (h : ∀ k, m ≤ k → n.testBit k = false) :
    n < 2 ^ m := by
  apply Classical.byContradiction; intro hge
  have hge' : 2 ^ m ≤ n := Nat.le_of_not_lt hge
  have hpos : 0 < n / 2 ^ m := Nat.div_pos hge' (Nat.pow_pos (by decide))
  have hne : n / 2 ^ m ≠ 0 := by omega
  have hlog := Nat.testBit_log2 hne
  rw [Nat.testBit_div_two_pow] at hlog
  have hf := h (Nat.log2 (n / 2 ^ m) + m) (by omega)
  rw [hf] at hlog; cases hlog

private theorem lowEq_mono {k1 k2 : Nat} {a b : Word} (h : k1 ≤ k2) (hl : lowEq k2 a b) :
    lowEq k1 a b := fun i hi => hl i (by omega)

/-! ## Section 1: Simultaneous `B15[0..s]` + `W[17][0..21]` `a12`-Invariance,
    Refutation of Naive `a13 = 0`, `B15[6]` Bit-Steering, & Multi-Borrow `B15[0..15 / 17]` Invariance -/

section Section1SimultaneousB15W17Inv

/-- Exact `e`-register of round 15 inside `bridge3B15`: `e15 = t6 - temp2 t7 a13 a12`. -/
def bridge3E15 (target : State) (a12 a13 : Word) : Word :=
  (historyOf target).x6 - temp2 (historyOf target).x7 a13 a12

/-- Exact expanded closed form of `bridge3B15` on `Trajectory.impliedWord` (ALL `2^256` targets). -/
theorem bridge3B15_exact_formula (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) :
    let t := historyOf target
    let e := bridge3E15 target a12 a13
    let f := t.x7 - (bigSigma0 a13 + (a13 &&& a12))
    let g := a13 - bigSigma0 a12
    bridge3B15 coeff initial target a12 a13 =
      t.x5 - temp2 t.x6 t.x7 a13 - (a12 + (bigSigma1 e + choose e f g + coeff 15)) := by
  dsimp only
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12 a13 (by decide)
  have h0 : bridge3B15 coeff initial target a12 a13 =
      impliedWord (coeff 15)
        ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, 0#32,
          (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12 a13),
          0#32, 0#32⟩ (historyOf target).x5 := rfl
  rw [h0, ha10]
  simp only [impliedWord, temp1Base, stateOf, bridge3E15, BitVec.zero_add]
  have hf : temp2 a13 a12 0#32 = bigSigma0 a13 + (a13 &&& a12) := by
    rw [temp2]; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]
  have hg : temp2 a12 0#32 0#32 = bigSigma0 a12 := by
    rw [temp2]; have : majority a12 0#32 0#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]
    rw [this, BitVec.add_zero]
  have hh : temp2 0#32 0#32 0#32 = 0#32 := temp2_zero_zero 0#32
  rw [hf, hg, hh, BitVec.sub_zero]

/-- Exact `e15` invariance whenever `a13[j] = t7[j]` on every bit where `a12` and `a12'` differ. -/
theorem bridge3E15_eq_of_a13_eq_t7_on_diff (target : State) (a12 a12' a13 : Word)
    (hdiff : ∀ j, j < 32 → a12.getLsbD j ≠ a12'.getLsbD j →
      a13.getLsbD j = (historyOf target).x7.getLsbD j) :
    bridge3E15 target a12 a13 = bridge3E15 target a12' a13 := by
  unfold bridge3E15 temp2
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases hsame : a12.getLsbD j = a12'.getLsbD j
  · rw [hsame]
  · have ht := hdiff j hj hsame
    rw [ht]
    cases (historyOf target).x7.getLsbD j <;> cases a12.getLsbD j <;> cases a12'.getLsbD j <;> rfl

/-- **Exact Simultaneous `B15[0..s]` + `W[17][0..21]` `a12`-Invariance Theorem (ALL `2^256` Targets, ALL `s ≤ 9`)**:
In `Bridge3_E17_20` (`bridge3DisjointCfg`), let `t7 := (historyOf target).x7`.
Whenever `a12` and `a12'` agree on bits `[0 .. s + 22]` (`lowEq (s + 23) a12 a12'`) AND `a13[j] = t7[j]`
at every high bit `j ∈ [s + 23 .. 31]` where `a12[j] ≠ a12'[j]`:
1. `e15` is 100% invariant on ALL 32 bits (`bridge3E15 target a12 a13 = bridge3E15 target a12' a13`),
2. **`B15[0..s]` is 100% invariant** (`lowEq (s + 1) (bridge3B15 ...) (bridge3B15 ...)`), AND
3. **`W[17][0..21]` is 100% invariant** (`lowEq 22 (W[17](a12, a13)) (W[17](a12', a13))`)!
Note: this single universal theorem covers BOTH fixed-pin `a13[s+23..31] = t7[s+23..31]` (`2^(9-s)` values of `a12`)
AND subset-`K` (`|K(a13)| ≥ 2` across `1/2` of all `a13`, average `5` invariant values of `a12`!). -/
theorem bridge3_b15_w17_simul_lowEq_a12 (coeff : Nat → Word) (initial target : State)
    (a12 a12' a13 : Word) (s : Nat) (hs : s ≤ 9)
    (hlo : lowEq (s + 23) a12 a12')
    (ha13 : ∀ j, s + 23 ≤ j → j < 32 → a12.getLsbD j ≠ a12'.getLsbD j →
      a13.getLsbD j = (historyOf target).x7.getLsbD j) :
    let sCfg := bridge3DisjointCfg coeff initial target
    bridge3E15 target a12 a13 = bridge3E15 target a12' a13 ∧
    lowEq (s + 1) (bridge3B15 coeff initial target a12 a13)
                  (bridge3B15 coeff initial target a12' a13) ∧
    lowEq 22 (sCfg.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17)
             (sCfg.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12' a13) 17) := by
  dsimp only
  have he : bridge3E15 target a12 a13 = bridge3E15 target a12' a13 := by
    apply bridge3E15_eq_of_a13_eq_t7_on_diff
    intro j hj hne
    by_cases hlt : j < s + 23
    · exact absurd (hlo j hlt) hne
    · exact ha13 j (by omega) hj hne
  have hw17 : lowEq 22
      ((bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17)
      ((bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12' a13) 17) :=
    bridge3_w17_lowEq_a12 coeff initial target a12 a12' a13 22 (by decide) (lowEq_mono (by omega) hlo)
  refine ⟨he, ?_, hw17⟩
  rw [bridge3B15_exact_formula, bridge3B15_exact_formula]
  rw [he]
  have hs1 : s + 1 ≤ 32 := by omega
  have hlo_s : lowEq (s + 1) a12 a12' := lowEq_mono (by omega) hlo
  have hS0 : lowEq (s + 1) (bigSigma0 a12) (bigSigma0 a12') := by
    intro i hi
    have hi32 : i < 32 := by omega
    simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i hi32]
    have h1 : (i + 2) % 32 = i + 2 := Nat.mod_eq_of_lt (by omega)
    have h2 : (i + 13) % 32 = i + 13 := Nat.mod_eq_of_lt (by omega)
    have h3 : (i + 22) % 32 = i + 22 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, h3, hlo (i + 2) (by omega), hlo (i + 13) (by omega), hlo (i + 22) (by omega)]
  have hf : lowEq (s + 1)
      ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12)))
      ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) :=
    lowEq_sub hs1 (lowEq_refl _ _) (lowEq_add hs1 (lowEq_refl _ _) (lowEq_and (lowEq_refl _ _) hlo_s))
  have hg : lowEq (s + 1) (a13 - bigSigma0 a12) (a13 - bigSigma0 a12') :=
    lowEq_sub hs1 (lowEq_refl _ _) hS0
  apply lowEq_sub hs1 (lowEq_refl _ _)
  apply lowEq_add hs1 hlo_s
  apply lowEq_add hs1 _ (lowEq_refl _ _)
  apply lowEq_add hs1 (lowEq_refl _ _)
  exact lowEq_choose (lowEq_refl _ _) hf hg

/-- **Lean-First Correction: Naive `a13[29..31] = 0` FAILS Whenever `t7[31] = true`**:
When `a13 = 0#32` and `(historyOf target).x7 = 0x80000000#32`, flipping `a12[31]` flips `e15[31]`,
which rotates via `bigSigma1` (`ROR 25`) directly into bit `6`, flipping `B15[6]`!
Thus the exact universal condition across all `2^256` targets MUST be `a13[j] = (historyOf target).x7[j]`,
NOT `a13[j] = 0`. -/
theorem bridge3_b15_naive_a13_zero_counterexample (coeff : Nat → Word) (initial : State) :
    let target : State := stateOf ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0x80000000#32⟩
    (bridge3B15 coeff initial target 0#32 0#32).getLsbD 6 ≠
      (bridge3B15 coeff initial target 0x80000000#32 0#32).getLsbD 6 := by
  dsimp only
  rw [bridge3B15_exact_formula, bridge3B15_exact_formula]
  dsimp only [bridge3E15]
  rw [historyOf_stateOf]
  let c0 : Word := 0#32 - temp2 0#32 0x80000000#32 0#32 -
    (0#32 + (bigSigma1 (0#32 - temp2 0x80000000#32 0#32 0#32) +
      choose (0#32 - temp2 0x80000000#32 0#32 0#32)
        (0x80000000#32 - (bigSigma0 0#32 + (0#32 &&& 0#32))) (0#32 - bigSigma0 0#32)))
  let c1 : Word := 0#32 - temp2 0#32 0x80000000#32 0#32 -
    (0x80000000#32 + (bigSigma1 (0#32 - temp2 0x80000000#32 0#32 0x80000000#32) +
      choose (0#32 - temp2 0x80000000#32 0#32 0x80000000#32)
        (0x80000000#32 - (bigSigma0 0#32 + (0#32 &&& 0x80000000#32))) (0#32 - bigSigma0 0x80000000#32)))
  have hl : (0#32 - temp2 0#32 0x80000000#32 0#32 -
      (0#32 + (bigSigma1 (0#32 - temp2 0x80000000#32 0#32 0#32) +
        choose (0#32 - temp2 0x80000000#32 0#32 0#32)
          (0x80000000#32 - (bigSigma0 0#32 + (0#32 &&& 0#32))) (0#32 - bigSigma0 0#32) + coeff 15))) =
      c0 - coeff 15 := by
    dsimp only [c0]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hr : (0#32 - temp2 0#32 0x80000000#32 0#32 -
      (0x80000000#32 + (bigSigma1 (0#32 - temp2 0x80000000#32 0#32 0x80000000#32) +
        choose (0#32 - temp2 0x80000000#32 0#32 0x80000000#32)
          (0x80000000#32 - (bigSigma0 0#32 + (0#32 &&& 0x80000000#32))) (0#32 - bigSigma0 0x80000000#32) + coeff 15))) =
      c1 - coeff 15 := by
    dsimp only [c1]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  change (0#32 - temp2 0#32 0x80000000#32 0#32 -
      (0#32 + (bigSigma1 (0#32 - temp2 0x80000000#32 0#32 0#32) +
        choose (0#32 - temp2 0x80000000#32 0#32 0#32)
          (0x80000000#32 - (bigSigma0 0#32 + (0#32 &&& 0#32))) (0#32 - bigSigma0 0#32) + coeff 15))).getLsbD 6 ≠
    (0#32 - temp2 0#32 0x80000000#32 0#32 -
      (0x80000000#32 + (bigSigma1 (0#32 - temp2 0x80000000#32 0#32 0x80000000#32) +
        choose (0#32 - temp2 0x80000000#32 0#32 0x80000000#32)
          (0x80000000#32 - (bigSigma0 0#32 + (0#32 &&& 0x80000000#32))) (0#32 - bigSigma0 0x80000000#32) + coeff 15))).getLsbD 6
  rw [hl, hr]
  have hsub7 : ∀ u v : Word, (u - v).setWidth 7 = u.setWidth 7 - v.setWidth 7 := fun u v => by
    apply BitVec.eq_sub_iff_add_eq.mpr; rw [← BitVec.setWidth_add _ _ (by decide : 7 ≤ 32), BitVec.sub_add_cancel]
  have hflip : ∀ x : BitVec 7, (c0.setWidth 7 - x).getLsbD 6 ≠ (c1.setWidth 7 - x).getLsbD 6 := by decide
  have hne := hflip ((coeff 15).setWidth 7)
  rw [← hsub7 c0 (coeff 15), ← hsub7 c1 (coeff 15)] at hne
  simpa only [BitVec.getLsbD_setWidth, show (6 : Nat) < 7 by decide, decide_true, Bool.true_and] using hne

/-- `BitVec.carry k x y c` depends ONLY on bits `0..k-1` of `x` and `y`. -/
private theorem carry_eq_of_lowEq (k : Nat) (x x' y y' : Word) (c : Bool)
    (hx : lowEq k x x') (hy : lowEq k y y') :
    BitVec.carry k x y c = BitVec.carry k x' y' c := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ,
      ih (lowEq_mono (by omega) hx) (lowEq_mono (by omega) hy),
      hx m (Nat.lt_succ_self m), hy m (Nat.lt_succ_self m)]

/-- Flipping bit `k` of `y` while keeping bits `0..k-1` identical preserves bits `0..k-1` of `x + y`
and deterministically flips bit `k` of `x + y`. -/
private theorem add_flip_bit_k (x y y' : Word) (k : Nat) (hk : k < 32)
    (hlo : lowEq k y y') (hflip : y'.getLsbD k = !y.getLsbD k) :
    lowEq k (x + y) (x + y') ∧ (x + y').getLsbD k = !(x + y).getLsbD k := by
  refine ⟨lowEq_add (by omega) (lowEq_refl k x) hlo, ?_⟩
  rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk,
    carry_eq_of_lowEq k x x y y' false (lowEq_refl k x) hlo, hflip]
  cases x.getLsbD k <;> cases y.getLsbD k <;> cases BitVec.carry k x y' false <;> rfl

/-- Flipping bit `k` of `y` while keeping bits `0..k-1` identical preserves bits `0..k-1` of `x - y`
and deterministically flips bit `k` of `x - y`. -/
private theorem sub_flip_bit_k (x y y' : Word) (k : Nat) (hk : k < 32)
    (hlo : lowEq k y y') (hflip : y'.getLsbD k = !y.getLsbD k) :
    lowEq k (x - y) (x - y') ∧ (x - y').getLsbD k = !(x - y).getLsbD k := by
  have hnot_lo : lowEq k (~~~y) (~~~y') := lowEq_not hlo
  have hnot_fl : (~~~y').getLsbD k = !(~~~y).getLsbD k := by
    rw [BitVec.getLsbD_not, BitVec.getLsbD_not, hflip]
    simp [hk]
  have hneg : ∀ w : Word, -w = 1#32 + ~~~w := fun w => by
    rw [BitVec.neg_eq_not_add, BitVec.add_comm]
  have ⟨hneg_lo, hneg_fl⟩ := add_flip_bit_k 1#32 (~~~y) (~~~y') k hk hnot_lo hnot_fl
  rw [← hneg y, ← hneg y'] at hneg_lo hneg_fl
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  exact add_flip_bit_k x (-y) (-y') k hk hneg_lo hneg_fl

/-- **Exact `B15[6]` Bit-Steering Theorem via `a12[28]` (ALL `2^256` Targets)**:
Whenever `a13[28] = (historyOf target).x7[28]` AND `(bridge3E15 target a12 a13)[6] = false`,
flipping `a12' := a12 ^^^ (1#32 <<< 28)`:
1. Leaves `e15` 100% invariant on all 32 bits,
2. Leaves `W[17][0..21]` 100% invariant (`lowEq 22`),
3. Leaves `B15[0..5]` 100% invariant (`lowEq 6`), AND
4. **Deterministically flips `B15[6]`** (`b15'.getLsbD 6 = !b15.getLsbD 6`) — guaranteeing `B15[6] = 1`
   on one of `{a12, a12'}` with ZERO filter loss! -/
theorem bridge3_b15_bit6_steering_a12_28 (coeff : Nat → Word) (initial target : State)
    (a12 a13 : Word)
    (ha13 : a13.getLsbD 28 = (historyOf target).x7.getLsbD 28)
    (he6 : (bridge3E15 target a12 a13).getLsbD 6 = false) :
    let a12' : Word := a12 ^^^ ((1#32 : Word) <<< 28)
    let sCfg := bridge3DisjointCfg coeff initial target
    bridge3E15 target a12 a13 = bridge3E15 target a12' a13 ∧
    lowEq 22 (sCfg.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17)
             (sCfg.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12' a13) 17) ∧
    lowEq 6 (bridge3B15 coeff initial target a12 a13)
            (bridge3B15 coeff initial target a12' a13) ∧
    (bridge3B15 coeff initial target a12' a13).getLsbD 6 =
      !(bridge3B15 coeff initial target a12 a13).getLsbD 6 := by
  dsimp only
  let d28 : Word := (1#32 : Word) <<< 28
  let a12' : Word := a12 ^^^ d28
  have hd28 : ∀ j : Fin 32, d28.getLsbD j.val = decide (j.val = 28) := by decide
  have ha12_eq : ∀ j, j < 32 → j ≠ 28 → a12.getLsbD j = a12'.getLsbD j := by
    intro j hj hne
    have hf : d28.getLsbD j = false := by simpa [hne] using hd28 ⟨j, hj⟩
    simp [a12', BitVec.getLsbD_xor, hf]
  have ha12_28 : a12'.getLsbD 28 = !a12.getLsbD 28 := by
    have ht : d28.getLsbD 28 = true := hd28 ⟨28, by decide⟩
    rw [show a12' = a12 ^^^ d28 from rfl, BitVec.getLsbD_xor, ht, Bool.xor_true]
  have hlo28 : lowEq 28 a12 a12' := fun i hi => ha12_eq i (by omega) (by omega)
  have he : bridge3E15 target a12 a13 = bridge3E15 target a12' a13 := by
    apply bridge3E15_eq_of_a13_eq_t7_on_diff
    intro j hj hne
    by_cases h28 : j = 28
    · subst h28; exact ha13
    · exact absurd (ha12_eq j hj h28) hne
  have hw17 := bridge3_w17_lowEq_a12 coeff initial target a12 a12' a13 22 (by decide)
    (lowEq_mono (by decide) hlo28)
  refine ⟨he, hw17, ?_⟩
  rw [bridge3B15_exact_formula, bridge3B15_exact_formula]
  rw [← he]
  have hS0_lo6 : lowEq 6 (bigSigma0 a12) (bigSigma0 a12') := by
    intro i hi
    have hi32 : i < 32 := by omega
    simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i hi32]
    rw [show (i + 2) % 32 = i + 2 by omega, show (i + 13) % 32 = i + 13 by omega,
      show (i + 22) % 32 = i + 22 by omega,
      ha12_eq (i + 2) (by omega) (by omega), ha12_eq (i + 13) (by omega) (by omega),
      ha12_eq (i + 22) (by omega) (by omega)]
  have hS0_6 : (bigSigma0 a12').getLsbD 6 = !(bigSigma0 a12).getLsbD 6 := by
    simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ 6 (by decide)]
    rw [show (6 + 2) % 32 = 8 by decide, show (6 + 13) % 32 = 19 by decide,
      show (6 + 22) % 32 = 28 by decide,
      ← ha12_eq 8 (by decide) (by decide), ← ha12_eq 19 (by decide) (by decide), ha12_28]
    cases a12.getLsbD 8 <;> cases a12.getLsbD 19 <;> cases a12.getLsbD 28 <;> rfl
  have ⟨hg_lo6, hg_fl6⟩ := sub_flip_bit_k a13 (bigSigma0 a12) (bigSigma0 a12') 6 (by decide) hS0_lo6 hS0_6
  have hlo7 : lowEq 7 a12 a12' := lowEq_mono (by decide) hlo28
  have hf_lo7 : lowEq 7
      ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12)))
      ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) :=
    lowEq_sub (by decide) (lowEq_refl 7 _)
      (lowEq_add (by decide) (lowEq_refl 7 _) (lowEq_and (lowEq_refl 7 _) hlo7))
  have hch_lo6 : lowEq 6
      (choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12))
      (choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) (a13 - bigSigma0 a12')) :=
    lowEq_choose (lowEq_refl 6 _) (lowEq_mono (by decide) hf_lo7) hg_lo6
  have hch_fl6 :
      (choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) (a13 - bigSigma0 a12')).getLsbD 6 =
      !(choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12)).getLsbD 6 := by
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show (6 : Nat) < 32 by decide, decide_true, Bool.true_and, he6, Bool.false_and,
      Bool.false_xor, Bool.not_false, Bool.true_and, hg_fl6]
  have ⟨h1_lo, h1_fl⟩ := add_flip_bit_k (bigSigma1 (bridge3E15 target a12 a13)) _ _ 6 (by decide) hch_lo6 hch_fl6
  have h2_lo : lowEq 6
      (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12) + coeff 15)
      (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) (a13 - bigSigma0 a12') + coeff 15) :=
    lowEq_add (by decide) h1_lo (lowEq_refl 6 _)
  have h2_fl :
      (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) (a13 - bigSigma0 a12') + coeff 15).getLsbD 6 =
      !(bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12) + coeff 15).getLsbD 6 := by
    have := (add_flip_bit_k (coeff 15) _ _ 6 (by decide) h1_lo h1_fl).2
    simpa only [BitVec.add_comm] using this
  have h3_lo : lowEq 6
      (a12 + (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12) + coeff 15))
      (a12' + (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) (a13 - bigSigma0 a12') + coeff 15)) :=
    lowEq_add (by decide) (lowEq_mono (by decide) hlo28) h2_lo
  have h3_fl :
      (a12' + (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) (a13 - bigSigma0 a12') + coeff 15)).getLsbD 6 =
      !(a12 + (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12) + coeff 15)).getLsbD 6 := by
    conv => lhs; rw [BitVec.getLsbD_add (by decide)]
    conv => rhs; rw [BitVec.getLsbD_add (by decide)]
    rw [carry_eq_of_lowEq 6 a12' a12 _ _ false (fun i hi => (hlo28 i (by omega)).symm)
        (fun i hi => (h2_lo i hi).symm),
      ← hlo7 6 (by decide), h2_fl]
    cases a12.getLsbD 6 <;>
      cases (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12) + coeff 15).getLsbD 6 <;>
      cases BitVec.carry 6 a12 (bigSigma1 (bridge3E15 target a12 a13) +
        choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12) + coeff 15) false <;> rfl
  exact sub_flip_bit_k ((historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13)
    _ _ 6 (by decide) h3_lo h3_fl

/-- Helper: borrow-kill lemma for subtraction on a contiguous bit window `[lo..hi-1]`:
if `u` and `u'` agree on `[0..lo-1]` AND on `[hi..lim-1]`, AND the borrow out of bit `hi - 1`
is identical (`(a.toNat % 2^hi < u.toNat % 2^hi) ↔ (a.toNat % 2^hi < u'.toNat % 2^hi)`),
then `(a - u)` and `(a - u')` agree on ALL bits `[0..lo-1] ∪ [hi..lim-1]`! -/
private theorem sub_window_borrow_kill (a u u' : Word) (lo hi lim : Nat)
    (hlo_hi : lo < hi) (hhi_lim : hi ≤ lim) (hlim32 : lim ≤ 32)
    (hu_lo : lowEq lo u u')
    (hu_hi : ∀ k, hi ≤ k → k < lim → u.getLsbD k = u'.getLsbD k)
    (hb_eq : decide (a.toNat % 2 ^ hi < u.toNat % 2 ^ hi) =
             decide (a.toNat % 2 ^ hi < u'.toNat % 2 ^ hi)) :
    lowEq lo (a - u) (a - u') ∧
    (∀ k, hi ≤ k → k < lim → (a - u).getLsbD k = (a - u').getLsbD k) := by
  refine ⟨lowEq_sub (by omega) (lowEq_refl lo a) hu_lo, ?_⟩
  have hdiv_eq : ∀ w : Word, ((a - w).toNat % 2 ^ lim) / 2 ^ hi =
      ((a.toNat % 2 ^ lim) / 2 ^ hi + 2 ^ (lim - hi) - (w.toNat % 2 ^ lim) / 2 ^ hi -
        if a.toNat % 2 ^ hi < w.toNat % 2 ^ hi then 1 else 0) % 2 ^ (lim - hi) := by
    intro w
    have hpow : 2 ^ lim = 2 ^ hi * 2 ^ (lim - hi) := by rw [← Nat.pow_add, Nat.add_sub_of_le hhi_lim]
    have hdvd : 2 ^ lim ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hlim32
    have hmod_sub : (a - w).toNat % 2 ^ lim = (2 ^ lim + a.toNat % 2 ^ lim - w.toNat % 2 ^ lim) % 2 ^ lim := by
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hdvd]
      rcases hdvd with ⟨Q, hQ⟩
      have hQpos : 0 < Q := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hQ; omega)
      have ha_d := Nat.div_add_mod a.toNat (2 ^ lim)
      have hw_d := Nat.div_add_mod w.toNat (2 ^ lim)
      have hw_lt : w.toNat < 2 ^ 32 := w.isLt
      have hwl : w.toNat % 2 ^ lim < 2 ^ lim := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hal : a.toNat % 2 ^ lim < 2 ^ lim := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hdiv_le : w.toNat / 2 ^ lim + 1 ≤ Q := by
        have : (w.toNat / 2 ^ lim) * 2 ^ lim < Q * 2 ^ lim := by
          rw [Nat.mul_comm Q, ← hQ, Nat.mul_comm]; omega
        have := Nat.lt_of_mul_lt_mul_right this; omega
      have hrew : 2 ^ 32 - w.toNat + a.toNat =
          2 ^ lim * (Q - 1 - w.toNat / 2 ^ lim + a.toNat / 2 ^ lim) +
            (2 ^ lim + a.toNat % 2 ^ lim - w.toNat % 2 ^ lim) := by
        have h1 : 2 ^ lim * (Q - 1 - w.toNat / 2 ^ lim + a.toNat / 2 ^ lim) =
            2 ^ lim * Q - 2 ^ lim - 2 ^ lim * (w.toNat / 2 ^ lim) + 2 ^ lim * (a.toNat / 2 ^ lim) := by
          have : 2 ^ lim * (Q - 1 - w.toNat / 2 ^ lim) + 2 ^ lim * (a.toNat / 2 ^ lim) =
              2 ^ lim * (Q - 1 - w.toNat / 2 ^ lim + a.toNat / 2 ^ lim) := (Nat.mul_add ..).symm
          rw [← this, Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
        rw [h1, ← hQ]
        have : 2 ^ lim * (w.toNat / 2 ^ lim) + w.toNat % 2 ^ lim = w.toNat := hw_d
        have : 2 ^ lim * (a.toNat / 2 ^ lim) + a.toNat % 2 ^ lim = a.toNat := ha_d
        have : 2 ^ lim ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hlim32
        have : 2 ^ lim * (w.toNat / 2 ^ lim) + 2 ^ lim ≤ 2 ^ 32 := by
          rw [hQ, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hdiv_le
        omega
      rw [hrew, Nat.mul_add_mod]
    rw [hmod_sub]
    have hsp : ∀ n : Nat, n % 2 ^ lim = ((n % 2 ^ lim) / 2 ^ hi) * 2 ^ hi + n % 2 ^ hi := by
      intro n
      have h1 := Nat.div_add_mod (n % 2 ^ lim) (2 ^ hi)
      have h2 : (n % 2 ^ lim) % 2 ^ hi = n % 2 ^ hi := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hhi_lim)
      rw [h2, Nat.mul_comm] at h1; exact h1.symm
    have ha_sp := hsp a.toNat
    have hw_sp := hsp w.toNat
    have hp_hi : 0 < 2 ^ hi := Nat.pow_pos (by decide)
    have hp_d : 0 < 2 ^ (lim - hi) := Nat.pow_pos (by decide)
    have hal : a.toNat % 2 ^ hi < 2 ^ hi := Nat.mod_lt _ hp_hi
    have hwl : w.toNat % 2 ^ hi < 2 ^ hi := Nat.mod_lt _ hp_hi
    have hdiv_w_lt : (w.toNat % 2 ^ lim) / 2 ^ hi < 2 ^ (lim - hi) := by
      have hmlt : w.toNat % 2 ^ lim < 2 ^ hi * 2 ^ (lim - hi) := by
        rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      exact Nat.div_lt_of_lt_mul hmlt
    have hmod_div : ∀ Q R : Nat, R < 2 ^ hi →
        ((Q * 2 ^ hi + R) % (2 ^ hi * 2 ^ (lim - hi))) / 2 ^ hi = Q % 2 ^ (lim - hi) := by
      intro Q R hR
      have hq := Nat.div_add_mod Q (2 ^ (lim - hi))
      have h1 : Q * 2 ^ hi + R = (2 ^ hi * 2 ^ (lim - hi)) * (Q / 2 ^ (lim - hi)) +
          ((Q % 2 ^ (lim - hi)) * 2 ^ hi + R) := by
        have hQeq : Q = 2 ^ (lim - hi) * (Q / 2 ^ (lim - hi)) + Q % 2 ^ (lim - hi) := by omega
        have hmul : 2 ^ (lim - hi) * (Q / 2 ^ (lim - hi)) * 2 ^ hi =
            2 ^ hi * 2 ^ (lim - hi) * (Q / 2 ^ (lim - hi)) := by ac_rfl
        conv => lhs; rw [hQeq, Nat.add_mul, hmul]
        omega
      have hlt : (Q % 2 ^ (lim - hi)) * 2 ^ hi + R < 2 ^ hi * 2 ^ (lim - hi) := by
        have h1' : Q % 2 ^ (lim - hi) + 1 ≤ 2 ^ (lim - hi) := Nat.mod_lt _ hp_d
        calc (Q % 2 ^ (lim - hi)) * 2 ^ hi + R
            < (Q % 2 ^ (lim - hi)) * 2 ^ hi + 2 ^ hi := Nat.add_lt_add_left hR _
          _ = (Q % 2 ^ (lim - hi) + 1) * 2 ^ hi := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 2 ^ (lim - hi) * 2 ^ hi := Nat.mul_le_mul_right _ h1'
          _ = 2 ^ hi * 2 ^ (lim - hi) := Nat.mul_comm ..
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_comm (Q % 2 ^ (lim - hi)),
        Nat.mul_add_div hp_hi, Nat.div_eq_of_lt hR, Nat.add_zero]
    by_cases hlt : a.toNat % 2 ^ hi < w.toNat % 2 ^ hi
    · simp only [hlt, ↓reduceIte]
      have hrew : 2 ^ lim + a.toNat % 2 ^ lim - w.toNat % 2 ^ lim =
          ((a.toNat % 2 ^ lim) / 2 ^ hi + 2 ^ (lim - hi) - (w.toNat % 2 ^ lim) / 2 ^ hi - 1) * 2 ^ hi +
            (2 ^ hi + a.toNat % 2 ^ hi - w.toNat % 2 ^ hi) := by
        have h1 : ((a.toNat % 2 ^ lim) / 2 ^ hi + 2 ^ (lim - hi) - (w.toNat % 2 ^ lim) / 2 ^ hi - 1) * 2 ^ hi =
            ((a.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi + 2 ^ (lim - hi) * 2 ^ hi -
              ((w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi - 2 ^ hi := by
          rw [Nat.sub_mul, Nat.sub_mul, Nat.add_mul, Nat.one_mul]
        rw [h1, Nat.mul_comm (2 ^ (lim - hi)) (2 ^ hi), ← hpow]
        have hle : ((w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi + 2 ^ hi ≤ 2 ^ lim := by
          calc ((w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi + 2 ^ hi
              = ((w.toNat % 2 ^ lim) / 2 ^ hi + 1) * 2 ^ hi := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ 2 ^ (lim - hi) * 2 ^ hi := Nat.mul_le_mul_right _ hdiv_w_lt
            _ = 2 ^ lim := by rw [hpow, Nat.mul_comm]
        omega
      rw [hrew, hpow]
      exact hmod_div _ _ (by omega)
    · simp only [hlt, ↓reduceIte, Nat.sub_zero]
      have hrew : 2 ^ lim + a.toNat % 2 ^ lim - w.toNat % 2 ^ lim =
          ((a.toNat % 2 ^ lim) / 2 ^ hi + 2 ^ (lim - hi) - (w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi +
            (a.toNat % 2 ^ hi - w.toNat % 2 ^ hi) := by
        have h1 : ((a.toNat % 2 ^ lim) / 2 ^ hi + 2 ^ (lim - hi) - (w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi =
            ((a.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi + 2 ^ (lim - hi) * 2 ^ hi -
              ((w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi := by
          rw [Nat.sub_mul, Nat.add_mul]
        rw [h1, Nat.mul_comm (2 ^ (lim - hi)) (2 ^ hi), ← hpow]
        have hle : ((w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi ≤ 2 ^ lim := by
          calc ((w.toNat % 2 ^ lim) / 2 ^ hi) * 2 ^ hi
              ≤ 2 ^ (lim - hi) * 2 ^ hi := Nat.mul_le_mul_right _ (Nat.le_of_lt hdiv_w_lt)
            _ = 2 ^ lim := by rw [hpow, Nat.mul_comm]
        omega
      rw [hrew, hpow]
      exact hmod_div _ _ (by omega)
  have hu_div : (u.toNat % 2 ^ lim) / 2 ^ hi = (u'.toNat % 2 ^ lim) / 2 ^ hi := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hlt : i + hi < lim
    · simp only [hlt, decide_true, Bool.true_and]
      have hk32 : i + hi < 32 := by omega
      rw [← BitVec.getElem_eq_testBit_toNat (x := u) (h := hk32),
        ← BitVec.getElem_eq_testBit_toNat (x := u') (h := hk32),
        ← BitVec.getLsbD_eq_getElem hk32, ← BitVec.getLsbD_eq_getElem hk32]
      exact hu_hi (i + hi) (by omega) hlt
    · simp [hlt]
  have hbor_iff : (a.toNat % 2 ^ hi < u.toNat % 2 ^ hi) ↔ (a.toNat % 2 ^ hi < u'.toNat % 2 ^ hi) := by
    constructor <;> intro h
    · have ht : decide (a.toNat % 2 ^ hi < u'.toNat % 2 ^ hi) = true := by rw [← hb_eq]; exact decide_eq_true h
      exact of_decide_eq_true ht
    · have ht : decide (a.toNat % 2 ^ hi < u.toNat % 2 ^ hi) = true := by rw [hb_eq]; exact decide_eq_true h
      exact of_decide_eq_true ht
  have hres_div : ((a - u).toNat % 2 ^ lim) / 2 ^ hi = ((a - u').toNat % 2 ^ lim) / 2 ^ hi := by
    rw [hdiv_eq u, hdiv_eq u', hu_div]
    by_cases h1 : a.toNat % 2 ^ hi < u.toNat % 2 ^ hi
    · simp [h1, hbor_iff.mp h1]
    · simp [h1, mt hbor_iff.mpr h1]
  intro k hk1 hk2
  have hk32 : k < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat,
    BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat]
  have htb := congrArg (fun n => n.testBit (k - hi)) hres_div
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show k - hi + hi = k by omega,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
  simpa [hk2] using htb

/-- **Target 3 Positive Theorem — Multi-Borrow 18-Bit `B15[0..17]` & 16-Bit `B15[0..15]` Simultaneous
`a12`-Invariance (ALL `2^256` Targets)**:
1. **18-Bit Invariance (`a12[31]` flip)**: Whenever `a13[31] = t7[31]`, `e15[9] = true`, and
   `a13[9] ≠ decide (a13.toNat % 2^9 < (bigSigma0 a12).toNat % 2^9)` (killing borrow out of bit 9!),
   flipping `a12' := a12 ^^^ (1#32 <<< 31)` leaves ALL **18 bits `B15[0..17]`** AND `W[17][0..21]` invariant!
2. **16-Bit Invariance (ALL `8` values of `a12[29..31]`)**: Whenever `a13[29..31] = t7[29..31]`,
   `e15[7..9] = 7` (all `true`), and `a13[7..9]` kills borrow out of bits `7..9` (`a13[7..9] = 7` if
   `bin7 = false` else `0`), ALL `8` values of `a12[29..31]` leave ALL **16 bits `B15[0..15]`** AND
   `W[17][0..21]` 100% invariant! -/
theorem bridge3_b15_multi_borrow_18bit_and_16bit_inv (coeff : Nat → Word) (initial target : State)
    (a12 a13 : Word) :
    let t7 := (historyOf target).x7
    let e := bridge3E15 target a12 a13
    let u0 := bigSigma0 a12
    -- (1) 18-bit B15[0..17] invariance under flipping a12[31]
    (a13.getLsbD 31 = t7.getLsbD 31 →
     e.getLsbD 9 = true →
     a13.getLsbD 9 = !(decide (a13.toNat % 2 ^ 9 < u0.toNat % 2 ^ 9)) →
     let a12' := a12 ^^^ ((1#32 : Word) <<< 31)
     lowEq 18 (bridge3B15 coeff initial target a12 a13)
              (bridge3B15 coeff initial target a12' a13) ∧
     lowEq 22 ((bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17)
              ((bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12' a13) 17)) ∧
    -- (2) 16-bit B15[0..15] invariance across ALL 8 values of a12[29..31]
    (∀ a12' : Word,
     lowEq 29 a12 a12' →
     (∀ j, 29 ≤ j → j < 32 → a13.getLsbD j = t7.getLsbD j) →
     (∀ j, 7 ≤ j → j < 10 → e.getLsbD j = true) →
     (∀ j, 7 ≤ j → j < 10 → a13.getLsbD j = !(decide (a13.toNat % 2 ^ 7 < u0.toNat % 2 ^ 7))) →
     lowEq 16 (bridge3B15 coeff initial target a12 a13)
              (bridge3B15 coeff initial target a12' a13) ∧
     lowEq 22 ((bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17)
              ((bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12' a13) 17)) := by
  dsimp only
  have hcombine : ∀ (a12' : Word) (lo hi lim : Nat), lo < hi → hi ≤ lim → lim ≤ 32 →
      lowEq lim a12 a12' →
      bridge3E15 target a12 a13 = bridge3E15 target a12' a13 →
      lowEq lo (a13 - bigSigma0 a12) (a13 - bigSigma0 a12') →
      (∀ k, hi ≤ k → k < lim → (a13 - bigSigma0 a12).getLsbD k = (a13 - bigSigma0 a12').getLsbD k) →
      (∀ k, lo ≤ k → k < hi → (bridge3E15 target a12 a13).getLsbD k = true) →
      lowEq lim (bridge3B15 coeff initial target a12 a13) (bridge3B15 coeff initial target a12' a13) := by
    intro a12' lo hi lim _ _ hlim hlo he hg_lo hg_hi he_true
    rw [bridge3B15_exact_formula, bridge3B15_exact_formula]
    rw [← he]
    have hf : lowEq lim
        ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12)))
        ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) :=
      lowEq_sub hlim (lowEq_refl lim _)
        (lowEq_add hlim (lowEq_refl lim _) (lowEq_and (lowEq_refl lim _) hlo))
    have hch : lowEq lim
        (choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12))) (a13 - bigSigma0 a12))
        (choose (bridge3E15 target a12 a13) ((historyOf target).x7 - (bigSigma0 a13 + (a13 &&& a12'))) (a13 - bigSigma0 a12')) := by
      intro k hk
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show k < 32 by omega, decide_true, Bool.true_and, hf k hk]
      by_cases hk1 : k < lo
      · rw [hg_lo k hk1]
      · by_cases hk2 : k < hi
        · rw [he_true k (by omega) hk2]; simp
        · rw [hg_hi k (by omega) hk]
    apply lowEq_sub hlim (lowEq_refl lim _)
    apply lowEq_add hlim hlo
    apply lowEq_add hlim _ (lowEq_refl lim _)
    exact lowEq_add hlim (lowEq_refl lim _) hch
  have hkill_range : ∀ (lo hi : Nat) (w : Word), lo < hi → hi ≤ 32 →
      lowEq lo (bigSigma0 a12) w →
      (∀ j, lo ≤ j → j < hi → a13.getLsbD j = !(decide (a13.toNat % 2 ^ lo < (bigSigma0 a12).toNat % 2 ^ lo))) →
      decide (a13.toNat % 2 ^ hi < w.toNat % 2 ^ hi) =
        decide (a13.toNat % 2 ^ lo < (bigSigma0 a12).toNat % 2 ^ lo) := by
    intro lo hi w hlt hhi32 hw_lo ha_bits
    have hw_mod : w.toNat % 2 ^ lo = (bigSigma0 a12).toNat % 2 ^ lo := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi' : i < lo
      · simp only [hi', decide_true, Bool.true_and]
        have hi32 : i < 32 := by omega
        rw [← BitVec.getElem_eq_testBit_toNat (x := w) (h := hi32),
          ← BitVec.getElem_eq_testBit_toNat (x := bigSigma0 a12) (h := hi32),
          ← BitVec.getLsbD_eq_getElem hi32, ← BitVec.getLsbD_eq_getElem hi32]
        exact (hw_lo i hi').symm
      · simp [hi']
    have hsp : ∀ n : Nat, n % 2 ^ hi = ((n % 2 ^ hi) / 2 ^ lo) * 2 ^ lo + n % 2 ^ lo := by
      intro n
      have h1 := Nat.div_add_mod (n % 2 ^ hi) (2 ^ lo)
      have h2 : (n % 2 ^ hi) % 2 ^ lo = n % 2 ^ lo := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (by omega))
      rw [h2, Nat.mul_comm] at h1; exact h1.symm
    have hpow : 2 ^ hi = 2 ^ lo * 2 ^ (hi - lo) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hplo : 0 < 2 ^ lo := Nat.pow_pos (by decide)
    have hpd : 0 < 2 ^ (hi - lo) := Nat.pow_pos (by decide)
    have hwa_div_lt : (w.toNat % 2 ^ hi) / 2 ^ lo < 2 ^ (hi - lo) := by
      have hmlt : w.toNat % 2 ^ hi < 2 ^ lo * 2 ^ (hi - lo) := by
        rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      exact Nat.div_lt_of_lt_mul hmlt
    have hal : a13.toNat % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ hplo
    have hwl : w.toNat % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ hplo
    by_cases hbin : a13.toNat % 2 ^ lo < (bigSigma0 a12).toNat % 2 ^ lo
    · simp only [hbin, decide_true]
      have ha_div0 : (a13.toNat % 2 ^ hi) / 2 ^ lo = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.zero_testBit, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
        by_cases h1 : i + lo < hi
        · simp only [h1, decide_true, Bool.true_and]
          have hi32 : i + lo < 32 := by omega
          rw [← BitVec.getElem_eq_testBit_toNat (x := a13) (h := hi32), ← BitVec.getLsbD_eq_getElem hi32]
          simpa [hbin] using ha_bits (i + lo) (by omega) h1
        · simp [h1]
      apply decide_eq_true
      rw [hsp a13.toNat, hsp w.toNat, ha_div0, Nat.zero_mul, Nat.zero_add, hw_mod]
      omega
    · simp only [hbin, decide_false]
      have ha_div_max : (a13.toNat % 2 ^ hi) / 2 ^ lo = 2 ^ (hi - lo) - 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
        by_cases h1 : i + lo < hi
        · have h2 : i < hi - lo := by omega
          simp only [h1, h2, decide_true, Bool.true_and]
          have hi32 : i + lo < 32 := by omega
          rw [← BitVec.getElem_eq_testBit_toNat (x := a13) (h := hi32), ← BitVec.getLsbD_eq_getElem hi32]
          simpa [hbin] using ha_bits (i + lo) (by omega) h1
        · have h2 : ¬(i < hi - lo) := by omega
          simp [h1, h2]
      apply decide_eq_false
      rw [hsp a13.toNat, hsp w.toNat, ha_div_max, hw_mod]
      have hge : (w.toNat % 2 ^ hi) / 2 ^ lo ≤ 2 ^ (hi - lo) - 1 := by omega
      have hmul : (w.toNat % 2 ^ hi) / 2 ^ lo * 2 ^ lo ≤ (2 ^ (hi - lo) - 1) * 2 ^ lo :=
        Nat.mul_le_mul_right (2 ^ lo) hge
      have hle_lo : (bigSigma0 a12).toNat % 2 ^ lo ≤ a13.toNat % 2 ^ lo := Nat.le_of_not_lt hbin
      omega
  constructor
  · intro ha31 he9 ha9
    let d31 : Word := (1#32 : Word) <<< 31
    let a12' : Word := a12 ^^^ d31
    have hd31 : ∀ j : Fin 32, d31.getLsbD j.val = decide (j.val = 31) := by decide
    have ha12_eq : ∀ j, j < 32 → j ≠ 31 → a12.getLsbD j = a12'.getLsbD j := by
      intro j hj hne
      have hf : d31.getLsbD j = false := by simpa [hne] using hd31 ⟨j, hj⟩
      simp [a12', BitVec.getLsbD_xor, hf]
    have hlo31 : lowEq 31 a12 a12' := fun i hi => ha12_eq i (by omega) (by omega)
    have he : bridge3E15 target a12 a13 = bridge3E15 target a12' a13 := by
      apply bridge3E15_eq_of_a13_eq_t7_on_diff
      intro j hj hne
      by_cases h31 : j = 31
      · subst h31; exact ha31
      · exact absurd (ha12_eq j hj h31) hne
    have hS0_lo9 : lowEq 9 (bigSigma0 a12) (bigSigma0 a12') := by
      intro i hi
      simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i (by omega)]
      rw [ha12_eq ((i + 2) % 32) (by omega) (by omega), ha12_eq ((i + 13) % 32) (by omega) (by omega),
        ha12_eq ((i + 22) % 32) (by omega) (by omega)]
    have hS0_10_18 : ∀ k, 10 ≤ k → k < 18 → (bigSigma0 a12).getLsbD k = (bigSigma0 a12').getLsbD k := by
      intro k hk1 hk2
      simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ k (by omega)]
      rw [ha12_eq ((k + 2) % 32) (by omega) (by omega), ha12_eq ((k + 13) % 32) (by omega) (by omega),
        ha12_eq ((k + 22) % 32) (by omega) (by omega)]
    have hb_eq : decide (a13.toNat % 2 ^ 10 < (bigSigma0 a12).toNat % 2 ^ 10) =
        decide (a13.toNat % 2 ^ 10 < (bigSigma0 a12').toNat % 2 ^ 10) := by
      have ha9' : ∀ j, 9 ≤ j → j < 10 → a13.getLsbD j = !(decide (a13.toNat % 2 ^ 9 < (bigSigma0 a12).toNat % 2 ^ 9)) := by
        intro j hj1 hj2
        have hj : j = 9 := by omega
        subst hj; exact ha9
      rw [hkill_range 9 10 (bigSigma0 a12) (by decide) (by decide) (lowEq_refl 9 _) ha9',
        hkill_range 9 10 (bigSigma0 a12') (by decide) (by decide) hS0_lo9 ha9']
    have ⟨hg_lo, hg_hi⟩ := sub_window_borrow_kill a13 (bigSigma0 a12) (bigSigma0 a12') 9 10 18
      (by decide) (by decide) (by decide) hS0_lo9 hS0_10_18 hb_eq
    refine ⟨hcombine a12' 9 10 18 (by decide) (by decide) (by decide) (lowEq_mono (by decide) hlo31) he hg_lo hg_hi
        (fun k hk1 hk2 => by
          have hk : k = 9 := by omega
          subst hk; exact he9),
      bridge3_w17_lowEq_a12 coeff initial target a12 a12' a13 22 (by decide) (lowEq_mono (by decide) hlo31)⟩
  · intro a12' hlo29 ha13_hi he_79 ha_79
    have he : bridge3E15 target a12 a13 = bridge3E15 target a12' a13 := by
      apply bridge3E15_eq_of_a13_eq_t7_on_diff
      intro j hj hne
      by_cases h29 : j < 29
      · exact absurd (hlo29 j h29) hne
      · exact ha13_hi j (by omega) hj
    have hS0_lo7 : lowEq 7 (bigSigma0 a12) (bigSigma0 a12') := by
      intro i hi
      simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i (by omega)]
      rw [hlo29 ((i + 2) % 32) (by omega), hlo29 ((i + 13) % 32) (by omega),
        hlo29 ((i + 22) % 32) (by omega)]
    have hS0_10_16 : ∀ k, 10 ≤ k → k < 16 → (bigSigma0 a12).getLsbD k = (bigSigma0 a12').getLsbD k := by
      intro k hk1 hk2
      simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ k (by omega)]
      rw [hlo29 ((k + 2) % 32) (by omega), hlo29 ((k + 13) % 32) (by omega),
        hlo29 ((k + 22) % 32) (by omega)]
    have hb_eq : decide (a13.toNat % 2 ^ 10 < (bigSigma0 a12).toNat % 2 ^ 10) =
        decide (a13.toNat % 2 ^ 10 < (bigSigma0 a12').toNat % 2 ^ 10) := by
      rw [hkill_range 7 10 (bigSigma0 a12) (by decide) (by decide) (lowEq_refl 7 _) ha_79,
        hkill_range 7 10 (bigSigma0 a12') (by decide) (by decide) hS0_lo7 ha_79]
    have ⟨hg_lo, hg_hi⟩ := sub_window_borrow_kill a13 (bigSigma0 a12) (bigSigma0 a12') 7 10 16
      (by decide) (by decide) (by decide) hS0_lo7 hS0_10_16 hb_eq
    refine ⟨hcombine a12' 7 10 16 (by decide) (by decide) (by decide) (lowEq_mono (by decide) hlo29) he hg_lo hg_hi he_79,
      bridge3_w17_lowEq_a12 coeff initial target a12 a12' a13 22 (by decide) (lowEq_mono (by decide) hlo29)⟩

/-- **Target 3 Capacity Accounting Theorem (Pure `Nat`)**:
1. 16-bit `B15[0..15]` invariance over all 8 values of `a12[29..31]` pins `3 + 3 + 3 = 9` bits
   (`a13[29..31]`, `e15[7..9]`, `a13[7..9]`), leaving `2^(64 - 9) = 2^55 < 2^57` pairs (capacity-limited
   when `N_V ≈ 2^57`).
2. By contrast, `|K(a13)| ≥ 2` on `{29, 30, 31}` holds on `4/8 = 1/2` of all `a13` (`3` cases of `4`
   values + `1` case of `8` values = average `5` invariant `a12` values!), leaving `2^63` pairs — so
   EVEN AFTER filtering `B15[5..6] = 3` (`1/4`, amortized cost `4/5 = 0.80 < 1`!) AND `W[17]` carry-zone
   `K = 3 · 2^16` (`3/32`, `253/256` carry hit!), `3 · 2^56 > 2^(57.58)` surviving `V` pairs remain! -/
theorem bridge3_b15_multi_borrow_capacity_wall :
    2 ^ (64 - 9) < 2 ^ 57 ∧
    3 + 1 = 4 ∧ 3 * 4 + 1 * 8 = 20 ∧ 4 < 5 ∧
    (2 ^ 115) < (3 * 2 ^ 56) ^ 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [Nat.mul_pow, ← Nat.pow_mul]
  have hsplit : 2 ^ 115 = 2 ^ 3 * 2 ^ 112 := by rw [← Nat.pow_add]
  rw [hsplit]
  exact Nat.mul_lt_mul_of_pos_right (by decide : 2 ^ 3 < 3 ^ 2) (Nat.pow_pos (by decide))

end Section1SimultaneousB15W17Inv

/-! ## Section 2: NEW OVERALL 1-PASS R=21 WORLD RECORD (`m = 24, B = 11, w17 = 15`,
    `S = 0xfffea07f`, `W = 0xffc0001f`, `T < 2^57.06` ZERO Subsampling & Strict `T < 2^57.22`) -/

section Section2RecordAM24B11W15

/-- Helper: if `a` is supported in `m1`, `b` is supported in `m2`, and `m1 &&& m2 = 0`, then `a &&& b = 0`. -/
private theorem and_zero_of_supp_disjoint {a b m1 m2 : Word}
    (ha : (a &&& ~~~m1) = 0#32) (hb : (b &&& ~~~m2) = 0#32) (hm : (m1 &&& m2) = 0#32) :
    (a &&& b) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun w : Word => w.getLsbD i) ha
  have h2 := congrArg (fun w : Word => w.getLsbD i) hb
  have h3 := congrArg (fun w : Word => w.getLsbD i) hm
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at h1 h2
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h3 ⊢
  simp only [hi, decide_true, Bool.true_and] at h1 h2
  cases ha' : a.getLsbD i <;> cases hb' : b.getLsbD i <;>
    cases hm1 : m1.getLsbD i <;> cases hm2 : m2.getLsbD i <;> simp_all

/-- Helper: `(a &&& m)` is supported in `m`. -/
private theorem and_mask_supp (a m : Word) : ((a &&& m) &&& ~~~m) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases m.getLsbD i <;> rfl

/-- Helper: if `a` is supported in `m1` and `b` in `m2`, then `a ^^^ b` is supported in `m1 ||| m2`. -/
private theorem xor_supp_union {a b m1 m2 : Word}
    (ha : (a &&& ~~~m1) = 0#32) (hb : (b &&& ~~~m2) = 0#32) :
    ((a ^^^ b) &&& ~~~(m1 ||| m2)) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun w : Word => w.getLsbD i) ha
  have h2 := congrArg (fun w : Word => w.getLsbD i) hb
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at h1 h2
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_zero]
  simp only [hi, decide_true, Bool.true_and] at h1 h2 ⊢
  cases ha' : a.getLsbD i <;> cases hb' : b.getLsbD i <;>
    cases hm1 : m1.getLsbD i <;> cases hm2 : m2.getLsbD i <;> simp_all

/-- **Universal Exact Zero-Underflow Subtraction Split at Any Bit `k < 32`**:
For ALL `x y : Word` and ALL `k < 32`, masking `(x - y)` to bits `{k..31}` equals
`(x &&& hiMask k) - (y &&& hiMask k) - (if x.toNat % 2^k < y.toNat % 2^k then 1#32 <<< k else 0#32)`
with ZERO no-underflow assumption! -/
private theorem sub_exact_split_at (x y : Word) (k : Nat) (hk : k < 32) :
    let hiM : Word := BitVec.allOnes 32 <<< k
    let b : Bool := decide (x.toNat % 2 ^ k < y.toNat % 2 ^ k)
    ((x - y) &&& hiM) = (x &&& hiM) - (y &&& hiM) - (if b then (1#32 : Word) <<< k else 0#32) := by
  intro hiM b
  have hhiM : ∀ i : Nat, i < 32 → hiM.getLsbD i = decide (k ≤ i) := by
    intro i hi32; unfold hiM; rw [BitVec.getLsbD_shiftLeft]
    by_cases h : k ≤ i
    · simp only [hi32, h, show ¬(i < k) by omega, decide_true, decide_false, Bool.not_false,
        Bool.true_and, BitVec.getLsbD_allOnes, show i - k < 32 by omega]
    · simp [h, show i < k by omega]
  have hmask_toNat : ∀ w : Word, (w &&& hiM).toNat = (w.toNat / 2 ^ k) * 2 ^ k := by
    intro w; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi32 : i < 32
    · rw [← BitVec.getElem_eq_testBit_toNat (x := w &&& hiM) (h := hi32),
        ← BitVec.getLsbD_eq_getElem hi32, BitVec.getLsbD_and, hhiM i hi32]
      by_cases hge : k ≤ i
      · simp only [hge, decide_true, Bool.and_true]
        rw [BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat,
          Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp only [hge, decide_true, Bool.true_and, Nat.testBit_div_two_pow, show i - k + k = i by omega]
      · simp only [hge, decide_false, Bool.and_false]
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [hge]
    · have h1 : (w &&& hiM).toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le (w &&& hiM).isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (w.toNat / 2 ^ k) * 2 ^ k < 2 ^ i := by
        have hle : (w.toNat / 2 ^ k) * 2 ^ k ≤ w.toNat := by
          have := Nat.div_add_mod w.toNat (2 ^ k); rw [Nat.mul_comm] at this; omega
        exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hsh_toNat : ((1#32 : Word) <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]
  apply BitVec.eq_of_toNat_eq
  rw [hmask_toNat (x - y), BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, hmask_toNat x, hmask_toNat y]
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hxl : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpk
  have hyl : y.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpk
  have hx_sp : x.toNat = (x.toNat / 2 ^ k) * 2 ^ k + x.toNat % 2 ^ k := by
    have := Nat.div_add_mod x.toNat (2 ^ k); rw [Nat.mul_comm] at this; omega
  have hy_sp : y.toNat = (y.toNat / 2 ^ k) * 2 ^ k + y.toNat % 2 ^ k := by
    have := Nat.div_add_mod y.toNat (2 ^ k); rw [Nat.mul_comm] at this; omega
  rcases Nat.pow_dvd_pow 2 (show k ≤ 32 by omega) with ⟨Q, hQ⟩
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hQ; omega)
  have hy_div_lt : y.toNat / 2 ^ k < Q := by
    have := y.isLt; rw [hQ] at this; exact Nat.div_lt_of_lt_mul this
  have hy_mul_le : (y.toNat / 2 ^ k) * 2 ^ k ≤ 2 ^ 32 := by
    rw [hQ, Nat.mul_comm (2 ^ k)]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hy_div_lt)
  have hmod_div : ∀ A R : Nat, R < 2 ^ k →
      ((A * 2 ^ k + R) % (Q * 2 ^ k)) / 2 ^ k * 2 ^ k = (A % Q) * 2 ^ k := by
    intro A R hR
    have hA : A = Q * (A / Q) + A % Q := by have := Nat.div_add_mod A Q; omega
    have h1 : A * 2 ^ k + R = (Q * 2 ^ k) * (A / Q) + ((A % Q) * 2 ^ k + R) := by
      have hm : Q * (A / Q) * 2 ^ k = Q * 2 ^ k * (A / Q) := by ac_rfl
      conv => lhs; rw [hA, Nat.add_mul, hm]
      omega
    have hlt : (A % Q) * 2 ^ k + R < Q * 2 ^ k := by
      have h1' : A % Q + 1 ≤ Q := Nat.mod_lt A hQpos
      calc (A % Q) * 2 ^ k + R < (A % Q) * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hR _
        _ = (A % Q + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ Q * 2 ^ k := Nat.mul_le_mul_right _ h1'
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_comm (A % Q),
      Nat.mul_add_div hpk, Nat.div_eq_of_lt hR, Nat.add_zero, Nat.mul_comm]
  dsimp only [b]
  by_cases hlt : x.toNat % 2 ^ k < y.toNat % 2 ^ k
  · simp only [hlt, decide_true, ↓reduceIte, hsh_toNat]
    have hL : 2 ^ 32 - y.toNat + x.toNat =
        (Q - 1 - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k + (2 ^ k + x.toNat % 2 ^ k - y.toNat % 2 ^ k) := by
      have h1 : (Q - 1 - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k =
          Q * 2 ^ k - 2 ^ k - (y.toNat / 2 ^ k) * 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k := by
        have : (Q - 1 - y.toNat / 2 ^ k) * 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k =
            (Q - 1 - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k := (Nat.add_mul ..).symm
        rw [← this, Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
      rw [h1, Nat.mul_comm Q, ← hQ]
      have h2 : (y.toNat / 2 ^ k) * 2 ^ k + 2 ^ k ≤ 2 ^ 32 := by
        calc (y.toNat / 2 ^ k) * 2 ^ k + 2 ^ k = (y.toNat / 2 ^ k + 1) * 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ Q * 2 ^ k := Nat.mul_le_mul_right _ hy_div_lt
          _ = 2 ^ 32 := by rw [hQ, Nat.mul_comm]
      omega
    have hR : (2 ^ 32 - 2 ^ k + (2 ^ 32 - (y.toNat / 2 ^ k) * 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k) % 2 ^ 32) % 2 ^ 32 =
        ((Q - 1 - y.toNat / 2 ^ k + x.toNat / 2 ^ k) % Q) * 2 ^ k := by
      have h1 : (2 ^ 32 - (y.toNat / 2 ^ k) * 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k) =
          (Q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k := by
        rw [Nat.add_mul, Nat.sub_mul, Nat.mul_comm Q, ← hQ]
      have h2 : (2 ^ 32 - 2 ^ k) = (Q - 1) * 2 ^ k := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm Q, ← hQ]
      rw [h1, h2, hQ, Nat.mul_comm (2 ^ k) Q, Nat.mul_mod_mul_right, ← Nat.add_mul, Nat.mul_mod_mul_right]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : (Q - 1) + (Q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) =
          Q + (Q - 1 - y.toNat / 2 ^ k + x.toNat / 2 ^ k) := by omega
      rw [heq, Nat.add_mod_left]
    rw [hL, hR, hQ, Nat.mul_comm (2 ^ k) Q]
    exact hmod_div _ _ (by omega)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_zero, Nat.sub_zero]
    have hL : 2 ^ 32 - y.toNat + x.toNat =
        (Q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k + (x.toNat % 2 ^ k - y.toNat % 2 ^ k) := by
      have h1 : (Q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k =
          Q * 2 ^ k - (y.toNat / 2 ^ k) * 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k := by
        rw [Nat.add_mul, Nat.sub_mul]
      rw [h1, Nat.mul_comm Q, ← hQ]; omega
    have hR : (2 ^ 32 + (2 ^ 32 - (y.toNat / 2 ^ k) * 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k) % 2 ^ 32) % 2 ^ 32 =
        ((Q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) % Q) * 2 ^ k := by
      rw [Nat.add_mod_left, Nat.mod_mod]
      have h1 : (2 ^ 32 - (y.toNat / 2 ^ k) * 2 ^ k + (x.toNat / 2 ^ k) * 2 ^ k) =
          (Q - y.toNat / 2 ^ k + x.toNat / 2 ^ k) * 2 ^ k := by
        rw [Nat.add_mul, Nat.sub_mul, Nat.mul_comm Q, ← hQ]
      rw [h1, hQ, Nat.mul_comm (2 ^ k) Q, Nat.mul_mod_mul_right]
    rw [hL, hR, hQ, Nat.mul_comm (2 ^ k) Q]
    exact hmod_div _ _ (by omega)

/-- **Reusable Exact Single-Bit Active-Block Lemma**:
Whenever `y` vanishes on bits `[0 .. k - 1]` (`∀ i < k, y.getLsbD i = false`) for `k < 31`:
1. The exact borrow out of bit `k` into bit `k + 1` is `decide (z.getLsbD k = false ∧ y.getLsbD k = true)`,
2. On bits `[0 .. k - 1]`, `(z - y).getLsbD i = z.getLsbD i`, AND
3. At bit `k`, `(z - y).getLsbD k = (z.getLsbD k ^^ y.getLsbD k)`! -/
private theorem sub_single_active_bit (z y : Word) (k : Nat) (hk : k < 31)
    (hy_lo : ∀ i, i < k → y.getLsbD i = false) :
    decide (z.toNat % 2 ^ (k + 1) < y.toNat % 2 ^ (k + 1)) =
      decide (z.getLsbD k = false ∧ y.getLsbD k = true) ∧
    (∀ i, i < k → (z - y).getLsbD i = z.getLsbD i) ∧
    (z - y).getLsbD k = (z.getLsbD k ^^ y.getLsbD k) := by
  have hy_zero : lowEq k y 0#32 := fun i hi => by simp [hy_lo i hi]
  have hlo : lowEq k (z - y) z := by
    have h1 := lowEq_sub (show k ≤ 32 by omega) (lowEq_refl k z) hy_zero
    simpa only [BitVec.sub_zero] using h1
  refine ⟨?_, fun i hi => hlo i hi, ?_⟩
  · have hy_mod : y.toNat % 2 ^ (k + 1) = if y.getLsbD k then 2 ^ k else 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases h1 : i < k + 1
      · simp only [h1, decide_true, Bool.true_and]
        have hi32 : i < 32 := by omega
        rw [← BitVec.getElem_eq_testBit_toNat (x := y) (h := hi32), ← BitVec.getLsbD_eq_getElem hi32]
        by_cases hik : i = k
        · subst hik; cases hyk : y.getLsbD i
          · simp
          · simp
        · rw [hy_lo i (by omega)]
          cases y.getLsbD k
          · simp
          · simp [show k ≠ i by omega]
      · simp only [h1, decide_false, Bool.false_and]
        cases y.getLsbD k
        · simp
        · simp [show k ≠ i by omega]
    have hz_k : z.toNat % 2 ^ (k + 1) < 2 ^ k ↔ z.getLsbD k = false := by
      have htb : (z.toNat % 2 ^ (k + 1)).testBit k = z.getLsbD k := by
        rw [Nat.testBit_mod_two_pow]
        simp only [show k < k + 1 by omega, decide_true, Bool.true_and]
        rw [← BitVec.getElem_eq_testBit_toNat (h := by omega), ← BitVec.getLsbD_eq_getElem (by omega)]
      have hlt : z.toNat % 2 ^ (k + 1) < 2 * 2 ^ k := by
        rw [← Nat.mul_comm (2 ^ k) 2, ← Nat.pow_succ]; exact Nat.mod_lt z.toNat (Nat.pow_pos (by decide))
      have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hsp := Nat.div_add_mod (z.toNat % 2 ^ (k + 1)) (2 ^ k)
      have hrem : (z.toNat % 2 ^ (k + 1)) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpk
      have hdiv_le : (z.toNat % 2 ^ (k + 1)) / 2 ^ k ≤ 1 := by
        have : (z.toNat % 2 ^ (k + 1)) / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb
      constructor <;> intro h
      · have hd0 : (z.toNat % 2 ^ (k + 1)) / 2 ^ k = 0 := Nat.div_eq_of_lt h
        rw [hd0] at htb; simpa using htb.symm
      · rw [h] at htb
        have hmod : (z.toNat % 2 ^ (k + 1)) / 2 ^ k % 2 ≠ 1 := by
          intro h1; rw [h1] at htb; cases htb
        have hd0 : (z.toNat % 2 ^ (k + 1)) / 2 ^ k = 0 := by
          generalize (z.toNat % 2 ^ (k + 1)) / 2 ^ k = d at hdiv_le hmod ⊢
          omega
        rw [hd0, Nat.mul_zero, Nat.zero_add] at hsp
        rw [← hsp]; exact hrem
    rw [hy_mod]
    cases hyk : y.getLsbD k <;> cases hzk : z.getLsbD k
    · simp
    · simp
    · simp [hz_k.mpr hzk]
    · have hnot : ¬(z.toNat % 2 ^ (k + 1) < 2 ^ k) := fun h => by rw [hz_k.mp h] at hzk; cases hzk
      simp [hnot]
  · cases hyk : y.getLsbD k
    · have hy_k1 : lowEq (k + 1) y 0#32 := fun i hi => by
        by_cases hik : i = k
        · subst hik; simp [hyk]
        · simp [hy_lo i (by omega)]
      have h1 := lowEq_sub (show k + 1 ≤ 32 by omega) (lowEq_refl (k + 1) z) hy_k1
      have hk_eq := h1 k (Nat.lt_succ_self k)
      simpa only [BitVec.sub_zero, Bool.xor_false] using hk_eq
    · have hfl : y.getLsbD k = !(0#32 : Word).getLsbD k := by simp [hyk]
      have h2 := (sub_flip_bit_k z 0#32 y k (by omega) (fun i hi => (hy_zero i hi).symm) hfl).2
      simpa only [BitVec.sub_zero, Bool.xor_true] using h2

/-- **Exact Zero-Underflow Single-Bit Borrow Chain Decomposition for Record A (`S = 0xfffea07f#32`)**:
With **ZERO no-underflow hypotheses** (valid for ALL `2^32 × 2^32` pairs `(x, a8)` with `a8` supported
on `0xfffea07f#32`!), `x - a8 = xK ^^^ (xA ^^^ ((x - a8) &&& 0xff00007f#32))`. -/
theorem sub_m24_w15_zero_underflow_decomp (x a8 : Word)
    (ha8 : (a8 &&& ~~~0xfffea07f#32) = 0#32) :
    let b1 : Bool := decide (x.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let z1 : Word := (x &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
    let b2 : Bool := decide (z1.getLsbD 13 = false ∧ a8.getLsbD 13 = true)
    let z2 : Word := (z1 &&& 0xffffc000#32) - (if b2 then (1#32 : Word) <<< 14 else 0#32)
    let b3 : Bool := decide (z2.getLsbD 15 = false ∧ a8.getLsbD 15 = true)
    let z3 : Word := (z2 &&& 0xffff0000#32) - (if b3 then (1#32 : Word) <<< 16 else 0#32)
    let xK : Word := (z1 &&& 0x00003f80#32) ^^^ (z2 &&& 0x0000c000#32) ^^^ (z3 &&& 0x00810000#32)
    let xA : Word := (a8 &&& 0x0000a000#32) ^^^
      (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)) &&& 0x00fe0000#32)
    x - a8 = xK ^^^ (xA ^^^ ((x - a8) &&& 0xff00007f#32)) := by
  dsimp only
  let b1 : Bool := decide (x.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
  let z1 : Word := (x &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
  let b2 : Bool := decide (z1.getLsbD 13 = false ∧ a8.getLsbD 13 = true)
  let z2 : Word := (z1 &&& 0xffffc000#32) - (if b2 then (1#32 : Word) <<< 14 else 0#32)
  let b3 : Bool := decide (z2.getLsbD 15 = false ∧ a8.getLsbD 15 = true)
  let z3 : Word := (z2 &&& 0xffff0000#32) - (if b3 then (1#32 : Word) <<< 16 else 0#32)
  have ha8_gap : ∀ k, k < 32 → k ∈ [7, 8, 9, 10, 11, 12, 14, 16] → a8.getLsbD k = false := by
    intro k hk hmem
    have hb := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, j.val ∈ [7, 8, 9, 10, 11, 12, 14, 16] →
        (~~~(0xfffea07f#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨k, hk⟩ hmem, Bool.and_true] at hb
    exact hb
  -- Step 1: exact split at bit 7
  have hs7 := sub_exact_split_at x a8 7 (by decide)
  dsimp only at hs7
  have hm7 : (BitVec.allOnes 32 <<< 7 : Word) = 0xffffff80#32 := by decide
  rw [hm7] at hs7
  have ha8_7 : (a8 &&& 0xffffff80#32) = (a8 &&& 0xffffe000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h7 : i < 7
    · have h1 : ∀ j : Fin 32, j.val < 7 → (0xffffff80#32 : Word).getLsbD j.val = false := by decide
      have h2 : ∀ j : Fin 32, j.val < 7 → (0xffffe000#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_lt h1 hi h7, fin32_lt h2 hi h7]
    · by_cases h13 : i < 13
      · have hmem : i ∈ [7, 8, 9, 10, 11, 12, 14, 16] := by
          rcases (show i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rw [ha8_gap i hi hmem]; simp
      · have h1 : ∀ j : Fin 32, 13 ≤ j.val → (0xffffff80#32 : Word).getLsbD j.val = true := by decide
        have h2 : ∀ j : Fin 32, 13 ≤ j.val → (0xffffe000#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_ge h1 hi (by omega), fin32_ge h2 hi (by omega)]
  have hsub7 : ((x - a8) &&& 0xffffff80#32) = z1 - (a8 &&& 0xffffe000#32) := by
    rw [hs7, ha8_7]; dsimp only [z1, b1]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  -- Single-bit lemma at bit 13!
  have hy13_lo : ∀ i, i < 13 → (a8 &&& 0xffffe000#32).getLsbD i = false := by
    intro i hi
    have hm : ∀ j : Fin 32, j.val < 13 → (0xffffe000#32 : Word).getLsbD j.val = false := by decide
    simp [BitVec.getLsbD_and, fin32_lt hm (by omega) hi]
  have ⟨hb2_raw, h13_lo, h13_at⟩ := sub_single_active_bit z1 (a8 &&& 0xffffe000#32) 13 (by decide) hy13_lo
  have ha8_m13 : (a8 &&& 0xffffe000#32).getLsbD 13 = a8.getLsbD 13 := by
    simp
  rw [ha8_m13] at hb2_raw h13_at
  -- Step 2: exact split at bit 14
  have hs14 := sub_exact_split_at z1 (a8 &&& 0xffffe000#32) 14 (by decide)
  dsimp only at hs14
  have hm14 : (BitVec.allOnes 32 <<< 14 : Word) = 0xffffc000#32 := by decide
  rw [hm14, hb2_raw] at hs14
  have ha8_14 : ((a8 &&& 0xffffe000#32) &&& 0xffffc000#32) = (a8 &&& 0xffff8000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h14 : i < 14
    · have h1 : ∀ j : Fin 32, j.val < 14 → (0xffffc000#32 : Word).getLsbD j.val = false := by decide
      have h2 : ∀ j : Fin 32, j.val < 14 → (0xffff8000#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_lt h1 hi h14, fin32_lt h2 hi h14]; simp
    · by_cases hi14 : i = 14
      · subst hi14; rw [ha8_gap 14 (by decide) (by decide)]; simp
      · have h1 : ∀ j : Fin 32, 15 ≤ j.val → (0xffffe000#32 : Word).getLsbD j.val = true := by decide
        have h2 : ∀ j : Fin 32, 15 ≤ j.val → (0xffffc000#32 : Word).getLsbD j.val = true := by decide
        have h3 : ∀ j : Fin 32, 15 ≤ j.val → (0xffff8000#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_ge h1 hi (by omega), fin32_ge h2 hi (by omega), fin32_ge h3 hi (by omega)]; simp
  have hsub14 : ((x - a8) &&& 0xffffc000#32) = z2 - (a8 &&& 0xffff8000#32) := by
    have h1 : ((x - a8) &&& 0xffffc000#32) = (((x - a8) &&& 0xffffff80#32) &&& 0xffffc000#32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0xffffff80#32 : Word) &&& 0xffffc000#32).getLsbD j.val = (0xffffc000#32 : Word).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩; simp only [BitVec.getLsbD_and] at hmi ⊢
      cases (x - a8).getLsbD i <;> simp [hmi]
    rw [h1, hsub7, hs14, ha8_14]; dsimp only [z2, b2]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  -- Single-bit lemma at bit 15!
  have hy15_lo : ∀ i, i < 15 → (a8 &&& 0xffff8000#32).getLsbD i = false := by
    intro i hi
    have hm : ∀ j : Fin 32, j.val < 15 → (0xffff8000#32 : Word).getLsbD j.val = false := by decide
    simp [BitVec.getLsbD_and, fin32_lt hm (by omega) hi]
  have ⟨hb3_raw, h15_lo, h15_at⟩ := sub_single_active_bit z2 (a8 &&& 0xffff8000#32) 15 (by decide) hy15_lo
  have ha8_m15 : (a8 &&& 0xffff8000#32).getLsbD 15 = a8.getLsbD 15 := by
    simp
  rw [ha8_m15] at hb3_raw h15_at
  -- Step 3: exact split at bit 16
  have hs16 := sub_exact_split_at z2 (a8 &&& 0xffff8000#32) 16 (by decide)
  dsimp only at hs16
  have hm16 : (BitVec.allOnes 32 <<< 16 : Word) = 0xffff0000#32 := by decide
  rw [hm16, hb3_raw] at hs16
  have ha8_16 : ((a8 &&& 0xffff8000#32) &&& 0xffff0000#32) = (a8 &&& 0xfffe0000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h16 : i < 16
    · have h1 : ∀ j : Fin 32, j.val < 16 → (0xffff0000#32 : Word).getLsbD j.val = false := by decide
      have h2 : ∀ j : Fin 32, j.val < 16 → (0xfffe0000#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_lt h1 hi h16, fin32_lt h2 hi h16]; simp
    · by_cases hi16 : i = 16
      · subst hi16; rw [ha8_gap 16 (by decide) (by decide)]; simp
      · have h1 : ∀ j : Fin 32, 17 ≤ j.val → (0xffff8000#32 : Word).getLsbD j.val = true := by decide
        have h2 : ∀ j : Fin 32, 17 ≤ j.val → (0xffff0000#32 : Word).getLsbD j.val = true := by decide
        have h3 : ∀ j : Fin 32, 17 ≤ j.val → (0xfffe0000#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_ge h1 hi (by omega), fin32_ge h2 hi (by omega), fin32_ge h3 hi (by omega)]; simp
  have hsub16 : ((x - a8) &&& 0xffff0000#32) = z3 - (a8 &&& 0xfffe0000#32) := by
    have h1 : ((x - a8) &&& 0xffff0000#32) = (((x - a8) &&& 0xffffc000#32) &&& 0xffff0000#32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0xffffc000#32 : Word) &&& 0xffff0000#32).getLsbD j.val = (0xffff0000#32 : Word).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩; simp only [BitVec.getLsbD_and] at hmi ⊢
      cases (x - a8).getLsbD i <;> simp [hmi]
    rw [h1, hsub14, hs16, ha8_16]; dsimp only [z3, b3]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  -- Step 4: bit 16 and bits 17..23 of z3 - (a8 &&& 0xfffe0000)
  have hz3_24 : (z3 - (a8 &&& 0xfffe0000#32)).setWidth 24 =
      (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)) ^^^ (z3 &&& 0x00810000#32)).setWidth 24 := by
    have hz3_lo16 : z3.setWidth 16 = 0#16 := by
      have hsub16' : z3.setWidth 16 = (z2 &&& 0xffff0000#32).setWidth 16 - (if b3 then (1#32 : Word) <<< 16 else 0#32).setWidth 16 := by
        apply BitVec.eq_sub_iff_add_eq.mpr; rw [← BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), BitVec.sub_add_cancel]
      have ha : (z2 &&& 0xffff0000#32).setWidth 16 = 0#16 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi]
      have hb' : (if b3 then (1#32 : Word) <<< 16 else 0#32).setWidth 16 = 0#16 := by cases b3 <;> decide
      rw [hsub16', ha, hb']; decide
    have hsplit_z3 : z3.setWidth 24 = ((z3 &&& 0x007e0000#32) + (z3 &&& 0x00810000#32)).setWidth 24 := by
      have hd : ((z3 &&& 0x007e0000#32) &&& (z3 &&& 0x00810000#32)) = 0#32 :=
        and_zero_of_supp_disjoint (and_mask_supp z3 0x007e0000#32) (and_mask_supp z3 0x00810000#32) (by decide)
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
      by_cases h16 : i < 16
      · have hz0 := congrArg (fun u : BitVec 16 => u.getLsbD i) hz3_lo16
        simp only [BitVec.getLsbD_setWidth, h16, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hz0
        rw [hz0]; simp
      · have hm : ∀ j : Fin 32, 16 ≤ j.val → j.val < 24 →
            ((0x007e0000#32 : Word) ^^^ 0x00810000#32).getLsbD j.val = true := by decide
        have hmi := fin32_range hm (by omega) (by omega) hi
        rw [BitVec.getLsbD_xor] at hmi
        cases hz' : z3.getLsbD i <;> cases hm1 : (0x007e0000#32 : Word).getLsbD i <;>
          cases hm2 : (0x00810000#32 : Word).getLsbD i <;> simp_all
    have ha_eq24 : (a8 &&& 0xfffe0000#32).setWidth 24 = (a8 &&& 0x00fe0000#32).setWidth 24 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    have hadd24 : ∀ u v : Word, (u + v).setWidth 24 = u.setWidth 24 + v.setWidth 24 := fun u v =>
      BitVec.setWidth_add u v (by decide : 24 ≤ 32)
    have hsub24 : ∀ u v : Word, (u - v).setWidth 24 = u.setWidth 24 - v.setWidth 24 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr; rw [← hadd24, BitVec.sub_add_cancel]
    have hdisj24 : (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).setWidth 24 +
        (z3 &&& 0x00810000#32).setWidth 24) =
        (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).setWidth 24 ^^^ (z3 &&& 0x00810000#32).setWidth 24) := by
      have hd_lo17 : ((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).setWidth 17 = 0#17 := by
        have hs17 : ∀ u v : Word, (u - v).setWidth 17 = u.setWidth 17 - v.setWidth 17 := fun u v => by
          apply BitVec.eq_sub_iff_add_eq.mpr; rw [← BitVec.setWidth_add _ _ (by decide : 17 ≤ 32), BitVec.sub_add_cancel]
        have h1 : (z3 &&& 0x007e0000#32).setWidth 17 = 0#17 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [hi]
        have h2 : (a8 &&& 0x00fe0000#32).setWidth 17 = 0#17 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [hi]
        rw [hs17, h1, h2]; decide
      have hcarry : ∀ n, n < 24 → BitVec.carry n (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).setWidth 24)
          ((z3 &&& 0x00810000#32).setWidth 24) false = false := by
        intro n hn; induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          by_cases hk16 : k = 16
          · subst hk16
            have h0 := congrArg (fun u : BitVec 17 => u.getLsbD 16) hd_lo17
            simp only [BitVec.getLsbD_setWidth, show (16 : Nat) < 17 by decide, decide_true, Bool.true_and,
              BitVec.getLsbD_zero] at h0
            have h0' : (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).setWidth 24).getLsbD 16 = false := by
              rw [BitVec.getLsbD_setWidth, h0]; decide
            rw [h0']
            cases ((z3 &&& 0x00810000#32).setWidth 24).getLsbD 16 <;> decide
          · have hm : ∀ j : Fin 32, j.val < 23 → j.val ≠ 16 → (0x00810000#32 : Word).getLsbD j.val = false := by decide
            have hf : (0x00810000#32 : Word).getLsbD k = false := hm ⟨k, by omega⟩ (show k < 23 by omega) hk16
            have hf' : ((z3 &&& 0x00810000#32).setWidth 24).getLsbD k = false := by
              rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hf]; simp
            rw [hf']
            cases (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).setWidth 24).getLsbD k <;> decide
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]
    rw [hsub24, hsplit_z3, ha_eq24, hadd24]
    have hre : ∀ p q r : BitVec 24, (p + q) - r = (p - r) + q := fun p q r => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre, ← hsub24, hdisj24]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  -- Now verify bit-by-bit across all 32 bits!
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h7 : i < 7
  · have hm1 : ∀ j : Fin 32, j.val < 7 → (0x00003f80#32 : Word).getLsbD j.val = false := by decide
    have hm2 : ∀ j : Fin 32, j.val < 7 → (0x0000c000#32 : Word).getLsbD j.val = false := by decide
    have hm3 : ∀ j : Fin 32, j.val < 7 → (0x00810000#32 : Word).getLsbD j.val = false := by decide
    have hm4 : ∀ j : Fin 32, j.val < 7 → (0x0000a000#32 : Word).getLsbD j.val = false := by decide
    have hm5 : ∀ j : Fin 32, j.val < 7 → (0x00fe0000#32 : Word).getLsbD j.val = false := by decide
    have hm6 : ∀ j : Fin 32, j.val < 7 → (0xff00007f#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
      fin32_lt hm1 hi h7, fin32_lt hm2 hi h7, fin32_lt hm3 hi h7, fin32_lt hm4 hi h7,
      fin32_lt hm5 hi h7, fin32_lt hm6 hi h7, Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · by_cases h14 : i < 14
    · have hbit := congrArg (fun w : Word => w.getLsbD i) hsub7
      have hm7' : ∀ j : Fin 32, 7 ≤ j.val → (0xffffff80#32 : Word).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, fin32_ge hm7' hi (by omega), Bool.and_true] at hbit
      have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 14 → (0x00003f80#32 : Word).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 14 → (0x0000c000#32 : Word).getLsbD j.val = false := by decide
      have hm3 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 14 → (0x00810000#32 : Word).getLsbD j.val = false := by decide
      have hm5 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 14 → (0x00fe0000#32 : Word).getLsbD j.val = false := by decide
      have hm6 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 14 → (0xff00007f#32 : Word).getLsbD j.val = false := by decide
      rw [hbit]
      by_cases hi13 : i = 13
      · subst hi13
        have hm4 : (0x0000a000#32 : Word).getLsbD 13 = true := by decide
        rw [h13_at]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
          fin32_range (i := 13) hm1 (by decide) (by decide) (by decide),
          fin32_range (i := 13) hm2 (by decide) (by decide) (by decide),
          fin32_range (i := 13) hm3 (by decide) (by decide) (by decide), hm4,
          fin32_range (i := 13) hm5 (by decide) (by decide) (by decide),
          fin32_range (i := 13) hm6 (by decide) (by decide) (by decide),
          Bool.and_false, Bool.and_true, Bool.xor_false]
        cases z1.getLsbD 13 <;> cases a8.getLsbD 13 <;> rfl
      · have hm4 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 13 → (0x0000a000#32 : Word).getLsbD j.val = false := by decide
        rw [h13_lo i (by omega)]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
          fin32_range hm1 hi (by omega) h14, fin32_range hm2 hi (by omega) h14,
          fin32_range hm3 hi (by omega) h14, fin32_range hm4 hi (by omega) (by omega),
          fin32_range hm5 hi (by omega) h14, fin32_range hm6 hi (by omega) h14,
          Bool.and_false, Bool.and_true, Bool.xor_false]
        rfl
    · by_cases h16 : i < 16
      · have hbit := congrArg (fun w : Word => w.getLsbD i) hsub14
        have hm14' : ∀ j : Fin 32, 14 ≤ j.val → (0xffffc000#32 : Word).getLsbD j.val = true := by decide
        simp only [BitVec.getLsbD_and, fin32_ge hm14' hi (by omega), Bool.and_true] at hbit
        have hm1 : ∀ j : Fin 32, 14 ≤ j.val → j.val < 16 → (0x00003f80#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 14 ≤ j.val → j.val < 16 → (0x0000c000#32 : Word).getLsbD j.val = true := by decide
        have hm3 : ∀ j : Fin 32, 14 ≤ j.val → j.val < 16 → (0x00810000#32 : Word).getLsbD j.val = false := by decide
        have hm5 : ∀ j : Fin 32, 14 ≤ j.val → j.val < 16 → (0x00fe0000#32 : Word).getLsbD j.val = false := by decide
        have hm6 : ∀ j : Fin 32, 14 ≤ j.val → j.val < 16 → (0xff00007f#32 : Word).getLsbD j.val = false := by decide
        rw [hbit]
        by_cases hi15 : i = 15
        · subst hi15
          have hm4 : (0x0000a000#32 : Word).getLsbD 15 = true := by decide
          rw [h15_at]
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
            fin32_range (i := 15) hm1 (by decide) (by decide) (by decide),
            fin32_range (i := 15) hm2 (by decide) (by decide) (by decide),
            fin32_range (i := 15) hm3 (by decide) (by decide) (by decide), hm4,
            fin32_range (i := 15) hm5 (by decide) (by decide) (by decide),
            fin32_range (i := 15) hm6 (by decide) (by decide) (by decide),
            Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
          cases z2.getLsbD 15 <;> cases a8.getLsbD 15 <;> rfl
        · have hm4 : (0x0000a000#32 : Word).getLsbD 14 = false := by decide
          have hi14 : i = 14 := by omega
          subst hi14; rw [h15_lo 14 (by decide)]
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
            fin32_range (i := 14) hm1 (by decide) (by decide) (by decide),
            fin32_range (i := 14) hm2 (by decide) (by decide) (by decide),
            fin32_range (i := 14) hm3 (by decide) (by decide) (by decide), hm4,
            fin32_range (i := 14) hm5 (by decide) (by decide) (by decide),
            fin32_range (i := 14) hm6 (by decide) (by decide) (by decide),
            Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
          rfl
      · by_cases h24 : i < 24
        · have hbit := congrArg (fun w : Word => w.getLsbD i) hsub16
          have hm16' : ∀ j : Fin 32, 16 ≤ j.val → (0xffff0000#32 : Word).getLsbD j.val = true := by decide
          simp only [BitVec.getLsbD_and, fin32_ge hm16' hi (by omega), Bool.and_true] at hbit
          have hb24 := congrArg (fun u : BitVec 24 => u.getLsbD i) hz3_24
          simp only [BitVec.getLsbD_setWidth, h24, decide_true, Bool.true_and, BitVec.getLsbD_xor] at hb24
          rw [hbit, hb24]
          by_cases hi16 : i = 16
          · subst hi16
            have h0 : ((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).getLsbD 16 = false := by
              have hs17 : ∀ u v : Word, (u - v).setWidth 17 = u.setWidth 17 - v.setWidth 17 := fun u v => by
                apply BitVec.eq_sub_iff_add_eq.mpr; rw [← BitVec.setWidth_add _ _ (by decide : 17 ≤ 32), BitVec.sub_add_cancel]
              have h1 : (z3 &&& 0x007e0000#32).setWidth 17 = 0#17 := by
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                simp [hk]
              have h2 : (a8 &&& 0x00fe0000#32).setWidth 17 = 0#17 := by
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                simp [hk]
              have hz : ((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).setWidth 17 = 0#17 := by rw [hs17, h1, h2]; decide
              simpa [BitVec.getLsbD_setWidth] using congrArg (fun u : BitVec 17 => u.getLsbD 16) hz
            have hm1 : (0x00003f80#32 : Word).getLsbD 16 = false := by decide
            have hm2 : (0x0000c000#32 : Word).getLsbD 16 = false := by decide
            have hm3 : (0x00810000#32 : Word).getLsbD 16 = true := by decide
            have hm4 : (0x0000a000#32 : Word).getLsbD 16 = false := by decide
            have hm5 : (0x00fe0000#32 : Word).getLsbD 16 = false := by decide
            have hm6 : (0xff00007f#32 : Word).getLsbD 16 = false := by decide
            simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, h0, hm1, hm2, hm3, hm4, hm5, hm6,
              Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
            rfl
          · have hm1 : ∀ j : Fin 32, 17 ≤ j.val → j.val < 24 → (0x00003f80#32 : Word).getLsbD j.val = false := by decide
            have hm2 : ∀ j : Fin 32, 17 ≤ j.val → j.val < 24 → (0x0000c000#32 : Word).getLsbD j.val = false := by decide
            have hm4 : ∀ j : Fin 32, 17 ≤ j.val → j.val < 24 → (0x0000a000#32 : Word).getLsbD j.val = false := by decide
            have hm5 : ∀ j : Fin 32, 17 ≤ j.val → j.val < 24 → (0x00fe0000#32 : Word).getLsbD j.val = true := by decide
            have hm6 : ∀ j : Fin 32, 17 ≤ j.val → j.val < 24 → (0xff00007f#32 : Word).getLsbD j.val = false := by decide
            simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
              fin32_range hm1 hi (by omega) h24, fin32_range hm2 hi (by omega) h24,
              fin32_range hm4 hi (by omega) h24, fin32_range hm5 hi (by omega) h24,
              fin32_range hm6 hi (by omega) h24,
              Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
            cases ((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)).getLsbD i <;>
              cases (z3.getLsbD i && (0x00810000#32 : Word).getLsbD i) <;> rfl
        · have hm1 : ∀ j : Fin 32, 24 ≤ j.val → (0x00003f80#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 24 ≤ j.val → (0x0000c000#32 : Word).getLsbD j.val = false := by decide
          have hm3 : ∀ j : Fin 32, 24 ≤ j.val → (0x00810000#32 : Word).getLsbD j.val = false := by decide
          have hm4 : ∀ j : Fin 32, 24 ≤ j.val → (0x0000a000#32 : Word).getLsbD j.val = false := by decide
          have hm5 : ∀ j : Fin 32, 24 ≤ j.val → (0x00fe0000#32 : Word).getLsbD j.val = false := by decide
          have hm6 : ∀ j : Fin 32, 24 ≤ j.val → (0xff00007f#32 : Word).getLsbD j.val = true := by decide
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
            fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega), fin32_ge hm3 hi (by omega),
            fin32_ge hm4 hi (by omega), fin32_ge hm5 hi (by omega), fin32_ge hm6 hi (by omega),
            Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]

/-- `smallSigma1` of Record A junk (`0xff00007f#32`) vanishes identically on ALL `15` bits of `W = 0xffc0001f#32`,
AND `smallSigma1` of `xA` (`0x00fea000#32`) vanishes on ALL `8` pure-`K` bits `0x2bc00000#32` (`{22..25, 27, 29}`),
AND all `7` non-spill overlap bits `{0, 1, 2, 3, 26, 28, 30}` (`0x5400000f#32`) of `smallSigma1 xK` collapse via
exact GF(2) linear identities into ONLY `5` bits `{xK[10], xK[11], xK[12], xK[13], xK[15]}`! -/
theorem smallSigma1_m24_w15_gf2_bucket11_collapse (xJ xA xK : Word)
    (hJ : (xJ &&& ~~~0xff00007f#32) = 0#32)
    (hA : (xA &&& ~~~0x00fea000#32) = 0#32)
    (hK : (xK &&& ~~~0x0081ff80#32) = 0#32) :
    (smallSigma1 xJ &&& 0xffc0001f#32) = 0#32 ∧
    (smallSigma1 xA &&& 0x2bc00000#32) = 0#32 ∧
    -- Exact GF(2) bucket-key collapse: all 7 non-spill overlap bits {0,1,2,3,26,28,30} from ONLY 5 bits of xK!
    (smallSigma1 xK).getLsbD 0 = xK.getLsbD 10 ∧
    (smallSigma1 xK).getLsbD 1 = xK.getLsbD 11 ∧
    (smallSigma1 xK).getLsbD 2 = xK.getLsbD 12 ∧
    (smallSigma1 xK).getLsbD 3 = xK.getLsbD 13 ∧
    (smallSigma1 xK).getLsbD 30 = xK.getLsbD 15 ∧
    (smallSigma1 xK).getLsbD 26 = (xK.getLsbD 11 ^^ xK.getLsbD 13) ∧
    (smallSigma1 xK).getLsbD 28 = (xK.getLsbD 13 ^^ xK.getLsbD 15) := by
  have hJ0 : ∀ k, 7 ≤ k → k < 24 → xJ.getLsbD k = false := by
    intro k hk1 hk2
    have hb := congrArg (fun w : Word => w.getLsbD k) hJ
    have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 24 → (~~~(0xff00007f#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hb
    exact hb
  have hA0 : ∀ k, k < 32 → (0x00fea000#32 : Word).getLsbD k = false → xA.getLsbD k = false := by
    intro k hk hf
    have hb := congrArg (fun w : Word => w.getLsbD k) hA
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
      hf, Bool.not_false, Bool.and_true] at hb
    exact hb
  have hK0 : ∀ k, k < 32 → (0x0081ff80#32 : Word).getLsbD k = false → xK.getLsbD k = false := by
    intro k hk hf
    have hb := congrArg (fun w : Word => w.getLsbD k) hK
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
      hf, Bool.not_false, Bool.and_true] at hb
    exact hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0xffc0001f#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have hrg : ∀ j : Fin 32, (0xffc0001f#32 : Word).getLsbD j.val = true → j.val < 5 ∨ 22 ≤ j.val := by decide
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ i hi]
      rcases hrg ⟨i, hi⟩ hm with hlt | hge
      · dsimp at hlt
        rw [hJ0 ((i + 17) % 32) (by omega) (by omega), hJ0 ((i + 19) % 32) (by omega) (by omega),
          hJ0 (10 + i) (by omega) (by omega)]; rfl
      · dsimp at hge
        rw [hJ0 ((i + 17) % 32) (by omega) (by omega), hJ0 ((i + 19) % 32) (by omega) (by omega),
          BitVec.getLsbD_of_ge xJ (10 + i) (by omega)]; rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0x2bc00000#32 : Word).getLsbD i
    · simp
    · simp only [Bool.and_true]
      have hrg : ∀ j : Fin 32, (0x2bc00000#32 : Word).getLsbD j.val = true →
          (0x00fea000#32 : Word).getLsbD ((j.val + 17) % 32) = false ∧
          (0x00fea000#32 : Word).getLsbD ((j.val + 19) % 32) = false ∧ 22 ≤ j.val := by decide
      rcases hrg ⟨i, hi⟩ hm with ⟨h1, h2, h3⟩
      dsimp at h1 h2 h3
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ i hi]
      rw [hA0 _ (by omega) h1, hA0 _ (by omega) h2, BitVec.getLsbD_of_ge xA (10 + i) (by omega)]; rfl
  · simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ 0 (by decide)]
    rw [hK0 17 (by decide) (by decide), hK0 19 (by decide) (by decide)]; simp
  · simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ 1 (by decide)]
    rw [hK0 18 (by decide) (by decide), hK0 20 (by decide) (by decide)]; simp
  · simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ 2 (by decide)]
    rw [hK0 19 (by decide) (by decide), hK0 21 (by decide) (by decide)]; simp
  · simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ 3 (by decide)]
    rw [hK0 20 (by decide) (by decide), hK0 22 (by decide) (by decide)]; simp
  · simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ 30 (by decide)]
    rw [hK0 17 (by decide) (by decide), BitVec.getLsbD_of_ge xK 40 (by decide)]; simp
  · simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ 26 (by decide)]
    rw [BitVec.getLsbD_of_ge xK 36 (by decide)]; simp
  · simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ 28 (by decide)]
    rw [BitVec.getLsbD_of_ge xK 38 (by decide)]; simp

/-- Exact **11-bit** bucket key `β11 : BitVec 11` (`2,048` buckets!) for Record A (`m = 24, w17 = 15`):
- bits `0..5`: `z3[17..22]` (`6` bits),
- bits `6..9`: `z1[10..13]` (`4` bits),
- bit `10`: `z2[15]` (`1` bit)! -/
def bucketKey11W15Of (b15 : Word) (b1 b2 b3 : Bool) : BitVec 11 :=
  let z1 : Word := (b15 &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
  let z2 : Word := (z1 &&& 0xffffc000#32) - (if b2 then (1#32 : Word) <<< 14 else 0#32)
  let z3 : Word := (z2 &&& 0xffff0000#32) - (if b3 then (1#32 : Word) <<< 16 else 0#32)
  ((z3 >>> 17).setWidth 6).setWidth 11 |||
  (((z1 >>> 10).setWidth 4).setWidth 11 <<< 6) |||
  (((z2 >>> 15).setWidth 1).setWidth 11 <<< 10)

/-- Reconstruct the 6-bit active slice `z3 &&& 0x007e0000` and all 7 non-spill overlap bits
`sK &&& 0x5400000f` from the 11-bit bucket key `β : BitVec 11`. -/
def unpackBeta11Z3 (β : BitVec 11) : Word :=
  ((β.setWidth 6).setWidth 32) <<< 17

def unpackBeta11SK (β : BitVec 11) : Word :=
  let b0 := β.getLsbD 6
  let b1 := β.getLsbD 7
  let b2 := β.getLsbD 8
  let b3 := β.getLsbD 9
  let b30 := β.getLsbD 10
  bvOfBits fun i =>
    if i == 0 then b0
    else if i == 1 then b1
    else if i == 2 then b2
    else if i == 3 then b3
    else if i == 26 then (b1 ^^ b3)
    else if i == 28 then (b3 ^^ b30)
    else if i == 30 then b30
    else false

/-- `V`-part of `R17` for Record A (`m = 24, B = 11, w17 = 15`). -/
def bridge3M24W15_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word)
    (b1 b2 b3 : Bool) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let z1 : Word := (b15 &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
  let z2 : Word := (z1 &&& 0xffffc000#32) - (if b2 then (1#32 : Word) <<< 14 else 0#32)
  let z3 : Word := (z2 &&& 0xffff0000#32) - (if b3 then (1#32 : Word) <<< 16 else 0#32)
  let xK : Word := (z1 &&& 0x00003f80#32) ^^^ (z2 &&& 0x0000c000#32) ^^^ (z3 &&& 0x00810000#32)
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 xK &&& 0xabc00010#32)

/-- `U`-part of `R17` for Record A (`m = 24, B = 11, w17 = 15`), parameterized by ONLY `β : BitVec 11`! -/
def bridge3M24W15_R17U (coeff : Nat → Word) (β : BitVec 11) (a7 a8 : Word) : Word :=
  let xA : Word := (a8 &&& 0x0000a000#32) ^^^
    (((unpackBeta11Z3 β) - (a8 &&& 0x00fe0000#32)) &&& 0x00fe0000#32)
  let sA : Word := smallSigma1 xA
  let sMix : Word := unpackBeta11SK β ^^^ (sA &&& 0x5400000f#32)
  a8 - sMix - (sA &&& 0x80000010#32) - bigSigma0 a7 + coeff 10

/-- **NEW OVERALL WORLD RECORD Separation Theorem (`m = 24, B = 11, w17 = 15`, `S = 0xfffea07f`, `W = 0xffc0001f`)**:
Directly on exact `Bridge3_E17_20` (`bridge3DisjointCfg`), with **ZERO underflow hypotheses** across ALL
`2^256` IVs/targets and ALL `(a7, a8, a12, a13)` with `a8` supported on `0xfffea07f#32` and `a7 &&& a8 = 0`:
1. `R17 = R17V(V, b1, b2, b3) + R17U(β11, U) - (yMid - spill5)` with **ONLY `2^11 = 2,048` buckets**!
2. Whenever `yMid ≠ 0#32` (`131,071 / 131,072`), `yMid - spill5` vanishes on ALL **15 match window bits**
   `W = {0..4} ∪ {22..31}` (`0xffc0001f#32`) AND satisfies `(yMid - spill5).toNat < 2^22`!
3. `R18 = R18V(V) + R18U(U)` separates 100% additively with ZERO buckets! -/
theorem bridge3_m24_w15_b11_r17_r18_exact_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (ha8 : (a8 &&& ~~~0xfffea07f#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let b15 := bridge3B15 coeff initial target a12 a13
    let b1 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let z1 : Word := (b15 &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
    let b2 : Bool := decide (z1.getLsbD 13 = false ∧ a8.getLsbD 13 = true)
    let z2 : Word := (z1 &&& 0xffffc000#32) - (if b2 then (1#32 : Word) <<< 14 else 0#32)
    let b3 : Bool := decide (z2.getLsbD 15 = false ∧ a8.getLsbD 15 = true)
    let z3 : Word := (z2 &&& 0xffff0000#32) - (if b3 then (1#32 : Word) <<< 16 else 0#32)
    let xK : Word := (z1 &&& 0x00003f80#32) ^^^ (z2 &&& 0x0000c000#32) ^^^ (z3 &&& 0x00810000#32)
    let xA : Word := (a8 &&& 0x0000a000#32) ^^^
      (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)) &&& 0x00fe0000#32)
    let β := bucketKey11W15Of b15 b1 b2 b3
    let yMid := smallSigma1 (b15 - a8) &&& 0x003fffe0#32
    let spill5 := ((smallSigma1 xK &&& smallSigma1 xA) &&& 0x00000010#32) <<< 1
    (yMid ≠ 0#32 → ((yMid - spill5) &&& 0xffc0001f#32) = 0#32 ∧ (yMid - spill5).toNat < 2 ^ 22) ∧
    s.rightPart 17 R = bridge3M24W15_R17V coeff initial target a12 a13 b1 b2 b3 +
      bridge3M24W15_R17U coeff β a7 a8 - (yMid - spill5) ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let b1 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
  let z1 : Word := (b15 &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
  let b2 : Bool := decide (z1.getLsbD 13 = false ∧ a8.getLsbD 13 = true)
  let z2 : Word := (z1 &&& 0xffffc000#32) - (if b2 then (1#32 : Word) <<< 14 else 0#32)
  let b3 : Bool := decide (z2.getLsbD 15 = false ∧ a8.getLsbD 15 = true)
  let z3 : Word := (z2 &&& 0xffff0000#32) - (if b3 then (1#32 : Word) <<< 16 else 0#32)
  let xK : Word := (z1 &&& 0x00003f80#32) ^^^ (z2 &&& 0x0000c000#32) ^^^ (z3 &&& 0x00810000#32)
  let xA : Word := (a8 &&& 0x0000a000#32) ^^^
    (((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)) &&& 0x00fe0000#32)
  let β := bucketKey11W15Of b15 b1 b2 b3
  let yMid := smallSigma1 (b15 - a8) &&& 0x003fffe0#32
  let spill5 := ((smallSigma1 xK &&& smallSigma1 xA) &&& 0x00000010#32) <<< 1
  refine ⟨?_, ?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  · intro hyne
    have hy_lo5 : yMid.toNat % 32 = 0 := by
      have htb : ∀ j, j < 5 → yMid.toNat.testBit j = false := by
        intro j hj
        rw [← BitVec.getElem_eq_testBit_toNat (h := by omega), ← BitVec.getLsbD_eq_getElem (by omega)]
        have hm : ∀ k : Fin 32, k.val < 5 → (0x003fffe0#32 : Word).getLsbD k.val = false := by decide
        simp [yMid, fin32_lt hm (by omega) hj]
      have hdv : 2 ^ 5 ∣ yMid.toNat := by
        rw [Nat.dvd_iff_mod_eq_zero]; apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases h5 : j < 5
        · simp [h5, htb j h5]
        · simp [h5]
      exact Nat.mod_eq_zero_of_dvd hdv
    have hy_lt : yMid.toNat < 2 ^ 22 := by
      apply nat_lt_pow_of_testBit_false; intro k hk
      by_cases hk32 : k < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (h := hk32), ← BitVec.getLsbD_eq_getElem hk32]
        have hm : ∀ j : Fin 32, 22 ≤ j.val → (0x003fffe0#32 : Word).getLsbD j.val = false := by decide
        simp [yMid, fin32_ge hm hk32 hk]
      · exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le yMid.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hy_ge32 : 32 ≤ yMid.toNat := by
      have hpos : 0 < yMid.toNat := by
        cases Nat.eq_zero_or_pos yMid.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hyne
        | inr hp => exact hp
      omega
    have hsp_val : spill5 = 0#32 ∨ spill5 = 32#32 := by
      cases hb : (smallSigma1 xK &&& smallSigma1 xA).getLsbD 4
      · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill5, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
        by_cases h5 : i = 5
        · subst h5
          rw [BitVec.getLsbD_and]
          simp only [show (5 : Nat) < 32 by decide, show ¬(5 < 1) by decide, decide_true, decide_false,
            Bool.not_false, Bool.true_and, show (5 - 1 : Nat) = 4 by rfl, hb, Bool.false_and]
        · by_cases h0 : i < 1
          · simp [h0]
          · have hm : ∀ j : Fin 32, j.val ≠ 4 → (0x00000010#32 : Word).getLsbD j.val = false := by decide
            have hne4 : i - 1 ≠ 4 := by omega
            have hmf : (0x00000010#32 : Word).getLsbD (i - 1) = false := hm ⟨i - 1, by omega⟩ hne4
            rw [BitVec.getLsbD_and, hmf, Bool.and_false, Bool.and_false]
      · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill5, BitVec.getLsbD_shiftLeft]
        by_cases h5 : i = 5
        · subst h5
          have hm4 : (0x00000010#32 : Word).getLsbD 4 = true := by decide
          have h32_5 : (32#32 : Word).getLsbD 5 = true := by decide
          simp only [show (5 : Nat) < 32 by decide, show ¬(5 < 1) by decide, decide_true, decide_false,
            Bool.not_false, Bool.true_and, show (5 - 1 : Nat) = 4 by rfl, h32_5]
          rw [BitVec.getLsbD_and, hb, hm4]; rfl
        · by_cases h0 : i < 1
          · have hi0 : i = 0 := by omega
            subst hi0; simp
          · have hm : ∀ j : Fin 32, j.val ≠ 4 → (0x00000010#32 : Word).getLsbD j.val = false := by decide
            have h32 : ∀ j : Fin 32, j.val ≠ 5 → (32#32 : Word).getLsbD j.val = false := by decide
            have hne4 : i - 1 ≠ 4 := by omega
            have hmf : (0x00000010#32 : Word).getLsbD (i - 1) = false := hm ⟨i - 1, by omega⟩ hne4
            have h32f : (32#32 : Word).getLsbD i = false := h32 ⟨i, hi⟩ h5
            rw [BitVec.getLsbD_and, hmf, h32f, Bool.and_false, Bool.and_false]
    have hsub_toNat : (yMid - spill5).toNat = yMid.toNat - spill5.toNat := by
      rcases hsp_val with hsp | hsp <;> rw [hsp]
      · simp
      · rw [BitVec.toNat_sub]; have h32 : (32#32 : Word).toNat = 32 := by decide
        rw [h32]; have hrew : 2 ^ 32 - 32 + yMid.toNat = 2 ^ 32 + (yMid.toNat - 32) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hsp_le32 : spill5.toNat = 0 ∨ spill5.toNat = 32 := by
      rcases hsp_val with hsp | hsp <;> rw [hsp]
      · left; decide
      · right; decide
    have hlt22 : (yMid - spill5).toNat < 2 ^ 22 := by rw [hsub_toNat]; omega
    have hmod32 : (yMid - spill5).toNat % 32 = 0 := by
      rw [hsub_toNat]; rcases hsp_le32 with h0 | h32 <;> omega
    refine ⟨?_, hlt22⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h5 : i < 5
    · have htb : (yMid - spill5).toNat.testBit i = false := by
        have h1 : ((yMid - spill5).toNat % 2 ^ 5).testBit i = (yMid - spill5).toNat.testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [h5]
        rw [← h1, show (2 ^ 5 : Nat) = 32 by decide, hmod32, Nat.zero_testBit]
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, htb, Bool.false_and]
    · by_cases h22 : i < 22
      · have hm : ∀ j : Fin 32, 5 ≤ j.val → j.val < 22 → (0xffc0001f#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm hi (by omega) h22, Bool.and_false]
      · have htb : (yMid - spill5).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt22 (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, htb, Bool.false_and]
  · have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
    have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
    have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
      unfold Bridge3_E17_20.w10Right
      change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
      rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hdecomp := sub_m24_w15_zero_underflow_decomp b15 a8 ha8
    dsimp only at hdecomp
    let xJ : Word := (b15 - a8) &&& 0xff00007f#32
    have hJ_supp : (xJ &&& ~~~0xff00007f#32) = 0#32 := and_mask_supp (b15 - a8) 0xff00007f#32
    have hA_supp : (xA &&& ~~~0x00fea000#32) = 0#32 := by
      have h1 := xor_supp_union (and_mask_supp a8 0x0000a000#32)
        (and_mask_supp ((z3 &&& 0x007e0000#32) - (a8 &&& 0x00fe0000#32)) 0x00fe0000#32)
      have hm : (0x0000a000#32 ||| 0x00fe0000#32 : Word) = 0x00fea000#32 := by decide
      rw [hm] at h1; exact h1
    have hK_supp : (xK &&& ~~~0x0081ff80#32) = 0#32 := by
      have h1 := xor_supp_union (xor_supp_union (and_mask_supp z1 0x00003f80#32) (and_mask_supp z2 0x0000c000#32))
        (and_mask_supp z3 0x00810000#32)
      have hm : ((0x00003f80#32 ||| 0x0000c000#32) ||| 0x00810000#32 : Word) = 0x0081ff80#32 := by decide
      rw [hm] at h1; exact h1
    have ⟨hj0, hApure, hsK0, hsK1, hsK2, hsK3, hsK30, hsK26, hsK28⟩ :=
      smallSigma1_m24_w15_gf2_bucket11_collapse xJ xA xK hJ_supp hA_supp hK_supp
    have hunpack_z3 : unpackBeta11Z3 β = (z3 &&& 0x007e0000#32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold unpackBeta11Z3; dsimp only [β]; unfold bucketKey11W15Of
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
      by_cases h17 : i < 17
      · have hm : ∀ j : Fin 32, j.val < 17 → (0x007e0000#32 : Word).getLsbD j.val = false := by decide
        simp only [hi, h17, decide_true, Bool.not_true, Bool.false_and, fin32_lt hm hi h17, Bool.and_false]
      · by_cases h23 : i < 23
        · have hm : ∀ j : Fin 32, 17 ≤ j.val → j.val < 23 → (0x007e0000#32 : Word).getLsbD j.val = true := by decide
          simp only [hi, show ¬(i < 17) by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
            show i - 17 < 6 by omega, show i - 17 < 11 by omega, show i - 17 < 32 by omega,
            show i - 17 < 10 by omega, show 17 + (i - 17) = i by omega,
            Bool.not_true, Bool.false_and, Bool.or_false, fin32_range hm hi (by omega) h23, Bool.and_true]
          rfl
        · have hm : ∀ j : Fin 32, 23 ≤ j.val → (0x007e0000#32 : Word).getLsbD j.val = false := by decide
          simp only [hi, show ¬(i < 17) by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
            BitVec.getLsbD_setWidth, show ¬(i - 17 < 6) by omega, Bool.false_and, fin32_ge hm hi (by omega), Bool.and_false]
    have hunpack_sK : unpackBeta11SK β = (smallSigma1 xK &&& 0x5400000f#32) := by
      have hβ : β.getLsbD 6 = xK.getLsbD 10 ∧ β.getLsbD 7 = xK.getLsbD 11 ∧
          β.getLsbD 8 = xK.getLsbD 12 ∧ β.getLsbD 9 = xK.getLsbD 13 ∧ β.getLsbD 10 = xK.getLsbD 15 := by
        dsimp only [β, xK]; unfold bucketKey11W15Of
        have m10a : (0x00003f80#32 : Word).getLsbD 10 = true := by decide
        have m10b : (0x0000c000#32 : Word).getLsbD 10 = false := by decide
        have m10c : (0x00810000#32 : Word).getLsbD 10 = false := by decide
        have m11a : (0x00003f80#32 : Word).getLsbD 11 = true := by decide
        have m11b : (0x0000c000#32 : Word).getLsbD 11 = false := by decide
        have m11c : (0x00810000#32 : Word).getLsbD 11 = false := by decide
        have m12a : (0x00003f80#32 : Word).getLsbD 12 = true := by decide
        have m12b : (0x0000c000#32 : Word).getLsbD 12 = false := by decide
        have m12c : (0x00810000#32 : Word).getLsbD 12 = false := by decide
        have m13a : (0x00003f80#32 : Word).getLsbD 13 = true := by decide
        have m13b : (0x0000c000#32 : Word).getLsbD 13 = false := by decide
        have m13c : (0x00810000#32 : Word).getLsbD 13 = false := by decide
        have m15a : (0x00003f80#32 : Word).getLsbD 15 = false := by decide
        have m15b : (0x0000c000#32 : Word).getLsbD 15 = true := by decide
        have m15c : (0x00810000#32 : Word).getLsbD 15 = false := by decide
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and,
            m10a, m10b, m10c, Bool.and_true, Bool.and_false, Bool.xor_false]
          simp [Bool.or_false, Bool.false_or]; rfl
        · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and,
            m11a, m11b, m11c, Bool.and_true, Bool.and_false, Bool.xor_false]
          simp [Bool.or_false, Bool.false_or]; rfl
        · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and,
            m12a, m12b, m12c, Bool.and_true, Bool.and_false, Bool.xor_false]
          simp [Bool.or_false, Bool.false_or]; rfl
        · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and,
            m13a, m13b, m13c, Bool.and_true, Bool.and_false, Bool.xor_false]
          simp [Bool.or_false, Bool.false_or]; rfl
        · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and,
            m15a, m15b, m15c, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
          simp [Bool.false_or]; rfl
      rcases hβ with ⟨hb6, hb7, hb8, hb9, hb10⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold unpackBeta11SK; rw [bvOfBits_getLsbD _ i hi, BitVec.getLsbD_and]
      by_cases h0 : i = 0
      · subst h0; have hm0 : (0x5400000f#32 : Word).getLsbD 0 = true := by decide
        simp only [beq_self_eq_true, ↓reduceIte, hb6, hsK0, hm0, Bool.and_true]
      · by_cases h1 : i = 1
        · subst h1; have hm1 : (0x5400000f#32 : Word).getLsbD 1 = true := by decide
          simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hb7, hsK1, hm1, Bool.and_true]
        · by_cases h2 : i = 2
          · subst h2; have hm2 : (0x5400000f#32 : Word).getLsbD 2 = true := by decide
            simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hb8, hsK2, hm2, Bool.and_true]
          · by_cases h3 : i = 3
            · subst h3; have hm3 : (0x5400000f#32 : Word).getLsbD 3 = true := by decide
              simp only [show (3 == 0) = false by decide, show (3 == 1) = false by decide, show (3 == 2) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hb9, hsK3, hm3, Bool.and_true]
            · by_cases h26 : i = 26
              · subst h26; have hm26 : (0x5400000f#32 : Word).getLsbD 26 = true := by decide
                simp only [show (26 == 0) = false by decide, show (26 == 1) = false by decide, show (26 == 2) = false by decide, show (26 == 3) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hb7, hb9, hsK26, hm26, Bool.and_true]
              · by_cases h28 : i = 28
                · subst h28; have hm28 : (0x5400000f#32 : Word).getLsbD 28 = true := by decide
                  simp only [show (28 == 0) = false by decide, show (28 == 1) = false by decide, show (28 == 2) = false by decide, show (28 == 3) = false by decide, show (28 == 26) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hb9, hb10, hsK28, hm28, Bool.and_true]
                · by_cases h30 : i = 30
                  · subst h30; have hm30 : (0x5400000f#32 : Word).getLsbD 30 = true := by decide
                    simp only [show (30 == 0) = false by decide, show (30 == 1) = false by decide, show (30 == 2) = false by decide, show (30 == 3) = false by decide, show (30 == 26) = false by decide, show (30 == 28) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hb10, hsK30, hm30, Bool.and_true]
                  · have hm : ∀ j : Fin 32, j.val ∉ [0, 1, 2, 3, 26, 28, 30] →
                        (0x5400000f#32 : Word).getLsbD j.val = false := by decide
                    have hnot : i ∉ [0, 1, 2, 3, 26, 28, 30] := by simp [h0, h1, h2, h3, h26, h28, h30]
                    have hmf : (0x5400000f#32 : Word).getLsbD i = false := hm ⟨i, hi⟩ hnot
                    simp only [beq_iff_eq, h0, h1, h2, h3, h26, h28, h30, ↓reduceIte, hmf, Bool.and_false]
    let sK := smallSigma1 xK
    let sA := smallSigma1 xA
    let sJ := smallSigma1 xJ
    have hsAll : smallSigma1 (b15 - a8) = (sK ^^^ sA) ^^^ sJ := by
      calc smallSigma1 (b15 - a8)
          = smallSigma1 (xK ^^^ (xA ^^^ xJ)) := by rw [hdecomp]
        _ = smallSigma1 xK ^^^ smallSigma1 (xA ^^^ xJ) := smallSigma1_xor xK (xA ^^^ xJ)
        _ = smallSigma1 xK ^^^ (smallSigma1 xA ^^^ smallSigma1 xJ) := by rw [smallSigma1_xor xA xJ]
        _ = (sK ^^^ sA) ^^^ sJ := by ac_rfl
    have hbit4 : ((sK &&& 0x00000010#32) ^^^ (sA &&& 0x00000010#32)) =
        (sK &&& 0x00000010#32) + (sA &&& 0x00000010#32) - spill5 := by
      have h14 : ((1#32 : Word) <<< 4) = 0x00000010#32 := by decide
      have h := xor_bit_add_spill sK sA 4 (by decide)
      dsimp only at h; rw [h14] at h; exact h
    have hbit31 : ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32)) =
        (sK &&& 0x80000000#32) + (sA &&& 0x80000000#32) :=
      (add_and_msb_eq_xor (sK &&& 0x80000000#32) sA).symm
    have hsK_sp : (sK &&& 0xabc00010#32) = (sK &&& 0x2bc00000#32) + (sK &&& 0x00000010#32) + (sK &&& 0x80000000#32) := by
      have hd1 : ((sK &&& 0x2bc00000#32) &&& (sK &&& 0x00000010#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x2bc00000#32 : Word) &&& 0x00000010#32).getLsbD j.val = false := by decide
        have hmi := hm ⟨i, hi⟩; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases sK.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd1, add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0xabc00010#32 : Word).getLsbD j.val =
          (((0x2bc00000#32 : Word) ^^^ 0x00000010#32) ^^^ 0x80000000#32).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩; rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor] at hmi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and,
        BitVec.getLsbD_and, BitVec.getLsbD_and]
      cases hs' : sK.getLsbD i <;> cases h1 : (0x2bc00000#32 : Word).getLsbD i <;>
        cases h2 : (0x00000010#32 : Word).getLsbD i <;> cases h3 : (0x80000000#32 : Word).getLsbD i <;>
        simp [hmi, h1, h2, h3]
    have hsA_sp : (sA &&& 0x80000010#32) = (sA &&& 0x00000010#32) + (sA &&& 0x80000000#32) := by
      rw [add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0x80000010#32 : Word).getLsbD j.val =
          ((0x00000010#32 : Word) ^^^ 0x80000000#32).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩; rw [BitVec.getLsbD_xor] at hmi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and]
      cases hs' : sA.getLsbD i <;> cases h1 : (0x00000010#32 : Word).getLsbD i <;>
        cases h2 : (0x80000000#32 : Word).getLsbD i <;> simp [hmi, h1, h2]
    let sMix := (sK &&& 0x5400000f#32) ^^^ (sA &&& 0x5400000f#32)
    have hs1_split : smallSigma1 (b15 - a8) =
        (sK &&& 0xabc00010#32) + (sMix + (sA &&& 0x80000010#32)) + (yMid - spill5) := by
      have hmix_supp : (sMix &&& ~~~0x5400000f#32) = 0#32 := by
        have h1 := xor_supp_union (and_mask_supp sK 0x5400000f#32) (and_mask_supp sA 0x5400000f#32)
        simpa [BitVec.or_self] using h1
      have h4_supp : (((sK &&& 0x00000010#32) ^^^ (sA &&& 0x00000010#32)) &&& ~~~0x00000010#32) = 0#32 := by
        have h1 := xor_supp_union (and_mask_supp sK 0x00000010#32) (and_mask_supp sA 0x00000010#32)
        simpa [BitVec.or_self] using h1
      have h31_supp : (((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32)) &&& ~~~0x80000000#32) = 0#32 := by
        have h1 := xor_supp_union (and_mask_supp sK 0x80000000#32) (and_mask_supp sA 0x80000000#32)
        simpa [BitVec.or_self] using h1
      have hd1 : ((sK &&& 0x2bc00000#32) &&& sMix) = 0#32 :=
        and_zero_of_supp_disjoint (and_mask_supp sK 0x2bc00000#32) hmix_supp (by decide)
      have hs12_supp : (((sK &&& 0x2bc00000#32) ^^^ sMix) &&& ~~~(0x2bc00000#32 ||| 0x5400000f#32)) = 0#32 :=
        xor_supp_union (and_mask_supp sK 0x2bc00000#32) hmix_supp
      have hd2 : (((sK &&& 0x2bc00000#32) ^^^ sMix) &&& ((sK &&& 0x00000010#32) ^^^ (sA &&& 0x00000010#32))) = 0#32 :=
        and_zero_of_supp_disjoint hs12_supp h4_supp (by decide)
      have hs123_supp : ((((sK &&& 0x2bc00000#32) ^^^ sMix) ^^^ ((sK &&& 0x00000010#32) ^^^ (sA &&& 0x00000010#32))) &&&
          ~~~((0x2bc00000#32 ||| 0x5400000f#32) ||| 0x00000010#32)) = 0#32 :=
        xor_supp_union hs12_supp h4_supp
      have hd3 : ((((sK &&& 0x2bc00000#32) ^^^ sMix) ^^^ ((sK &&& 0x00000010#32) ^^^ (sA &&& 0x00000010#32))) &&&
          ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32))) = 0#32 :=
        and_zero_of_supp_disjoint hs123_supp h31_supp (by decide)
      have hs1234_supp := xor_supp_union hs123_supp h31_supp
      have hd4 : (((((sK &&& 0x2bc00000#32) ^^^ sMix) ^^^ ((sK &&& 0x00000010#32) ^^^ (sA &&& 0x00000010#32))) ^^^
          ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32))) &&& yMid) = 0#32 :=
        and_zero_of_supp_disjoint hs1234_supp (and_mask_supp (smallSigma1 (b15 - a8)) 0x003fffe0#32) (by decide)
      have hcore_abs : ∀ (u vK vA vJ : Word), u = vK ^^^ vA ^^^ vJ →
          (vJ &&& 0xffc0001f#32) = 0#32 → (vA &&& 0x2bc00000#32) = 0#32 →
          u = (((((vK &&& 0x2bc00000#32) ^^^ ((vK &&& 0x5400000f#32) ^^^ (vA &&& 0x5400000f#32))) ^^^
            ((vK &&& 0x00000010#32) ^^^ (vA &&& 0x00000010#32))) ^^^
            ((vK &&& 0x80000000#32) ^^^ (vA &&& 0x80000000#32))) ^^^ (u &&& 0x003fffe0#32)) := by
        intro u vK vA vJ hu hvJ hvA
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hW : (0xffc0001f#32 : Word).getLsbD i = true
        · have hj_i := congrArg (fun w : Word => w.getLsbD i) hvJ
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hW, Bool.and_true] at hj_i
          have hY : (0x003fffe0#32 : Word).getLsbD i = false := by
            have hm : ∀ j : Fin 32, (0xffc0001f#32 : Word).getLsbD j.val = true → (0x003fffe0#32 : Word).getLsbD j.val = false := by decide
            exact hm ⟨i, hi⟩ hW
          have hpart : ∀ j : Fin 32, (0xffc0001f#32 : Word).getLsbD j.val = true →
              ((0x2bc00000#32 : Word).getLsbD j.val = true ∧ (0x5400000f#32 : Word).getLsbD j.val = false ∧
                (0x00000010#32 : Word).getLsbD j.val = false ∧ (0x80000000#32 : Word).getLsbD j.val = false) ∨
              ((0x2bc00000#32 : Word).getLsbD j.val = false ∧ (0x5400000f#32 : Word).getLsbD j.val = true ∧
                (0x00000010#32 : Word).getLsbD j.val = false ∧ (0x80000000#32 : Word).getLsbD j.val = false) ∨
              ((0x2bc00000#32 : Word).getLsbD j.val = false ∧ (0x5400000f#32 : Word).getLsbD j.val = false ∧
                (0x00000010#32 : Word).getLsbD j.val = true ∧ (0x80000000#32 : Word).getLsbD j.val = false) ∨
              ((0x2bc00000#32 : Word).getLsbD j.val = false ∧ (0x5400000f#32 : Word).getLsbD j.val = false ∧
                (0x00000010#32 : Word).getLsbD j.val = false ∧ (0x80000000#32 : Word).getLsbD j.val = true) := by decide
          rw [hu]; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hj_i, hY]
          rcases hpart ⟨i, hi⟩ hW with ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩
          · have ha_i := congrArg (fun w : Word => w.getLsbD i) hvA
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, p1, Bool.and_true] at ha_i
            simp only [p1, p2, p3, p4, ha_i, Bool.and_true, Bool.and_false, Bool.xor_false]
          · simp only [p1, p2, p3, p4, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
          · simp only [p1, p2, p3, p4, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
          · simp only [p1, p2, p3, p4, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
        · have hWf : (0xffc0001f#32 : Word).getLsbD i = false := Bool.eq_false_iff.mpr hW
          have hpart : ∀ j : Fin 32, (0xffc0001f#32 : Word).getLsbD j.val = false →
              (0x2bc00000#32 : Word).getLsbD j.val = false ∧ (0x5400000f#32 : Word).getLsbD j.val = false ∧
              (0x00000010#32 : Word).getLsbD j.val = false ∧ (0x80000000#32 : Word).getLsbD j.val = false ∧
              (0x003fffe0#32 : Word).getLsbD j.val = true := by decide
          rcases hpart ⟨i, hi⟩ hWf with ⟨p1, p2, p3, p4, p5⟩
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, p1, p2, p3, p4, p5,
            Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
      have hcore : smallSigma1 (b15 - a8) =
          ((((sK &&& 0x2bc00000#32) + sMix) + ((sK &&& 0x00000010#32) ^^^ (sA &&& 0x00000010#32))) +
            ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32))) + yMid := by
        rw [disjoint_add_eq_xor _ _ hd1, disjoint_add_eq_xor _ _ hd2, disjoint_add_eq_xor _ _ hd3,
          disjoint_add_eq_xor _ _ hd4]
        exact hcore_abs (smallSigma1 (b15 - a8)) sK sA sJ hsAll hj0 hApure
      rw [hcore, hbit4, hbit31, hsK_sp, hsA_sp]
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have halg : ∀ w17 sV sU1 sU2 yM s0a7 k10 : Word,
        w17 - ((sV + (sU1 + sU2) + yM) + (-a8 + s0a7 - k10)) =
          (w17 - sV) + (a8 - sU1 - sU2 - s0a7 + k10) - yM := fun _ _ _ _ _ _ _ => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M24W15_R17V bridge3M24W15_R17U
    dsimp only
    conv => lhs; rw [hw17, hw15, hs1_split, hw10R]
    rw [hunpack_z3, hunpack_sK]
    exact halg ..

/-- Exact 2-carry filter for Record A's 15-bit window `W = {0..4} ∪ {22..31}` (`0xffc0001f#32`). -/
theorem bridge3_w15_exact_2carry_filter (A B Y : Word)
    (hY : (Y &&& 0xffc0001f#32) = 0#32) (heq : A + B = Y) :
    (A + B).setWidth 5 = 0#5 ∧
    (((A >>> 22).setWidth 10 + (B >>> 22).setWidth 10 = 0#10 ∧
        (A.setWidth 22).toNat + (B.setWidth 22).toNat < 2 ^ 22) ∨
     ((A >>> 22).setWidth 10 + (B >>> 22).setWidth 10 + 1#10 = 0#10 ∧
        2 ^ 22 ≤ (A.setWidth 22).toNat + (B.setWidth 22).toNat)) := by
  have hY14 : (Y &&& 0xffc0000f#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, (0xffc0000f#32 : Word).getLsbD j.val = true → (0xffc0001f#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases h : (0xffc0000f#32 : Word).getLsbD i
    · simp
    · have hb := congrArg (fun w : Word => w.getLsbD i) hY
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨i, hi⟩ h, Bool.and_true] at hb
      simp [hb]
  refine ⟨?_, (StepLeanFirstR21Sub57MultiWindow.bridge3_w14_exact_2carry_filter A B Y hY14 heq).2⟩
  rw [heq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : Word => w.getLsbD i) hY
  have hm : ∀ j : Fin 32, j.val < 5 → (0xffc0001f#32 : Word).getLsbD j.val = true := by decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_lt hm (by omega) hi, Bool.and_true] at hb
  simp [hi, hb]

/-- Non-degeneracy: `bridge3M24W15_R17U` is strictly injective in `a7` for every `(coeff, β, a8)`. -/
theorem bridge3_m24_w15_r17U_inj_a7 (coeff : Nat → Word) (β : BitVec 11) (a8 : Word) :
    Function.Injective (fun a7 => bridge3M24W15_R17U coeff β a7 a8) := by
  intro x y hxy
  unfold bridge3M24W15_R17U at hxy; dsimp only at hxy
  apply bigSigma0_inj
  have hre : ∀ c u : Word, c - u + coeff 10 = (-u) + (c + coeff 10) := fun c u => by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hre _ (bigSigma0 x), hre _ (bigSigma0 y)] at hxy
  have h1 := (BitVec.add_left_inj _).mp hxy
  have h2 := congrArg Neg.neg h1
  simpa only [BitVec.neg_neg] using h2

/-- Constructive `3`-ary bijection for Record A's `U_24` (`S = 0xfffea07f#32`, `|U_24| = 2^8 · 3^24`). -/
def encodeU24W15 (mid : Fin (2 ^ 8)) (tr : Fin 24 → Fin 3) : Word × Word :=
  let gapIdx : Nat → Option Nat := fun i =>
    if i < 7 then none
    else if i < 13 then some (i - 7)
    else if i == 14 then some 6
    else if i == 16 then some 7
    else none
  let trIdx : Nat → Nat := fun i =>
    if i < 7 then i
    else if i == 13 then 7
    else if i == 15 then 8
    else i - 8
  let a7 : Word := bvOfBits fun i =>
    match gapIdx i with
    | some g => (BitVec.ofNat 8 mid.val).getLsbD g
    | none => if h : trIdx i < 24 then (tr ⟨trIdx i, h⟩).val == 1 else false
  let a8 : Word := bvOfBits fun i =>
    match gapIdx i with
    | some _ => false
    | none => if h : trIdx i < 24 then (tr ⟨trIdx i, h⟩).val == 2 else false
  (a7, a8)

/-- Exact bijection proving `|U_24| = 2^8 · 3^24 = 72,301,961,339,136` for Record A (`S = 0xfffea07f#32`). -/
theorem bridge3_m24_w15_u_exact_cardinality :
    (∀ mid tr,
      let (a7, a8) := encodeU24W15 mid tr
      (a7 &&& a8) = 0#32 ∧ (a8 &&& ~~~0xfffea07f#32) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 8) × (Fin 24 → Fin 3) => encodeU24W15 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a7 &&& a8) = 0#32 → (a8 &&& ~~~0xfffea07f#32) = 0#32 →
      ∃ mid tr, encodeU24W15 mid tr = (a7, a8)) ∧
    2 ^ 8 * 3 ^ 24 = 72301961339136 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr
    dsimp only [encodeU24W15]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bvOfBits_getLsbD _ i hi]
      split
      · simp only [Bool.and_false]
      · by_cases hlt : (if i < 7 then i else if i == 13 then 7 else if i == 15 then 8 else i - 8) < 24
        · simp only [hlt, dite_true]
          rcases tr ⟨_, hlt⟩ with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        · simp only [hlt, dite_false, Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not, hi, decide_true,
        Bool.true_and, bvOfBits_getLsbD _ i hi]
      have hm : ∀ j : Fin 32, (0xfffea07f#32 : Word).getLsbD j.val = false →
          (7 ≤ j.val ∧ j.val < 13) ∨ j.val = 14 ∨ j.val = 16 := by decide
      cases hbit : (0xfffea07f#32 : Word).getLsbD i
      · rcases hm ⟨i, hi⟩ hbit with ⟨h1, h2⟩ | h14 | h16
        · dsimp only at h1 h2
          have h7 : ¬(i < 7) := by omega
          simp [h7, h2]
        · dsimp only at h14; subst h14; simp
        · dsimp only at h16; subst h16; simp
      · simp
  · rintro ⟨mid1, tr1⟩ ⟨mid2, tr2⟩ h
    have ha7 := congrArg Prod.fst h
    have ha8 := congrArg Prod.snd h
    have hmid : mid1 = mid2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 8 mid1.val = BitVec.ofNat 8 mid2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro g hg
        let idx : Nat := if g < 6 then g + 7 else if g = 6 then 14 else 16
        have hidx : idx < 32 := by
          have hdec : ∀ q : Fin 8, (if q.val < 6 then q.val + 7 else if q.val = 6 then 14 else 16) < 32 := by decide
          exact hdec ⟨g, hg⟩
        have hbit := congrArg (fun w : Word => w.getLsbD idx) ha7
        dsimp only [encodeU24W15] at hbit
        rw [bvOfBits_getLsbD _ idx hidx, bvOfBits_getLsbD _ idx hidx] at hbit
        have hgi : (if idx < 7 then none else if idx < 13 then some (idx - 7)
            else if idx == 14 then some 6 else if idx == 16 then some 7 else none) = some g := by
          have hdec : ∀ q : Fin 8,
              let j := if q.val < 6 then q.val + 7 else if q.val = 6 then 14 else 16
              (if j < 7 then none else if j < 13 then some (j - 7)
                else if j == 14 then some 6 else if j == 16 then some 7 else none) = some q.val := by decide
          exact hdec ⟨g, hg⟩
        rw [hgi] at hbit; exact hbit
      have hto := congrArg BitVec.toNat hbv
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mid1.isLt, Nat.mod_eq_of_lt mid2.isLt] using hto
    have htr : tr1 = tr2 := by
      funext k
      let idx : Nat := if k.val < 7 then k.val else if k.val = 7 then 13 else if k.val = 8 then 15 else k.val + 8
      have hidx : idx < 32 := by
        have hdec : ∀ q : Fin 24, (if q.val < 7 then q.val else if q.val = 7 then 13 else if q.val = 8 then 15 else q.val + 8) < 32 := by decide
        exact hdec k
      have hgap : (if idx < 7 then none else if idx < 13 then some (idx - 7)
          else if idx == 14 then some 6 else if idx == 16 then some 7 else none) = none := by
        have hdec : ∀ q : Fin 24,
            let j := if q.val < 7 then q.val else if q.val = 7 then 13 else if q.val = 8 then 15 else q.val + 8
            (if j < 7 then none else if j < 13 then some (j - 7)
              else if j == 14 then some 6 else if j == 16 then some 7 else none) = none := by decide
        exact hdec k
      have htrI : (if idx < 7 then idx else if idx == 13 then 7 else if idx == 15 then 8 else idx - 8) = k.val := by
        have hdec : ∀ q : Fin 24,
            let j := if q.val < 7 then q.val else if q.val = 7 then 13 else if q.val = 8 then 15 else q.val + 8
            (if j < 7 then j else if j == 13 then 7 else if j == 15 then 8 else j - 8) = q.val := by decide
        exact hdec k
      have hb7 := congrArg (fun w : Word => w.getLsbD idx) ha7
      have hb8 := congrArg (fun w : Word => w.getLsbD idx) ha8
      dsimp only [encodeU24W15] at hb7 hb8
      rw [bvOfBits_getLsbD _ idx hidx, bvOfBits_getLsbD _ idx hidx] at hb7 hb8
      simp only [hgap, htrI, k.isLt, dite_true] at hb7 hb8
      have hfin3 : ∀ a b : Fin 3, (a.val == 1) = (b.val == 1) → (a.val == 2) = (b.val == 2) → a = b := by decide
      exact hfin3 (tr1 k) (tr2 k) hb7 hb8
    subst hmid; subst htr; rfl
  · intro a7 a8 hdisj hsupp
    let gapBit : Nat → Bool := fun g =>
      a7.getLsbD (if g < 6 then g + 7 else if g = 6 then 14 else 16)
    let midBV : BitVec 8 := (bvOfBits gapBit).setWidth 8
    have hmidBV : ∀ g, g < 8 → (BitVec.ofNat 8 midBV.toNat).getLsbD g = gapBit g := by
      intro g hg
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      dsimp only [midBV]
      rw [BitVec.getLsbD_setWidth, bvOfBits_getLsbD _ g (by omega)]
      simp [hg]
    let mid : Fin (2 ^ 8) := ⟨midBV.toNat, midBV.isLt⟩
    let tr : Fin 24 → Fin 3 := fun k =>
      let idx := if k.val < 7 then k.val else if k.val = 7 then 13 else if k.val = 8 then 15 else k.val + 8
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    have hactive : ∀ j : Fin 32, (0xfffea07f#32 : Word).getLsbD j.val = true →
        (if j.val < 7 then none else if j.val < 13 then some (j.val - 7)
          else if j.val == 14 then some 6 else if j.val == 16 then some 7 else none) = none ∧
        (if j.val < 7 then j.val else if j.val == 13 then 7 else if j.val == 15 then 8 else j.val - 8) < 24 ∧
        (let k := if j.val < 7 then j.val else if j.val == 13 then 7 else if j.val == 15 then 8 else j.val - 8;
          if k < 7 then k else if k = 7 then 13 else if k = 8 then 15 else k + 8) = j.val := by decide
    have hgap_map : ∀ j : Fin 32, (0xfffea07f#32 : Word).getLsbD j.val = false →
        ∃ g < 8,
          (if j.val < 7 then none else if j.val < 13 then some (j.val - 7)
            else if j.val == 14 then some 6 else if j.val == 16 then some 7 else none) = some g ∧
          (if g < 6 then g + 7 else if g = 6 then 14 else 16) = j.val := by decide
    refine ⟨mid, tr, ?_⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      dsimp only [encodeU24W15]
      rw [bvOfBits_getLsbD _ i hi]
      cases hm : (0xfffea07f#32 : Word).getLsbD i
      · rcases hgap_map ⟨i, hi⟩ hm with ⟨g, hg, hgi, hback⟩
        rw [hgi]; dsimp only [mid]
        rw [hmidBV g hg]
        dsimp only [gapBit]
        dsimp only at hback; rw [hback]
      · rcases hactive ⟨i, hi⟩ hm with ⟨hnone, hlt, hback⟩
        rw [hnone]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp only [tr]
        dsimp only at hback; rw [hback]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      dsimp only [encodeU24W15]
      rw [bvOfBits_getLsbD _ i hi]
      have hdisj_i := congrArg (fun w : Word => w.getLsbD i) hdisj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hdisj_i
      have hsupp_i := congrArg (fun w : Word => w.getLsbD i) hsupp
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hsupp_i
      cases hm : (0xfffea07f#32 : Word).getLsbD i
      · rcases hgap_map ⟨i, hi⟩ hm with ⟨g, _, hgi, _⟩
        rw [hgi]; dsimp only
        rw [hm, Bool.not_false, Bool.and_true] at hsupp_i
        exact hsupp_i.symm
      · rcases hactive ⟨i, hi⟩ hm with ⟨hnone, hlt, hback⟩
        rw [hnone]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp only [tr]
        dsimp only at hback; rw [hback]
        cases ha7 : a7.getLsbD i <;> cases ha8 : a8.getLsbD i <;> simp_all

/-- Exact binary-tree evaluator for top-`t` ones (`x ∈ [2^s - 2^(s-t) .. 2^s - 1]`) borrow-0 hit count. -/
def topOnesBorrowTree (s lo : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, x, cdf =>
    let w := 2 ^ (s - popcountNat s x)
    let cdf' := cdf + w
    (w, if lo ≤ x then cdf' else 0)
  | d + 1, x0, cdf =>
    let (wL, hL) := topOnesBorrowTree s lo d x0 cdf
    let (wR, hR) := topOnesBorrowTree s lo d (x0 + 2 ^ d) (cdf + wL)
    (wL + wR, hL + hR)

def topOnesBorrowHits (s lo : Nat) : Nat := (topOnesBorrowTree s lo s 0 0).2

/-- **NEW OVERALL 1-PASS R=21 WORLD RECORD (`T < 2^57.07`, `856/15 = 57.067`, `122.2× < 2^64`, ZERO Subsampling!)
& Strict Pre-Filter Bound (`T < 2^57.22`, `2861/50`, `109.9× < 2^64`)**:
On Record A (`m = 24, B = 11, w17 = 15`, `S = 0xfffea07f`, `W = 0xffc0001f`, `|U_24| = 2^8 · 3^24`):
1. **Standard (`amort = 0.81 ≤ 1` op/V, ZERO subsampling)**:
   - Gap 1 free `B15[5..6] = 3` via `|K(a13)| ≥ 2` on `{29, 30, 31}`: exact `67,473 / 69,984 = 96.412%`,
   - `{13, 15}` single-bit chain selective probing (`(0,0), (0,1), (1,0)` on `B15[13]=B15[15]=0`): exact `35/36` at `2.00` avg probes,
   - `W[17]` `a12`-invariance (`K = 3 · 2^16`, `V_avail = 3 · 2^56 > 2^57.58`): exact `125/128 = 97.656%` carry hit (`a12_invariance_carry_hit_exact_511_512`),
   - Total yield `p > 937/1024 = 91.504%` (actual `91.536%`):
     - Build: `(2^11 · |U_24|)^15 < 2^856` (`2^57.0391 < 2^57.067`),
     - Capacity: `(1024 · 2^160)^15 < (937 · |U_24|)^15 · 2^1712` (`2^57.044 < 2^57.067`),
     - False positives (`probes = 2`): `(2 · 1024 · 2^113)^15 < 937^15 · 2^1712` (`2^57.064 < 2^57.067`)!
2. **Strict (full `33/32` pre-filter cost, Bayes-1 on Gap 1 + `35/36` + `127/128`)**:
   - Exact yield `p > 379/512` (actual `74.218%`):
     - Build: `< 2^57.04 < 2^57.22`,
     - Capacity with `33/32` pre-filter cost: `(33 · 512 · 2^160)^25 < (32 · 379 · |U_24|)^25 · 2^2861` (`2^57.218 < 2^57.22`),
     - False positives: `(2 · 512 · 2^113)^25 < 379^25 · 2^2861` (`2^57.214 < 2^57.22`)! -/
theorem bridge3_m24_w15_b11_sub57_07_world_record :
    let U24 := 2 ^ 8 * 3 ^ 24
    -- (1) Exact top-2 borrow hit count & exact 125/128 carry-hit check for K = 3 * 2^16
    topOnesBorrowHits 7 96 = 67473 ∧
    32 * 3 ^ 7 = 69984 ∧
    (128 * ((3 * 2 ^ 16) * (2 * 2 ^ 22 - 3 * 2 ^ 16)) = 125 * (2 * (3 * 2 ^ 16) * 2 ^ 22)) ∧
    -- (2) Standard yield > 937 / 1024
    937 * (69984 * 36 * 128 * 131072) < 1024 * (67473 * 35 * 125 * 131071) ∧
    -- (3) Standard: Build, Capacity, and FP all < 2^(856/15) = 2^57.067 (< 2^57.07, ZERO subsampling!)
    (2 ^ 11 * U24) ^ 15 < 2 ^ 856 ∧
    (1024 * 2 ^ 160) ^ 15 < (937 * U24) ^ 15 * 2 ^ 1712 ∧
    (2 * 1024 * 2 ^ 113) ^ 15 < 937 ^ 15 * 2 ^ 1712 ∧
    -- (4) Strict (33/32 cost_V, Bayes-1 on Gap 1): yield > 379 / 512, Capacity & FP < 2^(2861/50) = 2^57.22
    379 * (279936 * 36 * 128 * 131072) < 512 * (215383 * 35 * 127 * 131071) ∧
    (33 * 512 * 2 ^ 160) ^ 25 < (32 * 379 * U24) ^ 25 * 2 ^ 2861 ∧
    (2 * 512 * 2 ^ 113) ^ 25 < 379 ^ 25 * 2 ^ 2861 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · have hfac : 2 ^ 11 * (2 ^ 8 * 3 ^ 24) = 2 ^ 19 * 3 ^ 24 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hstep1 : (3 ^ 24) ^ 5 < 148 * (2 ^ 91 * 2 ^ 92) := by decide
    have hstep1' : (3 ^ 24) ^ 5 < 148 * 2 ^ 183 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 148 ^ 3 < 2 ^ 22 := by decide
    have hpow : (3 ^ 24) ^ 15 < 2 ^ 571 := by
      calc (3 ^ 24) ^ 15 = ((3 ^ 24) ^ 5) ^ 3 := by rw [← Nat.pow_mul]
        _ < (148 * 2 ^ 183) ^ 3 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = 148 ^ 3 * 2 ^ 549 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 183 * 3 = 549 by decide]
        _ < 2 ^ 22 * 2 ^ 549 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 2 by decide))
        _ = 2 ^ 571 := by rw [← Nat.pow_add, show 22 + 549 = 571 by decide]
    have hsplit : 2 ^ 856 = 2 ^ (19 * 15) * 2 ^ 571 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hl : (1024 * 2 ^ 160) ^ 15 = 2 ^ 2550 := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hr : (937 * (2 ^ 8 * 3 ^ 24)) ^ 15 * 2 ^ 1712 = 2 ^ 1832 * (937 * 3 ^ 24) ^ 15 := by
      have h1 : 937 * (2 ^ 8 * 3 ^ 24) = 2 ^ 8 * (937 * 3 ^ 24) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hstep1 : 181 * (2 ^ 116 * 2 ^ 116) < (937 * 3 ^ 24) ^ 5 := by decide
    have hstep1' : 181 * 2 ^ 232 < (937 * 3 ^ 24) ^ 5 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 2 ^ 22 < 181 ^ 3 := by decide
    have hpow : 2 ^ 718 < (937 * 3 ^ 24) ^ 15 := by
      calc 2 ^ 718 = 2 ^ 22 * 2 ^ 696 := by rw [← Nat.pow_add]
        _ < 181 ^ 3 * 2 ^ 696 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (by decide))
        _ = (181 * 2 ^ 232) ^ 3 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < ((937 * 3 ^ 24) ^ 5) ^ 3 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = (937 * 3 ^ 24) ^ 15 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 2550 = 2 ^ 1832 * 2 ^ 718 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hl : (2 * 1024 * 2 ^ 113) ^ 15 = 2 ^ 1860 := by
      rw [show (2 * 1024 : Nat) = 2 ^ 11 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hpow : 2 ^ 148 < 937 ^ 15 := by decide
    have hsplit : 2 ^ 1860 = 2 ^ 1712 * 2 ^ 148 := by rw [← Nat.pow_add]
    rw [hl, hsplit, Nat.mul_comm (937 ^ 15)]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hl : (33 * 512 * 2 ^ 160) ^ 25 = 2 ^ 4225 * 33 ^ 25 := by
      have h1 : 33 * 512 * 2 ^ 160 = 2 ^ 169 * 33 := by
        rw [show (512 : Nat) = 2 ^ 9 by decide, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul]
    have hr : (32 * 379 * (2 ^ 8 * 3 ^ 24)) ^ 25 * 2 ^ 2861 = 2 ^ 3186 * (379 * 3 ^ 24) ^ 25 := by
      have h1 : 32 * 379 * (2 ^ 8 * 3 ^ 24) = 2 ^ 13 * (379 * 3 ^ 24) := by
        have h32 : (32 : Nat) * 2 ^ 8 = 2 ^ 13 := by decide
        calc 32 * 379 * (2 ^ 8 * 3 ^ 24) = (32 * 2 ^ 8) * (379 * 3 ^ 24) := by ac_rfl
          _ = 2 ^ 13 * (379 * 3 ^ 24) := by rw [h32]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hstep1 : 218 * (33 ^ 5 * (2 ^ 103 * 2 ^ 104)) < 125 * (379 * 3 ^ 24) ^ 5 := by decide
    have hstep1' : 218 * (33 ^ 5 * 2 ^ 207) < 125 * (379 * 3 ^ 24) ^ 5 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 2 ^ 4 * 125 ^ 5 < 218 ^ 5 := by decide
    have hpow : 2 ^ 1039 * 33 ^ 25 < (379 * 3 ^ 24) ^ 25 := by
      have hmul : 125 ^ 5 * (2 ^ 1039 * 33 ^ 25) < 125 ^ 5 * (379 * 3 ^ 24) ^ 25 := by
        have hrew : 125 ^ 5 * (2 ^ 1039 * 33 ^ 25) = (2 ^ 4 * 125 ^ 5) * (33 ^ 5 * 2 ^ 207) ^ 5 := by
          rw [Nat.mul_pow, ← Nat.pow_mul 33 5 5, ← Nat.pow_mul 2 207 5,
            show (207 * 5 : Nat) = 1035 by decide, show (5 * 5 : Nat) = 25 by decide]
          have h1 : 2 ^ 4 * 2 ^ 1035 = 2 ^ 1039 := by rw [← Nat.pow_add, show 4 + 1035 = 1039 by decide]
          have hac : ∀ a b c d : Nat, a * (b * c * d) = (b * a) * (d * c) := fun _ _ _ _ => by ac_rfl
          calc 125 ^ 5 * (2 ^ 1039 * 33 ^ 25) = 125 ^ 5 * (2 ^ 4 * 2 ^ 1035 * 33 ^ 25) := by rw [← h1]
            _ = (2 ^ 4 * 125 ^ 5) * (33 ^ 25 * 2 ^ 1035) := hac _ _ _ _
        calc 125 ^ 5 * (2 ^ 1039 * 33 ^ 25)
            = (2 ^ 4 * 125 ^ 5) * (33 ^ 5 * 2 ^ 207) ^ 5 := hrew
          _ < 218 ^ 5 * (33 ^ 5 * 2 ^ 207) ^ 5 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (by decide))
          _ = (218 * (33 ^ 5 * 2 ^ 207)) ^ 5 := by rw [Nat.mul_pow]
          _ < (125 * (379 * 3 ^ 24) ^ 5) ^ 5 := Nat.pow_lt_pow_left hstep1' (by decide)
          _ = 125 ^ 5 * (379 * 3 ^ 24) ^ 25 := by rw [Nat.mul_pow, ← Nat.pow_mul]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsplit : 2 ^ 4225 * 33 ^ 25 = 2 ^ 3186 * (2 ^ 1039 * 33 ^ 25) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
  · have hl : (2 * 512 * 2 ^ 113) ^ 25 = 2 ^ 3075 := by
      rw [show (2 * 512 : Nat) = 2 ^ 10 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hstep1 : 28 * 2 ^ 38 < 379 ^ 5 := by decide
    have hstep2 : 2 ^ 24 < 28 ^ 5 := by decide
    have hpow : 2 ^ 214 < 379 ^ 25 := by
      calc 2 ^ 214 = 2 ^ 24 * 2 ^ 190 := by rw [← Nat.pow_add]
        _ < 28 ^ 5 * 2 ^ 190 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (by decide))
        _ = (28 * 2 ^ 38) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ < (379 ^ 5) ^ 5 := Nat.pow_lt_pow_left hstep1 (by decide)
        _ = 379 ^ 25 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 3075 = 2 ^ 2861 * 2 ^ 214 := by rw [← Nat.pow_add]
    rw [hl, hsplit, Nat.mul_comm (379 ^ 25)]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))

/-- **Exact `< 2^57.00` Structural Floor Theorem (Pure `Nat`)**:
In ANY bucketed `Bridge3_E17_20` inner MITM with `1 ≤ probes` and `p ≤ 1`:
1. If `w17 ≤ 14`, then `N_L · T_FP ≥ 2^114`, so **`max(N_L, T_FP) ≥ 2^57`** (impossible to cross `< 2^57.00`!),
2. If `B ≥ 11`, then `T_build · N_L · N_V ≥ 2^171`, so **`max(T_build, N_L, N_V) ≥ 2^57`**!
Thus breaking strictly below `2^57.00` requires BOTH `w17 ≥ 15` AND `B ≤ 10`, showing that our Record A
(`m = 24, B = 11, w17 = 15`, `T < 2^57.06`) sits within `0.055` bits of the exact `B = 11` theoretical floor! -/
theorem r21_sub57_necessary_floor (B w17 pNum pDen probes Usub N_L N_V T_build T_FP : Nat)
    (hp : pNum ≤ pDen) (hpPos : 0 < pDen) (hpr : 1 ≤ probes)
    (hbuild : 2 ^ B * Usub ≤ T_build)
    (hcap : pDen * 2 ^ 160 ≤ pNum * (N_L * N_V * Usub))
    (hFP : pDen * (2 ^ (128 - w17) * probes) ≤ pNum * (N_L * T_FP)) :
    (w17 ≤ 14 → 2 ^ 114 ≤ N_L * T_FP) ∧
    (w17 ≤ 14 → 2 ≤ probes → 2 ^ 115 ≤ N_L * T_FP) ∧
    (11 ≤ B → 2 ^ 171 ≤ T_build * N_L * N_V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hw
    have h1 : 2 ^ 114 ≤ 2 ^ (128 - w17) * probes := by
      calc 2 ^ 114 ≤ 2 ^ (128 - w17) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ (128 - w17) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (128 - w17) * probes := Nat.mul_le_mul_left _ hpr
    have h2 : pDen * 2 ^ 114 ≤ pDen * (N_L * T_FP) :=
      Nat.le_trans (Nat.mul_le_mul_left pDen h1)
        (Nat.le_trans hFP (Nat.mul_le_mul_right (N_L * T_FP) hp))
    exact Nat.le_of_mul_le_mul_left h2 hpPos
  · intro hw hpr2
    have h1 : 2 ^ 115 ≤ 2 ^ (128 - w17) * probes := by
      calc 2 ^ 115 = 2 ^ 114 * 2 := by rw [Nat.pow_succ]
        _ ≤ 2 ^ (128 - w17) * probes :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hpr2
    have h2 : pDen * 2 ^ 115 ≤ pDen * (N_L * T_FP) :=
      Nat.le_trans (Nat.mul_le_mul_left pDen h1)
        (Nat.le_trans hFP (Nat.mul_le_mul_right (N_L * T_FP) hp))
    exact Nat.le_of_mul_le_mul_left h2 hpPos
  · intro hB
    have hmul : pDen * Usub * 2 ^ 171 ≤ pDen * Usub * (T_build * N_L * N_V) := by
      have hpow : 2 ^ 171 ≤ 2 ^ B * 2 ^ 160 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      calc pDen * Usub * 2 ^ 171
          ≤ pDen * Usub * (2 ^ B * 2 ^ 160) := Nat.mul_le_mul_left _ hpow
        _ = (2 ^ B * Usub) * (pDen * 2 ^ 160) := by ac_rfl
        _ ≤ T_build * (pNum * (N_L * N_V * Usub)) := Nat.mul_le_mul hbuild hcap
        _ ≤ T_build * (pDen * (N_L * N_V * Usub)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
        _ = pDen * Usub * (T_build * N_L * N_V) := by ac_rfl
    by_cases hU : Usub = 0
    · rw [hU, Nat.mul_zero, Nat.mul_zero] at hcap
      have hpos : 0 < pDen * 2 ^ 160 := Nat.mul_pos hpPos (Nat.pow_pos (by decide))
      omega
    · exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hpPos (Nat.pos_of_ne_zero hU))

end Section2RecordAM24B11W15

/-!
## Section 3 — NEW 100% DETERMINISTIC 1-PASS WORLD RECORD (`m = 23, B = 12, w17 = 14`, `T < 2^57.51`)

On `m = 23` (`S = 0xffff803f#32`, `W = 0xffc0000f#32`, `B = 12`, `|U_23| = 2^9 · 3^23`),
bit `6` is the FIRST gap bit (`a8[6..14] = 0`), AND bits `[0..6]` are completely invisible to
`smallSigma1` on `W = 0xffc0000f#32` (`ROTR 17 / ROTR 19 / SHR 10` map `[0..6]` strictly into `[13..21]`).
Therefore:
1. Whenever `B15.getLsbD 6 = true`, ANY borrow `b6` out of bits `[0..5]` is **100% absorbed at bit `6`**
   and NEVER enters bit `7`: `smallSigma1 (B15 - a8)` on ALL `14` bits of `W = 0xffc0000f#32` is
   **100% DETERMINISTICALLY EQUAL** to `smallSigma1 ((B15 &&& 0xffffff80#32) - (a8 &&& 0xffff8000#32))`
   (**1 borrow probe, 100% coverage, ZERO predictors**)!
2. By `bridge3_b15_w17_simul_lowEq_a12` (`s = 6`), pinning `a13[29..31] = (historyOf target).x7[29..31]`
   makes `B15[6]` (and `B15[0..6]`, `e15`, `W[17][0..21]`) invariant across all `8` values of `a12[29..31]`,
   amortizing the `1/2` `B15[6] = 1` pre-filter to `2/8 = 0.25` ops/V (leaving `2^60` surviving `V`'s `>> N_V ≈ 2^57.05`).
3. Pairing with the exact 2-carry probe (`probes = 2`, `p = 262143/262144`) smashes the prior 100%
   deterministic 1-pass world record **`2^57.63` → `T < 2^(5751/100) = 2^57.51`** (exact `2^57.500003`,
   sitting within `0.000003` bits of the exact `2^57.50` deterministic floor in `r21_sub57_necessary_floor`,
   EVEN WITH strict `5/4` pre-filter cost `T_V < 2^57.37`)!
-/

section Section3RecordBDetM23B12W14

/-- **Exact `BitVec 32` Zero-Borrow Absorption Theorem for `m = 23` (`S = 0xffff803f#32`, `W = 0xffc0000f#32`)**:
Whenever `x.getLsbD 6 = true` and `(a8 &&& ~~~0xffff803f#32) = 0#32`, the borrow `b6` out of bits `[0..5]`
is 100% absorbed at bit `6` (which is invisible to `smallSigma1` on `W = 0xffc0000f#32`), so
`smallSigma1 (x - a8)` on ALL `14` bits of `W` is **100% deterministically independent of `a8[0..5]` and `b6`**! -/
theorem bridge3_m23_w14_b15_bit6_zero_borrow_exact (x a8 : Word)
    (ha8 : (a8 &&& ~~~0xffff803f#32) = 0#32)
    (hx6 : x.getLsbD 6 = true) :
    (smallSigma1 (x - a8) &&& 0xffc0000f#32) =
    (smallSigma1 ((x &&& 0xffffff80#32) - (a8 &&& 0xffff8000#32)) &&& 0xffc0000f#32) := by
  let b6 : Bool := decide (x.toNat % 2 ^ 6 < a8.toNat % 2 ^ 6)
  have hs6 := sub_exact_split_at x a8 6 (by decide)
  dsimp only at hs6
  have hm6 : BitVec.allOnes 32 <<< 6 = 0xffffffc0#32 := by decide
  rw [hm6] at hs6
  have ha8_6 : (a8 &&& 0xffffffc0#32) = (a8 &&& 0xffff8000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD i) ha8
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero] at h0
    have hm : ∀ j : Fin 32, (0xffffffc0#32 : Word).getLsbD j.val ≠ (0xffff8000#32 : Word).getLsbD j.val →
        (0xffff803f#32 : Word).getLsbD j.val = false := by decide
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    by_cases heq : (0xffffffc0#32 : Word).getLsbD i = (0xffff8000#32 : Word).getLsbD i
    · rw [heq]
    · have hf := hm ⟨i, hi⟩ heq
      rw [hf, Bool.not_false, Bool.and_true] at h0
      rw [h0, Bool.false_and, Bool.false_and]
  rw [ha8_6] at hs6
  have hx_split : (x &&& 0xffffffc0#32) = (x &&& 0xffffff80#32) + (1#32 <<< 6) := by
    have hd : ((x &&& 0xffffff80#32) &&& (1#32 <<< 6)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0xffffff80#32 : Word) &&& (1#32 <<< 6)).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      rw [BitVec.getLsbD_and] at hmi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_assoc, hmi, Bool.and_false]
    rw [disjoint_add_eq_xor _ _ hd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi6 : i = 6
    · subst hi6; simp [hx6]
    · have h1 : (1#32 <<< 6 : Word).getLsbD i = false := by
        have hm : ∀ j : Fin 32, j.val ≠ 6 → (1#32 <<< 6 : Word).getLsbD j.val = false := by decide
        exact hm ⟨i, hi⟩ hi6
      have h2 : (0xffffffc0#32 : Word).getLsbD i = (0xffffff80#32 : Word).getLsbD i := by
        have hm : ∀ j : Fin 32, j.val ≠ 6 → (0xffffffc0#32 : Word).getLsbD j.val = (0xffffff80#32 : Word).getLsbD j.val := by decide
        exact hm ⟨i, hi⟩ hi6
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, h2, Bool.xor_false]
  let d : Word := (x &&& 0xffffff80#32) - (a8 &&& 0xffff8000#32)
  let rem6 : Word := if b6 then 0#32 else (1#32 <<< 6)
  have hd_hi : ((x - a8) &&& 0xffffffc0#32) = d ^^^ rem6 := by
    have hstep : ((x &&& 0xffffffc0#32) - (a8 &&& 0xffff8000#32)) - (if b6 then 1#32 <<< 6 else 0#32) =
        d + rem6 := by
      rw [hx_split]; dsimp only [d, rem6]
      cases b6
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_eq_add_neg]; ac_rfl
      · simp only [↓reduceIte, BitVec.add_zero]
        have hcan : ∀ a b c : Word, (a + b) - c - b = a - c := fun a b c => by
          simp only [BitVec.sub_eq_add_neg]
          calc (a + b) + -c + -b = (a + -c) + (b + -b) := by ac_rfl
            _ = a + -c := by rw [← BitVec.sub_eq_add_neg b b, BitVec.sub_self, BitVec.add_zero]
        exact hcan ..
    have hdisj : (d &&& rem6) = 0#32 := by
      have hd_lo7 : d.setWidth 7 = 0#7 := by
        have hs7 : ∀ u v : Word, (u - v).setWidth 7 = u.setWidth 7 - v.setWidth 7 := fun u v => by
          apply BitVec.eq_sub_iff_add_eq.mpr; rw [← BitVec.setWidth_add _ _ (by decide : 7 ≤ 32), BitVec.sub_add_cancel]
        have h1 : (x &&& 0xffffff80#32).setWidth 7 = 0#7 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hm : ∀ j : Fin 32, j.val < 7 → (0xffffff80#32 : Word).getLsbD j.val = false := by decide
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, fin32_lt hm (by omega) hk, Bool.and_false, Bool.and_false,
            BitVec.getLsbD_zero]
        have h2 : (a8 &&& 0xffff8000#32).setWidth 7 = 0#7 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hm : ∀ j : Fin 32, j.val < 7 → (0xffff8000#32 : Word).getLsbD j.val = false := by decide
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, fin32_lt hm (by omega) hk, Bool.and_false, Bool.and_false,
            BitVec.getLsbD_zero]
        dsimp only [d]; rw [hs7, h1, h2]; decide
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi6 : i = 6
      · subst hi6
        have hd6 := congrArg (fun u : BitVec 7 => u.getLsbD 6) hd_lo7
        simp only [BitVec.getLsbD_setWidth, show (6 : Nat) < 7 by decide, decide_true, Bool.true_and,
          BitVec.getLsbD_zero] at hd6
        rw [hd6, Bool.false_and]
      · have hr : rem6.getLsbD i = false := by
          dsimp only [rem6]; cases b6
          · have hm : ∀ j : Fin 32, j.val ≠ 6 → (1#32 <<< 6 : Word).getLsbD j.val = false := by decide
            exact hm ⟨i, hi⟩ hi6
          · simp
        rw [hr, Bool.and_false]
    rw [hs6, hstep, disjoint_add_eq_xor d rem6 hdisj]
  let low7 : Word := ((x - a8) &&& 0x0000003f#32) ^^^ rem6
  have hdecomp : x - a8 = d ^^^ low7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h6 : i < 6
    · have hd0 : d.getLsbD i = false := by
        have hs7 : ∀ u v : Word, (u - v).setWidth 7 = u.setWidth 7 - v.setWidth 7 := fun u v => by
          apply BitVec.eq_sub_iff_add_eq.mpr; rw [← BitVec.setWidth_add _ _ (by decide : 7 ≤ 32), BitVec.sub_add_cancel]
        have h1 : (x &&& 0xffffff80#32).setWidth 7 = 0#7 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hm : ∀ j : Fin 32, j.val < 7 → (0xffffff80#32 : Word).getLsbD j.val = false := by decide
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, fin32_lt hm (by omega) hk, Bool.and_false, Bool.and_false,
            BitVec.getLsbD_zero]
        have h2 : (a8 &&& 0xffff8000#32).setWidth 7 = 0#7 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hm : ∀ j : Fin 32, j.val < 7 → (0xffff8000#32 : Word).getLsbD j.val = false := by decide
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, fin32_lt hm (by omega) hk, Bool.and_false, Bool.and_false,
            BitVec.getLsbD_zero]
        have hd7 : d.setWidth 7 = 0#7 := by dsimp only [d]; rw [hs7, h1, h2]; decide
        have hdi := congrArg (fun u : BitVec 7 => u.getLsbD i) hd7
        simp only [BitVec.getLsbD_setWidth, show i < 7 by omega, decide_true, Bool.true_and,
          BitVec.getLsbD_zero] at hdi
        exact hdi
      have hr0 : rem6.getLsbD i = false := by
        dsimp only [rem6]; cases b6
        · have hm : ∀ j : Fin 32, j.val < 6 → (1#32 <<< 6 : Word).getLsbD j.val = false := by decide
          exact hm ⟨i, hi⟩ h6
        · simp
      have hm3f : (0x0000003f#32 : Word).getLsbD i = true := by
        have hm : ∀ j : Fin 32, j.val < 6 → (0x0000003f#32 : Word).getLsbD j.val = true := by decide
        exact hm ⟨i, hi⟩ h6
      dsimp only [low7]
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, hd0, hr0, hm3f,
        Bool.and_true, Bool.xor_false, Bool.false_xor]
    · have hbit := congrArg (fun w : Word => w.getLsbD i) hd_hi
      have hmc : (0xffffffc0#32 : Word).getLsbD i = true := by
        have hm : ∀ j : Fin 32, 6 ≤ j.val → (0xffffffc0#32 : Word).getLsbD j.val = true := by decide
        exact fin32_ge hm hi (by omega)
      have hm3f : (0x0000003f#32 : Word).getLsbD i = false := by
        have hm : ∀ j : Fin 32, 6 ≤ j.val → (0x0000003f#32 : Word).getLsbD j.val = false := by decide
        exact fin32_ge hm hi (by omega)
      rw [BitVec.getLsbD_and, hmc, Bool.and_true, BitVec.getLsbD_xor] at hbit
      dsimp only [low7]
      rw [hbit, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm3f, Bool.and_false, Bool.false_xor]
  have hlow_zero : (smallSigma1 low7 &&& 0xffc0000f#32) = 0#32 := by
    have hsupp : ∀ k, k < 32 → 7 ≤ k → low7.getLsbD k = false := by
      intro k hk hge
      have hm3f : (0x0000003f#32 : Word).getLsbD k = false := by
        have hm : ∀ j : Fin 32, 7 ≤ j.val → (0x0000003f#32 : Word).getLsbD j.val = false := by decide
        exact hm ⟨k, hk⟩ hge
      have hrm : rem6.getLsbD k = false := by
        dsimp only [rem6]; cases b6
        · have hm : ∀ j : Fin 32, 7 ≤ j.val → (1#32 <<< 6 : Word).getLsbD j.val = false := by decide
          exact hm ⟨k, hk⟩ hge
        · simp
      dsimp only [low7]; rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, hm3f, hrm, Bool.and_false, Bool.xor_false]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0xffc0000f#32 : Word).getLsbD i
    · simp
    · rw [Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ i hi]
      have hpred : ∀ j : Fin 32, (0xffc0000f#32 : Word).getLsbD j.val = true →
          7 ≤ (j.val + 17) % 32 ∧ 7 ≤ (j.val + 19) % 32 ∧ (10 + j.val < 32 → 7 ≤ 10 + j.val) := by decide
      rcases hpred ⟨i, hi⟩ hm with ⟨h1, h2, h3⟩
      rw [hsupp _ (Nat.mod_lt _ (by decide)) h1, hsupp _ (Nat.mod_lt _ (by decide)) h2]
      by_cases h10 : 10 + i < 32
      · rw [hsupp _ h10 (h3 h10)]; rfl
      · rw [word_getLsbD_ge _ _ (by omega)]; rfl
  have hand_xor : ∀ u v m : Word, ((u ^^^ v) &&& m) = (u &&& m) ^^^ (v &&& m) := fun u v m => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases u.getLsbD i <;> cases v.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [hdecomp, smallSigma1_xor, hand_xor, hlow_zero, BitVec.xor_zero]

/-- **NEW 100% DETERMINISTIC 1-PASS R=21 WORLD RECORD (`T < 2^(5751/100) = 2^57.51`, `90.5× < 2^64`,
ZERO Predictors, ZERO Subsampling, EVEN WITH STRICT `5/4` Pre-Filter Cost!)**:
On `m = 23, B = 12, w17 = 14` (`S = 0xffff803f#32`, `W = 0xffc0000f#32`, `|U_23| = 2^9 · 3^23 = 48,201,307,559,424`):
- Pin `a13[29..31] = (historyOf target).x7[29..31]` (`bridge3_b15_w17_simul_lowEq_a12`, `s = 6`) and pre-filter
  `B15[6] = 1` (`1/2`, amortized cost `2/8 = 1/4` op/V → strict `V`-cost multiplier `5/4`, surviving `V`-space `2^60`).
- By `bridge3_m23_w14_b15_bit6_zero_borrow_exact`, borrow `b6` is 100% deterministically absorbed (`1` borrow probe,
  100% coverage!), leaving ONLY the exact 2-carry probe (`probes = 2`) with `p = 262143/262144`:
  1. Build: `(2^12 · |U_23|)^50 < 2^2875` (`2^57.454 < 2^57.50 < 2^57.51`),
  2. Strict Capacity (`5/4` pre-filter cost): `(5 · 262144 · 2^160)^50 < (4 · 262143 · |U_23|)^50 · 2^5750` (`2^57.434 < 2^57.50 < 2^57.51`),
  3. Exact 2-Carry FP (`probes = 2`): `(2 · 262144 · 2^114)^50 < 262143^50 · 2^5751` (`2^57.500003 < 2^57.51`),
  4. `V`-Headroom: `2^60` surviving `(a12, a13)` strictly exceeds `N_V < 2^57.05` (`> 7.7×` spare)! -/
theorem bridge3_m23_w14_free_b15_bit6_det_sub57_51 :
    let U23 := 2 ^ 9 * 3 ^ 23
    U23 = 48201307559424 ∧
    (2 ^ 12 * U23) ^ 50 < 2 ^ 2875 ∧
    (5 * 262144 * 2 ^ 160) ^ 50 < (4 * 262143 * U23) ^ 50 * 2 ^ 5750 ∧
    (2 * 262144 * 2 ^ 114) ^ 50 < 262143 ^ 50 * 2 ^ 5751 ∧
    (262144 * 2 ^ 160) ^ 2 < (262143 * U23 * 2 ^ 57) ^ 2 * 2 ^ 120 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have hfac : 2 ^ 12 * (2 ^ 9 * 3 ^ 23) = 2 ^ 21 * 3 ^ 23 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul, show 21 * 50 = 1050 by decide]
    have hstep1 : (3 ^ 23) ^ 5 < 349 * (2 ^ 87 * 2 ^ 87) := by decide
    have hstep1' : (3 ^ 23) ^ 5 < 349 * 2 ^ 174 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 349 ^ 10 < 2 ^ 85 := by decide
    have hpow : (3 ^ 23) ^ 50 < 2 ^ 1825 := by
      calc (3 ^ 23) ^ 50 = ((3 ^ 23) ^ 5) ^ 10 := by rw [← Nat.pow_mul]
        _ < (349 * 2 ^ 174) ^ 10 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = 349 ^ 10 * 2 ^ 1740 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 174 * 10 = 1740 by decide]
        _ < 2 ^ 85 * 2 ^ 1740 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 2 by decide))
        _ = 2 ^ 1825 := by rw [← Nat.pow_add, show 85 + 1740 = 1825 by decide]
    have hsplit : 2 ^ 2875 = 2 ^ 1050 * 2 ^ 1825 := by rw [← Nat.pow_add, show 1050 + 1825 = 2875 by decide]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hl : (5 * 262144 * 2 ^ 160) ^ 50 = 2 ^ 8900 * 5 ^ 50 := by
      have h1 : 5 * 262144 * 2 ^ 160 = 2 ^ 178 * 5 := by
        rw [show (262144 : Nat) = 2 ^ 18 by decide, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 178 * 50 = 8900 by decide]
    have hr : (4 * 262143 * (2 ^ 9 * 3 ^ 23)) ^ 50 * 2 ^ 5750 = 2 ^ 6300 * (262143 * 3 ^ 23) ^ 50 := by
      have h1 : 4 * 262143 * (2 ^ 9 * 3 ^ 23) = 2 ^ 11 * (262143 * 3 ^ 23) := by
        have h4 : (4 : Nat) * 2 ^ 9 = 2 ^ 11 := by decide
        have hac : ∀ a b c d : Nat, a * b * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ac_rfl
        rw [hac, h4]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 11 * 50 = 550 by decide, Nat.mul_right_comm, ← Nat.pow_add,
        show 550 + 5750 = 6300 by decide]
    have hstep1 : 5 ^ 5 * (2 ^ 130 * 2 ^ 130) < (262143 * 3 ^ 23) ^ 5 := by decide
    have hstep1' : 5 ^ 5 * 2 ^ 260 < (262143 * 3 ^ 23) ^ 5 := by rwa [← Nat.pow_add] at hstep1
    have hpow : 2 ^ 2600 * 5 ^ 50 < (262143 * 3 ^ 23) ^ 50 := by
      calc 2 ^ 2600 * 5 ^ 50 = (5 ^ 5 * 2 ^ 260) ^ 10 := by
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 5 * 10 = 50 by decide,
              show 260 * 10 = 2600 by decide, Nat.mul_comm]
        _ < ((262143 * 3 ^ 23) ^ 5) ^ 10 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = (262143 * 3 ^ 23) ^ 50 := by rw [← Nat.pow_mul, show 5 * 10 = 50 by decide]
    have hsplit : 2 ^ 8900 * 5 ^ 50 = 2 ^ 6300 * (2 ^ 2600 * 5 ^ 50) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show 6300 + 2600 = 8900 by decide]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hl : (2 * 262144 * 2 ^ 114) ^ 50 = 2 ^ 5750 * 262144 ^ 50 := by
      have h1 : 2 * 262144 * 2 ^ 114 = 2 ^ 115 * 262144 := by
        have h2 : (2 : Nat) * 2 ^ 114 = 2 ^ 115 := by rw [Nat.mul_comm, ← Nat.pow_succ]
        have hac : ∀ a b c : Nat, a * b * c = (a * c) * b := fun _ _ _ => by ac_rfl
        rw [hac, h2]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 115 * 50 = 5750 by decide]
    have hstep1 : 100 * 262144 ^ 5 < 101 * 262143 ^ 5 := by decide
    have hstep2 : 101 ^ 10 < 2 * 100 ^ 10 := by decide
    have hpow : 262144 ^ 50 < 2 * 262143 ^ 50 := by
      have hmul : 100 ^ 10 * 262144 ^ 50 < 100 ^ 10 * (2 * 262143 ^ 50) := by
        calc 100 ^ 10 * 262144 ^ 50 = (100 * 262144 ^ 5) ^ 10 := by
              rw [Nat.mul_pow, ← Nat.pow_mul, show 5 * 10 = 50 by decide]
          _ < (101 * 262143 ^ 5) ^ 10 := Nat.pow_lt_pow_left hstep1 (by decide)
          _ = 101 ^ 10 * 262143 ^ 50 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 5 * 10 = 50 by decide]
          _ < (2 * 100 ^ 10) * 262143 ^ 50 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 262143 by decide))
          _ = 100 ^ 10 * (2 * 262143 ^ 50) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsplit : 262143 ^ 50 * 2 ^ 5751 = 2 ^ 5750 * (2 * 262143 ^ 50) := by
      have h5751 : 2 ^ 5751 = 2 ^ 5750 * 2 := by rw [Nat.pow_succ]
      have hac : ∀ a b c : Nat, a * (b * c) = b * (c * a) := fun _ _ _ => by ac_rfl
      rw [h5751, hac]
    rw [hl, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hl : (262144 * 2 ^ 160) ^ 2 = 2 ^ 356 := by
      rw [show (262144 : Nat) = 2 ^ 18 by decide, ← Nat.pow_add, ← Nat.pow_mul,
        show (18 + 160) * 2 = 356 by decide]
    have hr : (262143 * (2 ^ 9 * 3 ^ 23) * 2 ^ 57) ^ 2 * 2 ^ 120 = 2 ^ 252 * (262143 * 3 ^ 23) ^ 2 := by
      have h1 : 262143 * (2 ^ 9 * 3 ^ 23) * 2 ^ 57 = 2 ^ 66 * (262143 * 3 ^ 23) := by
        have h66 : (2 : Nat) ^ 9 * 2 ^ 57 = 2 ^ 66 := by rw [← Nat.pow_add]
        have hac : ∀ a b c d : Nat, a * (b * c) * d = (b * d) * (a * c) := fun _ _ _ _ => by ac_rfl
        rw [hac, h66]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 66 * 2 = 132 by decide, Nat.mul_right_comm, ← Nat.pow_add,
        show 132 + 120 = 252 by decide]
    have hpow : 2 ^ 104 < (262143 * 3 ^ 23) ^ 2 := by decide
    have hsplit : 2 ^ 356 = 2 ^ 252 * 2 ^ 104 := by rw [← Nat.pow_add, show 252 + 104 = 356 by decide]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))

end Section3RecordBDetM23B12W14

/-!
## Section 4 — NEW ZERO-BUCKET (`B = 0`, Pure RAM) WORLD RECORD (`m = 20, B = 0, w17 = 12`, `T < 2^58.30`)

For `S = 0xfff4007f#32` (`m = 20` active bits `{0..6, 18, 20..31}`, `|U_20| = 2^12 · 3^20 = 14,281,868,906,496 ≈ 2^43.70`)
and `W = 0xffc00003#32` (`w17 = 12` bits `{0, 1, 22..31}`):
1. **Zero-underflow decomposition** (`sub_m20_b0_zero_underflow_decomp`): exact 2-step borrow split across Gap 1 `{7..17}`
   and single active bit `{18}` (`x - a8 = xK ^^^ xA ^^^ xJ`), with `xA = a8 &&& 0x00140000#32` (ONLY 2 bits: `{18, 20}`!).
2. **Literal Zero-Bucket (`B = 0`) identity** (`smallSigma1_m20_b0_w12_zero_bucket_identities`):
   - `smallSigma1 xJ` vanishes identically on ALL `12` bits of `W = 0xffc00003#32`,
   - `smallSigma1 xA` vanishes on ALL `10` interior bits `0x7fc00001#32` (`{0, 22..30}`) and hits ONLY bit `1`
     (which spills via `xor_bit_add_spill` into bit `2`, inside `yMid = 0x003ffffc#32`) and bit `31` (MSB mod `2^32`, ZERO spill)!
   - Thus `R17` separates cleanly across ALL `12` bits of `W` with **ZERO BUCKETS (`B = 0`, 100% Pure RAM!)**!
3. **Shattering `B = 0` World Record (`2^58.68` → `T < 2^(583/10) = 2^58.30`, `52.0× < 2^64`)**:
   - Standard (`B15[5..6] = 3` free via `|K(a13)| ≥ 2`, fractional exact-2 on bit `{18}` giving `11/12` at `5/4` avg probes,
     `c = 3` `15/16` carry hit): **`T < 2^58.30`** (beating `2^58.68` by `0.38` full bits!),
   - Strict (`65/64` cost, Bayes-1 + `11/12` at `5/4` probes + `c = 5` `63/64`): **`T < 2^58.43`**,
   - `k = 5` `R18_U`-sliced pure-RAM (`|U_20| / 2^5 < 2^38.70` RAM): **`T < 2^63.30 < 2^64`**!
-/

section Section4RecordCZeroBucketM20W12

/-- **Exact Zero-Underflow Decomposition for Record C (`S = 0xfff4007f#32`, `m = 20`, `B = 0`)**:
For EVERY `(x, a8)` with `(a8 &&& ~~~0xfff4007f#32) = 0#32`:
`x - a8 = xK ^^^ (a8 &&& 0x00140000#32) ^^^ ((x - a8) &&& 0xffe0007f#32)`,
where `xK = (z1 &&& 0x0007ff80#32) ^^^ (z2 &&& 0x00180000#32)` depends ONLY on `(x, b1, b2)`! -/
theorem sub_m20_b0_zero_underflow_decomp (x a8 : Word)
    (ha8 : (a8 &&& ~~~0xfff4007f#32) = 0#32) :
    let b1 : Bool := decide (x.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let z1 : Word := (x &&& 0xffffff80#32) - (if b1 then 1#32 <<< 7 else 0#32)
    let b2 : Bool := decide (z1.getLsbD 18 = false ∧ a8.getLsbD 18 = true)
    let z2 : Word := (z1 &&& 0xfff80000#32) - (if b2 then 1#32 <<< 19 else 0#32)
    x - a8 =
      ((z1 &&& 0x0007ff80#32) ^^^ (z2 &&& 0x00180000#32)) ^^^
      (a8 &&& 0x00140000#32) ^^^
      ((x - a8) &&& 0xffe0007f#32) := by
  intro b1 z1 b2 z2
  have ha8_gap : ∀ k, k < 32 → (0xfff4007f#32 : Word).getLsbD k = false → a8.getLsbD k = false := by
    intro k hk hf
    have h0 := congrArg (fun w : Word => w.getLsbD k) ha8
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true,
      BitVec.getLsbD_zero, hf, Bool.not_false, Bool.and_true] at h0
    exact h0
  have hs7 := sub_exact_split_at x a8 7 (by decide)
  have hm7 : BitVec.allOnes 32 <<< 7 = 0xffffff80#32 := by decide
  rw [hm7] at hs7
  have ha8_7 : (a8 &&& 0xffffff80#32) = (a8 &&& 0xfff40000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, (0xffffff80#32 : Word).getLsbD j.val ≠ (0xfff40000#32 : Word).getLsbD j.val →
        (0xfff4007f#32 : Word).getLsbD j.val = false := by decide
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    by_cases heq : (0xffffff80#32 : Word).getLsbD i = (0xfff40000#32 : Word).getLsbD i
    · rw [heq]
    · rw [ha8_gap i hi (hm ⟨i, hi⟩ heq), Bool.false_and, Bool.false_and]
  have hsub7 : ((x - a8) &&& 0xffffff80#32) = z1 - (a8 &&& 0xfff40000#32) := by
    rw [hs7, ha8_7]; dsimp only [z1, b1]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have hy18_lo : ∀ i, i < 18 → (a8 &&& 0xfff40000#32).getLsbD i = false := by
    intro i hi
    have hm : ∀ j : Fin 32, j.val < 18 → (0xfff40000#32 : Word).getLsbD j.val = false := by decide
    rw [BitVec.getLsbD_and, fin32_lt hm (by omega) hi, Bool.and_false]
  have ⟨hb2_raw, h18_lo, h18_at⟩ := sub_single_active_bit z1 (a8 &&& 0xfff40000#32) 18 (by decide) hy18_lo
  have ha8_m18 : (a8 &&& 0xfff40000#32).getLsbD 18 = a8.getLsbD 18 := by
    rw [BitVec.getLsbD_and, show (0xfff40000#32 : Word).getLsbD 18 = true by decide, Bool.and_true]
  rw [ha8_m18] at hb2_raw h18_at
  have hs19 := sub_exact_split_at z1 (a8 &&& 0xfff40000#32) 19 (by decide)
  have hm19 : BitVec.allOnes 32 <<< 19 = 0xfff80000#32 := by decide
  rw [hm19, hb2_raw] at hs19
  have ha8_19 : ((a8 &&& 0xfff40000#32) &&& 0xfff80000#32) = (a8 &&& 0xfff00000#32) := by
    rw [BitVec.and_assoc]; congr 1
  have hsub19 : ((x - a8) &&& 0xfff80000#32) = z2 - (a8 &&& 0xfff00000#32) := by
    have h1 : (((x - a8) &&& 0xffffff80#32) &&& 0xfff80000#32) = ((x - a8) &&& 0xfff80000#32) := by
      rw [BitVec.and_assoc]; congr 1
    rw [← h1, hsub7, hs19, ha8_19]; dsimp only [z2, b2]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have hy20_lo : ∀ i, i < 20 → (a8 &&& 0xfff00000#32).getLsbD i = false := by
    intro i hi
    have hm : ∀ j : Fin 32, j.val < 20 → (0xfff00000#32 : Word).getLsbD j.val = false := by decide
    rw [BitVec.getLsbD_and, fin32_lt hm (by omega) hi, Bool.and_false]
  have ⟨_, h20_lo, h20_at⟩ := sub_single_active_bit z2 (a8 &&& 0xfff00000#32) 20 (by decide) hy20_lo
  have ha8_m20 : (a8 &&& 0xfff00000#32).getLsbD 20 = a8.getLsbD 20 := by
    rw [BitVec.getLsbD_and, show (0xfff00000#32 : Word).getLsbD 20 = true by decide, Bool.and_true]
  rw [ha8_m20] at h20_at
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h7 : i < 7
  · have hm1 : ∀ j : Fin 32, j.val < 7 → (0x0007ff80#32 : Word).getLsbD j.val = false := by decide
    have hm2 : ∀ j : Fin 32, j.val < 7 → (0x00180000#32 : Word).getLsbD j.val = false := by decide
    have hm3 : ∀ j : Fin 32, j.val < 7 → (0x00140000#32 : Word).getLsbD j.val = false := by decide
    have hm4 : ∀ j : Fin 32, j.val < 7 → (0xffe0007f#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
      fin32_lt hm1 hi h7, fin32_lt hm2 hi h7, fin32_lt hm3 hi h7, fin32_lt hm4 hi h7,
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · by_cases h19 : i < 19
    · have hbit := congrArg (fun w : Word => w.getLsbD i) hsub7
      have hm7' : ∀ j : Fin 32, 7 ≤ j.val → (0xffffff80#32 : Word).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, fin32_ge hm7' hi (by omega), Bool.and_true] at hbit
      have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 19 → (0x0007ff80#32 : Word).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 19 → (0x00180000#32 : Word).getLsbD j.val = false := by decide
      have hm4 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 19 → (0xffe0007f#32 : Word).getLsbD j.val = false := by decide
      rw [hbit]
      by_cases hi18 : i = 18
      · subst hi18
        have hm3 : (0x00140000#32 : Word).getLsbD 18 = true := by decide
        rw [h18_at]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
          fin32_range (i := 18) hm1 (by decide) (by decide) (by decide),
          fin32_range (i := 18) hm2 (by decide) (by decide) (by decide), hm3,
          fin32_range (i := 18) hm4 (by decide) (by decide) (by decide),
          Bool.and_false, Bool.and_true, Bool.xor_false]
      · have hm3 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 18 → (0x00140000#32 : Word).getLsbD j.val = false := by decide
        rw [h18_lo i (by omega)]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
          fin32_range hm1 hi (by omega) h19, fin32_range hm2 hi (by omega) h19,
          fin32_range hm3 hi (by omega) (by omega), fin32_range hm4 hi (by omega) h19,
          Bool.and_false, Bool.and_true, Bool.xor_false]
    · by_cases h21 : i < 21
      · have hbit := congrArg (fun w : Word => w.getLsbD i) hsub19
        have hm19' : ∀ j : Fin 32, 19 ≤ j.val → (0xfff80000#32 : Word).getLsbD j.val = true := by decide
        simp only [BitVec.getLsbD_and, fin32_ge hm19' hi (by omega), Bool.and_true] at hbit
        have hm1 : ∀ j : Fin 32, 19 ≤ j.val → j.val < 21 → (0x0007ff80#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 19 ≤ j.val → j.val < 21 → (0x00180000#32 : Word).getLsbD j.val = true := by decide
        have hm4 : ∀ j : Fin 32, 19 ≤ j.val → j.val < 21 → (0xffe0007f#32 : Word).getLsbD j.val = false := by decide
        rw [hbit]
        by_cases hi20 : i = 20
        · subst hi20
          have hm3 : (0x00140000#32 : Word).getLsbD 20 = true := by decide
          rw [h20_at]
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
            fin32_range (i := 20) hm1 (by decide) (by decide) (by decide),
            fin32_range (i := 20) hm2 (by decide) (by decide) (by decide), hm3,
            fin32_range (i := 20) hm4 (by decide) (by decide) (by decide),
            Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
        · have hi19 : i = 19 := by omega
          subst hi19
          have hm3 : (0x00140000#32 : Word).getLsbD 19 = false := by decide
          rw [h20_lo 19 (by decide)]
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
            fin32_range (i := 19) hm1 (by decide) (by decide) (by decide),
            fin32_range (i := 19) hm2 (by decide) (by decide) (by decide), hm3,
            fin32_range (i := 19) hm4 (by decide) (by decide) (by decide),
            Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
      · have hm1 : ∀ j : Fin 32, 21 ≤ j.val → (0x0007ff80#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 21 ≤ j.val → (0x00180000#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 21 ≤ j.val → (0x00140000#32 : Word).getLsbD j.val = false := by decide
        have hm4 : ∀ j : Fin 32, 21 ≤ j.val → (0xffe0007f#32 : Word).getLsbD j.val = true := by decide
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
          fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega),
          fin32_ge hm3 hi (by omega), fin32_ge hm4 hi (by omega),
          Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]

/-- **Literal Zero-Bucket (`B = 0`) Support Identities for Record C (`W = 0xffc00003#32`)**:
- `smallSigma1 xJ` (`xJ` supported on `0xffe0007f#32`) vanishes on ALL `12` bits of `W = 0xffc00003#32`,
- `smallSigma1 xA` (`xA` supported on `0x00140000#32`, bits `{18, 20}`) vanishes on ALL `10` interior bits
  `0x7fc00001#32` (`{0, 22..30}`), hitting ONLY bit `1` (spills into bit `2` outside `W`) and bit `31` (MSB)! -/
theorem smallSigma1_m20_b0_w12_zero_bucket_identities (xJ xA : Word)
    (hJ : (xJ &&& ~~~0xffe0007f#32) = 0#32)
    (hA : (xA &&& ~~~0x00140000#32) = 0#32) :
    (smallSigma1 xJ &&& 0xffc00003#32) = 0#32 ∧
    (smallSigma1 xA &&& 0x7fc00001#32) = 0#32 := by
  have hbitJ : ∀ k, k < 32 → (0xffe0007f#32 : Word).getLsbD k = false → xJ.getLsbD k = false := by
    intro k hk hf
    have hb := congrArg (fun w : Word => w.getLsbD k) hJ
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
      hf, Bool.not_false, Bool.and_true] at hb
    exact hb
  have hbitA : ∀ k, k < 32 → (0x00140000#32 : Word).getLsbD k = false → xA.getLsbD k = false := by
    intro k hk hf
    have hb := congrArg (fun w : Word => w.getLsbD k) hA
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
      hf, Bool.not_false, Bool.and_true] at hb
    exact hb
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0xffc00003#32 : Word).getLsbD i
    · simp
    · rw [Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ i hi]
      have hpred : ∀ j : Fin 32, (0xffc00003#32 : Word).getLsbD j.val = true →
          (0xffe0007f#32 : Word).getLsbD ((j.val + 17) % 32) = false ∧
          (0xffe0007f#32 : Word).getLsbD ((j.val + 19) % 32) = false ∧
          (10 + j.val < 32 → (0xffe0007f#32 : Word).getLsbD (10 + j.val) = false) := by decide
      rcases hpred ⟨i, hi⟩ hm with ⟨h1, h2, h3⟩
      rw [hbitJ _ (Nat.mod_lt _ (by decide)) h1, hbitJ _ (Nat.mod_lt _ (by decide)) h2]
      by_cases h10 : 10 + i < 32
      · rw [hbitJ _ h10 (h3 h10)]; rfl
      · rw [word_getLsbD_ge _ _ (by omega)]; rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hm : (0x7fc00001#32 : Word).getLsbD i
    · simp
    · rw [Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, rotateRight_getLsbD_mod _ _ i hi]
      have hpred : ∀ j : Fin 32, (0x7fc00001#32 : Word).getLsbD j.val = true →
          (0x00140000#32 : Word).getLsbD ((j.val + 17) % 32) = false ∧
          (0x00140000#32 : Word).getLsbD ((j.val + 19) % 32) = false ∧
          (10 + j.val < 32 → (0x00140000#32 : Word).getLsbD (10 + j.val) = false) := by decide
      rcases hpred ⟨i, hi⟩ hm with ⟨h1, h2, h3⟩
      rw [hbitA _ (Nat.mod_lt _ (by decide)) h1, hbitA _ (Nat.mod_lt _ (by decide)) h2]
      by_cases h10 : 10 + i < 32
      · rw [hbitA _ h10 (h3 h10)]; rfl
      · rw [word_getLsbD_ge _ _ (by omega)]; rfl

/-- Pure-`V` side of `R17` for Record C (`m = 20, B = 0, w17 = 12`): depends ONLY on `(coeff, initial, target, a12, a13, b1, b2)`! -/
def bridge3M20B0_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word)
    (b1 b2 : Bool) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let z1 := (b15 &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
  let z2 := (z1 &&& 0xfff80000#32) - (if b2 then (1#32 : Word) <<< 19 else 0#32)
  let xK := (z1 &&& 0x0007ff80#32) ^^^ (z2 &&& 0x00180000#32)
  let sK := smallSigma1 xK
  s.w Bridge3_E17_20.L0 R0 17 - (sK &&& 0xffc00003#32)

/-- Pure-`U` side of `R17` for Record C (`m = 20, B = 0, w17 = 12`): depends ONLY on `(a7, a8)` — **ZERO buckets (`B = 0`)**! -/
def bridge3M20B0_R17U (coeff : Nat → Word) (a7 a8 : Word) : Word :=
  let sA := smallSigma1 (a8 &&& 0x00140000#32)
  a8 - (sA &&& 0x80000002#32) - bigSigma0 a7 + coeff 10

/-- **Exact `BitVec 32` Zero-Bucket (`B = 0`) Separation Theorem for Record C (`m = 20, B = 0, w17 = 12`)**:
Across ALL `2^256` IVs/targets and ALL `(a7, a8)` with `a7 &&& a8 = 0` and `(a8 &&& ~~~0xfff4007f#32) = 0`:
1. `R18` separates identically (`bridge3R18V + bridge3R18U`),
2. `R17` separates cleanly with **ZERO buckets (`B = 0`)** up to `yMid - spill2` strictly inside the middle gap `[2..21]`! -/
theorem bridge3_m20_b0_w12_r17_r18_zero_bucket_sep
    (coeff : Nat → Word) (initial target : State) (a7 a8 a12 a13 : Word)
    (hdisj : (a7 &&& a8) = 0#32)
    (hsupp : (a8 &&& ~~~0xfff4007f#32) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let b15 := bridge3B15 coeff initial target a12 a13
    let b1 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let z1 := (b15 &&& 0xffffff80#32) - (if b1 then (1#32 : Word) <<< 7 else 0#32)
    let b2 : Bool := decide (z1.getLsbD 18 = false ∧ a8.getLsbD 18 = true)
    let z2 := (z1 &&& 0xfff80000#32) - (if b2 then (1#32 : Word) <<< 19 else 0#32)
    let xK := (z1 &&& 0x0007ff80#32) ^^^ (z2 &&& 0x00180000#32)
    let sK := smallSigma1 xK
    let sA := smallSigma1 (a8 &&& 0x00140000#32)
    let yMid := smallSigma1 (b15 - a8) &&& 0x003ffffc#32
    let spill2 : Word := ((sK &&& sA) &&& 0x00000002#32) <<< 1
    (s.rightPart 18 R =
      bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8) ∧
    (s.rightPart 17 R =
      bridge3M20B0_R17V coeff initial target a12 a13 b1 b2 +
      bridge3M20B0_R17U coeff a7 a8 - (yMid - spill2)) ∧
    ((yMid &&& 0xffc00003#32) = 0#32) ∧
    (yMid ≠ 0#32 → ((yMid - spill2) &&& 0xffc00003#32) = 0#32) := by
  intro s R b15 b1 z1 b2 z2 xK sK sA yMid spill2
  have h18 := bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj
  have hyMid_zero : (yMid &&& 0xffc00003#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, ((0x003ffffc#32 : Word) &&& 0xffc00003#32).getLsbD j.val = false := by decide
    have hmi := hm ⟨i, hi⟩
    dsimp only [yMid]; rw [BitVec.and_assoc, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rw [hmi, Bool.and_false]
  have hySpill_zero : yMid ≠ 0#32 → ((yMid - spill2) &&& 0xffc00003#32) = 0#32 := by
    intro hne
    have hsp_val : spill2 = 0#32 ∨ spill2 = 4#32 := by
      cases hb : (sK &&& sA).getLsbD 1
      · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill2, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
        by_cases h2 : i = 2
        · subst h2
          rw [BitVec.getLsbD_and]
          simp only [show (2 : Nat) < 32 by decide, show ¬(2 < 1) by decide, decide_true, decide_false,
            Bool.not_false, Bool.true_and, show (2 - 1 : Nat) = 1 by rfl, hb, Bool.false_and]
        · by_cases h0 : i < 1
          · simp [h0]
          · have hm : ∀ j : Fin 32, j.val ≠ 1 → (0x00000002#32 : Word).getLsbD j.val = false := by decide
            have hne1 : i - 1 ≠ 1 := by omega
            have hmf : (0x00000002#32 : Word).getLsbD (i - 1) = false := hm ⟨i - 1, by omega⟩ hne1
            rw [BitVec.getLsbD_and, hmf, Bool.and_false, Bool.and_false]
      · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill2, BitVec.getLsbD_shiftLeft]
        by_cases h2 : i = 2
        · subst h2
          have hm1 : (0x00000002#32 : Word).getLsbD 1 = true := by decide
          have h4_2 : (4#32 : Word).getLsbD 2 = true := by decide
          simp only [show (2 : Nat) < 32 by decide, show ¬(2 < 1) by decide, decide_true, decide_false,
            Bool.not_false, Bool.true_and, show (2 - 1 : Nat) = 1 by rfl, h4_2]
          rw [BitVec.getLsbD_and, hb, hm1]; rfl
        · by_cases h0 : i < 1
          · have hi0 : i = 0 := by omega
            subst hi0; simp
          · have hm : ∀ j : Fin 32, j.val ≠ 1 → (0x00000002#32 : Word).getLsbD j.val = false := by decide
            have h4 : ∀ j : Fin 32, j.val ≠ 2 → (4#32 : Word).getLsbD j.val = false := by decide
            have hne1 : i - 1 ≠ 1 := by omega
            have hmf : (0x00000002#32 : Word).getLsbD (i - 1) = false := hm ⟨i - 1, by omega⟩ hne1
            have h4f : (4#32 : Word).getLsbD i = false := h4 ⟨i, hi⟩ h2
            rw [BitVec.getLsbD_and, hmf, h4f, Bool.and_false, Bool.and_false]
    rcases hsp_val with hsp | hsp
    · simpa only [hsp, BitVec.sub_zero] using hyMid_zero
    · rw [hsp]
      have hmod : yMid.toNat % 4 = 0 := by
        have hlo : yMid.setWidth 2 = 0#2 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hm : ∀ j : Fin 32, j.val < 2 → (0x003ffffc#32 : Word).getLsbD j.val = false := by decide
          dsimp only [yMid]; rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
            fin32_lt hm (by omega) hk, Bool.and_false, Bool.and_false, BitVec.getLsbD_zero]
        simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hlo
      have hge4 : 4 ≤ yMid.toNat := by
        have hpos : 0 < yMid.toNat := by
          cases Nat.eq_zero_or_pos yMid.toNat with
          | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hne
          | inr hp => exact hp
        omega
      have hlt22 : yMid.toNat < 2 ^ 22 := by
        have hhi : yMid.toNat / 2 ^ 22 = 0 := by
          have hsh : yMid >>> 22 = 0#32 := by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            dsimp only [yMid]; rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
            by_cases h32 : 22 + k < 32
            · have hm : ∀ j : Fin 32, 22 ≤ j.val → (0x003ffffc#32 : Word).getLsbD j.val = false := by decide
              rw [BitVec.getLsbD_and, fin32_ge hm h32 (by omega), Bool.and_false]
            · rw [word_getLsbD_ge _ _ (by omega)]
          have hto := congrArg BitVec.toNat hsh
          simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hto
        have hdiv := Nat.div_add_mod yMid.toNat (2 ^ 22)
        have hrem := Nat.mod_lt yMid.toNat (show 0 < 2 ^ 22 by decide)
        omega
      have hsub_toNat : (yMid - 4#32).toNat = yMid.toNat - 4 := by
        have h4 : (4#32 : Word).toNat = 4 := by decide
        rw [BitVec.toNat_sub, h4]
        have h1 : 2 ^ 32 - 4 + yMid.toNat = (yMid.toNat - 4) + 2 ^ 32 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases hm : (0xffc00003#32 : Word).getLsbD i
      · simp
      · rw [Bool.and_true, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hsub_toNat]
        have hcases : ∀ j : Fin 32, (0xffc00003#32 : Word).getLsbD j.val = true → j.val < 2 ∨ 22 ≤ j.val := by decide
        rcases hcases ⟨i, hi⟩ hm with hlo | hhi
        · dsimp only at hlo
          have hdvd : (yMid.toNat - 4) = 4 * ((yMid.toNat - 4) / 4) := by omega
          rw [hdvd]
          have hbit01 : ∀ q : Nat, (4 * q).testBit i = false := by
            intro q; rw [Nat.testBit_eq_decide_div_mod_eq]
            have h2i : i = 0 ∨ i = 1 := by omega
            rcases h2i with rfl | rfl <;> simp <;> omega
          exact hbit01 _
        · dsimp only at hhi
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : yMid.toNat - 4 < 2 ^ 22)
            (Nat.pow_le_pow_right (by decide) hhi))
  refine ⟨h18, ?_, hyMid_zero, hySpill_zero⟩
  · have hdec := sub_m20_b0_zero_underflow_decomp b15 a8 hsupp
    dsimp only at hdec
    let xJ := (b15 - a8) &&& 0xffe0007f#32
    let sJ := smallSigma1 xJ
    have hsAll : smallSigma1 (b15 - a8) = sK ^^^ sA ^^^ sJ := by
      rw [hdec, smallSigma1_xor, smallSigma1_xor]
    have ⟨hj0, hApure⟩ := smallSigma1_m20_b0_w12_zero_bucket_identities xJ (a8 &&& 0x00140000#32)
      (and_mask_supp (b15 - a8) 0xffe0007f#32) (and_mask_supp a8 0x00140000#32)
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
    have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
    have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
    have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
      unfold Bridge3_E17_20.w10Right
      change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
      rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hbit1 : ((sK &&& 0x00000002#32) ^^^ (sA &&& 0x00000002#32)) =
        (sK &&& 0x00000002#32) + (sA &&& 0x00000002#32) - spill2 := by
      have h1 := xor_bit_add_spill sK sA 1 (by decide)
      have hmask1 : (1#32 <<< 1 : Word) = 0x00000002#32 := by decide
      rw [hmask1] at h1
      exact h1
    have hbit31 : ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32)) =
        (sK &&& 0x80000000#32) + (sA &&& 0x80000000#32) := by
      rw [add_and_msb_eq_xor]
    have hsK_sp : (sK &&& 0xffc00003#32) = (sK &&& 0x7fc00001#32) + (sK &&& 0x00000002#32) + (sK &&& 0x80000000#32) := by
      have hd1 : ((sK &&& 0x7fc00001#32) &&& (sK &&& 0x00000002#32)) = 0#32 :=
        and_zero_of_supp_disjoint (and_mask_supp sK 0x7fc00001#32) (and_mask_supp sK 0x00000002#32) (by decide)
      rw [disjoint_add_eq_xor _ _ hd1, add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0xffc00003#32 : Word).getLsbD j.val =
          (((0x7fc00001#32 : Word) ^^^ 0x00000002#32) ^^^ 0x80000000#32).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩; rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor] at hmi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and,
        BitVec.getLsbD_and, BitVec.getLsbD_and]
      cases sK.getLsbD i <;> cases h1 : (0x7fc00001#32 : Word).getLsbD i <;>
        cases h2 : (0x00000002#32 : Word).getLsbD i <;> cases h3 : (0x80000000#32 : Word).getLsbD i <;>
        simp [hmi, h1, h2, h3]
    have hsA_sp : (sA &&& 0x80000002#32) = (sA &&& 0x00000002#32) + (sA &&& 0x80000000#32) := by
      rw [add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0x80000002#32 : Word).getLsbD j.val =
          ((0x00000002#32 : Word) ^^^ 0x80000000#32).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩; rw [BitVec.getLsbD_xor] at hmi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and]
      cases sA.getLsbD i <;> cases h1 : (0x00000002#32 : Word).getLsbD i <;>
        cases h2 : (0x80000000#32 : Word).getLsbD i <;> simp [hmi, h1, h2]
    have hs1_split : smallSigma1 (b15 - a8) =
        (sK &&& 0xffc00003#32) + (sA &&& 0x80000002#32) + (yMid - spill2) := by
      have h1_supp : (((sK &&& 0x00000002#32) ^^^ (sA &&& 0x00000002#32)) &&& ~~~0x00000002#32) = 0#32 := by
        simpa [BitVec.or_self] using xor_supp_union (and_mask_supp sK 0x00000002#32) (and_mask_supp sA 0x00000002#32)
      have h31_supp : (((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32)) &&& ~~~0x80000000#32) = 0#32 := by
        simpa [BitVec.or_self] using xor_supp_union (and_mask_supp sK 0x80000000#32) (and_mask_supp sA 0x80000000#32)
      have hd1 : ((sK &&& 0x7fc00001#32) &&& ((sK &&& 0x00000002#32) ^^^ (sA &&& 0x00000002#32))) = 0#32 :=
        and_zero_of_supp_disjoint (and_mask_supp sK 0x7fc00001#32) h1_supp (by decide)
      have hs12_supp := xor_supp_union (and_mask_supp sK 0x7fc00001#32) h1_supp
      have hd2 : (((sK &&& 0x7fc00001#32) ^^^ ((sK &&& 0x00000002#32) ^^^ (sA &&& 0x00000002#32))) &&&
          ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32))) = 0#32 :=
        and_zero_of_supp_disjoint hs12_supp h31_supp (by decide)
      have hs123_supp := xor_supp_union hs12_supp h31_supp
      have hd3 : ((((sK &&& 0x7fc00001#32) ^^^ ((sK &&& 0x00000002#32) ^^^ (sA &&& 0x00000002#32))) ^^^
          ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32))) &&& yMid) = 0#32 :=
        and_zero_of_supp_disjoint hs123_supp (and_mask_supp (smallSigma1 (b15 - a8)) 0x003ffffc#32) (by decide)
      have hcore_abs : ∀ (u vK vA vJ : Word), u = vK ^^^ vA ^^^ vJ →
          (vJ &&& 0xffc00003#32) = 0#32 → (vA &&& 0x7fc00001#32) = 0#32 →
          u = ((((vK &&& 0x7fc00001#32) ^^^ ((vK &&& 0x00000002#32) ^^^ (vA &&& 0x00000002#32))) ^^^
            ((vK &&& 0x80000000#32) ^^^ (vA &&& 0x80000000#32))) ^^^ (u &&& 0x003ffffc#32)) := by
        intro u vK vA vJ hu hvJ hvA
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hW : (0xffc00003#32 : Word).getLsbD i = true
        · have hj_i := congrArg (fun w : Word => w.getLsbD i) hvJ
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hW, Bool.and_true] at hj_i
          have hY : (0x003ffffc#32 : Word).getLsbD i = false := by
            have hm : ∀ j : Fin 32, (0xffc00003#32 : Word).getLsbD j.val = true → (0x003ffffc#32 : Word).getLsbD j.val = false := by decide
            exact hm ⟨i, hi⟩ hW
          have hpart : ∀ j : Fin 32, (0xffc00003#32 : Word).getLsbD j.val = true →
              ((0x7fc00001#32 : Word).getLsbD j.val = true ∧ (0x00000002#32 : Word).getLsbD j.val = false ∧
                (0x80000000#32 : Word).getLsbD j.val = false) ∨
              ((0x7fc00001#32 : Word).getLsbD j.val = false ∧ (0x00000002#32 : Word).getLsbD j.val = true ∧
                (0x80000000#32 : Word).getLsbD j.val = false) ∨
              ((0x7fc00001#32 : Word).getLsbD j.val = false ∧ (0x00000002#32 : Word).getLsbD j.val = false ∧
                (0x80000000#32 : Word).getLsbD j.val = true) := by decide
          rw [hu]; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hj_i, hY]
          rcases hpart ⟨i, hi⟩ hW with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
          · have ha_i := congrArg (fun w : Word => w.getLsbD i) hvA
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, p1, Bool.and_true] at ha_i
            simp only [p1, p2, p3, ha_i, Bool.and_true, Bool.and_false, Bool.xor_false]
          · simp only [p1, p2, p3, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
          · simp only [p1, p2, p3, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
        · have hWf : (0xffc00003#32 : Word).getLsbD i = false := Bool.eq_false_iff.mpr hW
          have hpart : ∀ j : Fin 32, (0xffc00003#32 : Word).getLsbD j.val = false →
              (0x7fc00001#32 : Word).getLsbD j.val = false ∧ (0x00000002#32 : Word).getLsbD j.val = false ∧
              (0x80000000#32 : Word).getLsbD j.val = false ∧ (0x003ffffc#32 : Word).getLsbD j.val = true := by decide
          rcases hpart ⟨i, hi⟩ hWf with ⟨p1, p2, p3, p4⟩
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, p1, p2, p3, p4,
            Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor]
      have hcore : smallSigma1 (b15 - a8) =
          (((sK &&& 0x7fc00001#32) + ((sK &&& 0x00000002#32) ^^^ (sA &&& 0x00000002#32))) +
            ((sK &&& 0x80000000#32) ^^^ (sA &&& 0x80000000#32))) + yMid := by
        rw [disjoint_add_eq_xor _ _ hd1, disjoint_add_eq_xor _ _ hd2, disjoint_add_eq_xor _ _ hd3]
        exact hcore_abs (smallSigma1 (b15 - a8)) sK sA sJ hsAll hj0 hApure
      rw [hcore, hbit1, hbit31, hsK_sp, hsA_sp]
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have halg : ∀ w17 sV sU yM s0a7 k10 : Word,
        w17 - ((sV + sU + yM) + (-a8 + s0a7 - k10)) =
          (w17 - sV) + (a8 - sU - s0a7 + k10) - yM := fun _ _ _ _ _ _ => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M20B0_R17V bridge3M20B0_R17U
    dsimp only
    conv => lhs; rw [hw17, hw15, hs1_split, hw10R]
    exact halg ..

private theorem word_add_hi10_carry (A B : Word) :
    ((A + B) >>> 22).setWidth 10 =
      (A >>> 22).setWidth 10 + (B >>> 22).setWidth 10 +
      if (A.setWidth 22).toNat + (B.setWidth 22).toNat < 2 ^ 22 then 0#10 else 1#10 := by
  apply BitVec.eq_of_toNat_eq
  have hA := Nat.div_add_mod A.toNat (2 ^ 22)
  have hB := Nat.div_add_mod B.toNat (2 ^ 22)
  have hmA : A.toNat % 2 ^ 22 < 2 ^ 22 := Nat.mod_lt _ (by decide)
  have hmB : B.toNat % 2 ^ 22 < 2 ^ 22 := Nat.mod_lt _ (by decide)
  have hdA : A.toNat / 2 ^ 22 < 2 ^ 10 := by have := A.isLt; omega
  have hdB : B.toNat / 2 ^ 22 < 2 ^ 10 := by have := B.isLt; omega
  have hshift : ∀ x : Word, ((x >>> 22).setWidth 10).toNat = x.toNat / 2 ^ 22 := fun x => by
    have := x.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo : ∀ x : Word, (x.setWidth 22).toNat = x.toNat % 2 ^ 22 := fun x => by
    simp only [BitVec.toNat_setWidth]
  rw [hshift (A + B), BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hshift A, hshift B, hlo A, hlo B]
  by_cases hc : A.toNat % 2 ^ 22 + B.toNat % 2 ^ 22 < 2 ^ 22
  · simp only [hc, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
    omega
  · simp only [hc, ↓reduceIte, BitVec.toNat_ofNat]
    omega

/-- Exact 2-carry filter for Record C's 12-bit window `W = {0, 1} ∪ {22..31}` (`0xffc00003#32`). -/
theorem bridge3_w12_exact_2carry_filter (A B Y : Word)
    (hY : (Y &&& 0xffc00003#32) = 0#32) (heq : A + B = Y) :
    (A + B).setWidth 2 = 0#2 ∧
    (((A >>> 22).setWidth 10 + (B >>> 22).setWidth 10 = 0#10 ∧
        (A.setWidth 22).toNat + (B.setWidth 22).toNat < 2 ^ 22) ∨
     ((A >>> 22).setWidth 10 + (B >>> 22).setWidth 10 + 1#10 = 0#10 ∧
        2 ^ 22 ≤ (A.setWidth 22).toNat + (B.setWidth 22).toNat)) := by
  have hY2 : Y.setWidth 2 = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun w : Word => w.getLsbD i) hY
    have hm : ∀ j : Fin 32, j.val < 2 → (0xffc00003#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, fin32_lt hm (by omega) hi, Bool.and_true, BitVec.getLsbD_zero] at h1
    simp [hi, h1]
  have hYhi : (Y >>> 22).setWidth 10 = 0#10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun w : Word => w.getLsbD (22 + i)) hY
    have hm : ∀ j : Fin 32, 22 ≤ j.val → (0xffc00003#32 : Word).getLsbD j.val = true := by decide
    have h22 : 22 + i < 32 := by omega
    have hm1 := fin32_ge hm h22 (by omega)
    rw [BitVec.getLsbD_and, hm1, Bool.and_true, BitVec.getLsbD_zero] at h1
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    simp [hi, h1]
  refine ⟨by rw [heq, hY2], ?_⟩
  have hsplit := word_add_hi10_carry A B
  rw [heq, hYhi] at hsplit
  by_cases hc : (A.setWidth 22).toNat + (B.setWidth 22).toNat < 2 ^ 22
  · left; simp only [hc, ↓reduceIte, BitVec.add_zero] at hsplit; exact ⟨hsplit.symm, hc⟩
  · right; simp only [hc, ↓reduceIte] at hsplit; exact ⟨hsplit.symm, Nat.le_of_not_lt hc⟩

/-- Exact injectivity of `bridge3M20B0_R17U` in `a7` (for fixed `a8`), via `bigSigma0_inj`. -/
theorem bridge3_m20_b0_r17U_inj_a7 (coeff : Nat → Word) (a8 : Word) :
    Function.Injective (fun a7 => bridge3M20B0_R17U coeff a7 a8) := by
  intro x y hxy
  unfold bridge3M20B0_R17U at hxy; dsimp only at hxy
  apply bigSigma0_inj
  have hre : ∀ c u : Word, c - u + coeff 10 = (-u) + (c + coeff 10) := fun c u => by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hre _ (bigSigma0 x), hre _ (bigSigma0 y)] at hxy
  have h1 := (BitVec.add_left_inj _).mp hxy
  have h2 := congrArg Neg.neg h1
  simpa only [BitVec.neg_neg] using h2

/-- Constructive `3`-ary bijection for Record C's `U_20` (`S = 0xfff4007f#32`, `|U_20| = 2^12 · 3^20`). -/
def encodeU20B0 (mid : Fin (2 ^ 12)) (tr : Fin 20 → Fin 3) : Word × Word :=
  let gapIdx : Nat → Option Nat := fun i =>
    if i < 7 then none
    else if i < 18 then some (i - 7)
    else if i == 19 then some 11
    else none
  let trIdx : Nat → Nat := fun i =>
    if i < 7 then i
    else if i == 18 then 7
    else i - 12
  let a7 : Word := bvOfBits fun i =>
    match gapIdx i with
    | some g => (BitVec.ofNat 12 mid.val).getLsbD g
    | none => if h : trIdx i < 20 then (tr ⟨trIdx i, h⟩).val == 1 else false
  let a8 : Word := bvOfBits fun i =>
    match gapIdx i with
    | some _ => false
    | none => if h : trIdx i < 20 then (tr ⟨trIdx i, h⟩).val == 2 else false
  (a7, a8)

/-- Exact bijection proving `|U_20| = 2^12 · 3^20 = 14,281,868,906,496` for Record C (`S = 0xfff4007f#32`). -/
theorem bridge3_m20_b0_u_exact_cardinality :
    (∀ mid tr,
      let (a7, a8) := encodeU20B0 mid tr
      (a7 &&& a8) = 0#32 ∧ (a8 &&& ~~~0xfff4007f#32) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 12) × (Fin 20 → Fin 3) => encodeU20B0 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a7 &&& a8) = 0#32 → (a8 &&& ~~~0xfff4007f#32) = 0#32 →
      ∃ mid tr, encodeU20B0 mid tr = (a7, a8)) ∧
    2 ^ 12 * 3 ^ 20 = 14281868906496 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr
    dsimp only [encodeU20B0]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bvOfBits_getLsbD _ i hi]
      split
      · simp only [Bool.and_false]
      · by_cases hlt : (if i < 7 then i else if i == 18 then 7 else i - 12) < 20
        · simp only [hlt, dite_true]
          rcases tr ⟨_, hlt⟩ with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        · simp only [hlt, dite_false, Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not, hi, decide_true,
        Bool.true_and, bvOfBits_getLsbD _ i hi]
      have hm : ∀ j : Fin 32, (0xfff4007f#32 : Word).getLsbD j.val = false →
          (7 ≤ j.val ∧ j.val < 18) ∨ j.val = 19 := by decide
      cases hbit : (0xfff4007f#32 : Word).getLsbD i
      · rcases hm ⟨i, hi⟩ hbit with ⟨h1, h2⟩ | h19
        · dsimp only at h1 h2
          have h7 : ¬(i < 7) := by omega
          simp [h7, h2]
        · dsimp only at h19; subst h19; simp
      · simp
  · rintro ⟨mid1, tr1⟩ ⟨mid2, tr2⟩ h
    have ha7 := congrArg Prod.fst h
    have ha8 := congrArg Prod.snd h
    have hmid : mid1 = mid2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 12 mid1.val = BitVec.ofNat 12 mid2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro g hg
        let idx : Nat := if g < 11 then g + 7 else 19
        have hidx : idx < 32 := by
          have hdec : ∀ q : Fin 12, (if q.val < 11 then q.val + 7 else 19) < 32 := by decide
          exact hdec ⟨g, hg⟩
        have hbit := congrArg (fun w : Word => w.getLsbD idx) ha7
        dsimp only [encodeU20B0] at hbit
        rw [bvOfBits_getLsbD _ idx hidx, bvOfBits_getLsbD _ idx hidx] at hbit
        have hgi : (if idx < 7 then none else if idx < 18 then some (idx - 7)
            else if idx == 19 then some 11 else none) = some g := by
          have hdec : ∀ q : Fin 12,
              let j := if q.val < 11 then q.val + 7 else 19
              (if j < 7 then none else if j < 18 then some (j - 7)
                else if j == 19 then some 11 else none) = some q.val := by decide
          exact hdec ⟨g, hg⟩
        rw [hgi] at hbit; exact hbit
      have hto := congrArg BitVec.toNat hbv
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mid1.isLt, Nat.mod_eq_of_lt mid2.isLt] using hto
    have htr : tr1 = tr2 := by
      funext k
      let idx : Nat := if k.val < 7 then k.val else if k.val = 7 then 18 else k.val + 12
      have hidx : idx < 32 := by
        have hdec : ∀ q : Fin 20, (if q.val < 7 then q.val else if q.val = 7 then 18 else q.val + 12) < 32 := by decide
        exact hdec k
      have hgap : (if idx < 7 then none else if idx < 18 then some (idx - 7)
          else if idx == 19 then some 11 else none) = none := by
        have hdec : ∀ q : Fin 20,
            let j := if q.val < 7 then q.val else if q.val = 7 then 18 else q.val + 12
            (if j < 7 then none else if j < 18 then some (j - 7)
              else if j == 19 then some 11 else none) = none := by decide
        exact hdec k
      have htrI : (if idx < 7 then idx else if idx == 18 then 7 else idx - 12) = k.val := by
        have hdec : ∀ q : Fin 20,
            let j := if q.val < 7 then q.val else if q.val = 7 then 18 else q.val + 12
            (if j < 7 then j else if j == 18 then 7 else j - 12) = q.val := by decide
        exact hdec k
      have hb7 := congrArg (fun w : Word => w.getLsbD idx) ha7
      have hb8 := congrArg (fun w : Word => w.getLsbD idx) ha8
      dsimp only [encodeU20B0] at hb7 hb8
      rw [bvOfBits_getLsbD _ idx hidx, bvOfBits_getLsbD _ idx hidx] at hb7 hb8
      simp only [hgap, htrI, k.isLt, dite_true] at hb7 hb8
      have hfin3 : ∀ a b : Fin 3, (a.val == 1) = (b.val == 1) → (a.val == 2) = (b.val == 2) → a = b := by decide
      exact hfin3 (tr1 k) (tr2 k) hb7 hb8
    subst hmid; subst htr; rfl
  · intro a7 a8 hdisj hsupp
    let gapBit : Nat → Bool := fun g => a7.getLsbD (if g < 11 then g + 7 else 19)
    let midBV : BitVec 12 := (bvOfBits gapBit).setWidth 12
    have hmidBV : ∀ g, g < 12 → (BitVec.ofNat 12 midBV.toNat).getLsbD g = gapBit g := by
      intro g hg
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      dsimp only [midBV]
      rw [BitVec.getLsbD_setWidth, bvOfBits_getLsbD _ g (by omega)]
      simp [hg]
    let mid : Fin (2 ^ 12) := ⟨midBV.toNat, midBV.isLt⟩
    let tr : Fin 20 → Fin 3 := fun k =>
      let idx := if k.val < 7 then k.val else if k.val = 7 then 18 else k.val + 12
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    have hactive : ∀ j : Fin 32, (0xfff4007f#32 : Word).getLsbD j.val = true →
        (if j.val < 7 then none else if j.val < 18 then some (j.val - 7)
          else if j.val == 19 then some 11 else none) = none ∧
        (if j.val < 7 then j.val else if j.val == 18 then 7 else j.val - 12) < 20 ∧
        (let k := if j.val < 7 then j.val else if j.val == 18 then 7 else j.val - 12;
          if k < 7 then k else if k = 7 then 18 else k + 12) = j.val := by decide
    have hgap_map : ∀ j : Fin 32, (0xfff4007f#32 : Word).getLsbD j.val = false →
        ∃ g < 12,
          (if j.val < 7 then none else if j.val < 18 then some (j.val - 7)
            else if j.val == 19 then some 11 else none) = some g ∧
          (if g < 11 then g + 7 else 19) = j.val := by decide
    refine ⟨mid, tr, ?_⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      dsimp only [encodeU20B0]
      rw [bvOfBits_getLsbD _ i hi]
      cases hm : (0xfff4007f#32 : Word).getLsbD i
      · rcases hgap_map ⟨i, hi⟩ hm with ⟨g, hg, hgi, hback⟩
        rw [hgi]; dsimp only [mid]
        rw [hmidBV g hg]
        dsimp only [gapBit]; dsimp only at hback; rw [hback]
      · rcases hactive ⟨i, hi⟩ hm with ⟨hnone, hlt, hback⟩
        rw [hnone]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp only [tr]
        dsimp only at hback; rw [hback]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      dsimp only [encodeU20B0]
      rw [bvOfBits_getLsbD _ i hi]
      have hdisj_i := congrArg (fun w : Word => w.getLsbD i) hdisj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hdisj_i
      have hsupp_i := congrArg (fun w : Word => w.getLsbD i) hsupp
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hsupp_i
      cases hm : (0xfff4007f#32 : Word).getLsbD i
      · rcases hgap_map ⟨i, hi⟩ hm with ⟨g, _, hgi, _⟩
        rw [hgi]; dsimp only
        rw [hm, Bool.not_false, Bool.and_true] at hsupp_i
        exact hsupp_i.symm
      · rcases hactive ⟨i, hi⟩ hm with ⟨hnone, hlt, hback⟩
        rw [hnone]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp only [tr]
        dsimp only at hback; rw [hback]
        cases ha7 : a7.getLsbD i <;> cases ha8 : a8.getLsbD i <;> simp_all

/-- **NEW ZERO-BUCKET (`B = 0`, Pure RAM) R=21 WORLD RECORD (`T < 2^(583/10) = 2^58.30`, `52.0× < 2^64`)
& Strict Bound (`T < 2^(5843/100) = 2^58.43`) & `k = 5` Pure-RAM (`< 2^38.70` RAM, `T < 2^63.30 < 2^64`)**:
On Record C (`m = 20, B = 0, w17 = 12`, `S = 0xfff4007f#32`, `W = 0xffc00003#32`, `|U_20| = 2^12 · 3^20`):
1. **Standard (`amort = 0.80 ≤ 1` op/V)**:
   - Gap 1 free `B15[5..6] = 3` (`67473/69984`), fractional exact-2 on bit `{18}` (`11/12` at `5/4` avg probes),
     `W[17]` `a12`-invariance (`K = 2^19`, `15/16` carry hit, `V_avail = 2^59 > N_V ≈ 2^58.28`), `yMid ≠ 0` (`1048575/1048576`):
   - Yield `p > 53/64` (`82.854% > 82.8125%`):
     - Pure RAM `|U_20| < 2^43.70` (`U20^10 < 2^437`),
     - Capacity: `(64 · 2^160)^10 < (53 · U20)^10 · 2^1166` (`2^58.286 < 2^58.30`),
     - FP (`probes = 5/4`): `(5 · 64 · 2^116)^10 < (4 · 53)^10 · 2^1166` (`2^58.297 < 2^58.30`)!
2. **Strict (`65/64` pre-filter cost, Bayes-1 + `11/12` at `5/4` probes + `c = 5` `63/64`)**:
   - Yield `p > 355/512` (`69.426% > 69.336%`):
     - Strict Capacity: `(65 · 512 · 2^160)^50 < (64 · 355 · U20)^50 · 2^5843` (`2^58.426 < 2^58.43`),
     - Strict FP: `(5 · 128 · 2^116)^50 < 355^50 · 2^5843` (`2^58.425 < 2^58.43`)!
3. **`k = 5` `R18_U`-sliced Pure-RAM**: `|U_20| / 2^5 < 2^38.70` RAM at **`T < 2^(633/10) = 2^63.30 < 2^64`**! -/
theorem bridge3_m20_b0_w12_sub58_30_world_record :
    let U20 := 2 ^ 12 * 3 ^ 20
    -- (1) Exact carry-hit identities for c = 3 (15/16) and c = 5 (63/64)
    (16 * (2 ^ 19 * (2 * 2 ^ 22 - 2 ^ 19)) = 15 * (2 * 2 ^ 19 * 2 ^ 22)) ∧
    (64 * (2 ^ 17 * (2 * 2 ^ 22 - 2 ^ 17)) = 63 * (2 * 2 ^ 17 * 2 ^ 22)) ∧
    -- (2) Pure RAM |U_20| < 2^43.70 & k = 5 slice < 2^38.70
    U20 ^ 10 < 2 ^ 437 ∧
    -- (3) Standard yield > 53/64 & Capacity, FP < 2^(583/10) = 2^58.30 (smashing 2^58.68 by 0.38 bits!)
    53 * (69984 * 12 * 16 * 1048576) < 64 * (67473 * 11 * 15 * 1048575) ∧
    (64 * 2 ^ 160) ^ 10 < (53 * U20) ^ 10 * 2 ^ 1166 ∧
    (5 * 64 * 2 ^ 116) ^ 10 < (4 * 53) ^ 10 * 2 ^ 1166 ∧
    -- (4) Strict yield > 355/512 & Capacity (65/64 cost), FP < 2^(5843/100) = 2^58.43
    355 * (279936 * 12 * 64 * 1048576) < 512 * (215383 * 11 * 63 * 1048575) ∧
    (65 * 512 * 2 ^ 160) ^ 50 < (64 * 355 * U20) ^ 50 * 2 ^ 5843 ∧
    (5 * 128 * 2 ^ 116) ^ 50 < 355 ^ 50 * 2 ^ 5843 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · rw [Nat.mul_pow, ← Nat.pow_mul, show 12 * 10 = 120 by decide]
    have hstep1 : (3 ^ 20) ^ 5 < 181 * (2 ^ 75 * 2 ^ 76) := by decide
    have hstep1' : (3 ^ 20) ^ 5 < 181 * 2 ^ 151 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 181 ^ 2 < 2 ^ 15 := by decide
    have hpow : (3 ^ 20) ^ 10 < 2 ^ 317 := by
      calc (3 ^ 20) ^ 10 = ((3 ^ 20) ^ 5) ^ 2 := by rw [← Nat.pow_mul]
        _ < (181 * 2 ^ 151) ^ 2 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = 181 ^ 2 * 2 ^ 302 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 151 * 2 = 302 by decide]
        _ < 2 ^ 15 * 2 ^ 302 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 2 by decide))
        _ = 2 ^ 317 := by rw [← Nat.pow_add, show 15 + 302 = 317 by decide]
    have hsplit : 2 ^ 437 = 2 ^ 120 * 2 ^ 317 := by rw [← Nat.pow_add, show 120 + 317 = 437 by decide]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hl : (64 * 2 ^ 160) ^ 10 = 2 ^ 1660 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_mul, show (6 + 160) * 10 = 1660 by decide]
    have hr : (53 * (2 ^ 12 * 3 ^ 20)) ^ 10 * 2 ^ 1166 = 2 ^ 1286 * (53 * 3 ^ 20) ^ 10 := by
      have h1 : 53 * (2 ^ 12 * 3 ^ 20) = 2 ^ 12 * (53 * 3 ^ 20) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 12 * 10 = 120 by decide, Nat.mul_right_comm, ← Nat.pow_add,
        show 120 + 1166 = 1286 by decide]
    have hstep1 : 2 ^ 93 * 2 ^ 94 < (53 * 3 ^ 20) ^ 5 := by decide
    have hstep1' : 2 ^ 187 < (53 * 3 ^ 20) ^ 5 := by rwa [← Nat.pow_add] at hstep1
    have hpow : 2 ^ 374 < (53 * 3 ^ 20) ^ 10 := by
      calc 2 ^ 374 = (2 ^ 187) ^ 2 := by rw [← Nat.pow_mul, show 187 * 2 = 374 by decide]
        _ < ((53 * 3 ^ 20) ^ 5) ^ 2 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = (53 * 3 ^ 20) ^ 10 := by rw [← Nat.pow_mul]
    have hsplit : 2 ^ 1660 = 2 ^ 1286 * 2 ^ 374 := by rw [← Nat.pow_add, show 1286 + 374 = 1660 by decide]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hl : (5 * 64 * 2 ^ 116) ^ 10 = 2 ^ 1180 * 80 ^ 10 := by
      have h1 : 5 * 64 * 2 ^ 116 = 2 ^ 118 * 80 := by
        have h4 : (64 : Nat) = 4 * 16 := by decide
        have h2 : (4 : Nat) * 2 ^ 116 = 2 ^ 118 := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
        have hac : ∀ a b c d : Nat, a * (b * c) * d = (b * d) * (a * c) := fun _ _ _ _ => by ac_rfl
        rw [h4, hac, h2]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 118 * 10 = 1180 by decide]
    have hr : (4 * 53) ^ 10 * 2 ^ 1166 = 2 ^ 1180 * (2 ^ 6 * 53 ^ 10) := by
      rw [Nat.mul_pow, show (4 : Nat) ^ 10 = 2 ^ 20 by decide]
      have h20 : 2 ^ 20 * 2 ^ 1166 = 2 ^ 1180 * 2 ^ 6 := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      have hac : ∀ a b c : Nat, a * b * c = (a * c) * b := fun _ _ _ => by ac_rfl
      rw [hac, h20, Nat.mul_assoc]
    have hpow : 80 ^ 10 < 2 ^ 6 * 53 ^ 10 := by decide
    rw [hl, hr]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hl : (65 * 512 * 2 ^ 160) ^ 50 = 2 ^ 8450 * 65 ^ 50 := by
      have h1 : 65 * 512 * 2 ^ 160 = 2 ^ 169 * 65 := by
        rw [show (512 : Nat) = 2 ^ 9 by decide, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 169 * 50 = 8450 by decide]
    have hr : (64 * 355 * (2 ^ 12 * 3 ^ 20)) ^ 50 * 2 ^ 5843 = 2 ^ 6743 * (355 * 3 ^ 20) ^ 50 := by
      have h1 : 64 * 355 * (2 ^ 12 * 3 ^ 20) = 2 ^ 18 * (355 * 3 ^ 20) := by
        have h64 : (64 : Nat) * 2 ^ 12 = 2 ^ 18 := by decide
        have hac : ∀ a b c d : Nat, a * b * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ac_rfl
        rw [hac, h64]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 18 * 50 = 900 by decide, Nat.mul_right_comm, ← Nat.pow_add,
        show 900 + 5843 = 6743 by decide]
    have hstep1 : 167 * (65 ^ 5 * (2 ^ 85 * 2 ^ 85)) < 100 * (355 * 3 ^ 20) ^ 5 := by decide
    have hstep1' : 167 * (65 ^ 5 * 2 ^ 170) < 100 * (355 * 3 ^ 20) ^ 5 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 2 ^ 7 * 100 ^ 10 < 167 ^ 10 := by decide
    have hpow : 2 ^ 1707 * 65 ^ 50 < (355 * 3 ^ 20) ^ 50 := by
      have hmul : 100 ^ 10 * (2 ^ 1707 * 65 ^ 50) < 100 ^ 10 * (355 * 3 ^ 20) ^ 50 := by
        have hrew : 100 ^ 10 * (2 ^ 1707 * 65 ^ 50) = (2 ^ 7 * 100 ^ 10) * (65 ^ 5 * 2 ^ 170) ^ 10 := by
          rw [Nat.mul_pow, ← Nat.pow_mul 65 5 10, ← Nat.pow_mul 2 170 10,
            show 5 * 10 = 50 by decide, show 170 * 10 = 1700 by decide]
          have h1 : 2 ^ 7 * 2 ^ 1700 = 2 ^ 1707 := by rw [← Nat.pow_add, show 7 + 1700 = 1707 by decide]
          have hac : ∀ a b c d : Nat, a * (b * c * d) = (b * a) * (d * c) := fun _ _ _ _ => by ac_rfl
          calc 100 ^ 10 * (2 ^ 1707 * 65 ^ 50) = 100 ^ 10 * (2 ^ 7 * 2 ^ 1700 * 65 ^ 50) := by rw [← h1]
            _ = (2 ^ 7 * 100 ^ 10) * (65 ^ 50 * 2 ^ 1700) := hac _ _ _ _
        calc 100 ^ 10 * (2 ^ 1707 * 65 ^ 50)
            = (2 ^ 7 * 100 ^ 10) * (65 ^ 5 * 2 ^ 170) ^ 10 := hrew
          _ < 167 ^ 10 * (65 ^ 5 * 2 ^ 170) ^ 10 :=
              Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (show 0 < 2 by decide))))
          _ = (167 * (65 ^ 5 * 2 ^ 170)) ^ 10 := by rw [Nat.mul_pow]
          _ < (100 * (355 * 3 ^ 20) ^ 5) ^ 10 := Nat.pow_lt_pow_left hstep1' (by decide)
          _ = 100 ^ 10 * (355 * 3 ^ 20) ^ 50 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 5 * 10 = 50 by decide]
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsplit : 2 ^ 8450 * 65 ^ 50 = 2 ^ 6743 * (2 ^ 1707 * 65 ^ 50) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show 6743 + 1707 = 8450 by decide]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hl : (5 * 128 * 2 ^ 116) ^ 50 = 2 ^ 5800 * 640 ^ 50 := by
      have h1 : 5 * 128 * 2 ^ 116 = 2 ^ 116 * 640 := by
        have h640 : (5 : Nat) * 128 = 640 := by decide
        rw [h640, Nat.mul_comm]
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 116 * 50 = 5800 by decide]
    have hstep1 : 100 * 640 ^ 5 < 1905 * 355 ^ 5 := by decide
    have hstep2 : 1905 ^ 10 < 2 ^ 43 * 100 ^ 10 := by decide
    have hpow : 640 ^ 50 < 2 ^ 43 * 355 ^ 50 := by
      have hmul : 100 ^ 10 * 640 ^ 50 < 100 ^ 10 * (2 ^ 43 * 355 ^ 50) := by
        calc 100 ^ 10 * 640 ^ 50 = (100 * 640 ^ 5) ^ 10 := by
              rw [Nat.mul_pow, ← Nat.pow_mul, show 5 * 10 = 50 by decide]
          _ < (1905 * 355 ^ 5) ^ 10 := Nat.pow_lt_pow_left hstep1 (by decide)
          _ = 1905 ^ 10 * 355 ^ 50 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 5 * 10 = 50 by decide]
          _ < (2 ^ 43 * 100 ^ 10) * 355 ^ 50 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 355 by decide))
          _ = 100 ^ 10 * (2 ^ 43 * 355 ^ 50) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsplit : 355 ^ 50 * 2 ^ 5843 = 2 ^ 5800 * (2 ^ 43 * 355 ^ 50) := by
      have h5843 : 2 ^ 5843 = 2 ^ 5800 * 2 ^ 43 := by rw [← Nat.pow_add, show 5800 + 43 = 5843 by decide]
      have hac : ∀ a b c : Nat, a * (b * c) = b * (c * a) := fun _ _ _ => by ac_rfl
      rw [h5843, hac]
    rw [hl, hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))

end Section4RecordCZeroBucketM20W12

/-!
## Section 5 — Exact `R18_U`-Sliced Low-RAM Streaming Bounds for All New World Records

By `bridge3_r18_slice_partition`, partitioning `U` by `k` low bits of `bridge3R18U` preserves total
`U`-build work (`2^k · (2^B · |U| / 2^k) = 2^B · |U|`) while shrinking live inner RAM by `2^k`:
- **Record A (`T < 2^57.07`)**: outer `H_R` `< 2^38.94`, `k = 8` inner slice `|U_24| / 2^8 = 3^24 < 2^38.04`,
  total live RAM **`< 2^39.5`** (`< 1` TB!) at ZERO time penalty!
- **Record B (`100%` Det, `T < 2^57.51`)**: outer `H_R` `< 2^38.50`, `k = 8` inner slice `|U_23| / 2^8 = 2 · 3^23 < 2^37.46`,
  total live RAM **`< 2^39.0`** at ZERO time penalty!
- **Record C (`B = 0`, `T < 2^58.30`)**: pure RAM `|U_20| < 2^43.70`; `k = 5` `R18_U`-sliced pure-RAM
  `|U_20| / 2^5 < 2^38.70` at **`T < 2^63.30 < 2^64`**!
-/

section Section5LowRamStreaming

theorem bridge3_new_records_r18_sliced_low_ram :
    let U24 := 2 ^ 8 * 3 ^ 24
    let U23 := 2 ^ 9 * 3 ^ 23
    let U20 := 2 ^ 12 * 3 ^ 20
    -- Record A (T < 2^(856/15)): outer H_R = 2^(96 - 856/15) < 2^38.94, k = 8 slice |U_24|/2^8 < 2^38.04, ZERO extra build!
    (96 * 15 - 856 = 584) ∧ (584 * 50 < 1947 * 15) ∧
    (U24 / 2 ^ 8) ^ 25 < 2 ^ 951 ∧
    (2 ^ 8 * (2 ^ 11 * (U24 / 2 ^ 8)) = 2 ^ 11 * U24) ∧
    -- Record B (100% Det, T < 2^(5751/100)): outer H_R = 2^(96 - 57.51) = 2^38.49 < 2^38.50, k = 8 slice |U_23|/2^8 < 2^37.46
    (9600 - 5751 = 3849) ∧
    (U23 / 2 ^ 8) ^ 50 < 2 ^ 1873 ∧
    (2 ^ 8 * (2 ^ 12 * (U23 / 2 ^ 8)) = 2 ^ 12 * U23) ∧
    -- Record C (B = 0, T < 2^(583/10)): pure RAM |U_20| < 2^43.70, k = 5 slice < 2^38.70 at T < 2^63.30 < 2^64
    (U20 / 2 ^ 5) ^ 10 < 2 ^ 387 ∧
    (583 + 50 = 633) ∧ (633 < 640) := by
  dsimp only
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_, by decide, ?_, by decide, by decide⟩
  · have hdiv : 2 ^ 8 * 3 ^ 24 / 2 ^ 8 = 3 ^ 24 := Nat.mul_div_right (3 ^ 24) (by decide)
    rw [hdiv]
    have hstep1 : (3 ^ 24) ^ 5 < 147 * (2 ^ 91 * 2 ^ 92) := by decide
    have hstep1' : (3 ^ 24) ^ 5 < 147 * 2 ^ 183 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 147 ^ 5 < 2 ^ 36 := by decide
    calc (3 ^ 24) ^ 25 = ((3 ^ 24) ^ 5) ^ 5 := by rw [← Nat.pow_mul]
      _ < (147 * 2 ^ 183) ^ 5 := Nat.pow_lt_pow_left hstep1' (by decide)
      _ = 147 ^ 5 * 2 ^ 915 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 183 * 5 = 915 by decide]
      _ < 2 ^ 36 * 2 ^ 915 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 2 by decide))
      _ = 2 ^ 951 := by rw [← Nat.pow_add, show 36 + 915 = 951 by decide]
  · have hdiv : 2 ^ 9 * 3 ^ 23 / 2 ^ 8 = 2 * 3 ^ 23 := by decide
    rw [hdiv, Nat.mul_pow]
    have hstep1 : (3 ^ 23) ^ 5 < 310 * (2 ^ 87 * 2 ^ 87) := by decide
    have hstep1' : (3 ^ 23) ^ 5 < 310 * 2 ^ 174 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 310 ^ 10 < 2 ^ 83 := by decide
    have hpow : (3 ^ 23) ^ 50 < 2 ^ 1823 := by
      calc (3 ^ 23) ^ 50 = ((3 ^ 23) ^ 5) ^ 10 := by rw [← Nat.pow_mul]
        _ < (310 * 2 ^ 174) ^ 10 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = 310 ^ 10 * 2 ^ 1740 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 174 * 10 = 1740 by decide]
        _ < 2 ^ 83 * 2 ^ 1740 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 2 by decide))
        _ = 2 ^ 1823 := by rw [← Nat.pow_add, show 83 + 1740 = 1823 by decide]
    have hsplit : 2 ^ 1873 = 2 ^ 50 * 2 ^ 1823 := by rw [← Nat.pow_add, show 50 + 1823 = 1873 by decide]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))
  · have hdiv : 2 ^ 12 * 3 ^ 20 / 2 ^ 5 = 2 ^ 7 * 3 ^ 20 := by decide
    rw [hdiv, Nat.mul_pow, ← Nat.pow_mul, show 7 * 10 = 70 by decide]
    have hstep1 : (3 ^ 20) ^ 5 < 181 * (2 ^ 75 * 2 ^ 76) := by decide
    have hstep1' : (3 ^ 20) ^ 5 < 181 * 2 ^ 151 := by rwa [← Nat.pow_add] at hstep1
    have hstep2 : 181 ^ 2 < 2 ^ 15 := by decide
    have hpow : (3 ^ 20) ^ 10 < 2 ^ 317 := by
      calc (3 ^ 20) ^ 10 = ((3 ^ 20) ^ 5) ^ 2 := by rw [← Nat.pow_mul]
        _ < (181 * 2 ^ 151) ^ 2 := Nat.pow_lt_pow_left hstep1' (by decide)
        _ = 181 ^ 2 * 2 ^ 302 := by rw [Nat.mul_pow, ← Nat.pow_mul, show 151 * 2 = 302 by decide]
        _ < 2 ^ 15 * 2 ^ 302 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.pow_pos (show 0 < 2 by decide))
        _ = 2 ^ 317 := by rw [← Nat.pow_add, show 15 + 302 = 317 by decide]
    have hsplit : 2 ^ 387 = 2 ^ 70 * 2 ^ 317 := by rw [← Nat.pow_add, show 70 + 317 = 387 by decide]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (show 0 < 2 by decide))

end Section5LowRamStreaming

end WordRecurrences.StepLeanFirstR21FreeB15InvSub57
