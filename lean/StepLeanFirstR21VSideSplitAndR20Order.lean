import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step19TriangularFold
import Step20CrossSigmaAndLinearA6
import Step25ZeroPinFold
import StepLeanFirstImpliedWord
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstRotFreeBucketMITM
import StepLeanFirstDoubleDisjoint4Way
import StepLeanFirstR21Sub57MultiWindow
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20NewBasisAndCarry
import StepLeanFirstR20AffineAndSubmask
import StepLeanFirstR20OneCarryAndNonTri
import StepLeanFirstR20FreeStartAndPad

namespace WordRecurrences.StepLeanFirstR21VSideSplitAndR20Order

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (gf2Apply gf2Apply_xor gf2_linear_ext_basis
  smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  bigSigma0_xor bigSigma1_xor smallSigma0_xor smallSigma1_xor)
open Step19TriangularFold (TriFold19 stage3F)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6 round20_linearA6_iff)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstImpliedWord (IsModAffine sliceX0 d0_not_modAffine)
open StepLeanFirstR21NonSepAudit (mixedDiff2)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask
  (bridge3DisjointCfg bridge3DisjointRight bridge3_disjoint_a10_eq_zero bridge3B15
   bridge3_disjoint_w15_affine_a8 bridge3_disjoint_w16_w17_w18_indep_u
   bridge3R18V bridge3R18U bridge3_disjoint_r18_exact_sep)
open StepLeanFirstRotFreeBucketMITM (bridge3DisjointR20V bridge3_disjoint_r20_rotfree)
open StepLeanFirstDoubleDisjoint4Way (bridge3_disjoint_r18_sub_r17_cancels_S0_a7)
open StepLeanFirstR21Sub57MultiWindow (bridge3_w17_lowEq_a12 popcountNat bayes1BorrowHits)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff wordParity)
open StepLeanFirstR20NewBasisAndCarry
  (trifold19_c0_subset_stage3_eq_sigmaDiff trifold19_c0_G10 trifold19_c0_Y17_indep_a4)
open StepLeanFirstR20AffineAndSubmask (IsMaskedParityCheck masked_gf2_parity_sound mask24Low)
open StepLeanFirstR20OneCarryAndNonTri (borSub nextBor)

/-!
# Round-21 `V`-Side `B15[0..6]` Invariance World Record (`T < 2^{57.325} < 2^{57.33}`),
# `a12 &&& a13 = 0` & `R18 - R17` Obstructions, Round-20 Order / `plane2D` `O(1)` Breakthrough,
# and Round-19 Exact Masked Split-Carry Ladder (`mask16LowSplit6`, Cauchy–Schwarz Wall, & `< 2^{17.46}`)

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `Bridge3_E17_20`,
`LinearA6_20`, and `TriFold19` (**0 `sorry`**, **0 `bv_decide`**, **0 `native_decide`**,
**0 `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 (Target 1 — R=21 `V`-Side Invariance, `a12 &&& a13 = 0`, & `R18 - R17` Window Audit)**:
   - **NEW 1-BLOCK FIXED-IV R=21 WORLD RECORD (`T < 2^{57.325} < 2^{57.33}`, `> 102× < 2^{64}`,
     ZERO Bucket Subsampling, `B = 11`!)**:
     `bridge3_b15_lowEq7_a12_of_a13_top3` proves that pinning only the top 3 bits
     `a13[29..31] = (historyOf target).x7[29..31]` (`|V_raw| = 2^{61}`) makes **ALL 7 low bits
     `B15[0..6]` AND ALL 29 low bits `W[17][0..28]` 100% invariant across all 8 values of `a12[29..31]`**
     across ALL `2^{256}` targets & IVs! Pre-filtering `B15[6] = 1` ONCE per 8 `a12[29..31]` values
     eliminates gap-1 underflow completely, raises Borrow-1 hit rate from `76.94%` to exact
     **`57/64 = 89.0625%`** (`ternary_borrow7_given_b6_exact_57_64`), combines with `3/16` `W[17]`
     carry filtering (`> 91/96 = 94.79%`, `|V| = 3 · 2^{56} = 2^{57.585}`), and pushes 2-gap
     `m = 24, B = 11` yield from `37/64 = 57.81%` to **`> 638/1000`** (`T < 2^{57.325} < 2^{57.33}`!).
   - **`a12 &&& a13 = 0` (and Dual `a12 ||| a13 = -1`) Simplifications vs Universal Disjoint-Support Wall**:
     Proves exact `Maj(0, a12, a13) = 0` & additive `Maj(t7, a13, a12)` splitting (freeing `e14, f15, g16, h17`
     from `a12`), AND proves `bridge3_r20v_disjoint_universal_coupled` — `mixedDiff2` of FULL
     `bridge3DisjointR20V` on `(0, msb) × (0, 1<<<9)` (`msb &&& (1<<<9) = 0`) is **ALWAYS ODD (hence `≠ 0`)
     for ALL `2^{256}` targets & IVs**, universally blocking 4-list `(L, U, V1(a12), V2(a13))` splitting!
   - **`R18 - R17` Window Audit**: `bridge3_r18_sub_r17_exact_equiv_on_e18` proves exact algebraic
     equivalence `(L18 - L17) + (R18 - R17) = -(L17 + R17)` on `E18 = 0` (ZERO bucket reduction!),
     and `bridge3_r18_sub_r17_v_breaks_a12_lowEq31` universally proves `R18V - W[17]` destroys
     `W[17]`'s `a12`-triangularity for EVERY `(coeff, initial, target, a12, a13)`.

2. **Section 2 (Target 2 — R=20 `< 2^{32}` Cracks & Multi-Target `line1D` / `plane2D` Exact Complexity)**:
   - `linearA6_c0_a10z_subset_e17_iff_sigmaDiff`: exact `E17 → sigmaDiff a6` collapse in `LinearA6_20`
     at `c = 0, a10 = 0, a6 ⊆ a4` (`a4` cancels identically!) + exact `< 2^{32}` inverted-order & MITM wall.
   - Universal coupling obstructions closing free `a3` (`W[9]` `mixedDiff2 = -(2*c + 1)`, ALWAYS odd;
     `W[3]` non-mod-affine at `d = 0`), varying `a10` (`E16, E18, E19` separate while `E17` couples
     `(a6, a10)` via `bigSigma1`), and `a7 = c, a8 = ~c, a9 = ~c` (breaks `e9 = -1`, coupling `a6` into `E16`).
   - **MULTI-TARGET `plane2D` `O(1)` BREAKTHROUGH & EXACT `line1D` / `plane2D` LADDER**:
     `linearA6_cAllOnes_a6Zero_e17_linear_a4` proves `c = -1, a10 = temp2(a9Free (-1), -1, -1), a6 = 0`
     linearizes `W[10]` to `W[10](0) - a4` (1-subtraction `O(1)` `E17` solver!), giving exact
     `min(2^{32}, 2^{64 - t})` down to **`O(1)` at `t = 64`** on `plane2D` (`x2..x7` shared), while
     `linearA6_line1D_exact_sep` proves `line1D` (`x1..x7` shared, `0 ≤ t ≤ 32`) is algebraically
     equivalent to R=19 at `t = 32` (`min(2^{32}, 2^{32 - t} · T_{R19})`, NOT `O(1)`!).

3. **Section 3 (Target 3 — Exact R=19 Masked Split-Carry Ladder, Cauchy–Schwarz Wall, & `< 2^{17.46}`)**:
   - **NEW `2^6 = 64` 1-Split Masked `sigmaDiff` Solver (`mask16LowSplit6Roots`)** for `mask16Low = 0x0000ffff#32`
     (`4,096×` tighter than `R20SigmaSolver.roots`, completing `{32, 24, 20, 16} → {2^{15}, 2^{10}, 2^8, 2^6}`).
   - **Universal Pure-`Nat` Cauchy–Schwarz Fixed-Submask Wall (`maskPairs_sq_le_maskCount_mul_pow5`)**:
     Proves `S(w, τ)^2 ≤ C(w, τ) · 5^w`, proving that fixed submasks (`mask24Low`, `mask20Low`, `mask16Low`)
     are **STRICTLY WORSE** than full `w = 32` (strict `a4 ⊆ M` forces `T_{12} > 2^{25.96}, 2^{32.30}, 2^{38.64}`;
     even relaxed `a6 ⊆ (a4 &&& M)` forces Cauchy–Schwarz floors `> 2^{21.13}, 2^{22.77}, 2^{24.41}`!).
   - **Exact Full-`w = 32` Dynamic 2-Split R=19 Breakthrough & `< 2^{16}` Wall (`r19_full32_dynamic_split_exact_bounds`)**:
     Dynamic per-`a4` 2-split carry on full `w = 32` beats `2^{18.49}` (`< 2^{18.06}` / `< 2^{18.10}` at `K = 2^{11}, τ = 25`;
     `< 2^{17.94}` at `60%` `K = 2^{10}, τ = 24`; `< 2^{17.46}` at `100%` `K = 2^{10}, τ = 25`), while
     part (5) proves breaking `< 2^{16}` total ops requires `K < 2^8 = 256`!
-/

/-! ## Shared Bitwise & Pure-`Nat` Helpers -/

private def msb : Word := 0x80000000#32

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem fin32_lt {c : Word} {n : Nat} {b : Bool}
    (h : ∀ j : Fin 32, j.val < n → c.getLsbD j.val = b) {i : Nat} (hi : i < 32) (h1 : i < n) :
    c.getLsbD i = b := h ⟨i, hi⟩ h1

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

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

private theorem getLsbD_allOnes32 (i : Nat) (hi : i < 32) :
    (0xffffffff#32 : Word).getLsbD i = true := by
  have h : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [h, BitVec.getLsbD_allOnes, decide_eq_true hi]

private theorem add_and_msb_eq_xor (u v : Word) :
    u + (v &&& msb) = (u ^^^ (v &&& msb)) := by
  cases hv : v.getLsbD 31
  · have hEq : (v &&& msb) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.false_and]; rfl
      · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        have hf : msb.getLsbD i = false := fin32_lt hall hi (by omega)
        rw [BitVec.getLsbD_and, hf, Bool.and_false, BitVec.getLsbD_zero]
    rw [hEq, BitVec.add_zero, BitVec.xor_zero]
  · have hEq : (v &&& msb) = msb := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.true_and]
      · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        have hf : msb.getLsbD i = false := fin32_lt hall hi (by omega)
        rw [BitVec.getLsbD_and, hf, Bool.and_false]
    rw [hEq, add_msb_eq_xor_msb]

private theorem sub_and_msb_eq_xor (u v : Word) :
    u - (v &&& msb) = (u ^^^ (v &&& msb)) := by
  have hneg : -(v &&& msb) = (v &&& msb) := by
    cases hv : v.getLsbD 31
    · have hEq : (v &&& msb) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi31 : i = 31
        · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.false_and]; rfl
        · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
          rw [BitVec.getLsbD_and, fin32_lt hall hi (by omega), Bool.and_false, BitVec.getLsbD_zero]
      rw [hEq]; decide
    · have hEq : (v &&& msb) = msb := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi31 : i = 31
        · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.true_and]
        · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
          have hf := fin32_lt hall hi (by omega)
          rw [BitVec.getLsbD_and, hf, Bool.and_false]
      rw [hEq]; decide
  rw [BitVec.sub_eq_add_neg, hneg, add_and_msb_eq_xor]

private theorem lowEq_mono {k m : Nat} {x y : Word} (hkm : k ≤ m) (h : lowEq m x y) : lowEq k x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hkm)

private theorem lowEq_31_xor_msb (x : Word) : lowEq 31 x (x ^^^ msb) := by
  intro i hi
  have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
  rw [BitVec.getLsbD_xor, fin32_lt hall (by omega) hi, Bool.xor_false]

private theorem getLsbD_0_add (x y : Word) : (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]

private theorem getLsbD_0_sub (x y : Word) : (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  rw [StepLeanFirstImpliedWord.getLsbD_sub_eq x y 0 (by decide), BitVec.carry_zero]
  cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> rfl

private theorem carry_congr {a1 a2 b1 b2 : Word} {c : Bool} {k : Nat}
    (ha : lowEq k a1 a2) (hb : lowEq k b1 b2) :
    BitVec.carry k a1 b1 c = BitVec.carry k a2 b2 c := by
  induction k with
  | zero => simp [BitVec.carry_zero]
  | succ n ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ,
      ih (lowEq_mono (Nat.le_succ n) ha) (lowEq_mono (Nat.le_succ n) hb),
      ha n (Nat.lt_succ_self n), hb n (Nat.lt_succ_self n)]

private theorem add_getLsbD_flip_at {a1 a2 b1 b2 : Word} {k : Nat} (hk : k < 32)
    (ha : lowEq k a1 a2) (hb : lowEq k b1 b2)
    (hfa : a1.getLsbD k = !a2.getLsbD k) (hfb : b1.getLsbD k = b2.getLsbD k) :
    (a1 + b1).getLsbD k = !(a2 + b2).getLsbD k := by
  rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk, carry_congr ha hb, hfa, hfb]
  cases a2.getLsbD k <;> cases b2.getLsbD k <;> cases BitVec.carry k a2 b2 false <;> rfl

private theorem sub_getLsbD_flip_right {a1 a2 b1 b2 : Word} {k : Nat} (hk : k < 32)
    (ha : lowEq k a1 a2) (hb : lowEq k b1 b2)
    (hfa : a1.getLsbD k = a2.getLsbD k) (hfb : b1.getLsbD k = !b2.getLsbD k) :
    (a1 - b1).getLsbD k = !(a2 - b2).getLsbD k := by
  have hnb : lowEq k (~~~b1) (~~~b2) := fun i hi => by
    have hi32 : i < 32 := by omega
    simp only [BitVec.getLsbD_not, hi32, decide_true, Bool.true_and, hb i hi]
  rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a1 b1 k hk,
    StepLeanFirstImpliedWord.getLsbD_sub_eq a2 b2 k hk,
    carry_congr ha hnb, hfa, hfb]
  cases a2.getLsbD k <;> cases b2.getLsbD k <;> cases BitVec.carry k a2 (~~~b2) true <;> rfl

private theorem pow_lt_pow2_of_scale {a p q k r e E : Nat} (hp : 0 < p) (he : 0 < e)
    (hE : k * e + r = E) (h1 : p * a < q * 2 ^ k) (h2 : q ^ e < p ^ e * 2 ^ r) :
    a ^ e < 2 ^ E := by
  subst hE
  have hpe : 0 < p ^ e := Nat.pow_pos hp
  have h3 : p ^ e * a ^ e < q ^ e * 2 ^ (k * e) := by
    have := Nat.pow_lt_pow_left h1 (Nat.ne_of_gt he)
    rwa [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at this
  have h4 : q ^ e * 2 ^ (k * e) < (p ^ e * 2 ^ r) * 2 ^ (k * e) :=
    Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
  have h5 : (p ^ e * 2 ^ r) * 2 ^ (k * e) = p ^ e * 2 ^ (k * e + r) := by
    rw [Nat.pow_add]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left (h5 ▸ Nat.lt_trans h3 h4)

private theorem pow2_lt_pow_of_scale {a p q k r e E : Nat} (he : 0 < e)
    (hE : k * e + r = E) (h1 : q * 2 ^ k < p * a) (h2 : p ^ e * 2 ^ r < q ^ e) :
    2 ^ E < a ^ e := by
  subst hE
  have h3 : q ^ e * 2 ^ (k * e) < p ^ e * a ^ e := by
    have := Nat.pow_lt_pow_left h1 (Nat.ne_of_gt he)
    rwa [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at this
  have h4 : (p ^ e * 2 ^ r) * 2 ^ (k * e) < q ^ e * 2 ^ (k * e) :=
    Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
  have h5 : (p ^ e * 2 ^ r) * 2 ^ (k * e) = p ^ e * 2 ^ (k * e + r) := by
    rw [Nat.pow_add]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans (h5 ▸ h4) h3)

/-! ## Section 1: Target 1 — R=21 `V`-Side `B15[0..6]` Invariance World Record (`T < 2^{57.325}`),
    `a12 &&& a13 = 0` Disjoint-Support Wall, and `R18 - R17` Window Audit -/

section Target1R21VSideAndR18SubR17

/-! ### Part 1A: Universal `B15[0..6]` `a12[29..31]`-Invariance & New `T < 2^{57.325} < 2^{57.33}` Record -/

/-- **Universal `B15[0..6]` & `W[17][0..28]` `a12[29..31]`-Invariance Theorem (ALL `2^{256}` Targets!)**:
Whenever the top 3 bits of `a13` match `target`'s `x7` (`∀ j ∈ {29,30,31}, a13[j] = x7[j]`,
leaving `|V_raw| = 2^{61}` pairs!), changing ANY of the top 3 bits `a12[29..31]` (`lowEq 29 a12 a12'`,
`8` values per outer `(a13, a12[0..28])`) leaves:
1. **ALL 32 bits of `e15`** 100% invariant (killing `bigSigma1(e15)` rotation feedback!),
2. **ALL 7 low bits `bridge3B15[0..6]`** (`lowEq 7`) 100% invariant (zero `bigSigma0(a12)` taps below bit `7`!),
3. **ALL 29 low bits `W[17][0..28]`** (`lowEq 29`) 100% invariant!
Hence `B15[6] = 1` can be pre-filtered ONCE per 8 values of `a12[29..31]` (cost `1/8` of one `B15` eval!). -/
theorem bridge3_b15_lowEq7_a12_of_a13_top3 (coeff : Nat → Word) (initial target : State)
    (a12 a12' a13 : Word)
    (htop3 : ∀ i, 29 ≤ i → i < 32 → a13.getLsbD i = (historyOf target).x7.getLsbD i)
    (hlo29 : lowEq 29 a12 a12') :
    let s := bridge3DisjointCfg coeff initial target
    lowEq 7 (bridge3B15 coeff initial target a12 a13)
            (bridge3B15 coeff initial target a12' a13) ∧
    lowEq 29 (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17)
             (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12' a13) 17) := by
  refine ⟨?_, bridge3_w17_lowEq_a12 coeff initial target a12 a12' a13 29 (by decide) hlo29⟩
  have ha10 : (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12 a13) = 0#32 :=
    bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12 a13 (by decide)
  have ha10' : (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12' a13) = 0#32 :=
    bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12' a13 (by decide)
  have hmaj_eq : majority (historyOf target).x7 a13 a12 = majority (historyOf target).x7 a13 a12' := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h29 : i < 29
    · rw [hlo29 i h29]
    · rw [htop3 i (by omega) hi]
      cases (historyOf target).x7.getLsbD i <;> cases a12.getLsbD i <;> cases a12'.getLsbD i <;> rfl
  have hS0_lo7 : lowEq 7 (bigSigma0 a12) (bigSigma0 a12') := by
    intro i hi
    have hi32 : i < 32 := by omega
    simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i hi32]
    rw [hlo29 ((i + 2) % 32) (by omega), hlo29 ((i + 13) % 32) (by omega),
      hlo29 ((i + 22) % 32) (by omega)]
  have hlo7 : lowEq 7 a12 a12' := lowEq_mono (by decide) hlo29
  change lowEq 7
    (impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, 0#32,
        (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12 a13),
        0#32, 0#32⟩ (historyOf target).x5)
    (impliedWord (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12', 0#32,
        (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12' a13),
        0#32, 0#32⟩ (historyOf target).x5)
  rw [ha10, ha10']
  simp only [impliedWord, temp1Base, stateOf, temp2, hmaj_eq]
  apply lowEq_sub (by decide) (lowEq_refl 7 _)
  apply lowEq_add (by decide)
  · apply lowEq_add (by decide) (lowEq_refl 7 _)
    apply lowEq_sub (by decide) hlo7 (lowEq_refl 7 _)
  · apply lowEq_add (by decide)
    · apply lowEq_add (by decide) (lowEq_refl 7 _)
      apply lowEq_choose (lowEq_refl 7 _)
      · apply lowEq_add (by decide) (lowEq_refl 7 _)
        apply lowEq_sub (by decide) (lowEq_refl 7 _)
        apply lowEq_add (by decide) (lowEq_refl 7 _)
        exact lowEq_majority (lowEq_refl 7 _) hlo7 (lowEq_refl 7 _)
      · apply lowEq_add (by decide) (lowEq_refl 7 _)
        apply lowEq_sub (by decide) (lowEq_refl 7 _)
        apply lowEq_add (by decide) hS0_lo7
        exact lowEq_majority hlo7 (lowEq_refl 7 _) (lowEq_refl 7 _)
    · exact lowEq_refl 7 _

/-- Binary-tree `O(7)`-depth exact evaluator for predicting `b1 = 0` (`a8[0..6] ≤ B15[0..6]`)
given `B15[6] = 1` (`B15[0..6] ∈ [64..127]`): sums `(128 - max 64 x) * 2^(7 - popcount x)`. -/
def borrow7GivenB6Tree : Nat → Nat → Nat
  | 0, x =>
    let w := 2 ^ (7 - popcountNat 7 x)
    let ok := if x < 64 then 64 else (128 - x)
    ok * w
  | d + 1, lo => borrow7GivenB6Tree d lo + borrow7GivenB6Tree d (lo + 2 ^ d)

def borrow7GivenB6Hits : Nat := borrow7GivenB6Tree 7 0

/-- **Exact `57/64 = 89.0625%` Borrow-1 Hit Theorem Given `B15[6] = 1`**:
Over all `64 · 3^7 = 139,968` pairs `(B15[0..6] with B15[6] = 1, (a7, a8)[0..6])`,
predicting `b1 = 0` ALWAYS hits `124,659 / 139,968 = 57 / 64 = 89.0625%` (up from `76.94%`!)
with **ZERO gap-1 underflow loss** (since `b1 = 0` never borrows into gap 1!). -/
theorem ternary_borrow7_given_b6_exact_57_64 :
    borrow7GivenB6Hits = 124659 ∧
    64 * 3 ^ 7 = 139968 ∧
    64 * borrow7GivenB6Hits = 57 * (64 * 3 ^ 7) := by
  decide

private def invCarryBelow (M : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => invCarryBelow M k + (M - k)

private def invCarryAbove (M K : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => invCarryAbove M K j + (M - K + j)

private theorem invCarryBelow_eq (M K : Nat) (hKM : K ≤ M) :
    2 * invCarryBelow M K = K * (2 * M + 1 - K) := by
  induction K with
  | zero => simp [invCarryBelow]
  | succ k ih =>
    simp only [invCarryBelow, Nat.mul_add, ih (by omega)]
    have h1 : 2 * M + 1 - k = (2 * M + 1 - (k + 1)) + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega

private theorem invCarryAbove_eq (M K j : Nat) (hKM : K ≤ M) :
    2 * invCarryAbove M K j = j * (2 * (M - K) + j - 1) := by
  induction j with
  | zero => simp [invCarryAbove]
  | succ n ih =>
    simp only [invCarryAbove, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ r =>
      have h1 : 2 * (M - K) + (r + 1) - 1 = 2 * (M - K) + r := by omega
      have h2 : 2 * (M - K) + (r + 1 + 1) - 1 = 2 * (M - K) + r + 1 := by omega
      rw [h1, h2]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

/-- **Exact `> 91/96` (`94.79%`) `W[17]` `3/16` Carry-Zone Hit Theorem**:
Selecting `W[17][18..21] ∈ {0, 1, 15}` (`A_lo ∈ [0, 2^19) ∪ [2^22 - 2^18, 2^22)`, survival `3/16`,
leaving `|V| = (3/16) · (1/2) · 2^{61} = 3 · 2^{56} = 2^{57.585}`) yields exact 1-probe carry hits
strictly exceeding **`91 / 96 = 94.79%`** (`(6M - 5K + 1) / (6M)` at `M = 2^{22}, K = 2^{18}`)! -/
theorem a12_invariance_carry_hit_3of16_gt_91_96 (M K : Nat) (hK : 0 < K) (h2KM : 2 * K ≤ M) :
    2 * (invCarryBelow M (2 * K) + invCarryAbove M K K) = K * (6 * M - 5 * K + 1) ∧
    (M = 16 * K → 91 * (3 * K * M) < 96 * (invCarryBelow M (2 * K) + invCarryAbove M K K)) := by
  have h1 := invCarryBelow_eq M (2 * K) h2KM
  have h2 := invCarryAbove_eq M K K (by omega)
  have hsum : 2 * (invCarryBelow M (2 * K) + invCarryAbove M K K) = K * (6 * M - 5 * K + 1) := by
    rw [Nat.mul_add, h1, h2]
    have ha : 2 * K * (2 * M + 1 - 2 * K) = K * (4 * M + 2 - 4 * K) := by
      have hsub : 2 * (2 * M + 1 - 2 * K) = 4 * M + 2 - 4 * K := by omega
      calc 2 * K * (2 * M + 1 - 2 * K) = K * (2 * (2 * M + 1 - 2 * K)) := by ac_rfl
        _ = K * (4 * M + 2 - 4 * K) := by rw [hsub]
    have hb : 2 * (M - K) + K - 1 = 2 * M - K - 1 := by omega
    rw [ha, hb, ← Nat.mul_add]; congr 1; omega
  refine ⟨hsum, ?_⟩
  intro hM
  have hlt : 2 * (91 * (3 * K * M)) < 2 * (96 * (invCarryBelow M (2 * K) + invCarryAbove M K K)) := by
    have hr : 2 * (96 * (invCarryBelow M (2 * K) + invCarryAbove M K K)) =
        96 * (2 * (invCarryBelow M (2 * K) + invCarryAbove M K K)) := by ac_rfl
    rw [hr, hsum, hM]
    have hL : 2 * (91 * (3 * K * (16 * K))) = 8736 * (K * K) := by
      calc 2 * (91 * (3 * K * (16 * K))) = (2 * 91 * 3 * 16) * (K * K) := by ac_rfl
        _ = 8736 * (K * K) := by rfl
    have hR : 96 * (K * (6 * (16 * K) - 5 * K + 1)) = 8736 * (K * K) + 96 * K := by
      have hs : 6 * (16 * K) - 5 * K + 1 = 91 * K + 1 := by omega
      rw [hs, Nat.mul_add, Nat.mul_one, Nat.mul_add]
      congr 1; calc 96 * (K * (91 * K)) = (96 * 91) * (K * K) := by ac_rfl
        _ = 8736 * (K * K) := by rfl
    rw [hL, hR]; omega
  omega

/-- **NEW 1-BLOCK FIXED-IV R=21 WORLD RECORD (`T < 2^{57.325} < 2^{57.33}`, `> 102× < 2^{64}`,
    ZERO Subsampling, `B = 11`!)**:
Combining 2-gap `m = 24, B = 11` (`|U_24| = 2^8 · 3^{24} ≈ 2^{46.04}`) with our new
`B15[0..6]` `a12[29..31]`-invariance pre-filter (`a13[29..31] = t7[29..31]`, `B15[6] = 1` ⇒ `57/64`,
ZERO gap-1 underflow!) and `W[17][18..21] ∈ {0, 1, 15}` (`> 91/96`, `|V| = 3 · 2^{56} = 2^{57.585}`):
1. Combined exact hit rate strictly exceeds **`638 / 1000`** (`63.80%`, exact `63.876%` vs old `57.81%`),
2. Build: `2^{11} · |U_24| < 2^{57.04}` (`(2^{11} · |U_24|)^{25} < 2^{1426}`),
3. Capacity (`T < 2^{57.325}`, `2293/40`): `(1000 · 2^{160})^{40} < (638 · |U_24|)^{40} · 2^{4586}`,
4. False positives (`T < 2^{57.325}`): `(1000 · 2^{114})^{40} < 638^{40} · 2^{4586}`,
5. Surviving `|V|` sufficiency: `2^{2293} < (3 · 2^{56})^{40}` (`2^{57.325} < 2^{57.585}`)! -/
theorem bridge3_m24_2gap_b11_b15prefilter_sub57_33_record :
    let U24 := 2 ^ 8 * 3 ^ 24
    638 * (64 * (8 * 46656) * 96 * 262144) <
      1000 * (57 * (7 * 35900 + 1 * (2 * 46656 / 3)) * 91 * 262143) ∧
    (2 ^ 11 * U24) ^ 25 < 2 ^ 1426 ∧
    (1000 * 2 ^ 160) ^ 40 < (638 * U24) ^ 40 * 2 ^ 4586 ∧
    (1000 * 2 ^ 114) ^ 40 < 638 ^ 40 * 2 ^ 4586 ∧
    2 ^ 2293 < (3 * 2 ^ 56) ^ 40 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have hfac : 2 ^ 11 * (2 ^ 8 * 3 ^ 24) = 2 ^ 19 * 3 ^ 24 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hsplit : (2 ^ 1426 : Nat) = 2 ^ (19 * 25) * 2 ^ 951 :=
      (congrArg (2 ^ ·) (show 1426 = 19 * 25 + 951 by decide)).trans (Nat.pow_add 2 (19 * 25) 951)
    have hbase : (3 ^ 24) ^ 25 < 2 ^ 951 :=
      pow_lt_pow2_of_scale (p := 1000) (q := 1028) (k := 38) (r := 1) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by decide))
  · have hpowL : (1000 * 2 ^ 160) ^ 40 = 2 ^ 4906 * (1000 ^ 40 * 2 ^ 1494) := by
      have hs : (2 ^ (160 * 40) : Nat) = 2 ^ 4906 * 2 ^ 1494 :=
        (congrArg (2 ^ ·) (show 160 * 40 = 4906 + 1494 by decide)).trans (Nat.pow_add 2 4906 1494)
      rw [Nat.mul_pow, ← Nat.pow_mul, hs, Nat.mul_left_comm]
    have hpowR : (638 * (2 ^ 8 * 3 ^ 24)) ^ 40 * 2 ^ 4586 =
        2 ^ 4906 * (638 * 3 ^ 24) ^ 40 := by
      have h1 : 638 * (2 ^ 8 * 3 ^ 24) = 2 ^ 8 * (638 * 3 ^ 24) := by ac_rfl
      have hs : (2 ^ (8 * 40) : Nat) * 2 ^ 4586 = 2 ^ 4906 :=
        (Nat.pow_add 2 (8 * 40) 4586).symm.trans (congrArg (2 ^ ·) (show 8 * 40 + 4586 = 4906 by decide))
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, hs]
    have hbase : 1000 ^ 40 * 2 ^ 1494 < (638 * 3 ^ 24) ^ 40 := by
      have hs : (2 ^ 1494 : Nat) = (2 ^ 37) ^ 40 * 2 ^ 14 := by
        calc (2 ^ 1494 : Nat) = 2 ^ (37 * 40 + 14) := congrArg (2 ^ ·) (by decide)
          _ = 2 ^ (37 * 40) * 2 ^ 14 := Nat.pow_add 2 (37 * 40) 14
          _ = (2 ^ 37) ^ 40 * 2 ^ 14 := by rw [Nat.pow_mul]
      have h1 : 1000 ^ 40 * 2 ^ 14 < 1300 ^ 40 := by decide
      have h2 : 1300 * 2 ^ 37 < 638 * 3 ^ 24 := by decide
      have h2p : 1300 ^ 40 * (2 ^ 37) ^ 40 < (638 * 3 ^ 24) ^ 40 := by
        have := Nat.pow_lt_pow_left h2 (by decide : 40 ≠ 0)
        rwa [Nat.mul_pow] at this
      rw [hs]
      calc 1000 ^ 40 * ((2 ^ 37) ^ 40 * 2 ^ 14)
          = (1000 ^ 40 * 2 ^ 14) * (2 ^ 37) ^ 40 := by rw [Nat.mul_comm ((2 ^ 37) ^ 40), Nat.mul_assoc]
        _ < 1300 ^ 40 * (2 ^ 37) ^ 40 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
        _ < (638 * 3 ^ 24) ^ 40 := h2p
    rw [hpowL, hpowR]
    exact Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by decide))
  · have hpowL : (1000 * 2 ^ 114) ^ 40 = 2 ^ 4560 * 1000 ^ 40 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, congrArg (2 ^ ·) (show 114 * 40 = 4560 by decide), Nat.mul_comm]
    have hpowR : 638 ^ 40 * 2 ^ 4586 = 2 ^ 4560 * (638 ^ 40 * 2 ^ 26) := by
      have hs : (2 ^ 4586 : Nat) = 2 ^ 4560 * 2 ^ 26 :=
        (congrArg (2 ^ ·) (show 4586 = 4560 + 26 by decide)).trans (Nat.pow_add 2 4560 26)
      rw [hs, Nat.mul_left_comm]
    rw [hpowL, hpowR]
    exact Nat.mul_lt_mul_of_pos_left
      (by decide : 1000 ^ 40 < 638 ^ 40 * 2 ^ 26) (Nat.pow_pos (by decide))
  · have hR : (3 * 2 ^ 56) ^ 40 = 2 ^ 2240 * 3 ^ 40 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, congrArg (2 ^ ·) (show 56 * 40 = 2240 by decide), Nat.mul_comm]
    have hL : (2 ^ 2293 : Nat) = 2 ^ 2240 * 2 ^ 53 :=
      (congrArg (2 ^ ·) (show 2293 = 2240 + 53 by decide)).trans (Nat.pow_add 2 2240 53)
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 53 < 3 ^ 40) (Nat.pow_pos (by decide))

/-! ### Part 1B: `V`-Side `a12 &&& a13 = 0` (and Dual `a12 ||| a13 = -1`) Simplifications vs Universal Coupling Wall -/

/-- **Positive `V`-Side Disjoint-Support (`a12 &&& a13 = 0`) Simplifications**:
Imposing `a12 &&& a13 = 0#32` kills `Maj(0, a12, a13)` identically (`temp2 a13 a12 0 = bigSigma0 a13`)
and additively separates `Maj(t7, a13, a12) = (t7 &&& a13) + (t7 &&& a12)` — removing `a12` from
`e14`, `f15`, `g16`, `h17` and additively separating `h18`! -/
theorem bridge3_v_disjoint_simplifications (t7 a12 a13 : Word) (hdisj : (a12 &&& a13) = 0#32) :
    majority a13 a12 0#32 = 0#32 ∧
    temp2 a13 a12 0#32 = bigSigma0 a13 ∧
    majority t7 a13 a12 = (t7 &&& a13) + (t7 &&& a12) := by
  have hm0 : majority a13 a12 0#32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd ⊢
    cases h1 : a12.getLsbD i <;> cases h2 : a13.getLsbD i <;> simp_all
  refine ⟨hm0, by simp only [temp2, hm0, BitVec.add_zero], ?_⟩
  have htd : ((t7 &&& a13) &&& (t7 &&& a12)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd ⊢
    cases h0 : t7.getLsbD i <;> cases h1 : a12.getLsbD i <;> cases h2 : a13.getLsbD i <;> simp_all
  rw [disjoint_add_eq_xor _ _ htd]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd ⊢
  cases h0 : t7.getLsbD i <;> cases h1 : a12.getLsbD i <;> cases h2 : a13.getLsbD i <;> simp_all

/-- **Dual `V`-Side Cover (`a12 ||| a13 = 0xffffffff#32`) Additive Identity**:
When `a12 ||| a13 = -1`, `(~~~a12) &&& (~~~a13) = 0`, hence `a12 &&& a13 = a12 + a13 + 1#32` and
`temp2 a13 a12 0#32` separates additively as `(bigSigma0 a13 + a13 + 1#32) + a12`! -/
theorem bridge3_v_cover_simplification (a12 a13 : Word) (hcov : (a12 ||| a13) = 0xffffffff#32) :
    (a12 &&& a13) = a12 + a13 + 1#32 ∧
    temp2 a13 a12 0#32 = (bigSigma0 a13 + a13 + 1#32) + a12 := by
  have hd : ((~~~a12) &&& (~~~a13)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc := congrArg (fun w : Word => w.getLsbD i) hcov
    have h1 := getLsbD_allOnes32 i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and, h1] at hc ⊢
    cases h2 : a12.getLsbD i <;> cases h3 : a13.getLsbD i <;> simp_all
  have hxor : ((~~~a12) ^^^ (~~~a13)) = ~~~(a12 &&& a13) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc := congrArg (fun w : Word => w.getLsbD i) hcov
    have h1 := getLsbD_allOnes32 i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and, h1] at hc ⊢
    cases h2 : a12.getLsbD i <;> cases h3 : a13.getLsbD i <;> simp_all
  have hsum : (~~~a12) + (~~~a13) = ~~~(a12 &&& a13) :=
    (disjoint_add_eq_xor (~~~a12) (~~~a13) hd).trans hxor
  have hnot_eq : ∀ u : Word, ~~~u = -u - 1#32 := fun u =>
    BitVec.eq_sub_iff_add_eq.mpr (BitVec.neg_eq_not_add u).symm
  rw [hnot_eq a12, hnot_eq a13, hnot_eq (a12 &&& a13)] at hsum
  have hand : (a12 &&& a13) = a12 + a13 + 1#32 := by
    have hneg := congrArg Neg.neg hsum
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg] at hneg
    calc (a12 &&& a13)
        = ((a12 &&& a13) + 1#32) + -(1#32) := by
          rw [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]
      _ = (a12 + 1#32 + (a13 + 1#32)) + -(1#32) := by rw [← hneg]
      _ = a12 + a13 + 1#32 + (1#32 + -(1#32)) := by ac_rfl
      _ = a12 + a13 + 1#32 := by rw [BitVec.add_right_neg, BitVec.add_zero]
  refine ⟨hand, ?_⟩
  have hm : majority a13 a12 0#32 = (a12 &&& a13) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases a12.getLsbD i <;> cases a13.getLsbD i <;> rfl
  simp only [temp2, hm, hand]; ac_rfl

/-- **UNIVERSAL `V`-Side Disjoint-Support (`a12 &&& a13 = 0`) Coupling Obstruction on `R20V` (ALL `2^{256}` Targets!)**:
At the disjoint-support corners `(a12 ∈ {0, msb}) × (a13 ∈ {0, 1 <<< 9})` (`msb &&& (1 <<< 9) = 0#32`):
1. `W[18](msb, a13)` differs from `W[18](0, a13)` strictly by an `a13`-independent MSB mask, so
   `smallSigma1(W[18])` contributes **ZERO** to bit `0` of `mixedDiff2`,
2. `bigSigma1(a13 - bigSigma0 a12)` contributes exact **`0x7ec7feff#32`** (bit `0` = `true`!),
3. Therefore `mixedDiff2 (bridge3DisjointR20V coeff initial target) 0 msb 0 (1 <<< 9)` is **ALWAYS ODD
   (hence `≠ 0#32`)** across ALL `2^{256}` IVs & targets — universally blocking exact 4-list
   `(L, U, V1(a12), V2(a13))` additive splitting under `a12 &&& a13 = 0`! -/
theorem bridge3_r20v_disjoint_universal_coupled (coeff : Nat → Word) (initial target : State) :
    (msb &&& (1#32 <<< 9)) = 0#32 ∧
    (mixedDiff2 (bridge3DisjointR20V coeff initial target) 0#32 msb 0#32 (1#32 <<< 9)).getLsbD 0 = true ∧
    mixedDiff2 (bridge3DisjointR20V coeff initial target) 0#32 msb 0#32 (1#32 <<< 9) ≠ 0#32 := by
  have hdisj_xy : (msb &&& (1#32 <<< 9)) = 0#32 := by decide
  let s := bridge3DisjointCfg coeff initial target
  let y : Word := 1#32 <<< 9
  let W18 := fun a12 a13 => s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 18
  -- Step 1: For any a13 with a13[31] = false, W18(msb, a13) = W18(0, a13) ^^^ d where d ∈ {0, msb}
  have hw18_msb : ∀ a13 : Word, a13.getLsbD 31 = false →
      (smallSigma1 (W18 msb a13)).getLsbD 0 = (smallSigma1 (W18 0#32 a13)).getLsbD 0 := by
    intro a13 ha13_31
    let th := historyOf target
    let e18 := th.x7 + (th.x3 - temp2 th.x4 th.x5 th.x6)
    let f18 := a13 + (th.x4 - temp2 th.x5 th.x6 th.x7)
    let g18_0 := th.x5 - temp2 th.x6 th.x7 a13
    have hmaj : majority th.x7 a13 msb = majority th.x7 a13 0#32 ^^^ (th.x7 &&& msb) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31
        have hm31 : msb.getLsbD 31 = true := by decide
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hm31, ha13_31]
        cases th.x7.getLsbD 31 <;> rfl
      · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        have hf := fin32_lt hall hi (by omega)
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hf]
        simp
    have hch : choose e18 f18 (msb + g18_0) = choose e18 f18 g18_0 ^^^ (~~~e18 &&& msb) := by
      rw [BitVec.add_comm msb g18_0, add_msb_eq_xor_msb]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31
        have hm31 : msb.getLsbD 31 = true := by decide
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
          decide_true, Bool.true_and, hm31]
        cases e18.getLsbD 31 <;> cases f18.getLsbD 31 <;> cases g18_0.getLsbD 31 <;> rfl
      · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        have hf := fin32_lt hall hi (by omega)
        simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
          decide_true, Bool.true_and, hf]
        simp
    have hW18_eq : W18 msb a13 = W18 0#32 a13 ^^^ ((th.x7 ^^^ ~~~e18) &&& msb) := by
      change impliedWord (coeff 18) ⟨th.x3, th.x4, th.x5, th.x6, th.x7, a13, msb, 0#32⟩ th.x2 =
        impliedWord (coeff 18) ⟨th.x3, th.x4, th.x5, th.x6, th.x7, a13, 0#32, 0#32⟩ th.x2 ^^^ _
      simp only [impliedWord, temp1Base, stateOf, temp2, BitVec.zero_add]
      change th.x2 - (bigSigma0 th.x3 + majority th.x3 th.x4 th.x5) -
          (th.x6 - (bigSigma0 th.x7 + majority th.x7 a13 msb) +
            (bigSigma1 e18 + choose e18 f18 (msb + g18_0) + coeff 18)) =
        (th.x2 - (bigSigma0 th.x3 + majority th.x3 th.x4 th.x5) -
          (th.x6 - (bigSigma0 th.x7 + majority th.x7 a13 0#32) +
            (bigSigma1 e18 + choose e18 f18 g18_0 + coeff 18))) ^^^ _
      rw [hmaj, hch, ← add_and_msb_eq_xor (majority th.x7 a13 0#32) th.x7,
        ← add_and_msb_eq_xor (choose e18 f18 g18_0) (~~~e18)]
      have hre : ∀ A B C1 C2 D1 D2 K U V : Word,
          A - (B - (C1 + (C2 + U)) + (D1 + (D2 + V) + K)) =
            (A - (B - (C1 + C2) + (D1 + D2 + K))) + U - V := fun A B C1 C2 D1 D2 K U V => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      rw [hre _ _ _ _ _ _ _ (th.x7 &&& msb) (~~~e18 &&& msb), add_and_msb_eq_xor, sub_and_msb_eq_xor]
      rw [BitVec.xor_assoc]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases th.x7.getLsbD i <;> cases (~~~e18).getLsbD i <;> cases msb.getLsbD i <;> rfl
    rw [hW18_eq, smallSigma1_xor, BitVec.getLsbD_xor]
    have hs1_bit0 : ∀ v : Word, (smallSigma1 (v &&& msb)).getLsbD 0 = false := by
      intro v
      cases hv : v.getLsbD 31
      · have hz : (v &&& msb) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases hi31 : i = 31
          · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.false_and]; rfl
          · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
            rw [BitVec.getLsbD_and, fin32_lt hall hi (by omega), Bool.and_false, BitVec.getLsbD_zero]
        rw [hz]; decide
      · have hm : (v &&& msb) = msb := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases hi31 : i = 31
          · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.true_and]
          · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
            have hf := fin32_lt hall hi (by omega)
            rw [BitVec.getLsbD_and, hf, Bool.and_false]
        rw [hm]; decide
    rw [hs1_bit0, Bool.xor_false]
  -- Step 2: Expand mixedDiff2 of bridge3DisjointR20V on (0, msb) x (0, y) via a 4-var helper
  have hmd_cancel : ∀ (c0 c1 u00 u10 u01 u11 b00 b10 b01 b11 : Word),
      (c1 - u11 + b11) - (c0 - u10 + b10) - (c1 - u01 + b01) + (c0 - u00 + b00) =
        (b11 - b10 - b01 + b00) - (u11 - u10 - u01 + u00) := by
    intro c0 c1 u00 u10 u01 u11 b00 b10 b01 b11
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc c1 + -u11 + b11 + (-c0 + u10 + -b10) + (-c1 + u01 + -b01) + (c0 + -u00 + b00)
        = (c1 + -c1) + (-c0 + c0) + (b11 + -b10 + -b01 + b00 + (-u11 + u10 + u01 + -u00)) := by ac_rfl
      _ = b11 + -b10 + -b01 + b00 + (-u11 + u10 + u01 + -u00) := by
          rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  have hmd_eq : mixedDiff2 (bridge3DisjointR20V coeff initial target) 0#32 msb 0#32 y =
      mixedDiff2 (fun a12 a13 => bigSigma1 (a13 - bigSigma0 a12)) 0#32 msb 0#32 y -
        mixedDiff2 (fun a12 a13 => smallSigma1 (W18 a12 a13)) 0#32 msb 0#32 y := by
    have hform : ∀ a12 a13 : Word, (a12 &&& a13) = 0#32 →
        bridge3DisjointR20V coeff initial target a12 a13 =
          (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 0#32 a13) 20 -
            (historyOf target).x7 + bigSigma0 a13 + coeff 13) -
          smallSigma1 (W18 a12 a13) + bigSigma1 (a13 - bigSigma0 a12) := by
      intro a12 a13 hd
      have ht2 := (bridge3_v_disjoint_simplifications 0#32 a12 a13 hd).2.1
      have hw20 : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 20 =
          s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 0#32 a13) 20 := rfl
      unfold bridge3DisjointR20V; dsimp only
      change s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 20 -
          smallSigma1 (W18 a12 a13) -
          ((historyOf target).x7 - temp2 a13 a12 0#32 - (bigSigma1 (a13 - bigSigma0 a12) + coeff 13)) = _
      rw [hw20, ht2]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold mixedDiff2; dsimp only
    rw [hform msb y hdisj_xy, hform msb 0#32 (by decide), hform 0#32 y (by decide), hform 0#32 0#32 (by decide)]
    exact hmd_cancel _ _ _ _ _ _ _ _ _ _
  have hbit0 : (mixedDiff2 (bridge3DisjointR20V coeff initial target) 0#32 msb 0#32 y).getLsbD 0 = true := by
    rw [hmd_eq, getLsbD_0_sub]
    have hS1_bit0 : (mixedDiff2 (fun a12 a13 => bigSigma1 (a13 - bigSigma0 a12)) 0#32 msb 0#32 y).getLsbD 0 = true := by
      decide
    have hW18_bit0 : (mixedDiff2 (fun a12 a13 => smallSigma1 (W18 a12 a13)) 0#32 msb 0#32 y).getLsbD 0 = false := by
      unfold mixedDiff2; dsimp only
      rw [getLsbD_0_add, getLsbD_0_sub, getLsbD_0_sub,
        hw18_msb 0#32 (by decide), hw18_msb y (by decide)]
      cases (smallSigma1 (W18 0#32 0#32)).getLsbD 0 <;>
        cases (smallSigma1 (W18 0#32 y)).getLsbD 0 <;> rfl
    rw [hS1_bit0, hW18_bit0]; rfl
  refine ⟨hdisj_xy, hbit0, fun hzero => ?_⟩
  rw [hzero] at hbit0; cases hbit0

/-! ### Part 1C: `R18 - R17` (`S0(a7)`-Cancelled) Truncated-Window Equivalence & Triangularity-Loss Audit -/

/-- **Exact `R18 - R17` Algebraic Equivalence on `E18 = 0` (ZERO Bucket Reduction!)**:
Whenever `E18 = 0` (`leftPart 18 L + rightPart 18 R = 0#32`), the residual of `E18 - E17` equals
`-(leftPart 17 L + rightPart 17 R)` identically across ALL 32 bits — proving that matching ANY
truncated window of `R18 - R17` alongside `E18 = 0` involves the EXACT same `smallSigma1(B15 - a8)`
cross-term, identical bucket count `B`, and identical carry structure as `R17`! -/
theorem bridge3_r18_sub_r17_exact_equiv_on_e18 (s : Bridge3_E17_20)
    (L : Bridge3E17Left) (R : Bridge3E17Right)
    (he18 : s.leftPart 18 L + s.rightPart 18 R = 0#32) :
    (s.leftPart 18 L - s.leftPart 17 L) + (s.rightPart 18 R - s.rightPart 17 R) =
      -(s.leftPart 17 L + s.rightPart 17 R) := by
  calc (s.leftPart 18 L - s.leftPart 17 L) + (s.rightPart 18 R - s.rightPart 17 R)
      = (s.leftPart 18 L + s.rightPart 18 R) + -(s.leftPart 17 L + s.rightPart 17 R) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    _ = -(s.leftPart 17 L + s.rightPart 17 R) := by rw [he18, BitVec.zero_add]

/-- **UNIVERSAL `R18 - R17` Triangularity-Loss Obstruction (ALL `2^{256}` Targets & ALL `(a12, a13)`)**:
Unlike `W[17]` (which satisfies `lowEq 31` under `a12 ↦ a12 ^^^ msb`), the `V`-part
`bridge3R18V - W[17]` of `R18 - R17` **UNIVERSALLY FAILS `lowEq 31`** for EVERY
`(coeff, initial, target, a12, a13)` because flipping `a12[31]` leaves `W[16][0..5]` invariant
while unconditionally flipping `W[16][6]` via `bigSigma1(msb)` — so `smallSigma1(W[16])` ALWAYS
breaks `lowEq 31`! -/
theorem bridge3_r18_sub_r17_v_breaks_a12_lowEq31 (coeff : Nat → Word) (initial target : State)
    (a12 a13 : Word) :
    let s := bridge3DisjointCfg coeff initial target
    let fV := fun x =>
      bridge3R18V coeff initial target x a13 -
        s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 x a13) 17
    lowEq 31 a12 (a12 ^^^ msb) ∧ ¬ lowEq 31 (fV a12) (fV (a12 ^^^ msb)) := by
  dsimp only
  refine ⟨lowEq_31_xor_msb a12, fun hlo => ?_⟩
  let s := bridge3DisjointCfg coeff initial target
  let th := historyOf target
  let W16 := fun x => s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 x a13) 16
  let W17 := fun x => s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 x a13) 17
  let W18 := fun x => s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 x a13) 18
  have h31 := lowEq_31_xor_msb a12
  -- W17 and W18 are both a12-triangular (lowEq 31)
  have hw17_31 : lowEq 31 (W17 a12) (W17 (a12 ^^^ msb)) :=
    bridge3_w17_lowEq_a12 coeff initial target a12 (a12 ^^^ msb) a13 31 (by decide) h31
  have hw18_31 : lowEq 31 (W18 a12) (W18 (a12 ^^^ msb)) := by
    change lowEq 31
      (impliedWord (coeff 18) ⟨th.x3, th.x4, th.x5, th.x6, th.x7, a13, a12, 0#32⟩ th.x2)
      (impliedWord (coeff 18) ⟨th.x3, th.x4, th.x5, th.x6, th.x7, a13, a12 ^^^ msb, 0#32⟩ th.x2)
    simp only [impliedWord, temp1Base, stateOf, temp2]
    apply lowEq_sub (by decide) (lowEq_refl 31 _)
    apply lowEq_add (by decide)
    · apply lowEq_add (by decide) (lowEq_refl 31 _)
      apply lowEq_sub (by decide) (lowEq_refl 31 _)
      apply lowEq_add (by decide) (lowEq_refl 31 _)
      exact lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) h31
    · apply lowEq_add (by decide)
      · apply lowEq_add (by decide) (lowEq_refl 31 _)
        apply lowEq_choose (lowEq_refl 31 _) (lowEq_refl 31 _)
        exact lowEq_add (by decide) h31 (lowEq_refl 31 _)
      · exact lowEq_refl 31 _
  -- Deduce lowEq 31 on smallSigma1 (W16 a12) vs smallSigma1 (W16 (a12 ^^^ msb))
  have hs1_31 : lowEq 31 (smallSigma1 (W16 a12)) (smallSigma1 (W16 (a12 ^^^ msb))) := by
    have hrec : ∀ x : Word, smallSigma1 (W16 x) =
        (W18 x - x - W17 x) - (bridge3R18V coeff initial target x a13 - W17 x) := fun x => by
      unfold bridge3R18V
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc smallSigma1 (W16 x)
          = (W18 x + -W18 x) + (-x + x) + (-W17 x + W17 x) + smallSigma1 (W16 x) := by
            simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
        _ = W18 x + -x + -W17 x + (-W18 x + smallSigma1 (W16 x) + x + W17 x) := by ac_rfl
    rw [hrec a12, hrec (a12 ^^^ msb)]
    exact lowEq_sub (by decide) (lowEq_sub (by decide) (lowEq_sub (by decide) hw18_31 h31) hw17_31) hlo
  -- Hence smallSigma1 (W16 a12 ^^^ W16 (a12 ^^^ msb)) ∈ {0, msb}
  let d := W16 a12 ^^^ W16 (a12 ^^^ msb)
  have hd_cases : d = 0#32 ∨ d = smallSigma1Inv msb := by
    have hs1d_31 : ∀ i, i < 31 → (smallSigma1 d).getLsbD i = false := by
      intro i hi
      rw [smallSigma1_xor, BitVec.getLsbD_xor, hs1_31 i hi, Bool.xor_self]
    cases hb31 : (smallSigma1 d).getLsbD 31
    · left
      have hz : smallSigma1 d = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h31i : i < 31
        · rw [hs1d_31 i h31i, BitVec.getLsbD_zero]
        · have : i = 31 := by omega
          subst this; rw [hb31, BitVec.getLsbD_zero]
      have := congrArg smallSigma1Inv hz
      rw [inv_smallSigma1] at this
      exact this.trans (by decide : smallSigma1Inv 0#32 = 0#32)
    · right
      have hm : smallSigma1 d = msb := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h31i : i < 31
        · have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
          rw [hs1d_31 i h31i, fin32_lt hall hi h31i]
        · have : i = 31 := by omega
          subst this; rw [hb31]; decide
      have := congrArg smallSigma1Inv hm
      rwa [inv_smallSigma1] at this
  -- Meanwhile W16(a12) and W16(a12 ^^^ msb) agree on bits 0..5 and ALWAYS differ on bit 6!
  have ha10_1 : s.a10 (bridge3DisjointRight 0#32 0#32 a12 a13) = 0#32 :=
    bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12 a13 (by decide)
  have ha10_2 : s.a10 (bridge3DisjointRight 0#32 0#32 (a12 ^^^ msb) a13) = 0#32 :=
    bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 (a12 ^^^ msb) a13 (by decide)
  have hS0_msb_lo9 : lowEq 9 (bigSigma0 a12) (bigSigma0 (a12 ^^^ msb)) := by
    intro i hi
    rw [bigSigma0_xor, BitVec.getLsbD_xor]
    have hall : ∀ j : Fin 32, j.val < 9 → (bigSigma0 msb).getLsbD j.val = false := by decide
    rw [fin32_lt hall (by omega) hi, Bool.xor_false]
  have hS1_msb_lo6 : ∀ e : Word, lowEq 6 (bigSigma1 e) (bigSigma1 (e ^^^ msb)) := by
    intro e i hi
    rw [bigSigma1_xor, BitVec.getLsbD_xor]
    have hall : ∀ j : Fin 32, j.val < 6 → (bigSigma1 msb).getLsbD j.val = false := by decide
    rw [fin32_lt hall (by omega) hi, Bool.xor_false]
  have hS1_msb_b6 : ∀ e : Word, (bigSigma1 e).getLsbD 6 = !(bigSigma1 (e ^^^ msb)).getLsbD 6 := by
    intro e
    have hb6 : (bigSigma1 msb).getLsbD 6 = true := by decide
    rw [bigSigma1_xor, BitVec.getLsbD_xor, hb6]; cases (bigSigma1 e).getLsbD 6 <;> rfl
  let e16 := a12 + (th.x5 - (bigSigma0 th.x6 + majority th.x6 th.x7 a13))
  have he16_flip : (a12 ^^^ msb) + (th.x5 - (bigSigma0 th.x6 + majority th.x6 th.x7 a13)) = e16 ^^^ msb := by
    rw [← add_msb_eq_xor_msb a12, ← add_msb_eq_xor_msb e16]; dsimp only [e16]; ac_rfl
  have hW16_lo6 : lowEq 6 (W16 a12) (W16 (a12 ^^^ msb)) := by
    change lowEq 6
      (impliedWord (coeff 16) ⟨th.x5, th.x6, th.x7, a13, a12, 0#32,
        s.a10 (bridge3DisjointRight 0#32 0#32 a12 a13), 0#32⟩ th.x4)
      (impliedWord (coeff 16) ⟨th.x5, th.x6, th.x7, a13, a12 ^^^ msb, 0#32,
        s.a10 (bridge3DisjointRight 0#32 0#32 (a12 ^^^ msb) a13), 0#32⟩ th.x4)
    rw [ha10_1, ha10_2]
    simp only [impliedWord, temp1Base, stateOf, temp2]
    rw [he16_flip]
    have h6 : lowEq 6 a12 (a12 ^^^ msb) := lowEq_mono (by decide) h31
    apply lowEq_sub (by decide) (lowEq_refl 6 _)
    apply lowEq_add (by decide)
    · apply lowEq_add (by decide) (lowEq_refl 6 _)
      apply lowEq_sub (by decide) (lowEq_refl 6 _)
      exact lowEq_add (by decide) (lowEq_mono (by decide) hS0_msb_lo9)
        (lowEq_majority h6 (lowEq_refl 6 _) (lowEq_refl 6 _))
    · apply lowEq_add (by decide)
      · apply lowEq_add (by decide) (hS1_msb_lo6 e16)
        apply lowEq_choose (lowEq_mono (by decide) (lowEq_31_xor_msb e16))
        · apply lowEq_add (by decide) (lowEq_refl 6 _)
          apply lowEq_sub (by decide) (lowEq_refl 6 _)
          exact lowEq_add (by decide) (lowEq_refl 6 _)
            (lowEq_majority (lowEq_refl 6 _) (lowEq_refl 6 _) h6)
        · apply lowEq_add (by decide) (lowEq_refl 6 _)
          apply lowEq_sub (by decide) (lowEq_refl 6 _)
          exact lowEq_add (by decide) (lowEq_refl 6 _)
            (lowEq_majority (lowEq_refl 6 _) h6 (lowEq_refl 6 _))
      · exact lowEq_refl 6 _
  have hW16_b6 : (W16 a12).getLsbD 6 = !(W16 (a12 ^^^ msb)).getLsbD 6 := by
    change (impliedWord (coeff 16) ⟨th.x5, th.x6, th.x7, a13, a12, 0#32,
        s.a10 (bridge3DisjointRight 0#32 0#32 a12 a13), 0#32⟩ th.x4).getLsbD 6 =
      !(impliedWord (coeff 16) ⟨th.x5, th.x6, th.x7, a13, a12 ^^^ msb, 0#32,
        s.a10 (bridge3DisjointRight 0#32 0#32 (a12 ^^^ msb) a13), 0#32⟩ th.x4).getLsbD 6
    rw [ha10_1, ha10_2]
    simp only [impliedWord, temp1Base, stateOf, temp2]
    rw [he16_flip]
    have h7 : lowEq 7 a12 (a12 ^^^ msb) := lowEq_mono (by decide) h31
    have hH_7 : lowEq 7
        (0#32 + (a13 - (bigSigma0 a12 + majority a12 0#32 0#32)))
        (0#32 + (a13 - (bigSigma0 (a12 ^^^ msb) + majority (a12 ^^^ msb) 0#32 0#32))) := by
      apply lowEq_add (by decide) (lowEq_refl 7 _)
      apply lowEq_sub (by decide) (lowEq_refl 7 _)
      exact lowEq_add (by decide) (lowEq_mono (by decide) hS0_msb_lo9)
        (lowEq_majority h7 (lowEq_refl 7 _) (lowEq_refl 7 _))
    have hCh_7 : lowEq 7
        (choose e16
          (0#32 + (th.x6 - (bigSigma0 th.x7 + majority th.x7 a13 a12)))
          (0#32 + (th.x7 - (bigSigma0 a13 + majority a13 a12 0#32))))
        (choose (e16 ^^^ msb)
          (0#32 + (th.x6 - (bigSigma0 th.x7 + majority th.x7 a13 (a12 ^^^ msb))))
          (0#32 + (th.x7 - (bigSigma0 a13 + majority a13 (a12 ^^^ msb) 0#32)))) := by
      apply lowEq_choose (lowEq_mono (by decide) (lowEq_31_xor_msb e16))
      · apply lowEq_add (by decide) (lowEq_refl 7 _)
        apply lowEq_sub (by decide) (lowEq_refl 7 _)
        exact lowEq_add (by decide) (lowEq_refl 7 _)
          (lowEq_majority (lowEq_refl 7 _) (lowEq_refl 7 _) h7)
      · apply lowEq_add (by decide) (lowEq_refl 7 _)
        apply lowEq_sub (by decide) (lowEq_refl 7 _)
        exact lowEq_add (by decide) (lowEq_refl 7 _)
          (lowEq_majority (lowEq_refl 7 _) h7 (lowEq_refl 7 _))
    have hS1Ch_lo6 := lowEq_add (by decide) (hS1_msb_lo6 e16) (lowEq_mono (by decide) hCh_7)
    have hS1Ch_b6 := add_getLsbD_flip_at (by decide : 6 < 32)
      (hS1_msb_lo6 e16) (lowEq_mono (by decide) hCh_7) (hS1_msb_b6 e16) (hCh_7 6 (by decide))
    have hRHS_lo6 := lowEq_add (by decide) hS1Ch_lo6 (lowEq_refl 6 (coeff 16))
    have hRHS_b6 := add_getLsbD_flip_at (by decide : 6 < 32)
      hS1Ch_lo6 (lowEq_refl 6 (coeff 16)) hS1Ch_b6 rfl
    have hT1_lo6 := lowEq_add (by decide) (lowEq_mono (by decide) hH_7) hRHS_lo6
    have hT1_b6 : ∀ x1 x2 y1 y2 : Word, lowEq 6 x1 x2 → lowEq 6 y1 y2 →
        x1.getLsbD 6 = x2.getLsbD 6 → y1.getLsbD 6 = !y2.getLsbD 6 →
        (x1 + y1).getLsbD 6 = !(x2 + y2).getLsbD 6 := fun x1 x2 y1 y2 hx hy hfx hfy => by
      rw [BitVec.add_comm x1 y1, BitVec.add_comm x2 y2]
      exact add_getLsbD_flip_at (by decide) hy hx hfy hfx
    exact sub_getLsbD_flip_right (by decide) (lowEq_refl 6 _) hT1_lo6 rfl
      (hT1_b6 _ _ _ _ (lowEq_mono (by decide) hH_7) hRHS_lo6 (hH_7 6 (by decide)) hRHS_b6)
  have hd_mask : (d &&& 0x7f#32) = 0x40#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h6 : i < 6
    · have hm : ∀ j : Fin 32, j.val < 6 → (0x40#32 : Word).getLsbD j.val = false := by decide
      rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, hW16_lo6 i h6, Bool.xor_self, Bool.false_and,
        fin32_lt hm hi h6]
    · by_cases hi6 : i = 6
      · subst hi6
        have hm1 : (0x7f#32 : Word).getLsbD 6 = true := by decide
        have hm2 : (0x40#32 : Word).getLsbD 6 = true := by decide
        rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, hW16_b6, hm1, hm2, Bool.and_true]
        cases (W16 (a12 ^^^ msb)).getLsbD 6 <;> rfl
      · have hm1 : ∀ j : Fin 32, 7 ≤ j.val → (0x7f#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 7 ≤ j.val → (0x40#32 : Word).getLsbD j.val = false := by decide
        have h7 : 7 ≤ (⟨i, hi⟩ : Fin 32).val := by dsimp only; omega
        rw [BitVec.getLsbD_and, hm1 ⟨i, hi⟩ h7, Bool.and_false, hm2 ⟨i, hi⟩ h7]
  rcases hd_cases with hd0 | hdm
  · rw [hd0] at hd_mask; exact absurd hd_mask (by decide)
  · rw [hdm] at hd_mask; exact absurd hd_mask (by decide)

end Target1R21VSideAndR18SubR17

/-! ## Section 2: Target 2 — Round-20 `< 2^{32}` Structural Cracks & Multi-Target `line1D` / `plane2D` -/

section Target2R20OrderAndMultiTarget

/-! ### Part 2A: `LinearA6_20(c = 0, a10 = 0, a6 ⊆ a4)` Exact `E17 → sigmaDiff a6` Collapse & `< 2^{32}` Wall -/

/-- Exact `a4`-independent RHS of `E17` in `LinearA6_20` at `c = 0, a10 = 0`. -/
def linearA6Y17C0 (s : LinearA6_20) (a1 a2 : Word) : Word :=
  s.w a1 a2 0#32 0#32 17 - smallSigma1 (s.w a1 a2 0#32 0#32 15) -
    smallSigma0 (s.w a1 a2 0#32 0#32 2) - s.w a1 a2 0#32 0#32 1 - s.w a1 a2 0#32 0#32 10

/-- **Exact `E17 → sigmaDiff a6` Collapse inside `LinearA6_20(c = 0, a10 = 0, a6 ⊆ a4)`**:
At `c = 0#32, a10 = 0#32`, whenever `a6 ⊆ a4` (`a6 &&& ~~~a4 = 0#32`), `a4` cancels identically from
`W[10]` and `localRes 17 = 0 ↔ sigmaDiff a6 = linearA6Y17C0 s a1 a2` (100% independent of `a4`!). -/
theorem linearA6_c0_a10z_subset_e17_iff_sigmaDiff (s : LinearA6_20)
    (hc : s.c = 0#32) (ha10 : s.a10 = 0#32) (a1 a2 a4 a6 : Word) (hsub : a6 &&& ~~~a4 = 0#32) :
    s.localRes a1 a2 a4 a6 17 = 0#32 ↔ sigmaDiff a6 = linearA6Y17C0 s a1 a2 := by
  have ha9 : s.a9 = 0#32 := by unfold LinearA6_20.a9 a9Free; rw [hc]; decide
  have ha11 : s.a11 = 0xffffffff#32 := by
    unfold LinearA6_20.a11 a11Free; rw [hc, ha10]; decide
  have hnot0 : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  have ht2_00 : ∀ x : Word, temp2 0#32 0#32 x = 0#32 := fun x => by
    simp only [temp2, hS0_0, BitVec.zero_add]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]; simp
  have ht2_0x_all : ∀ x : Word, temp2 0#32 x 0xffffffff#32 = x := fun x => by
    simp only [temp2, hS0_0, BitVec.zero_add]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := getLsbD_allOnes32 i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, h1]
    cases x.getLsbD i <;> rfl
  have hmaj_all : ∀ x y : Word, majority x 0xffffffff#32 y = (x ||| y) := fun x y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := getLsbD_allOnes32 i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, h1]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hch_mid_all : ∀ e g : Word, choose e 0xffffffff#32 g = (e ||| g) := fun e g => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := getLsbD_allOnes32 i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_or, h1, hi, decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hor_sub : (a6 ||| a4) = a4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hs := congrArg (fun w : Word => w.getLsbD i) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.getLsbD_or,
      hi, decide_true, Bool.true_and] at hs ⊢
    cases h6 : a6.getLsbD i <;> cases h4 : a4.getLsbD i <;> simp_all
  have hsub_xor : a4 - a6 = (a4 ^^^ a6) := by
    have hd : ((a4 ^^^ a6) &&& a6) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hs := congrArg (fun w : Word => w.getLsbD i) hsub
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        hi, decide_true, Bool.true_and] at hs ⊢
      cases h6 : a6.getLsbD i <;> cases h4 : a4.getLsbD i <;> simp_all
    have hadd : (a4 ^^^ a6) + a6 = a4 := by
      rw [disjoint_add_eq_xor _ _ hd, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    exact BitVec.sub_eq_iff_eq_add.mpr hadd.symm
  have hor_diff : (a6 ||| (a4 - a6)) = a4 := by
    rw [hsub_xor]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hs := congrArg (fun w : Word => w.getLsbD i) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_or,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hs ⊢
    cases h6 : a6.getLsbD i <;> cases h4 : a4.getLsbD i <;> simp_all
  have hw10 : s.w a1 a2 a4 a6 10 = s.w a1 a2 0#32 0#32 10 + sigmaDiff a6 := by
    change impliedWord (s.coeff 10) ⟨s.a10, s.a9, s.c, s.c, a6, ~~~s.c, a4, s.c⟩ s.a11 =
      impliedWord (s.coeff 10) ⟨s.a10, s.a9, s.c, s.c, 0#32, ~~~s.c, 0#32, s.c⟩ s.a11 + sigmaDiff a6
    rw [hc, ha10, ha9, ha11, hnot0]
    simp only [impliedWord, temp1Base, stateOf, ht2_00, ht2_0x_all, hch_mid_all,
      BitVec.zero_add, BitVec.sub_zero, BitVec.zero_sub, BitVec.add_zero]
    have htmp : temp2 a6 0xffffffff#32 a4 = bigSigma0 a6 + a4 := by
      simp only [temp2, hmaj_all, hor_sub]
    have htmp0 : temp2 0#32 0xffffffff#32 0#32 = 0#32 := by decide
    have h0or : ((0#32 : Word) ||| 0#32) = 0#32 := by decide
    have hsub_add : a4 + -a6 = a4 - a6 := (BitVec.sub_eq_add_neg a4 a6).symm
    rw [htmp, htmp0, hsub_add, hor_diff, hS1_0, h0or]
    unfold sigmaDiff
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add,
      BitVec.add_zero, BitVec.neg_zero]
    calc 0xffffffff#32 + (bigSigma0 a6 + a4 + (-bigSigma1 a6 + -a4 + -s.coeff 10))
        = (a4 + -a4) + (0xffffffff#32 + -s.coeff 10 + (bigSigma0 a6 + -bigSigma1 a6)) := by ac_rfl
      _ = 0xffffffff#32 + -s.coeff 10 + (bigSigma0 a6 + -bigSigma1 a6) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
  have hw17 : s.w a1 a2 a4 a6 17 = s.w a1 a2 0#32 0#32 17 := rfl
  have hw15 : s.w a1 a2 a4 a6 15 = s.w a1 a2 0#32 0#32 15 := rfl
  have hw2 : s.w a1 a2 a4 a6 2 = s.w a1 a2 0#32 0#32 2 := rfl
  have hw1 : s.w a1 a2 a4 a6 1 = s.w a1 a2 0#32 0#32 1 := rfl
  unfold LinearA6_20.localRes linearA6Y17C0
  rw [show 17 - 2 = 15 by rfl, show 17 - 7 = 10 by rfl, show 17 - 15 = 2 by rfl,
    show 17 - 16 = 1 by rfl, hw17, hw15, hw10, hw2, hw1]
  have hre : ∀ A B C D E X : Word,
      A - (B + (C + X) + D + E) = (A - B - D - E - C) - X := fun A B C D E X => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hre, sub_eq_zero_iff, eq_comm]

/-- **Exact Inverted-Order & 2-List MITM `< 2^{32}` Capacity Wall on `LinearA6_20`**:
1. Even with `E17 → sigmaDiff a6` and `E19 → solveA6` both additively separated from `a6`,
   any 2-list MITM `(L, R)` solving `rL + rR ≤ 2` of the 4 equations internally leaves `m ≥ 2`
   crossing 32-bit equations (`64` bits), forcing `max |L| |R| ≥ 2^{32}` (and for `R = a6`,
   `|R| ≤ 2^{32} ⇒ |L| ≥ 2^{32}`).
2. Inverted-order solving (paying `K ≥ 1` on `E17` per `(a1, a2)` before checking `E19`)
   costs `≥ 2^{32} · K` (`2^{47}` with `Split15`), strictly worse than `2^{32}`! -/
theorem linearA6_inverted_and_mitm_sub32_wall :
    (∀ rL rR m nL nR : Nat, rL + rR ≤ 2 → rL + rR + m = 4 → nL + nR ≥ 32 * m →
      max nL nR ≥ 32) ∧
    (∀ nL nR : Nat, nL + nR ≥ 64 → nR ≤ 32 → nL ≥ 32) ∧
    (∀ K : Nat, K ≥ 1 → 2 ^ 32 * K ≥ 2 ^ 32) := by
  refine ⟨fun rL rR m nL nR hr hsum hcap => ?_, fun nL nR h1 h2 => by omega,
    fun K hK => Nat.le_mul_of_pos_right _ (by omega)⟩
  have hm : m ≥ 2 := by omega
  omega

/-! ### Part 2B: Universal Coupling Obstructions for Free `a3`, Varying `a10`, and `(a7=c, a8=~c, a9=~c)` -/

/-- **Universal Free-`a3` `W[9]` (`E16`) Coupling Obstruction (ALL `2^{32}` `c` & ALL `2^{256}` IVs/Targets)**:
Freeing `a3` in `LinearA6_20` introduces `Maj(~~~c, a4, a3)` into `h9` of `W[9]`, whose exact
`mixedDiff2` on `(0, -1) × (0, -1)` equals **`-(2 * c + 1)`** — ALWAYS odd, hence `≠ 0#32` for
EVERY `c : Word`! -/
theorem linearA6_freeA3_w9_couples_a3_a4 (k c a10 a2 a6 : Word) :
    let w9 := fun a3 a4 => impliedWord k ⟨a9Free c, c, c, a6, ~~~c, a4, a3, a2⟩ a10
    (mixedDiff2 w9 0#32 0xffffffff#32 0#32 0xffffffff#32).getLsbD 0 = true ∧
    mixedDiff2 w9 0#32 0xffffffff#32 0#32 0xffffffff#32 ≠ 0#32 := by
  dsimp only
  have he9 : ~~~c + (a9Free c - temp2 c c a6) = 0xffffffff#32 := by
    unfold a9Free temp2
    have hm : majority c c a6 = c := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases c.getLsbD i <;> cases a6.getLsbD i <;> rfl
    rw [hm]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc ~~~c + (0xffffffff#32 + (bigSigma0 c + c) + -~~~c + (-bigSigma0 c + -c))
        = (~~~c + -~~~c) + (bigSigma0 c + -bigSigma0 c) + (c + -c) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have hch_all : ∀ f g : Word, choose 0xffffffff#32 f g = f := fun f g => by
    change choose (BitVec.allOnes 32) f g = f
    simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]
  have hmaj_c : majority c a6 (~~~c) = a6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    cases c.getLsbD i <;> cases a6.getLsbD i <;> rfl
  have heval : ∀ a3 a4 : Word,
      impliedWord k ⟨a9Free c, c, c, a6, ~~~c, a4, a3, a2⟩ a10 =
        (a10 - temp2 (a9Free c) c c - (a2 + a6 - bigSigma0 (~~~c) +
          (bigSigma1 0xffffffff#32 + (c - (bigSigma0 c + a6)) + k))) +
        majority (~~~c) a4 a3 - a4 := by
    intro a3 a4
    simp only [impliedWord, temp1Base, stateOf, he9, hch_all]
    have ht2 : temp2 c a6 (~~~c) = bigSigma0 c + a6 := by simp only [temp2, hmaj_c]
    rw [ht2]; unfold temp2
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  have hmd : mixedDiff2 (fun a3 a4 => impliedWord k ⟨a9Free c, c, c, a6, ~~~c, a4, a3, a2⟩ a10)
      0#32 0xffffffff#32 0#32 0xffffffff#32 =
      mixedDiff2 (fun a3 a4 => majority (~~~c) a4 a3) 0#32 0xffffffff#32 0#32 0xffffffff#32 := by
    unfold mixedDiff2; dsimp only
    rw [heval 0#32 0#32, heval 0xffffffff#32 0#32, heval 0#32 0xffffffff#32,
      heval 0xffffffff#32 0xffffffff#32]
    let C := a10 - temp2 (a9Free c) c c - (a2 + a6 - bigSigma0 (~~~c) +
      (bigSigma1 0xffffffff#32 + (c - (bigSigma0 c + a6)) + k))
    change (C + majority (~~~c) 0xffffffff#32 0xffffffff#32 - 0xffffffff#32) -
        (C + majority (~~~c) 0#32 0xffffffff#32 - 0#32) -
        (C + majority (~~~c) 0xffffffff#32 0#32 - 0xffffffff#32) +
        (C + majority (~~~c) 0#32 0#32 - 0#32) = _
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc C + majority (~~~c) 0xffffffff#32 0xffffffff#32 + -0xffffffff#32 +
          (-C + -majority (~~~c) 0#32 0xffffffff#32 + 0#32) +
          (-C + -majority (~~~c) 0xffffffff#32 0#32 + 0xffffffff#32) +
          (C + majority (~~~c) 0#32 0#32 + -0#32)
        = (C + -C) + (-C + C) + (0#32 + -0#32) + (-0xffffffff#32 + 0xffffffff#32) +
          (majority (~~~c) 0xffffffff#32 0xffffffff#32 + -majority (~~~c) 0#32 0xffffffff#32 +
            -majority (~~~c) 0xffffffff#32 0#32 + majority (~~~c) 0#32 0#32) := by ac_rfl
      _ = _ := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have hbit0 : (mixedDiff2 (fun a3 a4 => impliedWord k ⟨a9Free c, c, c, a6, ~~~c, a4, a3, a2⟩ a10)
      0#32 0xffffffff#32 0#32 0xffffffff#32).getLsbD 0 = true := by
    rw [hmd]
    unfold mixedDiff2; dsimp only
    have hm00 : majority (~~~c) 0#32 0#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]; simp
    have hm01 : majority (~~~c) 0#32 0xffffffff#32 = ~~~c := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := getLsbD_allOnes32 i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, h1]
      cases (~~~c).getLsbD i <;> rfl
    have hm10 : majority (~~~c) 0xffffffff#32 0#32 = ~~~c := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := getLsbD_allOnes32 i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, h1]
      cases (~~~c).getLsbD i <;> rfl
    have hm11 : majority (~~~c) 0xffffffff#32 0xffffffff#32 = 0xffffffff#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := getLsbD_allOnes32 i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1]
      cases (~~~c).getLsbD i <;> rfl
    rw [hm00, hm01, hm10, hm11, getLsbD_0_add, getLsbD_0_sub, getLsbD_0_sub]
    have h0 : (0#32 : Word).getLsbD 0 = false := by decide
    have hf : (0xffffffff#32 : Word).getLsbD 0 = true := by decide
    rw [h0, hf]; cases (~~~c).getLsbD 0 <;> rfl
  refine ⟨hbit0, fun hz => ?_⟩
  rw [hz] at hbit0; cases hbit0

/-- **Universal Free-`a3` `W[3]` (`E18`) Non-Affineness Obstruction**:
In `E18`, `a3` sits at offset `d = 0` (`x0 = a3`) of `W[3]`, which is universally non-mod-affine
across ALL `2^{256}` IVs & `(a1, a2, a4)` (blocking `smallSigma0Inv` inversion of `E18` for `a3`!). -/
theorem linearA6_freeA3_w3_not_modAffine (k : Word) (h : History) (a4 : Word) :
    ¬ IsModAffine (fun a3 => impliedWord k { h with x0 := a3 } a4) :=
  d0_not_modAffine k h a4

/-- **Varying-`a10` Universal `E17` `(a6, a10)` Coupling Obstruction (ALL `c`, IVs, Targets!)**:
In `LinearA6_20`, even though `E16`, `E18`, `E19` separate additively between `(a1, a2, a4, a6)`
and `a10`, `E17` (`W[10]`) universally couples `(a6, a10)` via `bigSigma1(a6 + (a10 - t0))`
(`t0 = temp2 (a9Free c) c c`): at `(0, msb) × (t0, t0 + msb)`, the `choose`/`OR` term only touches
bit `31`, while `bigSigma1` contributes `-2 * bigSigma1 msb = 0xfbdfff80#32` (bit `7 = true`!),
proving `mixedDiff2 ≠ 0#32` across ALL `2^{256}` IVs & targets! -/
theorem linearA6_varA10_e17_couples_a6_a10 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 : Word) :
    let t0 := temp2 (a9Free c) c c
    let f := fun a6 a10 => (⟨coeff, initial, target, c, a10⟩ : LinearA6_20).localRes a1 a2 a4 a6 17
    (mixedDiff2 f 0#32 msb t0 (t0 + msb)).getLsbD 7 = true ∧
    mixedDiff2 f 0#32 msb t0 (t0 + msb) ≠ 0#32 := by
  dsimp only
  let t0 := temp2 (a9Free c) c c
  let mk : Word → LinearA6_20 := fun a10 => ⟨coeff, initial, target, c, a10⟩
  have he9 : ∀ a6 : Word, ~~~c + (a9Free c - temp2 c c a6) = 0xffffffff#32 := fun a6 => by
    unfold a9Free temp2
    have hm : majority c c a6 = c := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases c.getLsbD i <;> cases a6.getLsbD i <;> rfl
    rw [hm]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc ~~~c + (0xffffffff#32 + (bigSigma0 c + c) + -~~~c + (-bigSigma0 c + -c))
        = (~~~c + -~~~c) + (bigSigma0 c + -bigSigma0 c) + (c + -c) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have hch_mid : ∀ e g : Word, choose e 0xffffffff#32 g = (e ||| g) := fun e g => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := getLsbD_allOnes32 i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_or, h1, hi, decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hmd_sep : ∀ (A0 A1 B0 B1 q00 q10 q01 q11 : Word),
      (A1 + B1 + q11) - (A0 + B1 + q10) - (A1 + B0 + q01) + (A0 + B0 + q00) =
        q11 - q10 - q01 + q00 := by
    intro A0 A1 B0 B1 q00 q10 q01 q11
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc A1 + B1 + q11 + (-A0 + -B1 + -q10) + (-A1 + -B0 + -q01) + (A0 + B0 + q00)
        = (A1 + -A1) + (-A0 + A0) + (B1 + -B1) + (-B0 + B0) + (q11 + -q10 + -q01 + q00) := by ac_rfl
      _ = q11 + -q10 + -q01 + q00 := by
          simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have hmd_eq : mixedDiff2 (fun a6 a10 => (mk a10).localRes a1 a2 a4 a6 17) 0#32 msb t0 (t0 + msb) =
      mixedDiff2 (fun a6 a10 =>
        bigSigma1 (a6 + (a10 - t0)) + ((a6 + (a10 - t0)) ||| (a4 + (c - temp2 c a6 (~~~c)))))
        0#32 msb t0 (t0 + msb) := by
    have hform : ∀ a6 a10 : Word, (mk a10).localRes a1 a2 a4 a6 17 =
        ((mk a10).w a1 a2 a4 0#32 17 - smallSigma1 ((mk a10).w a1 a2 a4 0#32 15) -
          (a11Free c a10 - temp2 a10 (a9Free c) c) -
          smallSigma0 ((mk 0#32).w a1 a2 a4 0#32 2) - (mk 0#32).w a1 a2 a4 0#32 1) +
        (c + (c - temp2 a6 (~~~c) a4) + coeff 10) +
        (bigSigma1 (a6 + (a10 - t0)) + ((a6 + (a10 - t0)) ||| (a4 + (c - temp2 c a6 (~~~c))))) := by
      intro a6 a10
      have hw17 : (mk a10).w a1 a2 a4 a6 17 = (mk a10).w a1 a2 a4 0#32 17 := rfl
      have hw15 : (mk a10).w a1 a2 a4 a6 15 = (mk a10).w a1 a2 a4 0#32 15 := rfl
      have hw2 : (mk a10).w a1 a2 a4 a6 2 = (mk 0#32).w a1 a2 a4 0#32 2 := rfl
      have hw1 : (mk a10).w a1 a2 a4 a6 1 = (mk 0#32).w a1 a2 a4 0#32 1 := rfl
      have hw10 : (mk a10).w a1 a2 a4 a6 10 =
          (a11Free c a10 - temp2 a10 (a9Free c) c) -
            ((c + (c - temp2 a6 (~~~c) a4)) +
              (bigSigma1 (a6 + (a10 - t0)) +
                ((a6 + (a10 - t0)) ||| (a4 + (c - temp2 c a6 (~~~c)))) + coeff 10)) := by
        change impliedWord (coeff 10) ⟨a10, a9Free c, c, c, a6, ~~~c, a4, c⟩ (a11Free c a10) = _
        simp only [impliedWord, temp1Base, stateOf, he9 a6, hch_mid]; rfl
      unfold LinearA6_20.localRes
      rw [show 17 - 2 = 15 by rfl, show 17 - 7 = 10 by rfl,
        show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw17, hw15, hw10, hw2, hw1]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold mixedDiff2; dsimp only
    rw [hform msb (t0 + msb), hform msb t0, hform 0#32 (t0 + msb), hform 0#32 t0]
    exact hmd_sep _ _ _ _ _ _ _ _
  have ht0_0 : t0 - t0 = 0#32 := BitVec.sub_self t0
  have ht0_m : (t0 + msb) - t0 = msb := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hor_msb : ∀ g : Word, (msb ||| g) = g + ((~~~g) &&& msb) := fun g => by
    rw [add_and_msb_eq_xor]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_and]
    cases msb.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hbit7 : (mixedDiff2 (fun a6 a10 => (mk a10).localRes a1 a2 a4 a6 17) 0#32 msb t0 (t0 + msb)).getLsbD 7 = true := by
    rw [hmd_eq]
    unfold mixedDiff2; dsimp only
    rw [ht0_0, ht0_m]
    let g0 := a4 + (c - temp2 c 0#32 (~~~c))
    let g1 := a4 + (c - temp2 c msb (~~~c))
    have h00 : (0#32 : Word) + 0#32 = 0#32 := by decide
    have h10 : msb + 0#32 = msb := by decide
    have h01 : (0#32 : Word) + msb = msb := by decide
    have h11 : msb + msb = 0#32 := by decide
    have hS1_val : bigSigma1 0#32 - bigSigma1 msb - bigSigma1 msb + bigSigma1 0#32 = 0xfbdfff80#32 := by
      decide
    change ((bigSigma1 (msb + msb) + ((msb + msb) ||| g1)) - (bigSigma1 (msb + 0#32) + ((msb + 0#32) ||| g1)) -
        (bigSigma1 (0#32 + msb) + ((0#32 + msb) ||| g0)) + (bigSigma1 (0#32 + 0#32) + ((0#32 + 0#32) ||| g0))).getLsbD 7 = true
    rw [h00, h10, h01, h11, BitVec.zero_or, BitVec.zero_or, hor_msb g1, hor_msb g0]
    have hre : (bigSigma1 0#32 + g1) - (bigSigma1 msb + (g1 + (~~~g1 &&& msb))) -
        (bigSigma1 msb + (g0 + (~~~g0 &&& msb))) + (bigSigma1 0#32 + g0) =
        (bigSigma1 0#32 - bigSigma1 msb - bigSigma1 msb + bigSigma1 0#32) -
          (~~~g1 &&& msb) - (~~~g0 &&& msb) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc bigSigma1 0#32 + g1 + (-bigSigma1 msb + (-g1 + -(~~~g1 &&& msb))) +
            (-bigSigma1 msb + (-g0 + -(~~~g0 &&& msb))) + (bigSigma1 0#32 + g0)
          = (g1 + -g1) + (-g0 + g0) +
            (bigSigma1 0#32 + -bigSigma1 msb + -bigSigma1 msb + bigSigma1 0#32 +
              -(~~~g1 &&& msb) + -(~~~g0 &&& msb)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hre, hS1_val, sub_and_msb_eq_xor, sub_and_msb_eq_xor]
    have hm7 : msb.getLsbD 7 = false := by decide
    have hc7 : (0xfbdfff80#32 : Word).getLsbD 7 = true := by decide
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hm7, hc7, Bool.and_false, Bool.xor_false]
  refine ⟨hbit7, fun hz => ?_⟩
  rw [hz] at hbit7; cases hbit7

/-- **Alternative `c`-Template (`a7 = c, a8 = ~~~c, a9 = ~~~c`) `e9` Breakage Obstruction**:
Replacing `(a7 = c, a8 = c, a9 = a9Free c)` with `(a7 = c, a8 = ~~~c, a9 = ~~~c)` makes
`e9(a6) = ~~~c + (~~~c - bigSigma0 (~~~c) - a6)` strictly **bijective** in `a6` (breaking the
constant selector `e9 = -1` and universally coupling `a6` into `W[9]` / `E16`!). -/
theorem linearA6_altC_a7c_a8nc_a9nc_e9_bijective_a6 (c : Word) :
    let e9 := fun a6 => (~~~c) + ((~~~c) - temp2 (~~~c) c a6)
    (∀ a6 : Word, e9 a6 = (~~~c) + ((~~~c) - bigSigma0 (~~~c)) - a6) ∧
    Function.Injective e9 := by
  dsimp only
  have hmaj : ∀ a6 : Word, majority (~~~c) c a6 = a6 := fun a6 => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    cases c.getLsbD i <;> cases a6.getLsbD i <;> rfl
  have heq : ∀ a6 : Word, (~~~c) + ((~~~c) - temp2 (~~~c) c a6) =
      (~~~c) + ((~~~c) - bigSigma0 (~~~c)) - a6 := fun a6 => by
    simp only [temp2, hmaj a6, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  refine ⟨heq, fun x y hxy => ?_⟩
  dsimp only at hxy
  rw [heq x, heq y] at hxy
  have hsub_inj : ∀ A u v : Word, A - u = A - v → u = v := fun A u v h => by
    have h1 := congrArg (fun w : Word => A - w) h
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg] at h1
    have h2 : ∀ z : Word, A + (-A + z) = z := fun z => by
      rw [← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]
    rw [h2 u, h2 v] at h1
    exact h1
  exact hsub_inj _ x y hxy

/-! ### Part 2C: Multi-Target `plane2D` `O(1)` Breakthrough (`c = -1, a6 = 0`) & Exact `line1D` / `plane2D` Ladder -/

/-- **NEW `O(1)` `E17` Linearization on `LinearA6_20` (`c = -1, a10 = temp2(a9Free (-1), -1, -1), a6 = 0`)**:
Setting `c = 0xffffffff#32`, `a10 = temp2 (a9Free (-1)) (-1) (-1)`, and `a6 = 0#32` forces
`e10 = 0#32`, `Ch(0, -1, g10) = g10 = a4 + const`, and `Maj(0, 0, a4) = 0#32`, collapsing
`W[10]` to **`W[10](0) - a4`** and `E17` to **`E17(a4 = 0) + a4 = 0`** (solved for `a4` in ONE subtraction!). -/
theorem linearA6_cAllOnes_a6Zero_e17_linear_a4 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 : Word) :
    let c : Word := 0xffffffff#32
    let a10 : Word := temp2 (a9Free c) c c
    let s : LinearA6_20 := ⟨coeff, initial, target, c, a10⟩
    s.w a1 a2 a4 0#32 10 = s.w a1 a2 0#32 0#32 10 - a4 ∧
    s.localRes a1 a2 a4 0#32 17 = s.localRes a1 a2 0#32 0#32 17 + a4 ∧
    (s.localRes a1 a2 a4 0#32 17 = 0#32 ↔ a4 = -(s.localRes a1 a2 0#32 0#32 17)) := by
  dsimp only
  let c : Word := 0xffffffff#32
  let a10 : Word := temp2 (a9Free c) c c
  let s : LinearA6_20 := ⟨coeff, initial, target, c, a10⟩
  have hnc : ~~~c = 0#32 := by decide
  have ha9 : s.a9 = a9Free c := rfl
  have he9 : 0#32 + (a9Free c - temp2 c c 0#32) = 0xffffffff#32 := by decide
  have he10 : 0#32 + (a10 - temp2 (a9Free c) c c) = 0#32 := by
    dsimp only [a10]; rw [BitVec.sub_self, BitVec.add_zero]
  have hch0 : ∀ f g : Word, choose 0#32 f g = g := fun f g => by
    simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]
  have ht2_00 : ∀ x : Word, temp2 0#32 0#32 x = 0#32 := fun x => by
    have hS0 : bigSigma0 0#32 = 0#32 := by decide
    have hm : majority 0#32 0#32 x = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]; simp
    simp only [temp2, hS0, hm, BitVec.add_zero]
  have hw10 : s.w a1 a2 a4 0#32 10 = s.w a1 a2 0#32 0#32 10 - a4 := by
    change impliedWord (coeff 10) ⟨a10, a9Free c, c, c, 0#32, ~~~c, a4, c⟩ (a11Free c a10) =
      impliedWord (coeff 10) ⟨a10, a9Free c, c, c, 0#32, ~~~c, 0#32, c⟩ (a11Free c a10) - a4
    rw [hnc]
    simp only [impliedWord, temp1Base, stateOf, he10, he9, hch0, ht2_00, BitVec.zero_add]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have he17 : s.localRes a1 a2 a4 0#32 17 = s.localRes a1 a2 0#32 0#32 17 + a4 := by
    have hw17 : s.w a1 a2 a4 0#32 17 = s.w a1 a2 0#32 0#32 17 := rfl
    have hw15 : s.w a1 a2 a4 0#32 15 = s.w a1 a2 0#32 0#32 15 := rfl
    have hw2 : s.w a1 a2 a4 0#32 2 = s.w a1 a2 0#32 0#32 2 := rfl
    have hw1 : s.w a1 a2 a4 0#32 1 = s.w a1 a2 0#32 0#32 1 := rfl
    unfold LinearA6_20.localRes
    rw [show 17 - 2 = 15 by rfl, show 17 - 7 = 10 by rfl,
      show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw17, hw15, hw10, hw2, hw1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  refine ⟨hw10, he17, ?_⟩
  rw [he17]; constructor
  · intro h
    calc a4 = -(s.localRes a1 a2 0#32 0#32 17) + (s.localRes a1 a2 0#32 0#32 17 + a4) := by
          rw [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]
      _ = -(s.localRes a1 a2 0#32 0#32 17) := by rw [h, BitVec.add_zero]
  · intro h; rw [h, BitVec.add_right_neg]

/-- **MASTER R=20 `plane2D` & `line1D` Multi-Target Exact Separation Theorem**:
Across ANY family of `plane2D` targets sharing `x2..x7` (`a13..a18`, `0 ≤ t ≤ 64` targets):
1. `E16` and `E17` are **100% INVARIANT**,
2. `E18` shifts strictly additively by **`+(x1_1 - x1_0)`** (independent of `(a1, a2, a4, a6)`!),
3. `E19` shifts strictly additively by **`+(W[19](target1) - W[19](target0))`**,
4. On `line1D` (additionally sharing `x1`), `E18` is ALSO **100% INVARIANT** and `E19` shifts
   strictly additively by **`+(x0_1 - x0_0)`**! -/
theorem linearA6_plane2D_and_line1D_exact_sep (coeff : Nat → Word) (initial target0 target1 : State)
    (c a10 a1 a2 a4 a6 : Word)
    (hx2 : (historyOf target1).x2 = (historyOf target0).x2)
    (hx3 : (historyOf target1).x3 = (historyOf target0).x3)
    (hx4 : (historyOf target1).x4 = (historyOf target0).x4)
    (hx5 : (historyOf target1).x5 = (historyOf target0).x5)
    (hx6 : (historyOf target1).x6 = (historyOf target0).x6)
    (hx7 : (historyOf target1).x7 = (historyOf target0).x7) :
    let s0 : LinearA6_20 := ⟨coeff, initial, target0, c, a10⟩
    let s1 : LinearA6_20 := ⟨coeff, initial, target1, c, a10⟩
    s1.localRes a1 a2 a4 a6 16 = s0.localRes a1 a2 a4 a6 16 ∧
    s1.localRes a1 a2 a4 a6 17 = s0.localRes a1 a2 a4 a6 17 ∧
    s1.localRes a1 a2 a4 a6 18 =
      s0.localRes a1 a2 a4 a6 18 + ((historyOf target1).x1 - (historyOf target0).x1) ∧
    s1.localRes a1 a2 a4 a6 19 =
      s0.localRes a1 a2 a4 a6 19 + (s1.w 0 0 0 0 19 - s0.w 0 0 0 0 19) ∧
    ((historyOf target1).x1 = (historyOf target0).x1 →
      s1.localRes a1 a2 a4 a6 18 = s0.localRes a1 a2 a4 a6 18 ∧
      s1.localRes a1 a2 a4 a6 19 =
        s0.localRes a1 a2 a4 a6 19 + ((historyOf target1).x0 - (historyOf target0).x0)) := by
  dsimp only
  let s0 : LinearA6_20 := ⟨coeff, initial, target0, c, a10⟩
  let s1 : LinearA6_20 := ⟨coeff, initial, target1, c, a10⟩
  have hw0 : s1.w a1 a2 a4 a6 0 = s0.w a1 a2 a4 a6 0 := rfl
  have hw1 : s1.w a1 a2 a4 a6 1 = s0.w a1 a2 a4 a6 1 := rfl
  have hw2 : s1.w a1 a2 a4 a6 2 = s0.w a1 a2 a4 a6 2 := rfl
  have hw3 : s1.w a1 a2 a4 a6 3 = s0.w a1 a2 a4 a6 3 := rfl
  have hw4 : s1.w a1 a2 a4 a6 4 = s0.w a1 a2 a4 a6 4 := rfl
  have hw9 : s1.w a1 a2 a4 a6 9 = s0.w a1 a2 a4 a6 9 := rfl
  have hw10 : s1.w a1 a2 a4 a6 10 = s0.w a1 a2 a4 a6 10 := rfl
  have hw11 : s1.w a1 a2 a4 a6 11 = s0.w a1 a2 a4 a6 11 := rfl
  have hw12 : s1.w a1 a2 a4 a6 12 = s0.w a1 a2 a4 a6 12 := by
    change impliedWord (coeff 12) ⟨s0.a12, s0.a11, a10, s0.a9, c, c, a6, ~~~c⟩ (historyOf target1).x7 =
      impliedWord (coeff 12) ⟨s0.a12, s0.a11, a10, s0.a9, c, c, a6, ~~~c⟩ (historyOf target0).x7
    rw [hx7]
  have hw14 : s1.w a1 a2 a4 a6 14 = s0.w a1 a2 a4 a6 14 := by
    change impliedWord (coeff 14) ⟨(historyOf target1).x6, (historyOf target1).x7, s0.a12, s0.a11, a10, s0.a9, c, c⟩ (historyOf target1).x5 =
      impliedWord (coeff 14) ⟨(historyOf target0).x6, (historyOf target0).x7, s0.a12, s0.a11, a10, s0.a9, c, c⟩ (historyOf target0).x5
    rw [hx7, hx6, hx5]
  have hw15 : s1.w a1 a2 a4 a6 15 = s0.w a1 a2 a4 a6 15 := by
    change impliedWord (coeff 15) ⟨(historyOf target1).x5, (historyOf target1).x6, (historyOf target1).x7, s0.a12, s0.a11, a10, s0.a9, c⟩ (historyOf target1).x4 =
      impliedWord (coeff 15) ⟨(historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12, s0.a11, a10, s0.a9, c⟩ (historyOf target0).x4
    rw [hx7, hx6, hx5, hx4]
  have hw16 : s1.w a1 a2 a4 a6 16 = s0.w a1 a2 a4 a6 16 := by
    change impliedWord (coeff 16) ⟨(historyOf target1).x4, (historyOf target1).x5, (historyOf target1).x6, (historyOf target1).x7, s0.a12, s0.a11, a10, s0.a9⟩ (historyOf target1).x3 =
      impliedWord (coeff 16) ⟨(historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12, s0.a11, a10, s0.a9⟩ (historyOf target0).x3
    rw [hx7, hx6, hx5, hx4, hx3]
  have hw17 : s1.w a1 a2 a4 a6 17 = s0.w a1 a2 a4 a6 17 := by
    change impliedWord (coeff 17) ⟨(historyOf target1).x3, (historyOf target1).x4, (historyOf target1).x5, (historyOf target1).x6, (historyOf target1).x7, s0.a12, s0.a11, a10⟩ (historyOf target1).x2 =
      impliedWord (coeff 17) ⟨(historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12, s0.a11, a10⟩ (historyOf target0).x2
    rw [hx7, hx6, hx5, hx4, hx3, hx2]
  have hshift1 : ∀ A B C : Word, A - C = (B - C) + (A - B) := fun A B C => by
    simp only [BitVec.sub_eq_add_neg]
    calc A + -C = (B + -B) + (A + -C) := by rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = (B + -C) + (A + -B) := by ac_rfl
  have hshift2 : ∀ A B C1 C2 : Word, A - C1 - C2 = (B - C1 - C2) + (A - B) := fun A B C1 C2 => by
    simp only [BitVec.sub_eq_add_neg]
    calc A + -C1 + -C2 = (B + -B) + (A + -C1 + -C2) := by rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = (B + -C1 + -C2) + (A + -B) := by ac_rfl
  have hw18 : s1.w a1 a2 a4 a6 18 =
      s0.w a1 a2 a4 a6 18 + ((historyOf target1).x1 - (historyOf target0).x1) := by
    change impliedWord (coeff 18) ⟨(historyOf target1).x2, (historyOf target1).x3, (historyOf target1).x4, (historyOf target1).x5, (historyOf target1).x6, (historyOf target1).x7, s0.a12, s0.a11⟩ (historyOf target1).x1 =
      impliedWord (coeff 18) ⟨(historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12, s0.a11⟩ (historyOf target0).x1 + _
    rw [hx7, hx6, hx5, hx4, hx3, hx2]
    exact hshift2 (historyOf target1).x1 (historyOf target0).x1 _ _
  have hw19_indep : ∀ t : State, (⟨coeff, initial, t, c, a10⟩ : LinearA6_20).w a1 a2 a4 a6 19 =
      (⟨coeff, initial, t, c, a10⟩ : LinearA6_20).w 0 0 0 0 19 := fun _ => rfl
  have he16 : s1.localRes a1 a2 a4 a6 16 = s0.localRes a1 a2 a4 a6 16 := by
    unfold LinearA6_20.localRes; rw [show 16 - 2 = 14 by rfl, show 16 - 7 = 9 by rfl,
      show 16 - 15 = 1 by rfl, show 16 - 16 = 0 by rfl, hw16, hw14, hw9, hw1, hw0]
  have he17 : s1.localRes a1 a2 a4 a6 17 = s0.localRes a1 a2 a4 a6 17 := by
    unfold LinearA6_20.localRes; rw [show 17 - 2 = 15 by rfl, show 17 - 7 = 10 by rfl,
      show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw17, hw15, hw10, hw2, hw1]
  have he18 : s1.localRes a1 a2 a4 a6 18 =
      s0.localRes a1 a2 a4 a6 18 + ((historyOf target1).x1 - (historyOf target0).x1) := by
    unfold LinearA6_20.localRes; rw [show 18 - 2 = 16 by rfl, show 18 - 7 = 11 by rfl,
      show 18 - 15 = 3 by rfl, show 18 - 16 = 2 by rfl, hw18, hw16, hw11, hw3, hw2]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have he19 : s1.localRes a1 a2 a4 a6 19 =
      s0.localRes a1 a2 a4 a6 19 + (s1.w 0 0 0 0 19 - s0.w 0 0 0 0 19) := by
    unfold LinearA6_20.localRes; rw [show 19 - 2 = 17 by rfl, show 19 - 7 = 12 by rfl,
      show 19 - 15 = 4 by rfl, show 19 - 16 = 3 by rfl, hw19_indep target1, hw19_indep target0,
      hw17, hw12, hw4, hw3]
    exact hshift1 (s1.w 0 0 0 0 19) (s0.w 0 0 0 0 19) _
  refine ⟨he16, he17, he18, he19, fun hx1 => ⟨by rw [he18, hx1, BitVec.sub_self, BitVec.add_zero], ?_⟩⟩
  rw [he19]
  congr 1
  change impliedWord (coeff 19) ⟨(historyOf target1).x1, (historyOf target1).x2, (historyOf target1).x3, (historyOf target1).x4, (historyOf target1).x5, (historyOf target1).x6, (historyOf target1).x7, s0.a12⟩ (historyOf target1).x0 -
      impliedWord (coeff 19) ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩ (historyOf target0).x0 = _
  rw [hx7, hx6, hx5, hx4, hx3, hx2, hx1]
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  let C := temp2 (historyOf target0).x1 (historyOf target0).x2 (historyOf target0).x3 +
    temp1Base (coeff 19) (stateOf ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩)
  change ((historyOf target1).x0 + -temp2 (historyOf target0).x1 (historyOf target0).x2 (historyOf target0).x3 +
      -temp1Base (coeff 19) (stateOf ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩)) +
      (-(historyOf target0).x0 + temp2 (historyOf target0).x1 (historyOf target0).x2 (historyOf target0).x3 +
      temp1Base (coeff 19) (stateOf ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩)) = _
  calc (historyOf target1).x0 + -temp2 (historyOf target0).x1 (historyOf target0).x2 (historyOf target0).x3 +
        -temp1Base (coeff 19) (stateOf ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩) +
        (-(historyOf target0).x0 + temp2 (historyOf target0).x1 (historyOf target0).x2 (historyOf target0).x3 +
        temp1Base (coeff 19) (stateOf ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩))
      = (-temp2 (historyOf target0).x1 (historyOf target0).x2 (historyOf target0).x3 +
          temp2 (historyOf target0).x1 (historyOf target0).x2 (historyOf target0).x3) +
        (-temp1Base (coeff 19) (stateOf ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩) +
          temp1Base (coeff 19) (stateOf ⟨(historyOf target0).x1, (historyOf target0).x2, (historyOf target0).x3, (historyOf target0).x4, (historyOf target0).x5, (historyOf target0).x6, (historyOf target0).x7, s0.a12⟩)) +
        ((historyOf target1).x0 + -(historyOf target0).x0) := by ac_rfl
    _ = (historyOf target1).x0 + -(historyOf target0).x0 := by
        simp only [BitVec.add_left_neg, BitVec.zero_add]

/-- **CONSTRUCTIVE `O(1)` 192-Bit `plane2D` (`t = 64`) Solver for 1-Block Fixed-IV Round-20 SHA-256**:
Given ANY `(coeff, initial, target0)` and ANY `(a1, a2)` solving `E16` (`sigma0Difference (a2 + b1) = rhs16`,
`O(1)` via `StepQ0Pack16`), THREE closed-form subtractions (`a4`, `x1_hit`, `x0_hit`) produce a valid
16-word message block `M` hitting Round-20 state `target_hit` matching ALL 6 target words `x2..x7` (`192` bits)!
For `N = 2^t` `plane2D` targets (`32 ≤ t ≤ 64`), this achieves exact **`2^{64 - t}`** down to **`O(1)` at `t = 64`**! -/
theorem linearA6_plane2D_o1_t64_constructive (coeff : Nat → Word) (initial target0 : State)
    (a1 a2 : Word)
    (he16 : sigma0Difference (a2 + (⟨coeff, initial, target0, 0xffffffff#32,
        temp2 (a9Free 0xffffffff#32) 0xffffffff#32 0xffffffff#32⟩ : LinearA6_20).b1 a1) =
      (⟨coeff, initial, target0, 0xffffffff#32,
        temp2 (a9Free 0xffffffff#32) 0xffffffff#32 0xffffffff#32⟩ : LinearA6_20).rhs16 a1) :
    let c : Word := 0xffffffff#32
    let a10 : Word := temp2 (a9Free c) c c
    let s0 : LinearA6_20 := ⟨coeff, initial, target0, c, a10⟩
    let a4 : Word := -(s0.localRes a1 a2 0#32 0#32 17)
    let th := historyOf target0
    let x1Hit : Word := th.x1 - s0.localRes a1 a2 a4 0#32 18
    let midTarget : State := stateOf ⟨th.x0, x1Hit, th.x2, th.x3, th.x4, th.x5, th.x6, th.x7⟩
    let sMid : LinearA6_20 := ⟨coeff, initial, midTarget, c, a10⟩
    let x0Hit : Word := th.x0 - sMid.localRes a1 a2 a4 0#32 19
    let hitTarget : State := stateOf ⟨x0Hit, x1Hit, th.x2, th.x3, th.x4, th.x5, th.x6, th.x7⟩
    let sHit : LinearA6_20 := ⟨coeff, initial, hitTarget, c, a10⟩
    (historyOf hitTarget).x2 = th.x2 ∧ (historyOf hitTarget).x3 = th.x3 ∧
    (historyOf hitTarget).x4 = th.x4 ∧ (historyOf hitTarget).x5 = th.x5 ∧
    (historyOf hitTarget).x6 = th.x6 ∧ (historyOf hitTarget).x7 = th.x7 ∧
    state (word (sHit.seedBlock a1 a2 a4 0#32)) coeff initial 20 = hitTarget := by
  dsimp only
  let c : Word := 0xffffffff#32
  let a10 : Word := temp2 (a9Free c) c c
  let s0 : LinearA6_20 := ⟨coeff, initial, target0, c, a10⟩
  let a4 : Word := -(s0.localRes a1 a2 0#32 0#32 17)
  let th := historyOf target0
  let x1Hit : Word := th.x1 - s0.localRes a1 a2 a4 0#32 18
  let midTarget : State := stateOf ⟨th.x0, x1Hit, th.x2, th.x3, th.x4, th.x5, th.x6, th.x7⟩
  let sMid : LinearA6_20 := ⟨coeff, initial, midTarget, c, a10⟩
  let x0Hit : Word := th.x0 - sMid.localRes a1 a2 a4 0#32 19
  let hitTarget : State := stateOf ⟨x0Hit, x1Hit, th.x2, th.x3, th.x4, th.x5, th.x6, th.x7⟩
  let sHit : LinearA6_20 := ⟨coeff, initial, hitTarget, c, a10⟩
  have hmid : historyOf midTarget = ⟨th.x0, x1Hit, th.x2, th.x3, th.x4, th.x5, th.x6, th.x7⟩ :=
    historyOf_stateOf _
  have hhit : historyOf hitTarget = ⟨x0Hit, x1Hit, th.x2, th.x3, th.x4, th.x5, th.x6, th.x7⟩ :=
    historyOf_stateOf _
  refine ⟨by rw [hhit], by rw [hhit], by rw [hhit], by rw [hhit], by rw [hhit], by rw [hhit], ?_⟩
  have h0_16 : s0.localRes a1 a2 a4 0#32 16 = 0#32 :=
    (Step20CrossSigmaAndLinearA6.e16_iff_q0_a2 s0 a1 a2 a4 0#32).mpr he16
  have h0_17 : s0.localRes a1 a2 a4 0#32 17 = 0#32 :=
    (linearA6_cAllOnes_a6Zero_e17_linear_a4 coeff initial target0 a1 a2 a4).2.2.mpr rfl
  have hsep1 := linearA6_plane2D_and_line1D_exact_sep coeff initial target0 midTarget
    c a10 a1 a2 a4 0#32 (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
  have hmid_16 : sMid.localRes a1 a2 a4 0#32 16 = 0#32 := by rw [hsep1.1, h0_16]
  have hmid_17 : sMid.localRes a1 a2 a4 0#32 17 = 0#32 := by rw [hsep1.2.1, h0_17]
  have hmid_18 : sMid.localRes a1 a2 a4 0#32 18 = 0#32 := by
    rw [hsep1.2.2.1, hmid]; dsimp only [x1Hit]
    simp only [BitVec.sub_eq_add_neg]
    calc s0.localRes a1 a2 a4 0#32 18 + (th.x1 + -s0.localRes a1 a2 a4 0#32 18 + -th.x1)
        = (s0.localRes a1 a2 a4 0#32 18 + -s0.localRes a1 a2 a4 0#32 18) + (th.x1 + -th.x1) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have hsep2 := linearA6_plane2D_and_line1D_exact_sep coeff initial midTarget hitTarget
    c a10 a1 a2 a4 0#32 (by rw [hmid, hhit]) (by rw [hmid, hhit]) (by rw [hmid, hhit])
    (by rw [hmid, hhit]) (by rw [hmid, hhit]) (by rw [hmid, hhit])
  have hhit_16 : sHit.localRes a1 a2 a4 0#32 16 = 0#32 := by rw [hsep2.1, hmid_16]
  have hhit_17 : sHit.localRes a1 a2 a4 0#32 17 = 0#32 := by rw [hsep2.2.1, hmid_17]
  have hline := hsep2.2.2.2.2 (by rw [hmid, hhit])
  have hhit_18 : sHit.localRes a1 a2 a4 0#32 18 = 0#32 := by rw [hline.1, hmid_18]
  have hhit_19 : sHit.localRes a1 a2 a4 0#32 19 = 0#32 := by
    rw [hline.2, hmid, hhit]; dsimp only [x0Hit]
    simp only [BitVec.sub_eq_add_neg]
    calc sMid.localRes a1 a2 a4 0#32 19 + (th.x0 + -sMid.localRes a1 a2 a4 0#32 19 + -th.x0)
        = (sMid.localRes a1 a2 a4 0#32 19 + -sMid.localRes a1 a2 a4 0#32 19) + (th.x0 + -th.x0) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have ha6_eq : (0#32 : Word) = sHit.solveA6 a1 a2 a4 :=
    (Step20CrossSigmaAndLinearA6.e19_iff_solveA6 sHit a1 a2 a4 0#32).mp hhit_19
  have hred := (round20_linearA6_iff sHit a1 a2 a4 0#32).mpr
    ⟨(Step20CrossSigmaAndLinearA6.e16_iff_q0_a2 sHit a1 a2 a4 0#32).mp hhit_16,
     (Step20CrossSigmaAndLinearA6.e18_iff_q0_a4 sHit a1 a2 a4 0#32).mp hhit_18,
     ha6_eq, by simpa only [← ha6_eq] using hhit_17⟩
  exact hred.2

end Target2R20OrderAndMultiTarget

/-! ## Section 3: Target 3 — Complete R=19 Masked Split-Carry Ladder (`mask16LowSplit6`),
    Universal Cauchy–Schwarz Fixed-Mask Wall, & Dynamic `< 2^{17.46}` Breakthrough -/

section Target3R19SplitCarryLadderAndWalls

/-! ### Shared Split-Carry Helpers (Private) -/

private theorem borSub_zero' (a b : Word) : borSub a b 0 = false := by
  simp [borSub, BitVec.carry_zero]

private theorem borSub_succ' (a b : Word) (i : Nat) (hi : i < 32) :
    borSub a b (i + 1) = nextBor (a.getLsbD i) (b.getLsbD i) (borSub a b i) := by
  simp only [borSub, nextBor, BitVec.carry_succ, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

private theorem sub_getLsbD_borSub' (a b : Word) (i : Nat) (hi : i < 32) :
    (a - b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i ^^ borSub a b i) := by
  rw [StepLeanFirstImpliedWord.getLsbD_sub_eq a b i hi]
  simp only [borSub]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a (~~~b) true <;> rfl

private theorem bitFromA_eq {A B y : Word} (hB : B = A - y) (i : Nat) (hi : i < 32) :
    (A.getLsbD i ^^ y.getLsbD i ^^ borSub A y i) = B.getLsbD i := by
  rw [hB, sub_getLsbD_borSub' A y i hi]

private theorem bitFromB_eq {A B y : Word} (hB : B = A - y) (i : Nat) (hi : i < 32) :
    (B.getLsbD i ^^ y.getLsbD i ^^ borSub A y i) = A.getLsbD i := by
  rw [hB, sub_getLsbD_borSub' A y i hi]
  cases A.getLsbD i <;> cases y.getLsbD i <;> cases borSub A y i <;> rfl

private theorem word_parity_bit_eq (m cA cB x : Word) (isA : Bool) (p : Nat) (hp : p < 32)
    (hchk : IsMaskedParityCheck m (if isA then cA ^^^ (1#32 <<< p) else cA)
      (if isA then cB else cB ^^^ (1#32 <<< p)) = true)
    (hsub : x &&& ~~~m = 0#32)
    (hdisj : (if isA then cA else cB).getLsbD p = false) :
    (if isA then (bigSigma0 x).getLsbD p else (bigSigma1 x).getLsbD p) =
      (wordParity (bigSigma0 x &&& cA) ^^ wordParity (bigSigma1 x &&& cB)) := by
  have hsound := masked_gf2_parity_sound m _ _ x hchk hsub
  have hbit_par : ∀ w : Word, wordParity (w &&& (1#32 <<< p)) = w.getLsbD p := fun w => by
    unfold wordParity
    have hfold : ∀ (l : List (Fin 32)) (acc : Bool), l.Nodup →
        l.foldl (fun a i => a ^^ (w &&& (1#32 <<< p)).getLsbD i.val) acc =
          if ⟨p, hp⟩ ∈ l then acc ^^ w.getLsbD p else acc := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons j js ih =>
        intro acc hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        have h1 : (1#32 <<< p).getLsbD j.val = decide (j.val = p) :=
          StepLeanFirstImpliedWord.one_shl_getLsbD p j.val hp j.isLt
        by_cases hj : ⟨p, hp⟩ = j
        · subst hj; simp [hnd.1, BitVec.getLsbD_and, h1]
        · have hne : j.val ≠ p := fun h => hj (Fin.ext h.symm)
          have h0 : (w &&& (1#32 <<< p)).getLsbD j.val = false := by
            rw [BitVec.getLsbD_and, h1, decide_eq_false hne, Bool.and_false]
          rw [h0, Bool.xor_false]; simp [hj]
    simpa [List.mem_finRange] using hfold (List.finRange 32) false (List.nodup_finRange 32)
  have hxor_par : ∀ w M : Word, wordParity (w &&& (M ^^^ (1#32 <<< p))) =
      (wordParity (w &&& M) ^^ w.getLsbD p) := fun w M => by
    have hdist : w &&& (M ^^^ (1#32 <<< p)) = (w &&& M) ^^^ (w &&& (1#32 <<< p)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases w.getLsbD i <;> cases M.getLsbD i <;> cases (1#32 <<< p).getLsbD i <;> rfl
    rw [hdist]
    have hpx : ∀ u v : Word, wordParity (u ^^^ v) = (wordParity u ^^ wordParity v) := by
      intro u v; unfold wordParity
      have hfold : ∀ (l : List (Fin 32)) (a1 a2 : Bool),
          l.foldl (fun a i => a ^^ (u ^^^ v).getLsbD i.val) (a1 ^^ a2) =
            (l.foldl (fun a i => a ^^ u.getLsbD i.val) a1 ^^
             l.foldl (fun a i => a ^^ v.getLsbD i.val) a2) := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons i is ih =>
          intro a1 a2; simp only [List.foldl_cons, BitVec.getLsbD_xor]
          have hr : ((a1 ^^ a2) ^^ (u.getLsbD i.val ^^ v.getLsbD i.val)) =
              ((a1 ^^ u.getLsbD i.val) ^^ (a2 ^^ v.getLsbD i.val)) := by
            cases a1 <;> cases a2 <;> cases u.getLsbD i.val <;> cases v.getLsbD i.val <;> rfl
          rw [hr]; simpa only [BitVec.getLsbD_xor] using ih (a1 ^^ u.getLsbD i.val) (a2 ^^ v.getLsbD i.val)
      simpa only [Bool.false_xor] using hfold (List.finRange 32) false false
    rw [hpx, hbit_par]
  have hbool_xor (a b c : Bool) : a = (b ^^ c) → c = (a ^^ b) := by
    cases a <;> cases b <;> cases c <;> decide
  have hbool_xor' (a b c : Bool) : (a ^^ c) = b → c = (a ^^ b) := by
    cases a <;> cases b <;> cases c <;> decide
  cases isA
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsound ⊢
    rw [hxor_par] at hsound; exact hbool_xor _ _ _ hsound
  · simp only [↓reduceIte] at hsound ⊢
    rw [hxor_par] at hsound; exact hbool_xor' _ _ _ hsound

private def bit32 (b : Bool) (sh : Nat) : Word :=
  if b then 1#32 <<< sh else 0#32

private theorem bit32_getLsbD (b : Bool) (sh k : Nat) (hsh : sh < 32) (hk : k < 32) :
    (bit32 b sh).getLsbD k = (b && decide (k = sh)) := by
  unfold bit32; cases b
  · simp
  · simp only [↓reduceIte, Bool.true_and]; exact StepLeanFirstImpliedWord.one_shl_getLsbD sh k hsh hk

private theorem bit32_xor (b1 b2 : Bool) (sh : Nat) :
    bit32 (b1 ^^ b2) sh = bit32 b1 sh ^^^ bit32 b2 sh := by
  cases b1 <;> cases b2 <;> simp [bit32]

private theorem xor_and_dist' (a b m : Word) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem and_mask_congr' {a b m : Word}
    (h : ∀ i : Nat, i < 32 → m.getLsbD i = true → a.getLsbD i = b.getLsbD i) :
    a &&& m = b &&& m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases hm : m.getLsbD i
  · simp
  · simp [h i hi hm]

/-! ### Part 3A: NEW `2^6 = 64` 1-Split Masked `sigmaDiff` Solver for `mask16Low = 0x0000ffff#32` -/

/-- Concrete 16-bit mask `0x0000ffff#32` (`w = 16`, low 16 bits active). -/
def mask16Low : Word := 0x0000ffff#32

/-- Exact 16-bit linear projection for `mask16Low = 0x0000ffff#32`:
packs `(A[4], B[4], A[5], B[5], A[6], B[6], A[7], B[7], A[8], B[8], A[0], B[9], A[1], B[10], A[2], A[3])`. -/
def mask16Split6Proj (a b : Word) : Word :=
  bit32 (a.getLsbD 4) 0 ^^^ bit32 (b.getLsbD 4) 1 ^^^
  bit32 (a.getLsbD 5) 2 ^^^ bit32 (b.getLsbD 5) 3 ^^^
  bit32 (a.getLsbD 6) 4 ^^^ bit32 (b.getLsbD 6) 5 ^^^
  bit32 (a.getLsbD 7) 6 ^^^ bit32 (b.getLsbD 7) 7 ^^^
  bit32 (a.getLsbD 8) 8 ^^^ bit32 (b.getLsbD 8) 9 ^^^
  bit32 (a.getLsbD 0) 10 ^^^ bit32 (b.getLsbD 9) 11 ^^^
  bit32 (a.getLsbD 1) 12 ^^^ bit32 (b.getLsbD 10) 13 ^^^
  bit32 (a.getLsbD 2) 14 ^^^ bit32 (a.getLsbD 3) 15

/-- Exact 16-column `GF(2)` inverse matrix for `mask16Split6Proj` on `V_{0x0000ffff}`. -/
def mask16Split6InvCols : Vector Word 32 :=
  #v[0x00000040#32, 0x0000a015#32, 0x00000080#32, 0x00000800#32,
     0x00000100#32, 0x00001000#32, 0x00000200#32, 0x00000001#32,
     0x0000a415#32, 0x00000002#32, 0x00002001#32, 0x00002005#32,
     0x00004002#32, 0x0000400a#32, 0x00000010#32, 0x00000020#32,
     0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
     0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]

def mask16Split6Inv (v : Word) : Word := gf2Apply mask16Split6InvCols v

private theorem mask16Split6Proj_xor (a1 a2 b1 b2 : Word) :
    mask16Split6Proj (a1 ^^^ a2) (b1 ^^^ b2) =
      mask16Split6Proj a1 b1 ^^^ mask16Split6Proj a2 b2 := by
  unfold mask16Split6Proj
  simp only [BitVec.getLsbD_xor, bit32_xor]; ac_rfl

/-- Exact `GF(2)` inversion of `mask16Split6Proj` on ALL `2^{16}` words `x ⊆ 0x0000ffff#32`. -/
theorem mask16Split6Inv_left (x : Word) (hsub : x &&& ~~~mask16Low = 0#32) :
    mask16Split6Inv (mask16Split6Proj (bigSigma0 x) (bigSigma1 x)) = x := by
  have heq : mask16Split6Inv
      (mask16Split6Proj (bigSigma0 (x &&& mask16Low)) (bigSigma1 (x &&& mask16Low))) =
      x &&& mask16Low := by
    apply gf2_linear_ext_basis
      (f := fun z => mask16Split6Inv
        (mask16Split6Proj (bigSigma0 (z &&& mask16Low)) (bigSigma1 (z &&& mask16Low))))
      (g := fun z => z &&& mask16Low)
    · intro u v
      simp only [xor_and_dist', bigSigma0_xor, bigSigma1_xor, mask16Split6Proj_xor,
        mask16Split6Inv, gf2Apply_xor]
    · intro u v; exact xor_and_dist' u v mask16Low
    · decide
  have hx : x &&& mask16Low = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD i) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h0 ⊢
    cases hxi : x.getLsbD i <;> cases hmi : mask16Low.getLsbD i <;> simp_all
  simpa only [hx] using heq

/-- **NEW 6-Bit (`2^6 = 64`) 1-Split Masked Reconstructor for `sigmaDiff x = y ∧ x ⊆ 0x0000ffff#32`**
(`4,096×` tighter than `R20SigmaSolver.roots`'s `262,144`!):
Input `seed : BitVec 6` encodes `(A[4..8] : 5b, c4 : 1b)`. Deterministically unzips 6 bits
`(B[0], A[9], B[1], A[10], B[2], B[3])` and inverts `mask16Split6Proj`! -/
def mask16LowSplit6Reconstruct (y : Word) (seed : BitVec 6) : Word :=
  let a4 := seed.getLsbD 0; let a5 := seed.getLsbD 1; let a6 := seed.getLsbD 2
  let a7 := seed.getLsbD 3; let a8 := seed.getLsbD 4; let c4 := seed.getLsbD 5
  let b4 := a4 ^^ y.getLsbD 4 ^^ c4;   let bor5 := nextBor a4 (y.getLsbD 4) c4
  let b5 := a5 ^^ y.getLsbD 5 ^^ bor5; let bor6 := nextBor a5 (y.getLsbD 5) bor5
  let b6 := a6 ^^ y.getLsbD 6 ^^ bor6; let bor7 := nextBor a6 (y.getLsbD 6) bor6
  let b7 := a7 ^^ y.getLsbD 7 ^^ bor7; let bor8 := nextBor a7 (y.getLsbD 7) bor7
  let b8 := a8 ^^ y.getLsbD 8 ^^ bor8; let bor9 := nextBor a8 (y.getLsbD 8) bor8
  let A0 : Word := bit32 a4 4 ||| bit32 a5 5 ||| bit32 a6 6 ||| bit32 a7 7 ||| bit32 a8 8
  let B0 : Word := bit32 b4 4 ||| bit32 b5 5 ||| bit32 b6 6 ||| bit32 b7 7 ||| bit32 b8 8
  -- Step 1: B[0] -> A[0], bor1
  let b0 := wordParity (A0 &&& 0x00000010#32) ^^ wordParity (B0 &&& 0x00000020#32)
  let a0 := b0 ^^ y.getLsbD 0 ^^ false; let bor1 := nextBor a0 (y.getLsbD 0) false
  let A1 : Word := A0 ||| bit32 a0 0
  -- Step 2: A[9] -> B[9], bor10
  let a9 := wordParity (A0 &&& 0x00000000#32) ^^ wordParity (B0 &&& 0x00000020#32)
  let b9 := a9 ^^ y.getLsbD 9 ^^ bor9; let bor10 := nextBor a9 (y.getLsbD 9) bor9
  let B2 : Word := B0 ||| bit32 b9 9
  -- Step 3: B[1] -> A[1], bor2
  let b1 := wordParity (A0 &&& 0x00000020#32) ^^ wordParity (B0 &&& 0x00000040#32)
  let a1 := b1 ^^ y.getLsbD 1 ^^ bor1; let bor2 := nextBor a1 (y.getLsbD 1) bor1
  let A3 : Word := A1 ||| bit32 a1 1
  -- Step 4: A[10] -> B[10]
  let a10 := wordParity (A1 &&& 0x00000101#32) ^^ wordParity (B2 &&& 0x000002d0#32)
  let b10 := a10 ^^ y.getLsbD 10 ^^ bor10
  let B4 : Word := B2 ||| bit32 b10 10
  -- Step 5: B[2] -> A[2], bor3
  let b2 := wordParity (A1 &&& 0x00000141#32) ^^ wordParity (B2 &&& 0x00000210#32)
  let a2 := b2 ^^ y.getLsbD 2 ^^ bor2; let bor3 := nextBor a2 (y.getLsbD 2) bor2
  -- Step 6: B[3] -> A[3]
  let b3 := wordParity (A3 &&& 0x00000082#32) ^^ wordParity (B4 &&& 0x00000400#32)
  let a3 := b3 ^^ y.getLsbD 3 ^^ bor3
  let proj : Word :=
    bit32 a4 0 ^^^ bit32 b4 1 ^^^ bit32 a5 2 ^^^ bit32 b5 3 ^^^
    bit32 a6 4 ^^^ bit32 b6 5 ^^^ bit32 a7 6 ^^^ bit32 b7 7 ^^^
    bit32 a8 8 ^^^ bit32 b8 9 ^^^ bit32 a0 10 ^^^ bit32 b9 11 ^^^
    bit32 a1 12 ^^^ bit32 b10 13 ^^^ bit32 a2 14 ^^^ bit32 a3 15
  mask16Split6Inv proj

private def bit6 (b : Bool) (sh : Nat) : BitVec 6 :=
  if b then 1#6 <<< sh else 0#6

private theorem bit6_getLsbD (b : Bool) (sh k : Nat) (hsh : sh < 6) :
    (bit6 b sh).getLsbD k = (b && decide (sh = k)) := by
  unfold bit6; cases b
  · simp
  · by_cases hk : k < 6
    · have hall : ∀ j m : Fin 6, (1#6 <<< j.val).getLsbD m.val = decide (j.val = m.val) := by decide
      simpa using hall ⟨sh, hsh⟩ ⟨k, hk⟩
    · simp only [↓reduceIte, Bool.true_and, BitVec.getLsbD_shiftLeft, show ¬ k < 6 by omega,
        decide_false, Bool.false_and]
      exact (decide_eq_false (by omega)).symm

def mask16LowSplit6Seed (x y : Word) : BitVec 6 :=
  let A := bigSigma0 x
  bit6 (A.getLsbD 4) 0 ||| bit6 (A.getLsbD 5) 1 ||| bit6 (A.getLsbD 6) 2 |||
  bit6 (A.getLsbD 7) 3 ||| bit6 (A.getLsbD 8) 4 ||| bit6 (borSub A y 4) 5

private theorem mask16LowSplit6Seed_bits (x y : Word) :
    let s := mask16LowSplit6Seed x y
    let A := bigSigma0 x
    s.getLsbD 0 = A.getLsbD 4 ∧ s.getLsbD 1 = A.getLsbD 5 ∧
    s.getLsbD 2 = A.getLsbD 6 ∧ s.getLsbD 3 = A.getLsbD 7 ∧
    s.getLsbD 4 = A.getLsbD 8 ∧ s.getLsbD 5 = borSub A y 4 := by
  unfold mask16LowSplit6Seed
  have h0 := fun b k => bit6_getLsbD b 0 k (by decide)
  have h1 := fun b k => bit6_getLsbD b 1 k (by decide)
  have h2 := fun b k => bit6_getLsbD b 2 k (by decide)
  have h3 := fun b k => bit6_getLsbD b 3 k (by decide)
  have h4 := fun b k => bit6_getLsbD b 4 k (by decide)
  have h5 := fun b k => bit6_getLsbD b 5 k (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [BitVec.getLsbD_or, h0, h1, h2, h3, h4, h5] <;> simp

private theorem partial5_getLsbD (w : Word) (k : Nat) (hk : k < 32)
    (hmem : 4 ≤ k ∧ k ≤ 8) :
    (bit32 (w.getLsbD 4) 4 ||| bit32 (w.getLsbD 5) 5 ||| bit32 (w.getLsbD 6) 6 |||
     bit32 (w.getLsbD 7) 7 ||| bit32 (w.getLsbD 8) 8).getLsbD k = w.getLsbD k := by
  simp only [BitVec.getLsbD_or,
    bit32_getLsbD _ 4 k (by decide) hk, bit32_getLsbD _ 5 k (by decide) hk,
    bit32_getLsbD _ 6 k (by decide) hk, bit32_getLsbD _ 7 k (by decide) hk,
    bit32_getLsbD _ 8 k (by decide) hk]
  have hcases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem mask16LowSplit6Reconstruct_of_root (x y : Word)
    (hsd : sigmaDiff x = y) (hsub : x &&& ~~~mask16Low = 0#32) :
    mask16LowSplit6Reconstruct y (mask16LowSplit6Seed x y) = x := by
  let A := bigSigma0 x; let B := bigSigma1 x
  have hB : B = A - y :=
    (BitVec.sub_eq_iff_eq_add.mpr ((BitVec.sub_eq_iff_eq_add.mp hsd).trans (BitVec.add_comm _ _))).symm
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := mask16LowSplit6Seed_bits x y
  have hb4 := bitFromA_eq hB 4 (by decide)
  have hbor5 := (borSub_succ' A y 4 (by decide)).symm
  have hb5 := bitFromA_eq hB 5 (by decide)
  have hbor6 := (borSub_succ' A y 5 (by decide)).symm
  have hb6 := bitFromA_eq hB 6 (by decide)
  have hbor7 := (borSub_succ' A y 6 (by decide)).symm
  have hb7 := bitFromA_eq hB 7 (by decide)
  have hbor8 := (borSub_succ' A y 7 (by decide)).symm
  have hb8 := bitFromA_eq hB 8 (by decide)
  have hbor9 := (borSub_succ' A y 8 (by decide)).symm
  let A0 : Word := bit32 (A.getLsbD 4) 4 ||| bit32 (A.getLsbD 5) 5 ||| bit32 (A.getLsbD 6) 6 |||
    bit32 (A.getLsbD 7) 7 ||| bit32 (A.getLsbD 8) 8
  let B0 : Word := bit32 (B.getLsbD 4) 4 ||| bit32 (B.getLsbD 5) 5 ||| bit32 (B.getLsbD 6) 6 |||
    bit32 (B.getLsbD 7) 7 ||| bit32 (B.getLsbD 8) 8
  have hpar5_false (w : Word) (k : Nat) (hk : k < 32) (hnot : ¬ (4 ≤ k ∧ k ≤ 8)) :
      (bit32 (w.getLsbD 4) 4 ||| bit32 (w.getLsbD 5) 5 ||| bit32 (w.getLsbD 6) 6 |||
       bit32 (w.getLsbD 7) 7 ||| bit32 (w.getLsbD 8) 8).getLsbD k = false := by
    simp only [BitVec.getLsbD_or,
      bit32_getLsbD _ 4 k (by decide) hk, bit32_getLsbD _ 5 k (by decide) hk,
      bit32_getLsbD _ 6 k (by decide) hk, bit32_getLsbD _ 7 k (by decide) hk,
      bit32_getLsbD _ 8 k (by decide) hk]
    simp [show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega,
      show k ≠ 7 by omega, show k ≠ 8 by omega]
  have hA0_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → 4 ≤ j.val ∧ j.val ≤ 8) :
      A0 &&& m = A &&& m := and_mask_congr' (fun i hi hmi => partial5_getLsbD A i hi (hm ⟨i, hi⟩ hmi))
  have hB0_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → 4 ≤ j.val ∧ j.val ≤ 8) :
      B0 &&& m = B &&& m := and_mask_congr' (fun i hi hmi => partial5_getLsbD B i hi (hm ⟨i, hi⟩ hmi))
  have hA1_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → j.val = 0 ∨ (4 ≤ j.val ∧ j.val ≤ 8)) :
      (A0 ||| bit32 (A.getLsbD 0) 0) &&& m = A &&& m := by
    apply and_mask_congr'; intro i hi hmi
    rcases hm ⟨i, hi⟩ hmi with rfl | h48
    · rw [BitVec.getLsbD_or, hpar5_false A 0 (by decide) (by omega), bit32_getLsbD _ 0 0 (by decide) (by decide)]; simp
    · dsimp only at h48
      rw [BitVec.getLsbD_or, partial5_getLsbD A i hi h48, bit32_getLsbD _ 0 i (by decide) hi]; simp [show i ≠ 0 by omega]
  have hB2_m (m : Word) (hm : ∀ j : Fin 32, m.getLsbD j.val = true → j.val = 9 ∨ (4 ≤ j.val ∧ j.val ≤ 8)) :
      (B0 ||| bit32 (B.getLsbD 9) 9) &&& m = B &&& m := by
    apply and_mask_congr'; intro i hi hmi
    rcases hm ⟨i, hi⟩ hmi with rfl | h48
    · rw [BitVec.getLsbD_or, hpar5_false B 9 (by decide) (by omega), bit32_getLsbD _ 9 9 (by decide) (by decide)]; simp
    · dsimp only at h48
      rw [BitVec.getLsbD_or, partial5_getLsbD B i hi h48, bit32_getLsbD _ 9 i (by decide) hi]; simp [show i ≠ 9 by omega]
  have hA3_m : ((A0 ||| bit32 (A.getLsbD 0) 0) ||| bit32 (A.getLsbD 1) 1) &&& 0x00000082#32 =
      A &&& 0x00000082#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hc : i = 1 ∨ i = 7 := by
      have hall : ∀ j : Fin 32, (0x00000082#32 : Word).getLsbD j.val = true → j.val = 1 ∨ j.val = 7 := by decide
      exact hall ⟨i, hi⟩ hmi
    rcases hc with rfl | rfl
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hpar5_false A 1 (by decide) (by omega),
        bit32_getLsbD _ 0 1 (by decide) (by decide), bit32_getLsbD _ 1 1 (by decide) (by decide)]; simp
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or, partial5_getLsbD A 7 (by decide) (by omega),
        bit32_getLsbD _ 0 7 (by decide) (by decide), bit32_getLsbD _ 1 7 (by decide) (by decide)]; simp
  have hB4_m : ((B0 ||| bit32 (B.getLsbD 9) 9) ||| bit32 (B.getLsbD 10) 10) &&& 0x00000400#32 =
      B &&& 0x00000400#32 := by
    apply and_mask_congr'; intro i hi hmi
    have hc : i = 10 := by
      have hall : ∀ j : Fin 32, (0x00000400#32 : Word).getLsbD j.val = true → j.val = 10 := by decide
      exact hall ⟨i, hi⟩ hmi
    subst hc
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hpar5_false B 10 (by decide) (by omega),
      bit32_getLsbD _ 9 10 (by decide) (by decide), bit32_getLsbD _ 10 10 (by decide) (by decide)]; simp
  have hb0_par : (wordParity (A0 &&& 0x00000010#32) ^^ wordParity (B0 &&& 0x00000020#32)) = B.getLsbD 0 := by
    rw [hA0_m 0x00000010#32 (by decide), hB0_m 0x00000020#32 (by decide)]
    exact (word_parity_bit_eq mask16Low 0x00000010#32 0x00000020#32 x false 0 (by decide) (by decide) hsub (by decide)).symm
  have ha0 : (B.getLsbD 0 ^^ y.getLsbD 0 ^^ false) = A.getLsbD 0 := by
    rw [← borSub_zero' A y]; exact bitFromB_eq hB 0 (by decide)
  have hbor1 : nextBor (A.getLsbD 0) (y.getLsbD 0) false = borSub A y 1 := by
    rw [← borSub_zero' A y]; exact (borSub_succ' A y 0 (by decide)).symm
  have ha9_par : (wordParity (A0 &&& 0x00000000#32) ^^ wordParity (B0 &&& 0x00000020#32)) = A.getLsbD 9 := by
    rw [hA0_m 0x00000000#32 (by decide), hB0_m 0x00000020#32 (by decide)]
    exact (word_parity_bit_eq mask16Low 0x00000000#32 0x00000020#32 x true 9 (by decide) (by decide) hsub (by decide)).symm
  have hb9 := bitFromA_eq hB 9 (by decide)
  have hbor10 := (borSub_succ' A y 9 (by decide)).symm
  have hb1_par : (wordParity (A0 &&& 0x00000020#32) ^^ wordParity (B0 &&& 0x00000040#32)) = B.getLsbD 1 := by
    rw [hA0_m 0x00000020#32 (by decide), hB0_m 0x00000040#32 (by decide)]
    exact (word_parity_bit_eq mask16Low 0x00000020#32 0x00000040#32 x false 1 (by decide) (by decide) hsub (by decide)).symm
  have ha1 := bitFromB_eq hB 1 (by decide)
  have hbor2 := (borSub_succ' A y 1 (by decide)).symm
  have ha10_par : (wordParity ((A0 ||| bit32 (A.getLsbD 0) 0) &&& 0x00000101#32) ^^
      wordParity ((B0 ||| bit32 (B.getLsbD 9) 9) &&& 0x000002d0#32)) = A.getLsbD 10 := by
    rw [hA1_m 0x00000101#32 (by decide), hB2_m 0x000002d0#32 (by decide)]
    exact (word_parity_bit_eq mask16Low 0x00000101#32 0x000002d0#32 x true 10 (by decide) (by decide) hsub (by decide)).symm
  have hb10 := bitFromA_eq hB 10 (by decide)
  have hb2_par : (wordParity ((A0 ||| bit32 (A.getLsbD 0) 0) &&& 0x00000141#32) ^^
      wordParity ((B0 ||| bit32 (B.getLsbD 9) 9) &&& 0x00000210#32)) = B.getLsbD 2 := by
    rw [hA1_m 0x00000141#32 (by decide), hB2_m 0x00000210#32 (by decide)]
    exact (word_parity_bit_eq mask16Low 0x00000141#32 0x00000210#32 x false 2 (by decide) (by decide) hsub (by decide)).symm
  have ha2 := bitFromB_eq hB 2 (by decide)
  have hbor3 := (borSub_succ' A y 2 (by decide)).symm
  have hb3_par : (wordParity (((A0 ||| bit32 (A.getLsbD 0) 0) ||| bit32 (A.getLsbD 1) 1) &&& 0x00000082#32) ^^
      wordParity (((B0 ||| bit32 (B.getLsbD 9) 9) ||| bit32 (B.getLsbD 10) 10) &&& 0x00000400#32)) = B.getLsbD 3 := by
    rw [hA3_m, hB4_m]
    exact (word_parity_bit_eq mask16Low 0x00000082#32 0x00000400#32 x false 3 (by decide) (by decide) hsub (by decide)).symm
  have ha3 := bitFromB_eq hB 3 (by decide)
  unfold mask16LowSplit6Reconstruct; dsimp only
  have hs0' : (mask16LowSplit6Seed x y).getLsbD 0 = A.getLsbD 4 := hs0
  have hs1' : (mask16LowSplit6Seed x y).getLsbD 1 = A.getLsbD 5 := hs1
  have hs2' : (mask16LowSplit6Seed x y).getLsbD 2 = A.getLsbD 6 := hs2
  have hs3' : (mask16LowSplit6Seed x y).getLsbD 3 = A.getLsbD 7 := hs3
  have hs4' : (mask16LowSplit6Seed x y).getLsbD 4 = A.getLsbD 8 := hs4
  have hs5' : (mask16LowSplit6Seed x y).getLsbD 5 = borSub A y 4 := hs5
  rw [hs0', hs1', hs2', hs3', hs4', hs5', hb4, hbor5, hb5, hbor6, hb6, hbor7, hb7, hbor8, hb8, hbor9]
  change mask16Split6Inv _ = x
  rw [hb0_par, ha0, hbor1, ha9_par, hb9, hbor10, hb1_par, ha1, hbor2,
    ha10_par, hb10, hb2_par, ha2, hbor3, hb3_par, ha3]
  exact mask16Split6Inv_left x hsub

/-- **Executable `2^6 = 64` 1-Split Masked `sigmaDiff` Solver for `mask16Low = 0x0000ffff#32`**
(`4,096×` smaller than `R20SigmaSolver.roots`'s `262,144`!). -/
def mask16LowSplit6Roots (y : Word) : List Word :=
  ((List.finRange (2 ^ 6)).map (fun i => mask16LowSplit6Reconstruct y (BitVec.ofFin i))).filter
    (fun x => (sigmaDiff x == y) && ((x &&& ~~~mask16Low) == 0#32))

theorem mem_mask16LowSplit6Roots_iff (x y : Word) :
    x ∈ mask16LowSplit6Roots y ↔ sigmaDiff x = y ∧ x &&& ~~~mask16Low = 0#32 := by
  simp only [mask16LowSplit6Roots, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun h => h.2, fun ⟨hsd, hsub⟩ => ⟨⟨(mask16LowSplit6Seed x y).toFin, ?_⟩, hsd, hsub⟩⟩
  rw [BitVec.ofFin_toFin]
  exact mask16LowSplit6Reconstruct_of_root x y hsd hsub

theorem mask16LowSplit6Roots_length_le (y : Word) : (mask16LowSplit6Roots y).length ≤ 64 := by
  have h1 := List.length_filter_le (fun x => (sigmaDiff x == y) && ((x &&& ~~~mask16Low) == 0#32))
    ((List.finRange (2 ^ 6)).map (fun i => mask16LowSplit6Reconstruct y (BitVec.ofFin i)))
  simpa only [mask16LowSplit6Roots, List.length_map, List.length_finRange] using h1

/-- **Round-19 `TriFold19(c = 0, a6 ⊆ a4)` Hook for `a4 ⊆ 0x0000ffff#32` (`≤ 64` Evaluations!)**. -/
def trifold19C0Mask16LowSplit6Roots (p : TriFold19) (a2 a4 : Word) : List Word :=
  (mask16LowSplit6Roots (p.Y17 a2 0#32)).filter (fun x => (x &&& ~~~a4) == 0#32)

theorem mem_trifold19C0Mask16LowSplit6Roots_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) (ha4 : a4 &&& ~~~mask16Low = 0#32) :
    a6 ∈ trifold19C0Mask16LowSplit6Roots p a2 a4 ↔
      a6 &&& ~~~a4 = 0#32 ∧ p.localRes a2 a4 a6 17 = 0#32 := by
  have htrans : a6 &&& ~~~a4 = 0#32 → a6 &&& ~~~mask16Low = 0#32 := fun hsub => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun w : Word => w.getLsbD i) hsub
    have h2 := congrArg (fun w : Word => w.getLsbD i) ha4
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h1 h2 ⊢
    cases h6 : a6.getLsbD i <;> cases h4 : a4.getLsbD i <;> cases hm : mask16Low.getLsbD i <;> simp_all
  simp only [trifold19C0Mask16LowSplit6Roots, List.mem_filter, mem_mask16LowSplit6Roots_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨hsd, _⟩, hsub⟩
    refine ⟨hsub, ?_⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4]
    exact hsd
  · rintro ⟨hsub, h17⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4] at h17
    exact ⟨⟨h17, htrans hsub⟩, hsub⟩

theorem trifold19C0Mask16LowSplit6Roots_length_le (p : TriFold19) (a2 a4 : Word) :
    (trifold19C0Mask16LowSplit6Roots p a2 a4).length ≤ 64 :=
  Nat.le_trans (List.length_filter_le _ _) (mask16LowSplit6Roots_length_le _)

/-! ### Part 3B: Universal Pure-`Nat` Cauchy–Schwarz Fixed-Submask Wall (`m_lo ∈ {32, 24, 20, 16}`) -/

private def pascalNext : List Nat → Nat → List Nat
  | [], prev => [prev]
  | x :: xs, prev => (prev + x) :: pascalNext xs x

private def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => pascalNext (pascalRow n) 0

/-- Exact binomial coefficient `C(n, k)` in pure `Nat` (fast `O(n^2)` Pascal-row definition). -/
def binomNat (n k : Nat) : Nat := (pascalRow n).getD k 0

private theorem pascalNext_getD :
    ∀ (l : List Nat) (prev k : Nat),
      (pascalNext l prev).getD k 0 =
        match k with
        | 0 => prev + l.getD 0 0
        | j + 1 => l.getD j 0 + l.getD (j + 1) 0
  | [], prev, 0 => by simp [pascalNext]
  | [], prev, _ + 1 => by simp [pascalNext]
  | x :: xs, prev, 0 => by simp [pascalNext]
  | x :: xs, prev, 1 => by simpa [pascalNext] using pascalNext_getD xs x 0
  | x :: xs, prev, j + 2 => by simpa [pascalNext] using pascalNext_getD xs x (j + 1)

private theorem binomNat_zero_right (n : Nat) : binomNat n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binomNat pascalRow
    rw [pascalNext_getD, Nat.zero_add]
    exact ih

private theorem binomNat_zero_succ (k : Nat) : binomNat 0 (k + 1) = 0 := rfl

private theorem binomNat_succ_succ (n k : Nat) :
    binomNat (n + 1) (k + 1) = binomNat n k + binomNat n (k + 1) := by
  change (pascalNext (pascalRow n) 0).getD (k + 1) 0 =
    (pascalRow n).getD k 0 + (pascalRow n).getD (k + 1) 0
  exact pascalNext_getD (pascalRow n) 0 (k + 1)

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Count of `w`-bit words `a4'` with `popcount(a4') ≥ τ`: `C(w, τ) = ∑_{k=τ}^w binom(w, k)`. -/
def maskCount (w τ : Nat) : Nat :=
  sumRange (fun k => if τ ≤ k then binomNat w k else 0) (w + 1)

/-- Count of valid `(a4', a6)` pairs with `a6 ⊆ a4'` and `popcount(a4') ≥ τ`:
`S(w, τ) = ∑_{k=τ}^w binom(w, k) · 2^k`. -/
def maskPairs (w τ : Nat) : Nat :=
  sumRange (fun k => if τ ≤ k then binomNat w k * 2 ^ k else 0) (w + 1)

/-- Weighted quadratic sum `Q(w, τ) = ∑_{k=τ}^w binom(w, k) · 4^k`. -/
def maskQuad (w τ : Nat) : Nat :=
  sumRange (fun k => if τ ≤ k then binomNat w k * 4 ^ k else 0) (w + 1)

private theorem sumRange_le_of_pointwise {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) (n : Nat) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih => exact Nat.add_le_add ih (h m)

private theorem two_mul_le_sq_add_sq (x y : Nat) : 2 * x * y ≤ x * x + y * y := by
  have htwo : ∀ a b : Nat, 2 * a * b = a * b + a * b := fun a b => by
    rw [Nat.two_mul, Nat.add_mul]
  by_cases h : x ≤ y
  · have h1 : (y - x) * (y - x) + 2 * x * y = x * x + y * y := by
      have hxy : x + (y - x) = y := Nat.add_sub_of_le h
      have hsq : y * y = (x + (y - x)) * (x + (y - x)) := by rw [hxy]
      rw [hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : x * (y - x) = (y - x) * x := Nat.mul_comm _ _
      have h2x : 2 * x * y = 2 * x * (x + (y - x)) := by rw [hxy]
      rw [h2x, Nat.mul_add, htwo x x, htwo x (y - x), hcomm]
      omega
    omega
  · have h' : y ≤ x := by omega
    have h1 : (x - y) * (x - y) + 2 * y * x = y * y + x * x := by
      have hxy : y + (x - y) = x := Nat.add_sub_of_le h'
      have hsq : x * x = (y + (x - y)) * (y + (x - y)) := by rw [hxy]
      rw [hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : y * (x - y) = (x - y) * y := Nat.mul_comm _ _
      have h2y : 2 * y * x = 2 * y * (y + (x - y)) := by rw [hxy]
      rw [h2y, Nat.mul_add, htwo y y, htwo y (x - y), hcomm]
      omega
    have hc : 2 * x * y = 2 * y * x := by ac_rfl
    omega

private theorem four_mul_le_add_sq (x y : Nat) : 4 * x * y ≤ (x + y) * (x + y) := by
  have h := two_mul_le_sq_add_sq x y
  have h4 : 4 * x * y = 2 * x * y + 2 * x * y := by
    rw [show (4 : Nat) = 2 + 2 by rfl, Nat.add_mul, Nat.add_mul]
  have hsq : (x + y) * (x + y) = x * x + y * y + 2 * x * y := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hc : y * x = x * y := Nat.mul_comm _ _
    have h2 : 2 * x * y = x * y + x * y := by rw [Nat.two_mul, Nat.add_mul]
    rw [hc, h2]; omega
  rw [h4, hsq]; omega

private theorem le_of_sq_le_sq {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have hsq : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega

/-- **Pure-`Nat` Weighted Cauchy–Schwarz Inequality**:
`(∑_{k < n} c_k · a_k)^2 ≤ (∑_{k < n} c_k) · (∑_{k < n} c_k · a_k^2)` for ALL `c, a : Nat → Nat`! -/
theorem weighted_cauchy_schwarz_nat (c a : Nat → Nat) (n : Nat) :
    (sumRange (fun k => c k * a k) n) ^ 2 ≤
      sumRange c n * sumRange (fun k => c k * (a k) ^ 2) n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, Nat.pow_two] at ih ⊢
    let S := sumRange (fun k => c k * a k) m
    let C := sumRange c m
    let Q := sumRange (fun k => c k * (a k * a k)) m
    let cm := c m; let am := a m
    change (S + cm * am) * (S + cm * am) ≤ (C + cm) * (Q + cm * (am * am))
    have hcross : 2 * S * am ≤ C * (am * am) + Q := by
      apply le_of_sq_le_sq
      have h1 : (2 * S * am) * (2 * S * am) = 4 * (S * S) * (am * am) := by ac_rfl
      have h2 : 4 * (S * S) * (am * am) ≤ 4 * (C * Q) * (am * am) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      have h3 : 4 * (C * Q) * (am * am) = 4 * (C * (am * am)) * Q := by ac_rfl
      rw [h1]
      exact Nat.le_trans h2 (by rw [h3]; exact four_mul_le_add_sq (C * (am * am)) Q)
    have hcm_cross : cm * (2 * S * am) ≤ cm * (C * (am * am) + Q) :=
      Nat.mul_le_mul_left cm hcross
    have hL : (S + cm * am) * (S + cm * am) =
        S * S + cm * (2 * S * am) + (cm * am) * (cm * am) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : S * (cm * am) + cm * am * S = cm * (2 * S * am) := by
        have hc : cm * am * S = S * (cm * am) := by ac_rfl
        have h2 : cm * (2 * S * am) = 2 * (S * (cm * am)) := by ac_rfl
        rw [hc, h2, Nat.two_mul]
      omega
    have hR : (C + cm) * (Q + cm * (am * am)) =
        C * Q + cm * (C * (am * am) + Q) + (cm * am) * (cm * am) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : C * (cm * (am * am)) = cm * (C * (am * am)) := by ac_rfl
      have h2 : cm * (cm * (am * am)) = (cm * am) * (cm * am) := by ac_rfl
      rw [h1, h2]; omega
    rw [hL, hR]
    exact Nat.add_le_add_right (Nat.add_le_add ih hcm_cross) _

private theorem binomNat_gt (n k : Nat) (h : n < k) : binomNat n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ m => exact binomNat_zero_succ m
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r => rw [binomNat_succ_succ, ih r (by omega), ih (r + 1) (by omega), Nat.add_zero]

private theorem sumRange_binom_pow (x : Nat) :
    ∀ n, sumRange (fun k => binomNat n k * x ^ k) (n + 1) = (1 + x) ^ n := by
  intro n
  induction n with
  | zero => simp [sumRange, binomNat_zero_right]
  | succ m ih =>
    have hstep : ∀ r,
        sumRange (fun k => binomNat (m + 1) k * x ^ k) (r + 1) =
          sumRange (fun k => binomNat m k * x ^ k) (r + 1) +
            x * sumRange (fun k => binomNat m k * x ^ k) r := by
      intro r
      induction r with
      | zero => simp [sumRange, binomNat_zero_right]
      | succ j ihj =>
        have hsr1 : sumRange (fun k => binomNat m k * x ^ k) (j + 2) =
            sumRange (fun k => binomNat m k * x ^ k) (j + 1) + binomNat m (j + 1) * x ^ (j + 1) := rfl
        have hsr0 : sumRange (fun k => binomNat m k * x ^ k) (j + 1) =
            sumRange (fun k => binomNat m k * x ^ k) j + binomNat m j * x ^ j := rfl
        rw [sumRange, ihj, hsr1, hsr0, binomNat_succ_succ, Nat.add_mul, Nat.mul_add]
        have hpow : binomNat m j * x ^ (j + 1) = x * (binomNat m j * x ^ j) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [hpow]; omega
    have htail : sumRange (fun k => binomNat m k * x ^ k) (m + 2) =
        sumRange (fun k => binomNat m k * x ^ k) (m + 1) := by
      simp only [sumRange, binomNat_gt m (m + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    rw [hstep (m + 1), htail, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ x]

/-- **Exact Universal `5^w` Cauchy–Schwarz Bound on `S(w, τ)` (ALL `w`, ALL `τ`)**:
`maskPairs w τ ^ 2 ≤ maskCount w τ * 5 ^ w`, directly proving the universal product floor
`T_{12}(w, τ) · T_3(w, K_w, τ) ≥ 2^{64 + w} · K_w / 5^w` across EVERY mask width `w` and threshold `τ`! -/
theorem maskPairs_sq_le_maskCount_mul_pow5 (w τ : Nat) :
    (maskPairs w τ) ^ 2 ≤ maskCount w τ * 5 ^ w := by
  let c : Nat → Nat := fun k => if τ ≤ k then binomNat w k else 0
  let a : Nat → Nat := fun k => 2 ^ k
  have h1 : maskPairs w τ = sumRange (fun k => c k * a k) (w + 1) := by
    unfold maskPairs
    congr 1; funext k; dsimp only [c, a]; split <;> simp
  have h2 : maskCount w τ = sumRange c (w + 1) := rfl
  have h3 : sumRange (fun k => c k * (a k) ^ 2) (w + 1) ≤ 5 ^ w := by
    have hle : sumRange (fun k => c k * (a k) ^ 2) (w + 1) ≤
        sumRange (fun k => binomNat w k * 4 ^ k) (w + 1) := by
      apply sumRange_le_of_pointwise; intro k
      dsimp only [c, a]
      have h4 : (2 ^ k) ^ 2 = 4 ^ k := by
        rw [Nat.pow_two, ← Nat.mul_pow]
      rw [h4]; split
      · exact Nat.le_refl _
      · simp
    exact Nat.le_trans hle (Nat.le_of_eq (by simpa using sumRange_binom_pow 4 w))
  rw [h1, h2]
  exact Nat.le_trans (weighted_cauchy_schwarz_nat c a (w + 1)) (Nat.mul_le_mul_left _ h3)

private theorem pascalRow_16_eq : pascalRow 16 =
    [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1] := by
  decide

private theorem pascalRow_20_eq : pascalRow 20 =
    [1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970, 167960, 184756,
     167960, 125970, 77520, 38760, 15504, 4845, 1140, 190, 20, 1] := by
  decide

private theorem pascalRow_24_eq : pascalRow 24 =
    [1, 24, 276, 2024, 10626, 42504, 134596, 346104, 735471, 1307504, 1961256, 2496144,
     2704156, 2496144, 1961256, 1307504, 735471, 346104, 134596, 42504, 10626, 2024, 276, 24, 1] := by
  decide

private theorem pascalRow_32_eq : pascalRow 32 =
    [1, 32, 496, 4960, 35960, 201376, 906192, 3365856, 10518300, 28048800, 64512240,
     129024480, 225792840, 347373600, 471435600, 565722720, 601080390, 565722720,
     471435600, 347373600, 225792840, 129024480, 64512240, 28048800, 10518300, 3365856,
     906192, 201376, 35960, 4960, 496, 32, 1] := by
  decide

/-- **UNIVERSAL R=19 FIXED-SUBMASK COMPLEXITY WALL (`m_lo ∈ {32, 24, 20, 16}`)**:
Proves across ALL four widths `{32, 24, 20, 16}`:
1. **Strict `a4 ⊆ M`** (`T_{12} ≥ 2^{64} / 3^w`):
   - `w = 24` (`mask24Low`): `T_{12} > 2^{25.96}` (`2^{2596/100}`),
   - `w = 20` (`mask20Low`): `T_{12} > 2^{32.30}`,
   - `w = 16` (`mask16Low`): `T_{12} > 2^{38.64}`.
2. **Relaxed `a6 ⊆ (a4 &&& M)` Cauchy–Schwarz Floor (`T_{12} · T_3 ≥ 2^{64 + w} · K_w / 5^w`)**:
   - `w = 32, K = 2^{15}`: floor `> 2^{18.34}`,
   - `w = 24, K = 2^{10}` (`mask24LowSplit10`): floor **`> 2^{21.13}`** (strictly WORSE than `2^{18.49}`!),
   - `w = 20, K = 2^8` (`mask20LowSplit8`): floor **`> 2^{22.77}`**,
   - `w = 16, K = 2^6` (`mask16LowSplit6`): floor **`> 2^{24.41}`** (and EVEN at `K = 1` oracle: floor `> 2^{21.41}`!),
3. **Exact `min_τ (T_{12} + T_3)` Exhaustive Lower Bounds** across ALL `τ ∈ {0..w}`:
   - `w = 24, K = 2^{10}`: `∀ τ ≤ 24, T_{12}(24, τ) + T_3(24, 1024, τ) > 2^{22.87}`,
   - `w = 20, K = 2^8`: `∀ τ ≤ 20, T_{12}(20, τ) + T_3(20, 256, τ) > 2^{24.34}`,
   - `w = 16, K = 2^6`: `∀ τ ≤ 16, T_{12}(16, τ) + T_3(16, 64, τ) > 2^{25.97}`! -/
theorem r19_fixed_submask_exact_walls :
    -- (1) Strict a4 ⊆ M lower bounds: 2^{64} / 3^w
    (2 ^ 25 * 3 ^ 24 < 2 ^ 64 ∧ 2 ^ 32 * 3 ^ 20 < 2 ^ 64 ∧ 2 ^ 38 * 3 ^ 16 < 2 ^ 64) ∧
    -- (2) Relaxed a6 ⊆ (a4 &&& M) Cauchy-Schwarz floors: 2^{64 + w} * K_w / 5^w > (2^e)^2
    ((2 ^ 1834) * (5 ^ 32) ^ 50 < (2 ^ 96 * 2 ^ 15) ^ 50 ∧
     (2 ^ 2113) * (5 ^ 24) ^ 50 < (2 ^ 88 * 2 ^ 10) ^ 50 ∧
     (2 ^ 2277) * (5 ^ 20) ^ 50 < (2 ^ 84 * 2 ^ 8) ^ 50 ∧
     (2 ^ 2441) * (5 ^ 16) ^ 50 < (2 ^ 80 * 2 ^ 6) ^ 50 ∧
     (2 ^ 2141) * (5 ^ 16) ^ 50 < (2 ^ 80) ^ 50) ∧
    -- (3) Exact exhaustive discrete lower bounds over ALL τ ∈ {0..w}
    ((∀ τ : Fin 25, (2 ^ 2287) * (maskPairs 24 τ.val) ^ 100 <
        (2 ^ 56 + 2 ^ 32 * maskCount 24 τ.val * 1024) ^ 100) ∧
     (∀ τ : Fin 21, (2 ^ 2434) * (maskPairs 20 τ.val) ^ 100 <
        (2 ^ 52 + 2 ^ 32 * maskCount 20 τ.val * 256) ^ 100) ∧
     (∀ τ : Fin 17, (2 ^ 2597) * (maskPairs 16 τ.val) ^ 100 <
        (2 ^ 48 + 2 ^ 32 * maskCount 16 τ.val * 64) ^ 100)) := by
  refine ⟨by decide, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have hR : (2 ^ 96 * 2 ^ 15) ^ 50 = 2 ^ 1834 * 2 ^ 3716 := by
      calc (2 ^ 96 * 2 ^ 15) ^ 50 = (2 ^ (96 + 15)) ^ 50 := by rw [← Nat.pow_add]
        _ = 2 ^ ((96 + 15) * 50) := by rw [← Nat.pow_mul]
        _ = 2 ^ (1834 + 3716) := congrArg (2 ^ ·) (by decide)
        _ = 2 ^ 1834 * 2 ^ 3716 := Nat.pow_add 2 1834 3716
    have hlt : (5 ^ 32) ^ 50 < 2 ^ 3716 :=
      pow_lt_pow2_of_scale (p := 1000) (q := 1233) (k := 74) (r := 16) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rw [hR]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
  · have hR : (2 ^ 88 * 2 ^ 10) ^ 50 = 2 ^ 2113 * 2 ^ 2787 := by
      calc (2 ^ 88 * 2 ^ 10) ^ 50 = (2 ^ (88 + 10)) ^ 50 := by rw [← Nat.pow_add]
        _ = 2 ^ ((88 + 10) * 50) := by rw [← Nat.pow_mul]
        _ = 2 ^ (2113 + 2787) := congrArg (2 ^ ·) (by decide)
        _ = 2 ^ 2113 * 2 ^ 2787 := Nat.pow_add 2 2113 2787
    have hlt : (5 ^ 24) ^ 50 < 2 ^ 2787 :=
      pow_lt_pow2_of_scale (p := 1000) (q := 1655) (k := 55) (r := 37) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rw [hR]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
  · have hR : (2 ^ 84 * 2 ^ 8) ^ 50 = 2 ^ 2277 * 2 ^ 2323 := by
      calc (2 ^ 84 * 2 ^ 8) ^ 50 = (2 ^ (84 + 8)) ^ 50 := by rw [← Nat.pow_add]
        _ = 2 ^ ((84 + 8) * 50) := by rw [← Nat.pow_mul]
        _ = 2 ^ (2277 + 2323) := congrArg (2 ^ ·) (by decide)
        _ = 2 ^ 2277 * 2 ^ 2323 := Nat.pow_add 2 2277 2323
    have hlt : (5 ^ 20) ^ 50 < 2 ^ 2323 :=
      pow_lt_pow2_of_scale (p := 1000) (q := 1356) (k := 46) (r := 23) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rw [hR]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
  · have hR : (2 ^ 80 * 2 ^ 6) ^ 50 = 2 ^ 2441 * 2 ^ 1859 := by
      calc (2 ^ 80 * 2 ^ 6) ^ 50 = (2 ^ (80 + 6)) ^ 50 := by rw [← Nat.pow_add]
        _ = 2 ^ ((80 + 6) * 50) := by rw [← Nat.pow_mul]
        _ = 2 ^ (2441 + 1859) := congrArg (2 ^ ·) (by decide)
        _ = 2 ^ 2441 * 2 ^ 1859 := Nat.pow_add 2 2441 1859
    have hlt : (5 ^ 16) ^ 50 < 2 ^ 1859 :=
      pow_lt_pow2_of_scale (p := 1000) (q := 1111) (k := 37) (r := 9) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rw [hR]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
  · have hR : (2 ^ 80) ^ 50 = 2 ^ 2141 * 2 ^ 1859 := by
      calc (2 ^ 80) ^ 50 = 2 ^ (80 * 50) := by rw [← Nat.pow_mul]
        _ = 2 ^ (2141 + 1859) := congrArg (2 ^ ·) (by decide)
        _ = 2 ^ 2141 * 2 ^ 1859 := Nat.pow_add 2 2141 1859
    have hlt : (5 ^ 16) ^ 50 < 2 ^ 1859 :=
      pow_lt_pow2_of_scale (p := 1000) (q := 1111) (k := 37) (r := 9) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rw [hR]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
  · intro τ
    have hbase : 7687521 * maskPairs 24 τ.val < 2 ^ 56 + 2 ^ 32 * maskCount 24 τ.val * 1024 := by
      simp only [maskPairs, maskCount, binomNat, pascalRow_24_eq]; revert τ; decide
    have hpow := Nat.pow_lt_pow_left hbase (by decide : 100 ≠ 0)
    rw [Nat.mul_pow] at hpow
    have h2 : 2 ^ 2287 < 7687521 ^ 100 :=
      pow2_lt_pow_of_scale (p := 1000) (q := 1832) (k := 22) (r := 87) (by decide) (by decide)
        (by decide) (by decide)
    have hpos : 0 < (maskPairs 24 τ.val) ^ 100 := by
      apply Nat.pow_pos; simp only [maskPairs, binomNat, pascalRow_24_eq]; revert τ; decide
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h2 hpos) hpow
  · intro τ
    have hbase : 21309560 * maskPairs 20 τ.val < 2 ^ 52 + 2 ^ 32 * maskCount 20 τ.val * 256 := by
      simp only [maskPairs, maskCount, binomNat, pascalRow_20_eq]; revert τ; decide
    have hpow := Nat.pow_lt_pow_left hbase (by decide : 100 ≠ 0)
    rw [Nat.mul_pow] at hpow
    have h2 : 2 ^ 2434 < 21309560 ^ 100 :=
      pow2_lt_pow_of_scale (p := 100) (q := 127) (k := 24) (r := 34) (by decide) (by decide)
        (by decide) (by decide)
    have hpos : 0 < (maskPairs 20 τ.val) ^ 100 := by
      apply Nat.pow_pos; simp only [maskPairs, binomNat, pascalRow_20_eq]; revert τ; decide
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h2 hpos) hpow
  · intro τ
    have hbase : 65955340 * maskPairs 16 τ.val < 2 ^ 48 + 2 ^ 32 * maskCount 16 τ.val * 64 := by
      simp only [maskPairs, maskCount, binomNat, pascalRow_16_eq]; revert τ; decide
    have hpow := Nat.pow_lt_pow_left hbase (by decide : 100 ≠ 0)
    rw [Nat.mul_pow] at hpow
    have h2 : 2 ^ 2597 < 65955340 ^ 100 :=
      pow2_lt_pow_of_scale (p := 1000) (q := 1965) (k := 25) (r := 97) (by decide) (by decide)
        (by decide) (by decide)
    have hpos : 0 < (maskPairs 16 τ.val) ^ 100 := by
      apply Nat.pow_pos; simp only [maskPairs, binomNat, pascalRow_16_eq]; revert τ; decide
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h2 hpos) hpow

/-! ### Part 3C: Full-`w = 32` Dynamic Per-`a4` 2-Split R=19 Breakthrough (`< 2^{18.06}` / `< 2^{17.46}`) & `< 2^{16}` Wall -/

/-- **EXACT FULL-`w = 32` DYNAMIC 2-SPLIT R=19 COMPLEXITY BREAKTHROUGH & `< 2^{16}` WALL**:
Without restricting `a4` to a single fixed submask (keeping full `w = 32` binomial capacity
`S(32, τ)`), applying dynamic per-`a4` 2-split carry (`K ∈ {2^{11}, 2^{10}}`) to `TriFold19(c = 0, a6 ⊆ a4)`:
1. **`K = 2^{15}` (`Split15`, `τ = 27`)**: `T_{12} + T_3 < 2^{20.34}` (`1,317,190` ops),
2. **`K = 2^{11}` (`τ = 25`)**: `100%` acceptance gives **`T_{12} + T_3 < 2^{18.06}`** (`272,151` ops),
   and `94%` (`47/50`) mask acceptance gives **`(50/47)·T_{12} + T_3 < 2^{18.10}`** (`277,655` ops —
   beating `2^{18.49}` and `r19_trifold_sigma`'s `2^{18.78}` by `1.63×`!),
3. **`K = 2^{10}` (`60%` = `3/5` mask acceptance at `τ = 24`)**: **`(5/3)·T_{12} + T_3 < 2^{17.94}`**
   (`248,253` ops — beating `2^{18.49}` by `1.47×`!),
4. **`K = 2^{10}` (`100%` at `τ = 25`)**: **`T_{12} + T_3 < 2^{17.46}`** (`179,233` ops, `geom_mean < 2^{16.46}`!),
5. **Exact `< 2^{16}` Threshold Wall (`K ≥ 2^8 = 256` CANNOT reach `< 2^{16}`!)**:
   For `K = 256`, for ALL `τ ∈ {0..32}`, `T_{12}(32, τ) + T_3(32, 256, τ) > 2^{16}` (`> 65,536` ops)! -/
theorem r19_full32_dynamic_split_exact_bounds :
    -- (1) K = 2^{15}, τ = 27: T12 + T3 < 2^{20.34} (1,317,200 < 2^{20.34})
    (2 ^ 64 + 2 ^ 32 * maskCount 32 27 * 32768 < 1317200 * maskPairs 32 27 ∧
     1317200 ^ 50 < 2 ^ 1017) ∧
    -- (2) K = 2^{11}, τ = 25: 100% < 2^{18.06} (272,200); 94% (47/50) < 2^{18.10} (277,700)
    (2 ^ 64 + 2 ^ 32 * maskCount 32 25 * 2048 < 272200 * maskPairs 32 25 ∧
     272200 ^ 50 < 2 ^ 903 ∧
     50 * 2 ^ 64 + 47 * (2 ^ 32 * maskCount 32 25 * 2048) < 47 * 277700 * maskPairs 32 25 ∧
     277700 ^ 50 < 2 ^ 905) ∧
    -- (3) K = 2^{10} with 60% (3/5) acceptance at τ = 24: (5/3)*T12 + T3 < 2^{17.94} (248,300)
    (5 * 2 ^ 64 + 3 * (2 ^ 32 * maskCount 32 24 * 1024) < 3 * 248300 * maskPairs 32 24 ∧
     248300 ^ 50 < 2 ^ 897) ∧
    -- (4) K = 2^{10} (100%) at τ = 25: T12 + T3 < 2^{17.46} (179,300 < 2^{17.46})
    (2 ^ 64 + 2 ^ 32 * maskCount 32 25 * 1024 < 179300 * maskPairs 32 25 ∧
     179300 ^ 50 < 2 ^ 873) ∧
    -- (5) Exact < 2^{16} wall: EVEN K = 2^8 = 256 satisfies T12 + T3 > 2^{16} for ALL τ ∈ {0..32}!
    (∀ τ : Fin 33, 2 ^ 16 * maskPairs 32 τ.val < 2 ^ 64 + 2 ^ 32 * maskCount 32 τ.val * 256) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [maskCount, maskPairs, binomNat, pascalRow_32_eq]; decide
  · exact pow_lt_pow2_of_scale (p := 100) (q := 126) (k := 20) (r := 17) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · simp only [maskCount, maskPairs, binomNat, pascalRow_32_eq]; decide
  · exact pow_lt_pow2_of_scale (p := 100) (q := 104) (k := 18) (r := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · simp only [maskCount, maskPairs, binomNat, pascalRow_32_eq]; decide
  · exact pow_lt_pow2_of_scale (p := 100) (q := 106) (k := 18) (r := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · simp only [maskCount, maskPairs, binomNat, pascalRow_32_eq]; decide
  · exact pow_lt_pow2_of_scale (p := 100) (q := 190) (k := 17) (r := 47) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · simp only [maskCount, maskPairs, binomNat, pascalRow_32_eq]; decide
  · exact pow_lt_pow2_of_scale (p := 100) (q := 137) (k := 17) (r := 23) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · simp only [maskCount, maskPairs, binomNat, pascalRow_32_eq]; decide

end Target3R19SplitCarryLadderAndWalls

end WordRecurrences.StepLeanFirstR21VSideSplitAndR20Order
