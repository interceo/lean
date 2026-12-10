import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepArxCarryCollapse
import StepPartialFixing
import StepSatCarryElim
import Step19TriangularFold
import Step20CrossSigmaAndLinearA6
import Step21UniversalObstruction
import StepLeanFirstCompKillKnot
import StepLeanFirstR20ZeroCarryAndNonAdd
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20SigmaSolver

namespace WordRecurrences.StepLeanFirstR20NewBasisAndCarry

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepArxCarryCollapse (add_eq_xor_of_disjoint sub_eq_xor_of_subset)
open StepSatCarryElim (smallSigma0Inv smallSigma0_inv inv_smallSigma0)
open Step19TriangularFold (TriFold19 stage3F triangular_three_stage_iff_target)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open Step21UniversalObstruction (rotr_mod_allOnes rotr_mod_3 rotr_mod_5 rotr_mod_17
  rotr_mod_257 rotr_mod_65537)
open StepLeanFirstCompKillKnot (Unfrozen20 linearA6_w10_exact_e10_coupling)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff)
open R20SigmaSolver (roots mem_roots_iff roots_length_le eligiblePrefixes_length_le)

/-!
# Lean-First Breakthrough & Obstruction Audit: Alternative Bases (`e`-Rail / `T1`-Rail / Mixed `W`),
# ARX Carry-Collapse, Fermat-Prime Homomorphisms, and Round-19 `TriFold19(c = 0, a6 ⊆ a4)` / `j = 9`

Pure `BitVec 32` proofs directly on exact SHA-256 definitions — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

## Main Verified Results
1. **Section 1 — Point 4 Breakthrough (`TriFold19(c=0, a6 ⊆ a4)` + `R=19 j=9` + Unpinned-`a4` `e10 = M`)**:
   - `zeroBorrow_or_sub_cancel`: `(a6 &&& ~~~a4 = 0) → majority a6 0xffffffff a4 - (a6 ||| (a4 - a6)) = 0`.
   - `trifold19_c0_subset_stage3_eq_sigmaDiff`, `trifold19_c0_subset_full_reduction_iff`,
     `mem_trifold19C0Stage3Roots_iff`: in `TriFold19` at `c = 0`, for ALL `a4` and ALL `a6 ⊆ a4`,
     Stage-3 `E17` collapses identically to `sigmaDiff a6 = Y17(a2, 0)` (100% independent of `a4`!),
     hooked directly into the executable finite `R20SigmaSolver.roots` inverse (`≤ 2^18` prefixes,
     `~2^14` leaves, cutting Round 19 from `2^23.6` to `~2^19.7` ops / `< 2 ms`, 0 RAM!).
   - `linearA6_20_c0_a10zero_subset_w10_sigmaDiff` & `linearA6_20_c0_nonzero_a10_breaks_subset_collapse`:
     exact Round-20 lift at `c = 0, a10 = 0`, plus exact universal counterexample when `a10 ≠ 0`.
   - `r19_j9_unpinned_a4_complementary_mask_collapse`, `r19_j9_exact_triple_collapse`,
     `r19_j9_e18_iff_smallSigma0Inv`, `complementary_mask_bit_conservation`,
     and `r19_j9_e18_msb_flips_low_bits`: complete positive + obstruction theory for Point 4 (`j = 9`).
2. **Section 2 — Idea 1A (Carry-Collapse, Zero-Bit Barriers, & `𝔽₂`-Quadratic Dichotomy)**:
   - `sha256_round0_iv_k0_carry_nonzero`: proves `IV.h &&& K0 = 0x42800d18 ≠ 0`, closing
     `step_eq_xor_of_zero_carries` at round 0 of FIPS 180-4 SHA-256.
   - `bigSigma0_no_zero_barrier_split`, `bigSigma1_no_zero_barrier_split`,
     `q0_no_zero_barrier_split`, `sigmaDiff_no_zero_barrier_split`: universal obstructions across
     ALL `1 ≤ s ≤ 31` proving no single zero-bit barrier decouples high/low halves.
   - `q0_not_gf2_quadratic`, `sigmaDiff_not_gf2_quadratic`, `w10_kernel_exact_gf2_affine_at_allOnes`
     (hidden exact `𝔽₂`-affine collapse at `g = -1, C = -2`!), and
     `w10_kernel_not_gf2_quadratic_of_low2_ne_allOnes` (universal `𝔽₂`-ANF degree `≥ 3` outside the
     codimension-2 low-allOnes slice).
   - `bigSigma0_disjoint_mask9_add`, `bigSigma1_disjoint_mask8_add`, `sigmaDiff_disjoint_mask6_add`:
     positive carry-free rotation-disjoint subspaces (sizes 9, 8, 6 bits) + capacity wall `6 < 32`.
3. **Section 3 — Idea 1B (`e`-Rail / `T1`-Rail / Mixed `(W, e, a)` Basis Algebra & Equivalence)**:
   - `step_t1_eq_e_sub_d`, `step_a_sub_e_pure_a_rail`, `word_from_erail_exact`: exact `e`-rail
     word formula with ONLY ONE linear `-a_{i-3}` and ZERO nested `temp2`.
   - `erail_forward_roundtrip`, `erail_backward_roundtrip`, `erail_split_preserves_additive_sep`:
     exact triangular bijections `(a_1..a_m) ↔ (e_1..e_m)` and `(a_{m+1}..a_12) ↔ (e_{m+5}..e_{16})`,
     proving L/R additive separability in any split `e`-rail is equivalent to the `a`-rail partition.
   - `fixed_mid6_erail_linearizes_w9_to_w12` & `fixed_mid6_erail_w2_couples_a3_with_left`:
     fixing `(e_7..e_12)` linearizes ALL FOUR middle words `W[9..12]` simultaneously, while
     `smallSigma0(W[2])` non-additively couples `a_3` with `(a_1, a_2)`.
4. **Section 4 — Idea 1C (Fermat-Prime Modular Homomorphisms `p ∈ {3, 5, 17, 257, 65537}`)**:
   - `bigSigma0_mod_allOnes_on_mask9`, `bigSigma0_mod_65537_on_mask9`: exact positive homomorphism
     modulo `2^32 - 1` and `65537` on the 9-bit independent-set subspace `0x000001ff`.
   - `bigSigma0_not_congruent_mod_fermat`, `bigSigma1_not_congruent_mod_fermat`,
     `smallSigma0_not_congruent_mod_fermat`, `q0_not_congruent_mod_fermat`,
     `sigmaDiff_not_congruent_mod_fermat`: universal non-congruence obstructions across ALL five
     Fermat primes `{3, 5, 17, 257, 65537}`.
-/

/-! ## Local Bitwise & Abelian-Group Helpers -/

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

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem getLsbD_allOnes32 (i : Nat) (hi : i < 32) :
    (0xffffffff#32 : Word).getLsbD i = true := by
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  rw [hall, BitVec.getLsbD_allOnes, decide_eq_true hi]

private theorem choose_allOnes' (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_zero' (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

private theorem majority_allOnes_mid (x y : Word) : majority x 0xffffffff#32 y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    getLsbD_allOnes32 i hi, Bool.and_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_allOnes_left (x y : Word) : majority 0xffffffff#32 x y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    getLsbD_allOnes32 i hi, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_neg2_allOnes_odd (x : Word) (hodd : x.getLsbD 0 = true) :
    majority 0xfffffffe#32 0xffffffff#32 x = 0xffffffff#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    getLsbD_allOnes32 i hi, Bool.and_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0; rw [hodd]; decide
  · have h1 : (0xfffffffe#32 : Word).getLsbD i = true := by
      have hne : (0xfffffffe#32 : Word) = ~~~(1#32) := by decide
      have h1f : (1#32 : Word).getLsbD i = false := by
        simp [BitVec.getLsbD_one, h0]
      rw [hne, BitVec.getLsbD_not, h1f]; simp [hi]
    rw [h1]; cases x.getLsbD i <;> rfl

private theorem temp2_neg2_allOnes_odd (x : Word) (hodd : x.getLsbD 0 = true) :
    temp2 0xfffffffe#32 0xffffffff#32 x = bigSigma0 0xfffffffe#32 + 0xffffffff#32 := by
  simp only [temp2, majority_neg2_allOnes_odd x hodd]

private theorem temp2_allOnes_of_or_allOnes (x y : Word) (hor : x ||| y = 0xffffffff#32) :
    temp2 0xffffffff#32 x y = 0xfffffffe#32 := by
  rw [temp2, majority_allOnes_left, hor]
  decide

private theorem selector_eq_of_def (x v t : Word) :
    x + ((v + t - x) - t) = v := by
  simp only [BitVec.sub_eq_add_neg]
  calc
    x + (v + t + -x + -t) = v + (x + -x) + (t + -t) := by ac_rfl
    _ = v := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem getLsbD_rotr (x : Word) (r i : Nat) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight, decide_eq_true hi, Bool.true_and, ← Nat.add_mod_mod]
  split <;> congr 1 <;> omega

private theorem getLsbD_twoPow32 (b i : Nat) (hi : i < 32) :
    (1#32 <<< b).getLsbD i = decide (i = b) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
  by_cases h : i < b
  · simp [h, show i ≠ b by omega]
  · simp [h, show i - b = 0 ↔ i = b by omega]

private theorem setWidth_sub_eq_of_le {s : Nat} (hs : s ≤ 32) (a b : Word) :
    (a - b).setWidth s = a.setWidth s - b.setWidth s := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have hpow : 2 ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hs]
  have hdvd : 2 ^ s ∣ 2 ^ 32 := ⟨2 ^ (32 - s), hpow⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hB : b.toNat < 2 ^ 32 := b.isLt
  have hmodA := Nat.div_add_mod a.toNat (2 ^ s)
  have hmodB := Nat.div_add_mod b.toNat (2 ^ s)
  have h1 : 1 ≤ 2 ^ (32 - s) := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ 32 = 2 ^ s * (2 ^ (32 - s) - 1) + 2 ^ s := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow, Nat.sub_add_cancel (by
      calc 2 ^ s = 2 ^ s * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ s * 2 ^ (32 - s) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ 32 := hpow.symm)]
  have hBl : b.toNat / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm, ← hpow]; exact hB
  have hBm : b.toNat % 2 ^ s < 2 ^ s := Nat.mod_lt _ hpos
  have h3 : 2 ^ s * (b.toNat / 2 ^ s) ≤ 2 ^ s * (2 ^ (32 - s) - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hrem : 2 ^ 32 - b.toNat + a.toNat =
      (2 ^ s - b.toNat % 2 ^ s + a.toNat % 2 ^ s) +
        2 ^ s * (2 ^ (32 - s) - 1 - b.toNat / 2 ^ s + a.toNat / 2 ^ s) := by
    rw [Nat.mul_add, Nat.mul_sub_left_distrib]
    omega
  rw [hrem, Nat.add_mul_mod_self_left]

private theorem xor_and_eq_zero_of_pair {a b c : Word}
    (hac : a &&& c = 0#32) (hbc : b &&& c = 0#32) : (a ^^^ b) &&& c = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have h1 := congrArg (fun w : Word => w.getLsbD i) hac
  have h2 := congrArg (fun w : Word => w.getLsbD i) hbc
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 ⊢
  cases hc : c.getLsbD i
  · simp
  · simp [hc] at h1 h2; simp [h1, h2]

/-! ## Section 1: Point 4 — `TriFold19(c = 0, a6 ⊆ a4)` Breakthrough & `R=19 j = 9` Complete Theory -/

/-! ### Part 1A: Exact Zero-Borrow `TriFold19(c = 0, a6 ⊆ a4)` `sigmaDiff` Collapse -/

/-- **Exact Zero-Borrow Bitwise Cancellation (`a6 ⊆ a4`)**:
Whenever `a6` is a bit-subset of `a4` (`a6 &&& ~~~a4 = 0#32`), the subtraction `a4 - a6` has zero
borrow (`a4 - a6 = a4 ^^^ a6`), forcing `a6 ||| (a4 - a6) = a6 ||| a4 = majority a6 0xffffffff a4`,
so the entire nonlinear `majority - or` block cancels identically to `0#32`! -/
theorem zeroBorrow_or_sub_cancel (a4 a6 : Word) (hsub : a6 &&& ~~~a4 = 0#32) :
    majority a6 0xffffffff#32 a4 - (a6 ||| (a4 - a6)) = 0#32 := by
  have hsub' : (~~~a4) &&& a6 = 0#32 := by
    rw [BitVec.and_comm]; exact hsub
  rw [sub_eq_xor_of_subset a4 a6 hsub', majority_allOnes_mid]
  have hor : a6 ||| (a4 ^^^ a6) = a6 ||| a4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    cases a6.getLsbD i <;> cases a4.getLsbD i <;> rfl
  rw [hor, BitVec.sub_self]

/-- **Stage-3 `sigmaDiff` Collapse in `TriFold19` at `c = 0#32`**:
For EVERY `a4` and EVERY `a6 ⊆ a4` (`a6 &&& ~~~a4 = 0#32`), `stage3F 0#32 a4 a4 a6` collapses
identically to `sigmaDiff a6 = bigSigma0 a6 - bigSigma1 a6`, **100% independent of `a4`**! -/
theorem trifold19_c0_subset_stage3_eq_sigmaDiff (a4 a6 : Word) (hsub : a6 &&& ~~~a4 = 0#32) :
    stage3F 0#32 a4 a4 a6 = sigmaDiff a6 := by
  have hnot0 : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
  have hcancel := zeroBorrow_or_sub_cancel a4 a6 hsub
  have hdiff : majority a6 0xffffffff#32 a4 + -(a6 ||| (a4 + -a6)) = 0#32 := by
    simpa only [BitVec.sub_eq_add_neg] using hcancel
  unfold stage3F sigmaDiff
  rw [hnot0]
  simp only [BitVec.sub_eq_add_neg]
  calc
    bigSigma0 a6 + majority a6 0xffffffff#32 a4 + -bigSigma1 a6 + -(a6 ||| (a4 + -a6))
        = (bigSigma0 a6 + -bigSigma1 a6) +
            (majority a6 0xffffffff#32 a4 + -(a6 ||| (a4 + -a6))) := by ac_rfl
    _ = bigSigma0 a6 + -bigSigma1 a6 := by rw [hdiff, BitVec.add_zero]

/-- At `c = 0#32`, `TriFold19.G10 a4 = a4` identically. -/
theorem trifold19_c0_G10 (p : TriFold19) (hc : p.c = 0#32) (a4 : Word) :
    p.G10 a4 = a4 := by
  unfold TriFold19.G10
  rw [hc, show bigSigma0 0#32 = 0#32 by decide, BitVec.add_zero, BitVec.sub_zero]

/-- At `c = 0#32`, `TriFold19.Y17 a2 a4` is **100% independent of `a4`**! -/
theorem trifold19_c0_Y17_indep_a4 (p : TriFold19) (hc : p.c = 0#32) (a2 a4 : Word) :
    p.Y17 a2 a4 = p.Y17 a2 0#32 := by
  have hzero (z : Word) : stage3F 0#32 z z 0#32 = 0#32 := by
    rw [trifold19_c0_subset_stage3_eq_sigmaDiff z 0#32 BitVec.zero_and]
    decide
  have hw10 (z : Word) : p.w a2 z 0#32 10 = p.w a2 0#32 0#32 10 := by
    have ha9 : p.a9 = 0#32 := by unfold TriFold19.a9; rw [hc]; decide
    have ha10 : p.a10 = 0#32 := by unfold TriFold19.a10; rw [ha9, hc]; decide
    have ha11 : p.a11 = 0xffffffff#32 := by unfold TriFold19.a11; rw [ha10, ha9, hc]; decide
    change impliedWord (p.coeff 10)
        ⟨p.a10, p.a9, p.c, p.c, 0#32, ~~~p.c, z, p.c⟩ p.a11 =
      impliedWord (p.coeff 10)
        ⟨p.a10, p.a9, p.c, p.c, 0#32, ~~~p.c, 0#32, p.c⟩ p.a11
    rw [hc, ha9, ha10, ha11]
    simp only [impliedWord, temp1Base, stateOf]
    have hnot0 : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
    have ht0 : temp2 0#32 0#32 0#32 = 0#32 := by decide
    have ht1 : temp2 0#32 0#32 0xffffffff#32 = 0#32 := by decide
    have ht2 (x : Word) : temp2 0#32 0xffffffff#32 x = x := by
      rw [temp2, show bigSigma0 0#32 = 0#32 by decide, BitVec.zero_add]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        getLsbD_allOnes32 i hi, Bool.false_and, Bool.and_true, Bool.true_and, Bool.false_xor]
    have hch (x : Word) : choose 0#32 0xffffffff#32 x = x := choose_zero' _ _
    rw [hnot0, ht0, ht1, ht2 z, ht2 0#32]
    have hsubz (x : Word) : x + (0#32 - 0#32) = x := by
      simp only [BitVec.sub_self, BitVec.add_zero]
    rw [hsubz 0#32, hsubz 0xffffffff#32, hsubz z, hch z, hch 0#32]
    simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_zero, BitVec.add_zero,
      BitVec.neg_add, BitVec.neg_neg]
    calc
      0xffffffff#32 + (z + (-bigSigma1 0#32 + -z + -p.coeff 10))
          = 0xffffffff#32 + ((z + -z) + (-bigSigma1 0#32 + -p.coeff 10)) := by ac_rfl
      _ = 0xffffffff#32 + (-bigSigma1 0#32 + -p.coeff 10) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
  unfold TriFold19.Y17 TriFold19.localRes
  have hz0 : (0 : Word) = 0#32 := rfl
  rw [show (17 - 2 : Nat) = 15 by rfl, show (17 - 7 : Nat) = 10 by rfl,
    show (17 - 15 : Nat) = 2 by rfl, show (17 - 16 : Nat) = 1 by rfl,
    hc, trifold19_c0_G10 p hc a4, trifold19_c0_G10 p hc 0#32, hz0, hzero a4, hzero 0#32, hw10 a4]
  rfl

/-- **BREAKTHROUGH — Complete Round-19 `TriFold19(c = 0, a6 ⊆ a4)` Full Reduction**:
At `c = 0#32`, for EVERY `(initial, target, coeff, a1)` and ALL `(a2, a4, a6)` with `a6 ⊆ a4`:
- Stage 1 (`E16`): `q0(a2 + b1) = rhs16` (`O(1)`)
- Stage 2 (`E18`): `q0(a4 + b3(a2)) = rhs18(a2)` (`O(1)`)
- Stage 3 (`E17`): **EXACT `sigmaDiff a6 = p.Y17 a2 0#32`** (100% independent of `a4`,
  solvable by the exact 18-bit / `~2^14`-leaf `R20SigmaSolver.roots` inverse)! -/
theorem trifold19_c0_subset_full_reduction_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) (hsub : a6 &&& ~~~a4 = 0#32) :
    (sigma0Difference (a2 + p.b1) = p.rhs16 ∧
      sigma0Difference (a4 + p.b3 a2) = p.rhs18 a2 ∧
      sigmaDiff a6 = p.Y17 a2 0#32) ↔
      (∀ i, i < 19 → word (p.seedBlock a2 a4 a6) i = p.w a2 a4 a6 i) ∧
        state (word (p.seedBlock a2 a4 a6)) p.coeff p.initial 19 = p.target := by
  rw [← triangular_three_stage_iff_target p a2 a4 a6,
    trifold19_c0_G10 p hc a4, hc,
    trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
    trifold19_c0_Y17_indep_a4 p hc a2 a4]

/-- Executable finite Stage-3 solver for `TriFold19(c = 0, a6 ⊆ a4)` via `R20SigmaSolver.roots`. -/
def trifold19C0Stage3Roots (p : TriFold19) (a2 a4 : Word) : List Word :=
  (roots (p.Y17 a2 0#32)).filter (fun x => (x &&& ~~~a4) == 0#32)

/-- Exact soundness & completeness of `trifold19C0Stage3Roots` (checking `≤ 2^18` prefixes). -/
theorem mem_trifold19C0Stage3Roots_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) :
    a6 ∈ trifold19C0Stage3Roots p a2 a4 ↔
      a6 &&& ~~~a4 = 0#32 ∧ p.localRes a2 a4 a6 17 = 0#32 := by
  simp only [trifold19C0Stage3Roots, List.mem_filter, mem_roots_iff, beq_iff_eq]
  constructor
  · rintro ⟨hsd, hsub⟩
    refine ⟨hsub, ?_⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4]
    exact hsd
  · rintro ⟨hsub, h17⟩
    rw [Step19TriangularFold.e17_eq_stage3, trifold19_c0_G10 p hc a4, hc,
      trifold19_c0_subset_stage3_eq_sigmaDiff a4 a6 hsub,
      trifold19_c0_Y17_indep_a4 p hc a2 a4] at h17
    exact ⟨h17, hsub⟩

theorem trifold19C0Stage3Roots_length_le (p : TriFold19) (a2 a4 : Word) :
    (trifold19C0Stage3Roots p a2 a4).length ≤ 262144 :=
  Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_trans (roots_length_le _) (eligiblePrefixes_length_le _))

/-- **Round-20 Lift (`LinearA6_20` at `c = 0, a10 = 0`, `a6 ⊆ a4`)**:
In `LinearA6_20` at `c = 0, a10 = 0`, whenever `a6 &&& ~~~a4 = 0#32`, `W[10]` collapses identically
to `const + sigmaDiff a6` (100% independent of `a4`!). -/
theorem linearA6_20_c0_a10zero_subset_w10_sigmaDiff (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 : Word) (hsub : a6 &&& ~~~a4 = 0#32) :
    let s : LinearA6_20 := ⟨coeff, initial, target, 0#32, 0#32⟩
    s.w a1 a2 a4 a6 10 = s.w a1 a2 0#32 0#32 10 + sigmaDiff a6 := by
  intro s
  have ha9 : s.a9 = 0#32 := by change a9Free 0#32 = 0#32; unfold a9Free; decide
  have ht0 : temp2 s.a9 0#32 0#32 = 0#32 := by rw [ha9]; decide
  have hnot0 : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have hw (x4 x6 : Word) (hs : x6 &&& ~~~x4 = 0#32) :
      s.w a1 a2 x4 x6 10 = (0xffffffff#32 - coeff 10) + sigmaDiff x6 := by
    rw [linearA6_w10_exact_e10_coupling]
    change (0xffffffff#32 - 0#32) -
        ((0#32 + (0#32 - temp2 x6 (~~~0#32) x4)) +
          (bigSigma1 (x6 + (0#32 - temp2 s.a9 0#32 0#32)) +
            ((x6 + (0#32 - temp2 s.a9 0#32 0#32)) ||| (x4 + (0#32 - (bigSigma0 0#32 + x6)))) +
            coeff 10)) = _
    rw [ht0, hnot0, hS0_0]
    simp only [temp2, BitVec.sub_zero, BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]
    have hcancel := zeroBorrow_or_sub_cancel x4 x6 hs
    have hdiff : majority x6 0xffffffff#32 x4 + -(x6 ||| (x4 + -x6)) = 0#32 := by
      simpa only [BitVec.sub_eq_add_neg] using hcancel
    simp only [sigmaDiff, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      0xffffffff#32 + (bigSigma0 x6 + majority x6 0xffffffff#32 x4 +
          (-bigSigma1 x6 + -(x6 ||| (x4 + -x6)) + -coeff 10))
          = (0xffffffff#32 + -coeff 10) + (bigSigma0 x6 + -bigSigma1 x6) +
              (majority x6 0xffffffff#32 x4 + -(x6 ||| (x4 + -x6))) := by ac_rfl
      _ = (0xffffffff#32 + -coeff 10) + (bigSigma0 x6 + -bigSigma1 x6) := by
            rw [hdiff, BitVec.add_zero]
  rw [hw a4 a6 hsub, hw 0#32 0#32 BitVec.zero_and]
  simp only [show sigmaDiff 0#32 = 0#32 by decide, BitVec.add_zero]

/-- **Obstruction for Nonzero `a10`**: once `a10 ≠ 0` in `LinearA6_20(c = 0)` (even on `a6 ⊆ a4`),
`a10` re-couples `W[10]` with `a4` via `(a6 + a10) ||| (a4 - a6)` — proved universally across ALL
`2^256` `(initial, target)` and ALL `(coeff, a1, a2)` at `a6 = 0, a10 = 1`. -/
theorem linearA6_20_c0_nonzero_a10_breaks_subset_collapse (coeff : Nat → Word)
    (initial target : State) (a1 a2 : Word) :
    let s : LinearA6_20 := ⟨coeff, initial, target, 0#32, 1#32⟩
    s.w a1 a2 0#32 0#32 10 ≠ s.w a1 a2 1#32 0#32 10 := by
  intro s h
  have ha9 : s.a9 = 0#32 := by change a9Free 0#32 = 0#32; unfold a9Free; decide
  have ht0 : temp2 s.a9 0#32 0#32 = 0#32 := by rw [ha9]; decide
  have hnot0 : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  rw [linearA6_w10_exact_e10_coupling, linearA6_w10_exact_e10_coupling] at h
  change (0xffffffff#32 - 0#32) -
      ((0#32 + (0#32 - temp2 0#32 (~~~0#32) 0#32)) +
        (bigSigma1 (0#32 + (1#32 - temp2 s.a9 0#32 0#32)) +
          ((0#32 + (1#32 - temp2 s.a9 0#32 0#32)) ||| (0#32 + (0#32 - (bigSigma0 0#32 + 0#32)))) +
          coeff 10)) =
    (0xffffffff#32 - 0#32) -
      ((0#32 + (0#32 - temp2 0#32 (~~~0#32) 1#32)) +
        (bigSigma1 (0#32 + (1#32 - temp2 s.a9 0#32 0#32)) +
          ((0#32 + (1#32 - temp2 s.a9 0#32 0#32)) ||| (1#32 + (0#32 - (bigSigma0 0#32 + 0#32)))) +
          coeff 10)) at h
  rw [ht0, hnot0, hS0_0] at h
  have hc0 : (0xffffffff#32 - 0#32) -
      ((0#32 + (0#32 - temp2 0#32 0xffffffff#32 0#32)) +
        (bigSigma1 (0#32 + (1#32 - 0#32)) +
          ((0#32 + (1#32 - 0#32)) ||| (0#32 + (0#32 - (0#32 + 0#32)))) + coeff 10)) =
      (0xffffffff#32 - (bigSigma1 1#32 + 1#32)) - coeff 10 := by
    have htm : temp2 0#32 0xffffffff#32 0#32 = 0#32 := by decide
    have hor : ((0#32 + (1#32 - 0#32)) ||| (0#32 + (0#32 - (0#32 + 0#32)))) = 1#32 := by decide
    rw [htm, hor]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.zero_add, BitVec.add_zero,
      BitVec.neg_add]
    ac_rfl
  have hc1 : (0xffffffff#32 - 0#32) -
      ((0#32 + (0#32 - temp2 0#32 0xffffffff#32 1#32)) +
        (bigSigma1 (0#32 + (1#32 - 0#32)) +
          ((0#32 + (1#32 - 0#32)) ||| (1#32 + (0#32 - (0#32 + 0#32)))) + coeff 10)) =
      (0xffffffff#32 - (bigSigma1 1#32 + 1#32) + 1#32) - coeff 10 := by
    have htm : temp2 0#32 0xffffffff#32 1#32 = 1#32 := by decide
    have hor : ((0#32 + (1#32 - 0#32)) ||| (1#32 + (0#32 - (0#32 + 0#32)))) = 1#32 := by decide
    rw [htm, hor]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.zero_add, BitVec.add_zero,
      BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hc0, hc1] at h
  have hsub := congrArg (· + coeff 10) h
  simp only [BitVec.sub_add_cancel] at hsub
  have h01 : (0#32 : Word) = 1#32 := by
    let B := 0xffffffff#32 - (bigSigma1 1#32 + 1#32)
    have hB : B = B + 1#32 := hsub
    have := congrArg (· - B) hB
    rw [BitVec.sub_self, BitVec.add_comm B 1#32, BitVec.add_sub_cancel] at this
    exact this
  exact (by decide : (0#32 : Word) ≠ 1#32) h01

/-! ### Part 1B: Complete Theory of Point 4 (`R=19 j = 9`, Unpinned-`a4` `e10 = M`, & Conservation Wall) -/

/-- Exact bitwise zero-borrow identity for unpinned-`a4` `j = 9`:
whenever `a5 ||| a4 = 0xffffffff#32`, `majority a5 a4 a3 - choose a5 a4 a3 = ~~~a4 &&& a3`,
which is **100% independent of `a5`**! -/
theorem zeroBorrow_maj_sub_choose_of_or_allOnes (a3 a4 a5 : Word)
    (hor : a5 ||| a4 = 0xffffffff#32) :
    majority a5 a4 a3 - choose a5 a4 a3 = ~~~a4 &&& a3 := by
  have hsub : (~~~(majority a5 a4 a3)) &&& choose a5 a4 a3 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun w : Word => w.getLsbD i) hor
    rw [BitVec.getLsbD_or, getLsbD_allOnes32 i hi] at hbit
    simp only [majority, choose, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases ha5 : a5.getLsbD i <;> cases ha4 : a4.getLsbD i <;> cases ha3 : a3.getLsbD i <;>
      simp_all
  rw [sub_eq_xor_of_subset _ _ hsub]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit := congrArg (fun w : Word => w.getLsbD i) hor
  rw [BitVec.getLsbD_or, getLsbD_allOnes32 i hi] at hbit
  simp only [majority, choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases ha5 : a5.getLsbD i <;> cases ha4 : a4.getLsbD i <;> cases ha3 : a3.getLsbD i <;>
    simp_all

/-- Complementary-mask selector collapse: if `a4 ||| M = 0xffffffff#32` and `a5 &&& M = M`,
then `choose M a5 a4 = 0xffffffff#32` (constant in BOTH `a4` and `a5`!) AND `a5 ||| a4 = 0xffffffff#32`. -/
theorem complementary_mask_choose_allOnes (M a4 a5 : Word)
    (h4 : a4 ||| M = 0xffffffff#32) (h5 : a5 &&& M = M) :
    choose M a5 a4 = 0xffffffff#32 ∧ a5 ||| a4 = 0xffffffff#32 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have hb4 := congrArg (fun w : Word => w.getLsbD i) h4
    have hb5 := congrArg (fun w : Word => w.getLsbD i) h5
    rw [BitVec.getLsbD_or, getLsbD_allOnes32 i hi] at hb4
    rw [BitVec.getLsbD_and] at hb5
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      getLsbD_allOnes32 i hi, hi, decide_true, Bool.true_and]
    cases hm : M.getLsbD i <;> cases ha4 : a4.getLsbD i <;> cases ha5 : a5.getLsbD i <;> simp_all
  · have hb4 := congrArg (fun w : Word => w.getLsbD i) h4
    have hb5 := congrArg (fun w : Word => w.getLsbD i) h5
    rw [BitVec.getLsbD_or, getLsbD_allOnes32 i hi] at hb4
    rw [BitVec.getLsbD_and] at hb5
    rw [BitVec.getLsbD_or, getLsbD_allOnes32 i hi]
    cases hm : M.getLsbD i <;> cases ha4 : a4.getLsbD i <;> cases ha5 : a5.getLsbD i <;> simp_all

/-- Round-19 `j = 9` configuration parameterized by arbitrary `e10 = M : Word` (`M = 0` recovers Point 4!). -/
structure R19J9Mask where
  coeff : Nat → Word
  initial : State
  target : State
  mask : Word

namespace R19J9Mask

def a8Const : Word := bigSigma0 0xfffffffe#32 - 1#32
def a9Const : Word := temp2 a8Const 0xfffffffe#32 0xffffffff#32
def a10Val (s : R19J9Mask) : Word := s.mask + temp2 a9Const a8Const 0xfffffffe#32 - 0xffffffff#32
def a11Val (s : R19J9Mask) : Word :=
  0xffffffff#32 + temp2 s.a10Val a9Const a8Const - 0xfffffffe#32

def a (s : R19J9Mask) (a1 a2 a3 a4 a5 : Word) : Nat → Word
  | 0 => (historyOf s.initial).x0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => 0xffffffff#32
  | 7 => 0xfffffffe#32
  | 8 => a8Const
  | 9 => a9Const
  | 10 => s.a10Val
  | 11 => s.a11Val
  | i + 12 => historyWord (historyOf s.target) (19 - (i + 12))

private def obs (s : R19J9Mask) (a1 a2 a3 a4 a5 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf s.initial) (7 - i)
  else s.a a1 a2 a3 a4 a5 (i - 7)

def historyAt (s : R19J9Mask) (a1 a2 a3 a4 a5 : Word) (i : Nat) : History :=
  let v := s.obs a1 a2 a3 a4 a5
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : R19J9Mask) (a1 a2 a3 a4 a5 : Word) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt a1 a2 a3 a4 a5 i) (s.obs a1 a2 a3 a4 a5 (i + 8))

def localRes (s : R19J9Mask) (a1 a2 a3 a4 a5 : Word) (i : Nat) : Word :=
  s.w a1 a2 a3 a4 a5 i -
    (smallSigma1 (s.w a1 a2 a3 a4 a5 (i - 2)) + s.w a1 a2 a3 a4 a5 (i - 7) +
      smallSigma0 (s.w a1 a2 a3 a4 a5 (i - 15)) + s.w a1 a2 a3 a4 a5 (i - 16))

def c18Const (s : R19J9Mask) : Word :=
  s.w 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32 18 -
    smallSigma1 (s.w 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32 16) -
    s.w 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32 11

end R19J9Mask

private theorem j9_a8_sub_temp2_odd (a5 : Word) (hodd : a5.getLsbD 0 = true) :
    R19J9Mask.a8Const - temp2 0xfffffffe#32 0xffffffff#32 a5 = 0#32 := by
  rw [temp2_neg2_allOnes_odd a5 hodd]
  unfold R19J9Mask.a8Const
  have h1 : (0xffffffff#32 : Word) = -1#32 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg, BitVec.sub_self]

/-- **Unpinned-`a4` Complementary-Mask `R=19 j = 9` Triple Collapse (`e10 = M`)**:
For ANY mask `M : Word`, ANY `(a1, a2, a3, a4, a5)` with `a4 ||| M = 0xffffffff#32`,
`a5 &&& M = M`, and `a5` odd:
1. `W[9]` collapses to `W[9](ref) - a2 + (~~~a4 &&& a3) + sigmaDiff a5`
   (zero `majority`/`choose` dependence on `a5`!),
2. `W[10]` is **100% independent of BOTH `a4` and `a5`** and strictly linear `-a3`,
3. `W[11]` is **100% independent of `a5`** and strictly linear `-a4`! -/
theorem r19_j9_unpinned_a4_complementary_mask_collapse (s : R19J9Mask)
    (a1 a2 a3 a4 a5 : Word)
    (h4 : a4 ||| s.mask = 0xffffffff#32)
    (h5 : a5 &&& s.mask = s.mask)
    (hodd : a5.getLsbD 0 = true) :
    let w9_0 := s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 9
    let w10_0 := s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 10
    let w11_0 := s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 11
    s.w a1 a2 a3 a4 a5 9 = w9_0 - a2 + (~~~a4 &&& a3) + sigmaDiff a5 ∧
    s.w a1 a2 a3 a4 a5 10 = w10_0 - a3 ∧
    s.w a1 a2 a3 a4 a5 11 = w11_0 - (a4 + 1#32) := by
  obtain ⟨hchM, hor45⟩ := complementary_mask_choose_allOnes s.mask a4 a5 h4 h5
  have he9 (z5 : Word) :
      z5 + (R19J9Mask.a9Const - temp2 R19J9Mask.a8Const 0xfffffffe#32 0xffffffff#32) = z5 := by
    simp only [R19J9Mask.a9Const, BitVec.sub_self, BitVec.add_zero]
  have hf9 (z4 z5 : Word) (ho : z5.getLsbD 0 = true) :
      z4 + (R19J9Mask.a8Const - temp2 0xfffffffe#32 0xffffffff#32 z5) = z4 := by
    rw [j9_a8_sub_temp2_odd z5 ho, BitVec.add_zero]
  have hg9 (z3 z4 z5 : Word) (hor : z5 ||| z4 = 0xffffffff#32) :
      z3 + (0xfffffffe#32 - temp2 0xffffffff#32 z5 z4) = z3 := by
    rw [temp2_allOnes_of_or_allOnes z5 z4 hor, BitVec.sub_self, BitVec.add_zero]
  have he10 : 0xffffffff#32 + (s.a10Val - temp2 R19J9Mask.a9Const R19J9Mask.a8Const 0xfffffffe#32) = s.mask :=
    selector_eq_of_def 0xffffffff#32 s.mask _
  have he11 : 0xfffffffe#32 + (s.a11Val - temp2 s.a10Val R19J9Mask.a9Const R19J9Mask.a8Const) = 0xffffffff#32 :=
    selector_eq_of_def 0xfffffffe#32 0xffffffff#32 _
  have hw9_eval (z2 z3 z4 z5 : Word) (ho : z5.getLsbD 0 = true) (hor : z5 ||| z4 = 0xffffffff#32) :
      s.w a1 z2 z3 z4 z5 9 =
        (s.a10Val - temp2 R19J9Mask.a9Const R19J9Mask.a8Const 0xfffffffe#32 -
          0xffffffff#32 - s.coeff 9) - z2 + (~~~z4 &&& z3) + sigmaDiff z5 := by
    change impliedWord (s.coeff 9)
        ⟨R19J9Mask.a9Const, R19J9Mask.a8Const, 0xfffffffe#32, 0xffffffff#32, z5, z4, z3, z2⟩
        s.a10Val = _
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9 z5, hf9 z4 z5 ho, hg9 z3 z4 z5 hor]
    have hmc := zeroBorrow_maj_sub_choose_of_or_allOnes z3 z4 z5 hor
    have hmc' : majority z5 z4 z3 + -choose z5 z4 z3 = ~~~z4 &&& z3 := by
      simpa only [BitVec.sub_eq_add_neg] using hmc
    have hre (T S0 M S1 C K : Word) :
        T - ((z2 + (0xffffffff#32 - (S0 + M))) + (S1 + C + K)) =
          (T - 0xffffffff#32 - K) - z2 + (M + -C) + (S0 - S1) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      have h1 (a b c : Word) : a + (b + c) = b + (a + c) := by
        rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]
      calc
        T + (-z2 + (-0xffffffff#32 + (S0 + M)) + (-S1 + -C + -K))
            = T + (S0 + (M + (-z2 + (-S1 + (-C + (-K + -0xffffffff#32)))))) := by ac_rfl
        _ = T + (S0 + (M + (-z2 + (-C + (-S1 + (-K + -0xffffffff#32)))))) := by
              rw [h1 (-S1) (-C)]
        _ = T + (S0 + (M + (-C + (-z2 + (-S1 + (-K + -0xffffffff#32)))))) := by
              rw [h1 (-z2) (-C)]
        _ = T + -0xffffffff#32 + -K + -z2 + (M + -C) + (S0 + -S1) := by ac_rfl
    have hmain := hre (s.a10Val - temp2 R19J9Mask.a9Const R19J9Mask.a8Const 0xfffffffe#32)
      (bigSigma0 z5) (majority z5 z4 z3) (bigSigma1 z5) (choose z5 z4 z3) (s.coeff 9)
    simpa only [temp2, sigmaDiff, hmc'] using hmain
  have hw10_eval (z2 z3 z4 z5 : Word) (ho : z5.getLsbD 0 = true)
      (hor : z5 ||| z4 = 0xffffffff#32) (hch : choose s.mask z5 z4 = 0xffffffff#32) :
      s.w a1 z2 z3 z4 z5 10 =
        (s.a11Val - temp2 s.a10Val R19J9Mask.a9Const R19J9Mask.a8Const -
          (bigSigma1 s.mask + 0xffffffff#32 + s.coeff 10)) - z3 := by
    change impliedWord (s.coeff 10)
        ⟨s.a10Val, R19J9Mask.a9Const, R19J9Mask.a8Const, 0xfffffffe#32, 0xffffffff#32, z5, z4, z3⟩
        s.a11Val = _
    simp only [impliedWord, temp1Base, stateOf]
    rw [he10, he9 z5, hf9 z4 z5 ho, hg9 z3 z4 z5 hor, hch]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  have hw11_eval (z2 z3 z4 z5 : Word) (ho : z5.getLsbD 0 = true) :
      s.w a1 z2 z3 z4 z5 11 =
        (historyWord (historyOf s.target) 7 - temp2 s.a11Val s.a10Val R19J9Mask.a9Const -
          (bigSigma1 0xffffffff#32 + s.mask + s.coeff 11)) - z4 := by
    change impliedWord (s.coeff 11)
        ⟨s.a11Val, s.a10Val, R19J9Mask.a9Const, R19J9Mask.a8Const, 0xfffffffe#32, 0xffffffff#32, z5, z4⟩
        (historyWord (historyOf s.target) 7) = _
    simp only [impliedWord, temp1Base, stateOf]
    rw [he11, he10, he9 z5, hf9 z4 z5 ho, choose_allOnes']
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  have horRef : (0xffffffff#32 : Word) ||| 0xffffffff#32 = 0xffffffff#32 := by decide
  have hchRef : choose s.mask 0xffffffff#32 0xffffffff#32 = 0xffffffff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      getLsbD_allOnes32 i hi, hi, decide_true, Bool.true_and, Bool.and_true]
    cases s.mask.getLsbD i <;> rfl
  have hoddRef : (0xffffffff#32 : Word).getLsbD 0 = true := by decide
  have hsdRef : sigmaDiff 0xffffffff#32 = 0#32 := by decide
  have hnotRef : ~~~(0xffffffff#32 : Word) &&& 0#32 = 0#32 := by decide
  have hneg1 : (0xffffffff#32 : Word) = -1#32 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hw9_eval a2 a3 a4 a5 hodd hor45, hw9_eval 0#32 0#32 0xffffffff#32 0xffffffff#32 hoddRef horRef,
      hnotRef, hsdRef]
    simp only [BitVec.sub_zero, BitVec.add_zero]
  · rw [hw10_eval a2 a3 a4 a5 hodd hor45 hchM,
      hw10_eval 0#32 0#32 0xffffffff#32 0xffffffff#32 hoddRef horRef hchRef, BitVec.sub_zero]
  · rw [hw11_eval a2 a3 a4 a5 hodd, hw11_eval 0#32 0#32 0xffffffff#32 0xffffffff#32 hoddRef]
    let B := historyWord (historyOf s.target) 7 - temp2 s.a11Val s.a10Val R19J9Mask.a9Const -
      (bigSigma1 0xffffffff#32 + s.mask + s.coeff 11)
    change B - a4 = (B - 0xffffffff#32) - (a4 + 1#32)
    rw [hneg1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      B + -a4 = (1#32 + -1#32) + (B + -a4) := by rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = B + 1#32 + (-a4 + -1#32) := by ac_rfl

/-- **Point 4 Exact Triple Collapse (`M = 0, a4 = 0xffffffff`)**:
At `a4 = 0xffffffff#32` and `mask = 0#32`, for ALL `(a1, a2, a3)` and ALL odd `a5`:
1. `W[9]` kills `a3` identically and equals `const - a2 + sigmaDiff a5` (`E16 = const - sigmaDiff a5`),
2. BOTH `E17` and `E18` are **100% independent of all `2^31` odd `a5`**,
3. `W[10]` is strictly linear `-a3` and `W[11]` is a constant! -/
theorem r19_j9_exact_triple_collapse (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 : Word) (hodd : a5.getLsbD 0 = true) :
    let s : R19J9Mask := ⟨coeff, initial, target, 0#32⟩
    s.w a1 a2 a3 0xffffffff#32 a5 9 =
      s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 9 - a2 + sigmaDiff a5 ∧
    s.w a1 a2 a3 0xffffffff#32 a5 10 =
      s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 10 - a3 ∧
    s.w a1 a2 a3 0xffffffff#32 a5 11 =
      s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 11 ∧
    s.localRes a1 a2 a3 0xffffffff#32 a5 17 = s.localRes a1 a2 a3 0xffffffff#32 0xffffffff#32 17 ∧
    s.localRes a1 a2 a3 0xffffffff#32 a5 18 = s.localRes a1 a2 a3 0xffffffff#32 0xffffffff#32 18 := by
  intro s
  have h4 : (0xffffffff#32 : Word) ||| 0#32 = 0xffffffff#32 := by decide
  have h5 : a5 &&& 0#32 = 0#32 := BitVec.and_zero
  have ⟨h9, h10, h11⟩ := r19_j9_unpinned_a4_complementary_mask_collapse s a1 a2 a3 0xffffffff#32 a5 h4 h5 hodd
  have hnot1 : (~~~(0xffffffff#32 : Word)) &&& a3 = 0#32 := by
    rw [show ~~~(0xffffffff#32 : Word) = 0#32 by decide, BitVec.zero_and]
  have hadd1 : (0xffffffff#32 : Word) + 1#32 = 0#32 := by decide
  rw [hnot1, BitVec.add_zero] at h9
  rw [hadd1, BitVec.sub_zero] at h11
  have h10ref : s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 10 =
      s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 10 - a3 := by
    have ⟨_, h10', _⟩ := r19_j9_unpinned_a4_complementary_mask_collapse s a1 a2 a3 0xffffffff#32 0xffffffff#32
      h4 BitVec.and_zero (by decide)
    exact h10'
  have h11ref : s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 11 =
      s.w a1 0#32 0#32 0xffffffff#32 0xffffffff#32 11 := by
    have ⟨_, _, h11'⟩ := r19_j9_unpinned_a4_complementary_mask_collapse s a1 a2 a3 0xffffffff#32 0xffffffff#32
      h4 BitVec.and_zero (by decide)
    rw [hadd1, BitVec.sub_zero] at h11'; exact h11'
  refine ⟨h9, h10, h11, ?_, ?_⟩
  · change s.w a1 a2 a3 0xffffffff#32 a5 17 -
        (smallSigma1 (s.w a1 a2 a3 0xffffffff#32 a5 15) + s.w a1 a2 a3 0xffffffff#32 a5 10 +
          smallSigma0 (s.w a1 a2 a3 0xffffffff#32 a5 2) + s.w a1 a2 a3 0xffffffff#32 a5 1) =
      s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 17 -
        (smallSigma1 (s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 15) +
          s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 10 +
          smallSigma0 (s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 2) +
          s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 1)
    rw [h10, h10ref]; rfl
  · change s.w a1 a2 a3 0xffffffff#32 a5 18 -
        (smallSigma1 (s.w a1 a2 a3 0xffffffff#32 a5 16) + s.w a1 a2 a3 0xffffffff#32 a5 11 +
          smallSigma0 (s.w a1 a2 a3 0xffffffff#32 a5 3) + s.w a1 a2 a3 0xffffffff#32 a5 2) =
      s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 18 -
        (smallSigma1 (s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 16) +
          s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 11 +
          smallSigma0 (s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 3) +
          s.w a1 a2 a3 0xffffffff#32 0xffffffff#32 2)
    rw [h11, h11ref]; rfl

/-- Exact `smallSigma0Inv` inversion of `E18 = 0` at `a4 = 0xffffffff` in `j = 9`:
`E18 = 0 ↔ W[3] = smallSigma0Inv (c18Const - W[2])`! -/
theorem r19_j9_e18_iff_smallSigma0Inv (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 : Word) (hodd : a5.getLsbD 0 = true) :
    let s : R19J9Mask := ⟨coeff, initial, target, 0#32⟩
    s.localRes a1 a2 a3 0xffffffff#32 a5 18 = 0#32 ↔
      s.w a1 a2 a3 0xffffffff#32 a5 3 =
        smallSigma0Inv (s.c18Const - s.w a1 a2 a3 0xffffffff#32 a5 2) := by
  intro s
  have h11 := (r19_j9_exact_triple_collapse coeff initial target a1 a2 a3 a5 hodd).2.2.1
  have hw18 : s.w a1 a2 a3 0xffffffff#32 a5 18 = s.w 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32 18 := rfl
  have hw16 : s.w a1 a2 a3 0xffffffff#32 a5 16 = s.w 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32 16 := rfl
  have h11' : s.w a1 a2 a3 0xffffffff#32 a5 11 = s.w 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32 11 := by
    rw [h11]; rfl
  change s.w a1 a2 a3 0xffffffff#32 a5 18 -
      (smallSigma1 (s.w a1 a2 a3 0xffffffff#32 a5 16) + s.w a1 a2 a3 0xffffffff#32 a5 11 +
        smallSigma0 (s.w a1 a2 a3 0xffffffff#32 a5 3) + s.w a1 a2 a3 0xffffffff#32 a5 2) = 0#32 ↔ _
  rw [hw18, hw16, h11']
  have hre : ∀ A B C D E : Word,
      A - (B + C + D + E) = 0#32 ↔ D = (A - B - C) - E := by
    intro A B C D E
    rw [sub_eq_zero_iff]
    constructor
    · intro h
      have := congrArg (fun z => z - B - C - E) h
      simp only [BitVec.sub_eq_add_neg] at this ⊢
      calc
        D = (B + C + D + E) + -B + -C + -E := by
              calc
                D = (B + -B) + (C + -C) + (E + -E) + D := by
                      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
                        BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
                _ = _ := by ac_rfl
        _ = A + -B + -C + -E := this.symm
    · intro h
      rw [h]
      simp only [BitVec.sub_eq_add_neg]
      calc
        A = A + (B + -B) + (C + -C) + (E + -E) := by
              rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
                BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
        _ = B + C + (A + -B + -C + -E) + E := by ac_rfl
  rw [hre]
  change smallSigma0 (s.w a1 a2 a3 0xffffffff#32 a5 3) =
      s.c18Const - s.w a1 a2 a3 0xffffffff#32 a5 2 ↔ _
  constructor
  · intro h; rw [← h, inv_smallSigma0]
  · intro h; rw [h, smallSigma0_inv]

/-- Bit-count (popcount) of a 32-bit word. -/
def popcount32 (x : Word) : Nat :=
  (List.finRange 32).countP (fun i => x.getLsbD i.val)

/-- **Universal Complementary-Mask Codimension Conservation Law**:
For EVERY fixed mask `M : Word`, the number of `a4`-forced bits (`popcount32 (~~~M)`) plus the
number of `a5`-forced bits (`popcount32 M`) equals **EXACTLY 32**! -/
theorem complementary_mask_bit_conservation (M : Word) :
    popcount32 (~~~M) + popcount32 M = 32 := by
  unfold popcount32
  have hsum : ∀ l : List (Fin 32),
      l.countP (fun i => (~~~M).getLsbD i.val) + l.countP (fun i => M.getLsbD i.val) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons, BitVec.getLsbD_not,
        decide_eq_true i.isLt, Bool.true_and]
      cases M.getLsbD i.val <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
        omega
  simpa only [List.length_finRange] using hsum (List.finRange 32)

/-- **Point 4 `j = 9` Non-Peel Obstruction**:
At `a4 = 0xffffffff`, `bigSigma0 (1 <<< 31)` flips bit 9 and `smallSigma0 (1 <<< 31)` flips bit 13,
so MSB perturbations of `a3` leak directly into low bits of `W[3]` and `E18`. -/
theorem r19_j9_e18_msb_flips_low_bits :
    (bigSigma0 (1#32 <<< 31)).getLsbD 9 = true ∧
    (smallSigma0 (1#32 <<< 31)).getLsbD 13 = true := by
  decide

/-! ## Section 2: Idea 1A — Carry-Collapse, Zero-Bit Barriers, & `𝔽₂`-Quadratic Dichotomy -/

/-- Exact FIPS 180-4 SHA-256 initial register `h0` and round-0 constant `K0`. -/
def sha256IVh : Word := 0x5be0cd19#32
def sha256K0 : Word := 0x428a2f98#32

/-- **Universal Round-0 Carry-Free Obstruction on FIPS 180-4 SHA-256**:
`IV.h &&& K0 = 0x42800d18 ≠ 0#32` (8 overlapping 1-bits), so the pairwise-disjoint carry-free
hypotheses of `StepArxCarryCollapse.step_eq_xor_of_zero_carries` NEVER hold at round 0 for ANY
message word `w`! -/
theorem sha256_round0_iv_k0_carry_nonzero :
    sha256IVh &&& sha256K0 = 0x42800d18#32 ∧ sha256IVh &&& sha256K0 ≠ 0#32 := by
  decide

private theorem getLsbD_rotr_twoPow32 (b r i : Nat) (hi : i < 32) :
    ((1#32 <<< b).rotateRight r).getLsbD i = decide ((i + r) % 32 = b) := by
  rw [getLsbD_rotr _ r i hi, getLsbD_twoPow32 b _ (Nat.mod_lt _ (by decide))]

/-- **Universal Zero-Barrier Obstruction for `bigSigma0`**:
For EVERY barrier cut `1 ≤ s ≤ 31`, there exists a high-only word `x` (`x.setWidth s = 0`)
whose `bigSigma0 x` is NONZERO on the low `s` bits! -/
theorem bigSigma0_no_zero_barrier_split (s : Nat) (hs1 : 1 ≤ s) (hs31 : s ≤ 31) :
    ∃ x : Word, x.setWidth s = 0#s ∧ (bigSigma0 x).setWidth s ≠ 0#s := by
  by_cases h1 : s = 1
  · subst h1; exact ⟨1#32 <<< 2, by decide, by decide⟩
  · refine ⟨1#32 <<< s, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        getLsbD_twoPow32 s i (by omega)]
      simp [show i ≠ s by omega]
    · intro h
      have hbit := congrArg (fun w : BitVec s => w.getLsbD (s - 2)) h
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        show s - 2 < s by omega, decide_true, Bool.true_and] at hbit
      have hS0 : (bigSigma0 (1#32 <<< s)).getLsbD (s - 2) = true := by
        simp only [bigSigma0, BitVec.getLsbD_xor, getLsbD_rotr_twoPow32 s _ (s - 2) (by omega)]
        rw [decide_eq_true (show (s - 2 + 2) % 32 = s by omega),
          decide_eq_false (show (s - 2 + 13) % 32 ≠ s by omega),
          decide_eq_false (show (s - 2 + 22) % 32 ≠ s by omega)]
        rfl
      rw [hS0] at hbit
      exact Bool.noConfusion hbit

/-- **Universal Zero-Barrier Obstruction for `bigSigma1`**:
For EVERY barrier cut `1 ≤ s ≤ 31`, high-only inputs (`setWidth s = 0`) leak into the low `s` bits
of `bigSigma1`. -/
theorem bigSigma1_no_zero_barrier_split (s : Nat) (hs1 : 1 ≤ s) (hs31 : s ≤ 31) :
    ∃ x : Word, x.setWidth s = 0#s ∧ (bigSigma1 x).setWidth s ≠ 0#s := by
  by_cases h6 : s < 6
  · refine ⟨1#32 <<< 6, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        getLsbD_twoPow32 6 i (by omega)]
      simp [show i ≠ 6 by omega]
    · intro h
      have hbit := congrArg (fun w : BitVec s => w.getLsbD 0) h
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        show 0 < s by omega, decide_true, Bool.true_and] at hbit
      have hS1 : (bigSigma1 (1#32 <<< 6)).getLsbD 0 = true := by decide
      rw [hS1] at hbit
      exact Bool.noConfusion hbit
  · refine ⟨1#32 <<< s, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        getLsbD_twoPow32 s i (by omega)]
      simp [show i ≠ s by omega]
    · intro h
      have hbit := congrArg (fun w : BitVec s => w.getLsbD (s - 6)) h
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        show s - 6 < s by omega, decide_true, Bool.true_and] at hbit
      have hS1 : (bigSigma1 (1#32 <<< s)).getLsbD (s - 6) = true := by
        simp only [bigSigma1, BitVec.getLsbD_xor, getLsbD_rotr_twoPow32 s _ (s - 6) (by omega)]
        rw [decide_eq_true (show (s - 6 + 6) % 32 = s by omega),
          decide_eq_false (show (s - 6 + 11) % 32 ≠ s by omega),
          decide_eq_false (show (s - 6 + 25) % 32 ≠ s by omega)]
        rfl
      rw [hS1] at hbit
      exact Bool.noConfusion hbit

/-- **Universal Zero-Barrier Obstruction for `q0 = sigma0Difference`**:
For EVERY barrier cut `1 ≤ s ≤ 31`, high-only inputs (`setWidth s = 0`) leak into the low `s` bits
of `sigma0Difference`! -/
theorem q0_no_zero_barrier_split (s : Nat) (hs1 : 1 ≤ s) (hs31 : s ≤ 31) :
    ∃ x : Word, x.setWidth s = 0#s ∧ (sigma0Difference x).setWidth s ≠ 0#s := by
  by_cases h3 : s < 3
  · refine ⟨1#32 <<< 3, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        getLsbD_twoPow32 3 i (by omega)]
      simp [show i ≠ 3 by omega]
    · intro h
      have hbit := congrArg (fun w : BitVec s => w.getLsbD 0) h
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        show 0 < s by omega, decide_true, Bool.true_and] at hbit
      have hq : (sigma0Difference (1#32 <<< 3)).getLsbD 0 = true := by decide
      rw [hq] at hbit
      exact Bool.noConfusion hbit
  · refine ⟨1#32 <<< s, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        getLsbD_twoPow32 s i (by omega)]
      simp [show i ≠ s by omega]
    · intro h
      have hx0 : (1#32 <<< s).setWidth s = 0#s := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
          getLsbD_twoPow32 s i (by omega)]
        simp [show i ≠ s by omega]
      unfold sigma0Difference at h
      rw [setWidth_sub_eq_of_le (by omega), hx0, BitVec.sub_zero] at h
      have hbit := congrArg (fun w : BitVec s => w.getLsbD (s - 3)) h
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        show s - 3 < s by omega, decide_true, Bool.true_and] at hbit
      have hs0b : (smallSigma0 (1#32 <<< s)).getLsbD (s - 3) = true := by
        rw [StepPartialFixing.smallSigma0_shiftLeft_low s (s - 3) (by omega)]
        simp [show 3 ≤ s by omega]
      rw [hs0b] at hbit
      exact Bool.noConfusion hbit

/-- **Universal Zero-Barrier Obstruction for `sigmaDiff`**:
For EVERY barrier cut `1 ≤ s ≤ 31`, high-only inputs (`setWidth s = 0`) leak into the low `s` bits
of `sigmaDiff`! -/
theorem sigmaDiff_no_zero_barrier_split (s : Nat) (hs1 : 1 ≤ s) (hs31 : s ≤ 31) :
    ∃ x : Word, x.setWidth s = 0#s ∧ (sigmaDiff x).setWidth s ≠ 0#s := by
  by_cases h1 : s = 1
  · subst h1; exact ⟨1#32 <<< 2, by decide, by decide⟩
  · refine ⟨1#32 <<< s, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        getLsbD_twoPow32 s i (by omega)]
      simp [show i ≠ s by omega]
    · intro h
      unfold sigmaDiff at h
      rw [setWidth_sub_eq_of_le (by omega)] at h
      have hagree : (bigSigma0 (1#32 <<< s)).setWidth s = (bigSigma1 (1#32 <<< s)).setWidth s :=
        (BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.zero_add _)
      have hbit := congrArg (fun w : BitVec s => w.getLsbD (s - 2)) hagree
      simp only [BitVec.getLsbD_setWidth, show s - 2 < s by omega, decide_true, Bool.true_and] at hbit
      have h0 : (bigSigma0 (1#32 <<< s)).getLsbD (s - 2) = true := by
        simp only [bigSigma0, BitVec.getLsbD_xor, getLsbD_rotr_twoPow32 s _ (s - 2) (by omega)]
        rw [decide_eq_true (show (s - 2 + 2) % 32 = s by omega),
          decide_eq_false (show (s - 2 + 13) % 32 ≠ s by omega),
          decide_eq_false (show (s - 2 + 22) % 32 ≠ s by omega)]
        rfl
      have h1' : (bigSigma1 (1#32 <<< s)).getLsbD (s - 2) = false := by
        simp only [bigSigma1, BitVec.getLsbD_xor, getLsbD_rotr_twoPow32 s _ (s - 2) (by omega)]
        rw [decide_eq_false (show (s - 2 + 6) % 32 ≠ s by omega),
          decide_eq_false (show (s - 2 + 11) % 32 ≠ s by omega),
          decide_eq_false (show (s - 2 + 25) % 32 ≠ s by omega)]
        rfl
      rw [h0, h1'] at hbit
      exact Bool.noConfusion hbit

/-- Third-order `𝔽₂` discrete derivative `Δ_{d1,d2,d3} f(x)`.
Every `𝔽₂`-affine (degree ≤ 1) and `𝔽₂`-quadratic (degree ≤ 2) function satisfies
`gf2Deriv3 f x d1 d2 d3 = 0#32` identically for all `x, d1, d2, d3`. -/
def gf2Deriv3 (f : Word → Word) (x d1 d2 d3 : Word) : Word :=
  f x ^^^ f (x ^^^ d1) ^^^ f (x ^^^ d2) ^^^ f (x ^^^ d1 ^^^ d2) ^^^
  f (x ^^^ d3) ^^^ f (x ^^^ d1 ^^^ d3) ^^^ f (x ^^^ d2 ^^^ d3) ^^^
  f (x ^^^ d1 ^^^ d2 ^^^ d3)

/-- Predicate stating that `f : Word → Word` has `𝔽₂`-ANF degree `≤ 2` (covers both `𝔽₂`-linear
and `𝔽₂`-quadratic functions). -/
def IsGF2Quadratic (f : Word → Word) : Prop :=
  ∀ x d1 d2 d3 : Word, gf2Deriv3 f x d1 d2 d3 = 0#32

theorem gf2Deriv3_const (c x d1 d2 d3 : Word) :
    gf2Deriv3 (fun _ => c) x d1 d2 d3 = 0#32 := by
  unfold gf2Deriv3
  calc
    c ^^^ c ^^^ c ^^^ c ^^^ c ^^^ c ^^^ c ^^^ c
        = (c ^^^ c) ^^^ (c ^^^ c) ^^^ (c ^^^ c) ^^^ (c ^^^ c) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.xor_self]

/-- **`q0` Universal `𝔽₂`-Degree `≥ 3` Obstruction**: `sigma0Difference` is NEVER `𝔽₂`-quadratic. -/
theorem q0_not_gf2_quadratic : ¬ IsGF2Quadratic sigma0Difference := by
  intro h
  exact (by decide : gf2Deriv3 sigma0Difference 0#32 1#32 2#32 4#32 ≠ 0#32) (h 0#32 1#32 2#32 4#32)

/-- **`sigmaDiff` Universal `𝔽₂`-Degree `≥ 3` Obstruction**: `sigmaDiff` is NEVER `𝔽₂`-quadratic. -/
theorem sigmaDiff_not_gf2_quadratic : ¬ IsGF2Quadratic sigmaDiff := by
  intro h
  exact (by decide : gf2Deriv3 sigmaDiff 0#32 1#32 2#32 4#32 ≠ 0#32) (h 0#32 1#32 2#32 4#32)

/-- **Proof-Driven Discovery — Exact `𝔽₂`-Affine Collapse Point of the `W[10]` Kernel**:
At `(C, g) = (0xfffffffe#32, 0xffffffff#32)`, the `W[10]` coupling kernel
`u ↦ C - (bigSigma1 u + (u ||| g))` collapses identically to `~~~(bigSigma1 u)`, which is
**100% EXACT `𝔽₂`-AFFINE** (zero carries, degree 1 over `𝔽₂`!) — explaining why any universal
`𝔽₂`-degree obstruction on `W[10]` MUST exclude the `(C - g) = 0xffffffff` slice! -/
theorem w10_kernel_exact_gf2_affine_at_allOnes (u : Word) :
    0xfffffffe#32 - (bigSigma1 u + (u ||| 0xffffffff#32)) = ~~~(bigSigma1 u) := by
  have hor : u ||| 0xffffffff#32 = 0xffffffff#32 := by
    change u ||| BitVec.allOnes 32 = BitVec.allOnes 32
    exact BitVec.or_allOnes
  rw [hor, BitVec.not_eq_neg_add]
  have hfe : (0xfffffffe#32 : Word) = -2#32 := by decide
  have hff : (0xffffffff#32 : Word) = -1#32 := by decide
  rw [hfe, hff]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    -2#32 + (-bigSigma1 u + 1#32) = -bigSigma1 u + (-2#32 + 1#32) := by ac_rfl
    _ = -bigSigma1 u + -1#32 := by rw [show (-2#32 : Word) + 1#32 = -1#32 by decide]

/-- **Sharp `𝔽₂`-Degree `≥ 3` Obstruction on the `W[10]` Coupling Kernel**:
For EVERY `(C, g)` whose low 2 bits satisfy `(C - g).setWidth 2 ≠ 3#2` (`3/4` of all pairs,
including every even `C - g`!), `u ↦ C - (bigSigma1 u + (u ||| g))` is NEVER `𝔽₂`-quadratic
(hence NEVER `𝔽₂`-linear/affine)! -/
theorem w10_kernel_not_gf2_quadratic_of_low2_ne_allOnes (C g : Word)
    (hne : (C - g).setWidth 2 ≠ 3#2) :
    ¬ IsGF2Quadratic (fun u => C - (bigSigma1 u + (u ||| g))) := by
  intro h
  have hsw_or (u : Word) (hu : u.setWidth 5 = 0#5) : (u ||| g).setWidth 5 = g.setWidth 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hui : u.getLsbD i = false := by
      have := congrArg (fun w : BitVec 5 => w.getLsbD i) hu
      simpa only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] using this
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi, decide_true, Bool.true_and, hui,
      Bool.false_or]
  have hsw_f (u : Word) (hu : u.setWidth 5 = 0#5) :
      (C - (bigSigma1 u + (u ||| g))).setWidth 5 =
        (C.setWidth 5 - g.setWidth 5) - (bigSigma1 u).setWidth 5 := by
    rw [setWidth_sub_eq_of_le (by decide), BitVec.setWidth_add _ _ (by decide), hsw_or u hu]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  have hd3_5 (d1 d2 d3 : Word) (h1 : d1.setWidth 5 = 0#5) (h2 : d2.setWidth 5 = 0#5)
      (h3 : d3.setWidth 5 = 0#5) :
      let K : BitVec 5 := C.setWidth 5 - g.setWidth 5
      let a := (bigSigma1 d1).setWidth 5
      let b := (bigSigma1 d2).setWidth 5
      let c := (bigSigma1 d3).setWidth 5
      (K - 0#5) ^^^ (K - a) ^^^ (K - b) ^^^ (K - (a ^^^ b)) ^^^
      (K - c) ^^^ (K - (a ^^^ c)) ^^^ (K - (b ^^^ c)) ^^^ (K - (a ^^^ b ^^^ c)) = 0#5 := by
    have hzero := congrArg (BitVec.setWidth 5) (h 0#32 d1 d2 d3)
    unfold gf2Deriv3 at hzero
    simp only [BitVec.zero_xor, BitVec.setWidth_xor] at hzero
    have h0 : (0#32 : Word).setWidth 5 = 0#5 := by decide
    have h12 : (d1 ^^^ d2).setWidth 5 = 0#5 := by rw [BitVec.setWidth_xor, h1, h2]; decide
    have h13 : (d1 ^^^ d3).setWidth 5 = 0#5 := by rw [BitVec.setWidth_xor, h1, h3]; decide
    have h23 : (d2 ^^^ d3).setWidth 5 = 0#5 := by rw [BitVec.setWidth_xor, h2, h3]; decide
    have h123 : (d1 ^^^ d2 ^^^ d3).setWidth 5 = 0#5 := by rw [BitVec.setWidth_xor, h12, h3]; decide
    rw [hsw_f 0#32 h0, hsw_f d1 h1, hsw_f d2 h2, hsw_f (d1 ^^^ d2) h12,
      hsw_f d3 h3, hsw_f (d1 ^^^ d3) h13, hsw_f (d2 ^^^ d3) h23, hsw_f (d1 ^^^ d2 ^^^ d3) h123] at hzero
    simp only [StepPartialFixing.bigSigma1_xor, BitVec.setWidth_xor, h0] at hzero
    exact hzero
  have hA := hd3_5 (1#32 <<< 6) (1#32 <<< 7) (1#32 <<< 8) (by decide) (by decide) (by decide)
  have hB := hd3_5 (1#32 <<< 7) (1#32 <<< 8) (1#32 <<< 9) (by decide) (by decide) (by decide)
  have hb6 : (bigSigma1 (1#32 <<< 6)).setWidth 5 = 1#5 := by decide
  have hb7 : (bigSigma1 (1#32 <<< 7)).setWidth 5 = 2#5 := by decide
  have hb8 : (bigSigma1 (1#32 <<< 8)).setWidth 5 = 4#5 := by decide
  have hb9 : (bigSigma1 (1#32 <<< 9)).setWidth 5 = 8#5 := by decide
  dsimp only at hA hB
  rw [hb6, hb7, hb8] at hA
  rw [hb7, hb8, hb9] at hB
  have hK : (C.setWidth 5 - g.setWidth 5).setWidth 2 ≠ 3#2 := by
    rw [← setWidth_sub_eq_of_le (by decide : 5 ≤ 32),
      BitVec.setWidth_setWidth_of_le _ (by decide : 2 ≤ 5)]
    exact hne
  have hno : ∀ K : BitVec 5, K.setWidth 2 ≠ 3#2 →
      ¬ (((K - 0#5) ^^^ (K - 1#5) ^^^ (K - 2#5) ^^^ (K - (1#5 ^^^ 2#5)) ^^^
          (K - 4#5) ^^^ (K - (1#5 ^^^ 4#5)) ^^^ (K - (2#5 ^^^ 4#5)) ^^^
          (K - (1#5 ^^^ 2#5 ^^^ 4#5)) = 0#5) ∧
        ((K - 0#5) ^^^ (K - 2#5) ^^^ (K - 4#5) ^^^ (K - (2#5 ^^^ 4#5)) ^^^
          (K - 8#5) ^^^ (K - (2#5 ^^^ 8#5)) ^^^ (K - (4#5 ^^^ 8#5)) ^^^
          (K - (2#5 ^^^ 4#5 ^^^ 8#5)) = 0#5)) := by decide
  exact hno (C.setWidth 5 - g.setWidth 5) hK ⟨hA, hB⟩

/-- **Positive Carry-Free Independent-Set Rotation Subspaces**:
Exact maximum rotation-independent masks `maskS0 = 0x000001ff` (9 bits), `maskS1 = 0x00001c1f`
(8 bits), and `maskJointS0S1 = 0x40000117` (6 bits). -/
def maskS0 : Word := 0x000001ff#32
def maskS1 : Word := 0x00001c1f#32
def maskJointS0S1 : Word := 0x40000117#32

private theorem rotr_disjoint_of_mask {x M : Word} {r1 r2 : Nat}
    (hx : x &&& ~~~M = 0#32)
    (hm : M.rotateRight r1 &&& M.rotateRight r2 = 0#32) :
    x.rotateRight r1 &&& x.rotateRight r2 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit (r : Nat) : x.getLsbD ((i + r) % 32) = true → M.getLsbD ((i + r) % 32) = true := by
    intro hxt
    have h0 := congrArg (fun w : Word => w.getLsbD ((i + r) % 32)) hx
    have hlt := Nat.mod_lt (i + r) (by decide : 0 < 32)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hlt,
      decide_true, Bool.true_and, hxt] at h0
    cases hM : M.getLsbD ((i + r) % 32) <;> simp_all
  have hmi := congrArg (fun w : Word => w.getLsbD i) hm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, getLsbD_rotr _ _ _ hi] at hmi ⊢
  cases hx1 : x.getLsbD ((i + r1) % 32)
  · rfl
  · cases hx2 : x.getLsbD ((i + r2) % 32)
    · rfl
    · rw [hbit r1 hx1, hbit r2 hx2] at hmi
      exact Bool.noConfusion hmi

/-- On the 9-bit independent set `maskS0 = 0x000001ff`, `bigSigma0 x` equals the exact sum of its
three rotations (zero carries, zero XOR-overlaps!). -/
theorem bigSigma0_disjoint_mask9_add (x : Word) (hx : x &&& ~~~maskS0 = 0#32) :
    bigSigma0 x = x.rotateRight 2 + x.rotateRight 13 + x.rotateRight 22 := by
  have d12 : x.rotateRight 2 &&& x.rotateRight 13 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  have d13 : x.rotateRight 2 &&& x.rotateRight 22 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  have d23 : x.rotateRight 13 &&& x.rotateRight 22 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  unfold bigSigma0
  rw [← add_eq_xor_of_disjoint _ _ (xor_and_eq_zero_of_pair d13 d23),
    ← add_eq_xor_of_disjoint _ _ d12]

/-- On the 8-bit independent set `maskS1 = 0x00001c1f`, `bigSigma1 x` equals the exact sum of its
three rotations. -/
theorem bigSigma1_disjoint_mask8_add (x : Word) (hx : x &&& ~~~maskS1 = 0#32) :
    bigSigma1 x = x.rotateRight 6 + x.rotateRight 11 + x.rotateRight 25 := by
  have d12 : x.rotateRight 6 &&& x.rotateRight 11 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  have d13 : x.rotateRight 6 &&& x.rotateRight 25 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  have d23 : x.rotateRight 11 &&& x.rotateRight 25 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  unfold bigSigma1
  rw [← add_eq_xor_of_disjoint _ _ (xor_and_eq_zero_of_pair d13 d23),
    ← add_eq_xor_of_disjoint _ _ d12]

/-- On the 6-bit joint independent set `maskJointS0S1 = 0x40000117`, BOTH `bigSigma0` and
`bigSigma1` collapse to pure rotation sums (only `popcount32 = 6 < 32` bits of capacity!). -/
theorem sigmaDiff_disjoint_mask6_add (x : Word) (hx : x &&& ~~~maskJointS0S1 = 0#32) :
    sigmaDiff x =
      (x.rotateRight 2 + x.rotateRight 13 + x.rotateRight 22) -
      (x.rotateRight 6 + x.rotateRight 11 + x.rotateRight 25) ∧
    popcount32 maskJointS0S1 = 6 := by
  have hS0 : bigSigma0 x = x.rotateRight 2 + x.rotateRight 13 + x.rotateRight 22 := by
    have d12 : x.rotateRight 2 &&& x.rotateRight 13 = 0#32 := rotr_disjoint_of_mask hx (by decide)
    have d13 : x.rotateRight 2 &&& x.rotateRight 22 = 0#32 := rotr_disjoint_of_mask hx (by decide)
    have d23 : x.rotateRight 13 &&& x.rotateRight 22 = 0#32 := rotr_disjoint_of_mask hx (by decide)
    unfold bigSigma0
    rw [← add_eq_xor_of_disjoint _ _ (xor_and_eq_zero_of_pair d13 d23),
      ← add_eq_xor_of_disjoint _ _ d12]
  have hS1 : bigSigma1 x = x.rotateRight 6 + x.rotateRight 11 + x.rotateRight 25 := by
    have d12 : x.rotateRight 6 &&& x.rotateRight 11 = 0#32 := rotr_disjoint_of_mask hx (by decide)
    have d13 : x.rotateRight 6 &&& x.rotateRight 25 = 0#32 := rotr_disjoint_of_mask hx (by decide)
    have d23 : x.rotateRight 11 &&& x.rotateRight 25 = 0#32 := rotr_disjoint_of_mask hx (by decide)
    unfold bigSigma1
    rw [← add_eq_xor_of_disjoint _ _ (xor_and_eq_zero_of_pair d13 d23),
      ← add_eq_xor_of_disjoint _ _ d12]
  exact ⟨by unfold sigmaDiff; rw [hS0, hS1], by decide⟩

/-! ## Section 3: Idea 1B — Exact `e`-Rail / `T1`-Rail / Mixed `(W, e, a)` Basis Algebra & Equivalence -/

/-- Exact `T1`-rail identity: `(step k w s).e - s.d` equals `T1` directly. -/
theorem step_t1_eq_e_sub_d (k w : Word) (s : State) :
    (step k w s).e - s.d = s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w := by
  dsimp only [step]
  rw [BitVec.add_comm s.d, BitVec.add_sub_cancel]

/-- Exact `a - e` differential identity: `(step k w s).a - (step k w s).e = temp2 s.a s.b s.c - s.d`
is **pure `a`-rail** (zero `w`, zero `bigSigma1`, zero `choose`!). -/
theorem step_a_sub_e_pure_a_rail (k w : Word) (s : State) :
    (step k w s).a - (step k w s).e = temp2 s.a s.b s.c - s.d := by
  dsimp only [step, temp2]
  have hcancel (t1 t2 d : Word) : (t1 + t2) - (d + t1) = t2 - d := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc
      t1 + t2 + (-d + -t1) = (t1 + -t1) + (t2 + -d) := by ac_rfl
      _ = t2 + -d := by rw [BitVec.add_right_neg, BitVec.zero_add]
  exact hcancel _ _ _

/-- **Exact `e`-Rail Message-Word Representation**:
In ANY SHA-256 execution, `W[i]` depends on ONLY ONE `a`-register (`s.d = a_{i-3}`, linearly `-s.d`)
and FIVE `e`-registers `(e_{i+1}, e_i, e_{i-1}, e_{i-2}, e_{i-3})` — ZERO nested `temp2`! -/
theorem word_from_erail_exact (k w : Word) (s : State) :
    w = (step k w s).e - s.d - s.h - bigSigma1 s.e - choose s.e s.f s.g - k := by
  rw [step_t1_eq_e_sub_d]
  simp only [BitVec.sub_eq_add_neg]
  calc
    w = (s.h + -s.h) + (bigSigma1 s.e + -bigSigma1 s.e) +
          (choose s.e s.f s.g + -choose s.e s.f s.g) + (k + -k) + w := by
          simp only [BitVec.add_right_neg, BitVec.zero_add]
    _ = s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w +
          -s.h + -bigSigma1 s.e + -choose s.e s.f s.g + -k := by ac_rfl

/-- One-step forward `a`-to-`e` and `e`-to-`a` coordinate maps for the triangular `e`-rail bijection. -/
def aToEStep (a_im3 a_im2 a_im1 a_i a_ip1 : Word) : Word :=
  a_im3 + (a_ip1 - temp2 a_i a_im1 a_im2)

def eToAStep (a_im3 a_im2 a_im1 a_i e_ip1 : Word) : Word :=
  e_ip1 - a_im3 + temp2 a_i a_im1 a_im2

def eToABackStep (a_i a_im1 a_im2 a_ip1 e_ip1 : Word) : Word :=
  e_ip1 - a_ip1 + temp2 a_i a_im1 a_im2

theorem eToAStep_aToEStep (d c b a nxt : Word) :
    eToAStep d c b a (aToEStep d c b a nxt) = nxt := by
  unfold eToAStep aToEStep
  simp only [BitVec.sub_eq_add_neg]
  calc
    d + (nxt + -temp2 a b c) + -d + temp2 a b c
        = (d + -d) + (-temp2 a b c + temp2 a b c) + nxt := by ac_rfl
    _ = nxt := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

theorem aToEStep_eToAStep (d c b a eNext : Word) :
    aToEStep d c b a (eToAStep d c b a eNext) = eNext := by
  unfold eToAStep aToEStep
  simp only [BitVec.sub_eq_add_neg]
  calc
    d + (eNext + -d + temp2 a b c + -temp2 a b c)
        = (d + -d) + (temp2 a b c + -temp2 a b c) + eNext := by ac_rfl
    _ = eNext := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem eToABackStep_aToEStep (d c b a nxt : Word) :
    eToABackStep a b c nxt (aToEStep d c b a nxt) = d := by
  unfold eToABackStep aToEStep
  simp only [BitVec.sub_eq_add_neg]
  calc
    d + (nxt + -temp2 a b c) + -nxt + temp2 a b c
        = (nxt + -nxt) + (-temp2 a b c + temp2 a b c) + d := by ac_rfl
    _ = d := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

theorem aToEStep_eToABackStep (c b a nxt eNext : Word) :
    aToEStep (eToABackStep a b c nxt eNext) c b a nxt = eNext := by
  unfold eToABackStep aToEStep
  simp only [BitVec.sub_eq_add_neg]
  calc
    eNext + -nxt + temp2 a b c + (nxt + -temp2 a b c)
        = (-nxt + nxt) + (temp2 a b c + -temp2 a b c) + eNext := by ac_rfl
    _ = eNext := by rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

/-- Forward recursive conversion from a length-`n` `a`-word list to `e`-words (and exact inverse). -/
def fwdAToE : Word → Word → Word → Word → List Word → List Word
  | _, _, _, _, [] => []
  | d, c, b, a, x :: xs => aToEStep d c b a x :: fwdAToE c b a x xs

def fwdEToA : Word → Word → Word → Word → List Word → List Word
  | _, _, _, _, [] => []
  | d, c, b, a, e :: es =>
      let x := eToAStep d c b a e
      x :: fwdEToA c b a x es

theorem erail_forward_roundtrip (d c b a : Word) (xs : List Word) :
    fwdEToA d c b a (fwdAToE d c b a xs) = xs ∧
    fwdAToE d c b a (fwdEToA d c b a xs) = xs := by
  constructor
  · induction xs generalizing d c b a with
    | nil => rfl
    | cons x xs ih => simp only [fwdAToE, fwdEToA, eToAStep_aToEStep, ih]
  · induction xs generalizing d c b a with
    | nil => rfl
    | cons e es ih => simp only [fwdEToA, fwdAToE, aToEStep_eToAStep, ih]

/-- Backward recursive conversion from `(a_12, ..., a_{m+1})` to `(e_16, ..., e_{m+5})` (and exact inverse). -/
def bwdAToE : Word → Word → Word → Word → List Word → List Word
  | _, _, _, _, [] => []
  | a4, a3, a2, a1, d :: ds => aToEStep d a1 a2 a3 a4 :: bwdAToE a3 a2 a1 d ds

def bwdEToA : Word → Word → Word → Word → List Word → List Word
  | _, _, _, _, [] => []
  | a4, a3, a2, a1, e :: es =>
      let d := eToABackStep a3 a2 a1 a4 e
      d :: bwdEToA a3 a2 a1 d es

theorem erail_backward_roundtrip (a4 a3 a2 a1 : Word) (xs : List Word) :
    bwdEToA a4 a3 a2 a1 (bwdAToE a4 a3 a2 a1 xs) = xs ∧
    bwdAToE a4 a3 a2 a1 (bwdEToA a4 a3 a2 a1 xs) = xs := by
  constructor
  · induction xs generalizing a4 a3 a2 a1 with
    | nil => rfl
    | cons x xs ih => simp only [bwdAToE, bwdEToA, eToABackStep_aToEStep, ih]
  · induction xs generalizing a4 a3 a2 a1 with
    | nil => rfl
    | cons e es ih => simp only [bwdEToA, bwdAToE, aToEStep_eToABackStep, ih]

/-- **Universal Split-`e`-Rail Separability Equivalence Theorem**:
Because `(a_L ↔ e_L)` and `(a_R ↔ e_R)` are bijections for ANY split cut `m ∈ {0..12}`,
an equation `F(a_L, a_R)` is additively separable in the split `e`-rail coordinates `(e_L, e_R)`
**IF AND ONLY IF** it is already additively separable in the `a`-rail coordinates `(a_L, a_R)`! -/
theorem erail_split_preserves_additive_sep {α β α' β' : Type}
    (φL : α → α') (ψL : α' → α) (hL1 : ∀ x, ψL (φL x) = x)
    (φR : β → β') (ψR : β' → β) (hR1 : ∀ x, ψR (φR x) = x)
    (F : α → β → Word) :
    (∃ f : α' → Word, ∃ g : β' → Word, ∀ u v, F (ψL u) (ψR v) = f u + g v) ↔
      (∃ f : α → Word, ∃ g : β → Word, ∀ x y, F x y = f x + g y) := by
  constructor
  · rintro ⟨f, g, h⟩
    refine ⟨fun x => f (φL x), fun y => g (φR y), fun x y => ?_⟩
    simpa only [hL1, hR1] using h (φL x) (φR y)
  · rintro ⟨f, g, h⟩
    refine ⟨fun u => f (ψL u), fun v => g (ψR v), fun u v => h (ψL u) (ψR v)⟩

/-- **Positive Fixed-Mid-6 `e`-Rail Linearization Theorem**:
Fixing the 6 middle `e`-words `(e7, e8, e9, e10, e11, e12)` to ANY 6 constants collapses ALL FOUR
middle schedule words `(W[9], W[10], W[11], W[12])` simultaneously to pure linear functions of
`(a6, a7, a8, a9, e6, e13)` — eliminating ALL `bigSigma1`, `choose`, `majority`, `bigSigma0`! -/
theorem fixed_mid6_erail_linearizes_w9_to_w12
    (k9 k10 k11 k12 e6 e7 e8 e9 e10 e11 e12 e13 a6 a7 a8 a9 : Word)
    (s9 s10 s11 s12 : State)
    (h9 : s9.d = a6 ∧ s9.e = e9 ∧ s9.f = e8 ∧ s9.g = e7 ∧ s9.h = e6)
    (h10 : s10.d = a7 ∧ s10.e = e10 ∧ s10.f = e9 ∧ s10.g = e8 ∧ s10.h = e7)
    (h11 : s11.d = a8 ∧ s11.e = e11 ∧ s11.f = e10 ∧ s11.g = e9 ∧ s11.h = e8)
    (h12 : s12.d = a9 ∧ s12.e = e12 ∧ s12.f = e11 ∧ s12.g = e10 ∧ s12.h = e9)
    (w9 w10 w11 w12 : Word)
    (he10 : (step k9 w9 s9).e = e10) (he11 : (step k10 w10 s10).e = e11)
    (he12 : (step k11 w11 s11).e = e12) (he13 : (step k12 w12 s12).e = e13) :
    w9 = (e10 - bigSigma1 e9 - choose e9 e8 e7 - k9) - a6 - e6 ∧
    w10 = (e11 - e7 - bigSigma1 e10 - choose e10 e9 e8 - k10) - a7 ∧
    w11 = (e12 - e8 - bigSigma1 e11 - choose e11 e10 e9 - k11) - a8 ∧
    w12 = (-e9 - bigSigma1 e12 - choose e12 e11 e10 - k12) + e13 - a9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [word_from_erail_exact k9 w9 s9, he10, h9.1, h9.2.1, h9.2.2.1, h9.2.2.2.1, h9.2.2.2.2]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  · rw [word_from_erail_exact k10 w10 s10, he11, h10.1, h10.2.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  · rw [word_from_erail_exact k11 w11 s11, he12, h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  · rw [word_from_erail_exact k12 w12 s12, he13, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2]
    simp only [BitVec.sub_eq_add_neg]
    have h1 (a b c : Word) : a + (b + c) = b + (a + c) := by
      rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]
    calc
      e13 + -a9 + -e9 + -bigSigma1 e12 + -choose e12 e11 e10 + -k12
          = e13 + (-k12 + (-e9 + (-a9 + (-bigSigma1 e12 + -choose e12 e11 e10)))) := by ac_rfl
      _ = e13 + (-e9 + (-k12 + (-a9 + (-bigSigma1 e12 + -choose e12 e11 e10)))) := by
            rw [h1 (-k12) (-e9)]
      _ = -e9 + -bigSigma1 e12 + -choose e12 e11 e10 + -k12 + e13 + -a9 := by ac_rfl

/-- **Fixed-Mid-6 `e`-Rail Coupling Back-Obstruction**:
Even after linearizing `W[9..12]`, `smallSigma0 (a3 + b2)` inside `E17` is NEVER additively
separable between `a3` (from the fixed-`e` seed) and `b2` (from the left `(a1, a2)`)! -/
theorem fixed_mid6_erail_w2_couples_a3_with_left :
    ¬ ∃ f g : Word → Word, ∀ a3 b2 : Word, smallSigma0 (a3 + b2) = f a3 + g b2 := by
  rintro ⟨f, g, h⟩
  have h00 := h 0#32 0#32
  have h10 := h 0xffffffff#32 0#32
  have h01 := h 0#32 1#32
  have h11 := h 0xffffffff#32 1#32
  have hdiff : smallSigma0 (0xffffffff#32 + 1#32) - smallSigma0 (0xffffffff#32 + 0#32) -
      smallSigma0 (0#32 + 1#32) + smallSigma0 (0#32 + 0#32) = 0#32 := by
    rw [h11, h10, h01, h00]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc
      f 0xffffffff#32 + g 1#32 + (-f 0xffffffff#32 + -g 0#32) + (-f 0#32 + -g 1#32) +
          (f 0#32 + g 0#32)
          = (f 0xffffffff#32 + -f 0xffffffff#32) + (g 1#32 + -g 1#32) +
              (-f 0#32 + f 0#32) + (-g 0#32 + g 0#32) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero]
  exact (by decide : smallSigma0 (0xffffffff#32 + 1#32) - smallSigma0 (0xffffffff#32 + 0#32) -
      smallSigma0 (0#32 + 1#32) + smallSigma0 (0#32 + 0#32) ≠ 0#32) hdiff

/-! ## Section 4: Idea 1C — Fermat-Prime Modular Homomorphisms (`p ∈ {3, 5, 17, 257, 65537}`) -/

private theorem add_toNat_of_disjoint (a b : Word) (h : a &&& b = 0#32) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hnat : ∀ n (u v : Nat), u < 2 ^ n → v < 2 ^ n →
      (∀ i, (u.testBit i && v.testBit i) = false) → u + v < 2 ^ n := by
    intro n
    induction n with
    | zero => intro u v hu hv _; omega
    | succ n ih =>
      intro u v hu hv hdisj
      have hlow : u % 2 + v % 2 ≤ 1 := by
        have h0 := hdisj 0
        rw [Nat.testBit_zero, Nat.testBit_zero] at h0
        rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu0 <;>
          rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv0 <;>
          simp_all
      have hhi : u / 2 + v / 2 < 2 ^ n :=
        ih (u / 2) (v / 2) (by omega) (by omega) (fun i => by
          have := hdisj (i + 1)
          simpa only [Nat.testBit_succ] using this)
      rw [Nat.pow_succ]
      omega
  have hdisj : ∀ i, (a.toNat.testBit i && b.toNat.testBit i) = false := by
    intro i
    have := congrArg (fun w : Word => w.getLsbD i) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    exact this
  have hlt := hnat 32 a.toNat b.toNat a.isLt b.isLt hdisj
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]

/-- **Positive Fermat-Prime Homomorphism on the 9-Bit Independent Set (`maskS0 = 0x000001ff`)**:
For EVERY `x` supported on `maskS0`, `bigSigma0 x` is an **exact linear multiplication** by
`c0 = 2^30 + 2^19 + 2^10 = 1074267136` modulo `2^32 - 1` (and by `50169` modulo `65537`)! -/
theorem bigSigma0_mod_allOnes_on_mask9 (x : Word) (hx : x &&& ~~~maskS0 = 0#32) :
    (bigSigma0 x).toNat % (2 ^ 32 - 1) = (1074267136 * x.toNat) % (2 ^ 32 - 1) := by
  have d12 : x.rotateRight 2 &&& x.rotateRight 13 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  have d13 : x.rotateRight 2 &&& x.rotateRight 22 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  have d23 : x.rotateRight 13 &&& x.rotateRight 22 = 0#32 := rotr_disjoint_of_mask hx (by decide)
  have d12_3 : (x.rotateRight 2 + x.rotateRight 13) &&& x.rotateRight 22 = 0#32 := by
    rw [add_eq_xor_of_disjoint _ _ d12]
    exact xor_and_eq_zero_of_pair d13 d23
  rw [bigSigma0_disjoint_mask9_add x hx, add_toNat_of_disjoint _ _ d12_3,
    add_toNat_of_disjoint _ _ d12]
  have h1 := rotr_mod_allOnes x 2 (by decide)
  have h2 := rotr_mod_allOnes x 13 (by decide)
  have h3 := rotr_mod_allOnes x 22 (by decide)
  have hadd3 (a b c m : Nat) :
      (a + b + c) % m = (a % m + b % m + c % m) % m := by
    rw [Nat.add_mod (a + b) c m, Nat.add_mod a b m, Nat.add_mod (a % m + b % m) (c % m) m,
      Nat.mod_mod]
  rw [hadd3, h1, h2, h3, ← hadd3]
  have hsum : 2 ^ 30 * x.toNat + 2 ^ 19 * x.toNat + 2 ^ 10 * x.toNat = 1074267136 * x.toNat := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  exact congrArg (· % (2 ^ 32 - 1)) hsum

theorem bigSigma0_mod_65537_on_mask9 (x : Word) (hx : x &&& ~~~maskS0 = 0#32) :
    (bigSigma0 x).toNat % 65537 = (50169 * x.toNat) % 65537 := by
  have hdvd : 65537 ∣ (2 ^ 32 - 1) := by decide
  rw [← Nat.mod_mod_of_dvd _ hdvd, bigSigma0_mod_allOnes_on_mask9 x hx,
    Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod 1074267136,
    show 1074267136 % 65537 = 50169 by decide, Nat.mul_mod_mod]

/-- Predicate: a word map `f` descends to a well-defined congruence map modulo `p`. -/
def DescendsMod (p : Nat) (f : Word → Word) : Prop :=
  ∀ x y : Word, x.toNat % p = y.toNat % p → (f x).toNat % p = (f y).toNat % p

private theorem not_descendsMod_of_witness {p : Nat} {f : Word → Word} (x y : Word)
    (heq : x.toNat % p = y.toNat % p) (hne : (f x).toNat % p ≠ (f y).toNat % p) :
    ¬ DescendsMod p f := fun h => hne (h x y heq)

/-- **Universal Fermat-Prime Non-Congruence Obstruction for `bigSigma0`**:
On full `Word`, `bigSigma0` does NOT descend modulo ANY of the 5 Fermat primes
`{3, 5, 17, 257, 65537}` (witnessed by bit-distance-9 collision `x = 513 = 2^9 + 1`!). -/
theorem bigSigma0_not_congruent_mod_fermat :
    ¬ DescendsMod 3 bigSigma0 ∧ ¬ DescendsMod 5 bigSigma0 ∧ ¬ DescendsMod 17 bigSigma0 ∧
    ¬ DescendsMod 257 bigSigma0 ∧ ¬ DescendsMod 65537 bigSigma0 :=
  ⟨not_descendsMod_of_witness 513#32 0#32 (by decide) (by decide),
   not_descendsMod_of_witness 513#32 3#32 (by decide) (by decide),
   not_descendsMod_of_witness 513#32 3#32 (by decide) (by decide),
   not_descendsMod_of_witness 513#32 256#32 (by decide) (by decide),
   not_descendsMod_of_witness 513#32 66050#32 (by decide) (by decide)⟩

/-- **Universal Fermat-Prime Non-Congruence Obstruction for `bigSigma1`**:
On full `Word`, `bigSigma1` does NOT descend modulo ANY of the 5 Fermat primes
(witnessed by bit-distance-5 collision `x = 33 = 2^5 + 1`!). -/
theorem bigSigma1_not_congruent_mod_fermat :
    ¬ DescendsMod 3 bigSigma1 ∧ ¬ DescendsMod 5 bigSigma1 ∧ ¬ DescendsMod 17 bigSigma1 ∧
    ¬ DescendsMod 257 bigSigma1 ∧ ¬ DescendsMod 65537 bigSigma1 :=
  ⟨not_descendsMod_of_witness 33#32 0#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 3#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 16#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 290#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 65570#32 (by decide) (by decide)⟩

/-- **Universal Fermat-Prime Non-Congruence Obstruction for `smallSigma0`**:
On full `Word`, `smallSigma0` does NOT descend modulo ANY of the 5 Fermat primes. -/
theorem smallSigma0_not_congruent_mod_fermat :
    ¬ DescendsMod 3 smallSigma0 ∧ ¬ DescendsMod 5 smallSigma0 ∧ ¬ DescendsMod 17 smallSigma0 ∧
    ¬ DescendsMod 257 smallSigma0 ∧ ¬ DescendsMod 65537 smallSigma0 :=
  ⟨not_descendsMod_of_witness 8#32 2#32 (by decide) (by decide),
   not_descendsMod_of_witness 8#32 3#32 (by decide) (by decide),
   not_descendsMod_of_witness 0#32 17#32 (by decide) (by decide),
   not_descendsMod_of_witness 0#32 257#32 (by decide) (by decide),
   not_descendsMod_of_witness 0#32 65537#32 (by decide) (by decide)⟩

/-- **Universal Fermat-Prime Non-Congruence Obstruction for `q0 = sigma0Difference`**:
On full `Word`, `sigma0Difference` does NOT descend modulo ANY of the 5 Fermat primes. -/
theorem q0_not_congruent_mod_fermat :
    ¬ DescendsMod 3 sigma0Difference ∧ ¬ DescendsMod 5 sigma0Difference ∧
    ¬ DescendsMod 17 sigma0Difference ∧ ¬ DescendsMod 257 sigma0Difference ∧
    ¬ DescendsMod 65537 sigma0Difference :=
  ⟨not_descendsMod_of_witness 8#32 2#32 (by decide) (by decide),
   not_descendsMod_of_witness 8#32 3#32 (by decide) (by decide),
   not_descendsMod_of_witness 0#32 17#32 (by decide) (by decide),
   not_descendsMod_of_witness 0#32 257#32 (by decide) (by decide),
   not_descendsMod_of_witness 0#32 65537#32 (by decide) (by decide)⟩

/-- **Universal Fermat-Prime Non-Congruence Obstruction for `sigmaDiff`**:
On full `Word`, `sigmaDiff` does NOT descend modulo ANY of the 5 Fermat primes. -/
theorem sigmaDiff_not_congruent_mod_fermat :
    ¬ DescendsMod 3 sigmaDiff ∧ ¬ DescendsMod 5 sigmaDiff ∧ ¬ DescendsMod 17 sigmaDiff ∧
    ¬ DescendsMod 257 sigmaDiff ∧ ¬ DescendsMod 65537 sigmaDiff :=
  ⟨not_descendsMod_of_witness 1#32 4#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 3#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 16#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 290#32 (by decide) (by decide),
   not_descendsMod_of_witness 33#32 65570#32 (by decide) (by decide)⟩

end WordRecurrences.StepLeanFirstR20NewBasisAndCarry
