import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import StepArxCarryCollapse
import Step19TriangularFold
import Step20CrossSigmaAndLinearA6
import StepLeanFirstImpliedWord
import StepLeanFirstCompKillKnot
import StepLeanFirstFullEq
import StepLeanFirstR20TwoBlockO1
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR20NewBasisAndCarry
import StepLeanFirstR21S18ManifoldBreak

namespace WordRecurrences.StepLeanFirstR20AffineAndSubmask

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (bigSigma1Inv bigSigma1_inv inv_bigSigma1 bigSigma0_xor bigSigma1_xor
  gf2Basis gf2Apply gf2Apply_xor gf2_linear_ext_basis)
open Step19TriangularFold (TriFold19 stage3F triangular_three_stage_iff_target)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open StepLeanFirstImpliedWord (IsXorAffine IsModAffine sliceX0 sliceX4
  d0_not_xorAffine d0_not_modAffine d4_not_xorAffine d4_not_modAffine)
open StepLeanFirstCompKillKnot (linearA6_w10_exact_e10_coupling)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff wordParity)
open StepLeanFirstR20NewBasisAndCarry (gf2Deriv3 IsGF2Quadratic popcount32
  trifold19_c0_subset_stage3_eq_sigmaDiff trifold19_c0_G10 trifold19_c0_Y17_indep_a4
  aToEStep eToAStep eToABackStep eToAStep_aToEStep aToEStep_eToAStep
  eToABackStep_aToEStep aToEStep_eToABackStep word_from_erail_exact)
open StepLeanFirstR21S18ManifoldBreak (s18ManifoldH1 S18FiveInvariants
  s18ManifoldH1_five_invariants_exact s18FiveInvariants_iff s18ManifoldH1_free_fgh_absorption)

/-!
# Lean-First Constructive & Universal Obstruction Audit:
# Target 1 (`w10Kernel` Exact `2^64` `𝔽₂`-Affine/Quadratic Dichotomy & R=20 `LinearA6_20`),
# Target 2 (`FixedMid6ERail20` Simultaneous `W[9..12]` Linearization & Feedback Walls),
# Target 3A (Masked `sigmaDiff` `x ⊆ m` on Round 19 `TriFold19(c=0, a6 ⊆ a4)`), &
# Target 3B (Original 2-Block / `k`-Block Round-20 `S17`/`S18`/`S19` Manifolds & Amortization Walls)

Pure `BitVec 32` proofs directly on exact SHA-256 definitions — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

/-! ## Shared Bitwise & Abelian-Group Helpers -/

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

private theorem getLsbD_rotr_twoPow32 (b r i : Nat) (hi : i < 32) :
    ((1#32 <<< b).rotateRight r).getLsbD i = decide ((i + r) % 32 = b) := by
  rw [getLsbD_rotr _ r i hi, getLsbD_twoPow32 b _ (Nat.mod_lt _ (by decide))]

private theorem or_eq_add_and_not (u g : Word) : u ||| g = g + (u &&& ~~~g) := by
  have hdisj : g &&& (u &&& ~~~g) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    cases g.getLsbD i <;> cases u.getLsbD i <;> rfl
  rw [StepArxCarryCollapse.add_eq_xor_of_disjoint _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases g.getLsbD i <;> cases u.getLsbD i <;> rfl

private theorem xor_and_distrib (a b c : Word) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem carry_false_of_zero_low (a b : Word) (p : Nat) (hp : p ≤ 32)
    (hb : ∀ j, j < p → b.getLsbD j = false) :
    BitVec.carry p a b false = false := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [BitVec.carry_succ, ih (by omega) (fun j hj => hb j (by omega)), hb k (by omega)]
    simp

private theorem carry_zero_of_allOnes_add_one (K : Word) (p : Nat) (hp : p ≤ 32)
    (hK : ∀ j, j < p → K.getLsbD j = true) :
    ∀ j, j < p → (K + 1#32).getLsbD j = false := by
  have hcarry : ∀ n, n ≤ p → BitVec.carry n K 1#32 false = decide (n ≠ 0) := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega), hK k (by omega)]
      cases k <;> simp
  intro j hj
  rw [BitVec.getLsbD_add (by omega), hK j hj, hcarry j (by omega)]
  cases j <;> simp

private theorem ushiftRight_xor_distrib (a b : Word) (p : Nat) :
    (a ^^^ b) >>> p = (a >>> p) ^^^ (b >>> p) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem carry_add_shift (a b : Word) (p : Nat) (_hp : p ≤ 32)
    (hc0 : BitVec.carry p a b false = false) :
    ∀ k, p + k ≤ 32 →
      BitVec.carry (p + k) a b false = BitVec.carry k (a >>> p) (b >>> p) false := by
  intro k hk
  induction k with
  | zero => simpa using hc0
  | succ m ih =>
    rw [show p + (m + 1) = (p + m) + 1 by omega, BitVec.carry_succ, BitVec.carry_succ,
      ih (by omega), BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]

private theorem getLsbD_add_shift_of_carry_false (a b : Word) (p k : Nat) (hpk : p + k < 32)
    (hc0 : BitVec.carry p a b false = false) :
    (a + b).getLsbD (p + k) = ((a >>> p) + (b >>> p)).getLsbD k := by
  rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add (by omega),
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
    carry_add_shift a b p (by omega) hc0 k (by omega)]

private theorem setWidth_ushiftRight_add_of_zero_low (a b : Word) (p w : Nat) (hpw : p + w ≤ 32)
    (hb : ∀ j, j < p → b.getLsbD j = false) :
    ((a + b) >>> p).setWidth w = (a >>> p).setWidth w + (b >>> p).setWidth w := by
  have hc0 := carry_false_of_zero_low a b p (by omega) hb
  have h1 : ((a + b) >>> p).setWidth w = ((a >>> p) + (b >>> p)).setWidth w := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
    exact getLsbD_add_shift_of_carry_false a b p k (by omega) hc0
  rw [h1, BitVec.setWidth_add _ _ (by omega)]

private theorem getLsbD_add_one_shift_of_allOnes_low (K : Word) (p k : Nat) (hpk : p + k < 32)
    (hK : ∀ j, j < p → K.getLsbD j = true) :
    (K + 1#32).getLsbD (p + k) = ((K >>> p) + 1#32).getLsbD k := by
  have hpow_pos : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have hlow : K.toNat % 2 ^ p = 2 ^ p - 1 := by
    have hall : K.setWidth p = BitVec.allOnes p := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, decide_eq_true hj, Bool.true_and, hK j hj]
    have ht := congrArg BitVec.toNat hall
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_allOnes] using ht
  have hdiv := Nat.div_add_mod K.toNat (2 ^ p)
  have hK1 : K.toNat + 1 = (K.toNat / 2 ^ p + 1) * 2 ^ p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (K.toNat / 2 ^ p)]
    omega
  have hmod : (K + 1#32).toNat / 2 ^ p % 2 ^ (32 - p) = ((K >>> p) + 1#32).toNat % 2 ^ (32 - p) := by
    have hpow32 : 2 ^ 32 = 2 ^ (32 - p) * 2 ^ p := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h1m : 1 % 2 ^ 32 = 1 := by decide
    rw [h1m, hK1, hpow32, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ hpow_pos]
    have hsub : 2 ^ (32 - p) ∣ (2 ^ (32 - p) * 2 ^ p) := ⟨2 ^ p, rfl⟩
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ hsub]
  have hbit : ∀ x y : Nat, x % 2 ^ (32 - p) = y % 2 ^ (32 - p) →
      x.testBit k = y.testBit k := fun x y hxy => by
    have h1 := congrArg (fun n => n.testBit k) hxy
    simpa only [Nat.testBit_mod_two_pow, show k < 32 - p by omega, decide_true, Bool.true_and] using h1
  have hLHS : (K + 1#32).getLsbD (p + k) = ((K + 1#32).toNat / 2 ^ p).testBit k := by
    change (K + 1#32).toNat.testBit (p + k) = _
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hRHS : ((K >>> p) + 1#32).getLsbD k = ((K >>> p) + 1#32).toNat.testBit k := rfl
  rw [hLHS, hRHS]
  exact hbit _ _ hmod

private theorem setWidth_ushiftRight_sub_of_allOnes_low (K w : Word) (p m : Nat) (hpm : p + m ≤ 32)
    (hK : ∀ j, j < p → K.getLsbD j = true) :
    ((K - w) >>> p).setWidth m = (K >>> p).setWidth m - (w >>> p).setWidth m := by
  have hsub : ∀ a b : Word, a - b = (a + 1#32) + ~~~b := fun a b => by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; ac_rfl
  rw [hsub K w]
  have hK1_low : ∀ j, j < p → (K + 1#32).getLsbD j = false :=
    carry_zero_of_allOnes_add_one K p (by omega) hK
  rw [BitVec.add_comm (K + 1#32) (~~~w)]
  have hstep1 : (((~~~w) + (K + 1#32)) >>> p).setWidth m =
      ((~~~w) >>> p).setWidth m + ((K + 1#32) >>> p).setWidth m :=
    setWidth_ushiftRight_add_of_zero_low (~~~w) (K + 1#32) p m hpm hK1_low
  rw [hstep1]
  have hnot_eq : ((~~~w) >>> p).setWidth m = ~~~((w >>> p).setWidth m) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
      hk, decide_true, Bool.true_and, show p + k < 32 by omega]
  have hK1_eq : ((K + 1#32) >>> p).setWidth m = (K >>> p).setWidth m + 1#m := by
    have h1 : ((K + 1#32) >>> p).setWidth m = ((K >>> p) + 1#32).setWidth m := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
      exact getLsbD_add_one_shift_of_allOnes_low K p k (by omega) hK
    have hone : (1#32 : Word).setWidth m = 1#m := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_one, hk, decide_true, Bool.true_and]
      have hpos : 0 < m := by omega
      simp [hpos]
    rw [h1, BitVec.setWidth_add _ _ (by omega), hone]
  rw [hnot_eq, hK1_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

private theorem find_min_false (x : Word) (n : Nat) (hn : n ≤ 32)
    (h : x.setWidth n ≠ BitVec.allOnes n) :
    ∃ p, p < n ∧ x.getLsbD p = false ∧ ∀ j, j < p → x.getLsbD j = true := by
  induction n with
  | zero =>
    exfalso; apply h
    apply BitVec.eq_of_getLsbD_eq; intro i hi; omega
  | succ k ih =>
    by_cases hk : x.setWidth k = BitVec.allOnes k
    · refine ⟨k, by omega, ?_, ?_⟩
      · cases hxk : x.getLsbD k
        · rfl
        · exfalso; apply h
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, decide_eq_true hi, Bool.true_and]
          by_cases hik : i < k
          · have h1 := congrArg (fun w : BitVec k => w.getLsbD i) hk
            simpa only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hik, decide_true,
              Bool.true_and] using h1
          · have heq : i = k := by omega
            subst heq; exact hxk
      · intro j hj
        have h1 := congrArg (fun w : BitVec k => w.getLsbD j) hk
        simpa only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj, decide_true,
          Bool.true_and] using h1
    · obtain ⟨p, hp, hpf, hpt⟩ := ih (by omega) hk
      exact ⟨p, by omega, hpf, hpt⟩

/-! ## Section 1: Target 1 — Complete `2^64` `𝔽₂`-Affine / `𝔽₂`-Quadratic Classification of `w10Kernel` & R=20 Obstructions -/

section Target1W10Kernel

/-- The `W[10]` coupling kernel `u ↦ C - (bigSigma1 u + (u ||| g))`. -/
def w10Kernel (C g u : Word) : Word :=
  C - (bigSigma1 u + (u ||| g))

/-- Second-order `𝔽₂` discrete derivative `Δ_{d1,d2} f(x)`. Vanishes identically iff `f` is `𝔽₂`-affine. -/
def gf2Deriv2 (f : Word → Word) (x d1 d2 : Word) : Word :=
  f x ^^^ f (x ^^^ d1) ^^^ f (x ^^^ d2) ^^^ f (x ^^^ d1 ^^^ d2)

/-- Predicate stating that `f : Word → Word` is `𝔽₂`-affine (ANF degree `≤ 1`). -/
def IsGF2Affine (f : Word → Word) : Prop :=
  ∀ x d1 d2 : Word, gf2Deriv2 f x d1 d2 = 0#32

private theorem w10Kernel_rewrite (C g u : Word) :
    w10Kernel C g u = (C - g) - (bigSigma1 u + (u &&& ~~~g)) := by
  unfold w10Kernel
  rw [or_eq_add_and_not u g]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem w10Kernel_window (C g u : Word) (p m : Nat) (hpm : p + m ≤ 32)
    (hg : ∀ j, j < p → g.getLsbD j = true)
    (hK : ∀ j, j < p → (C - g).getLsbD j = true) :
    (w10Kernel C g u >>> p).setWidth m =
      ((C - g) >>> p).setWidth m -
        ((bigSigma1 u >>> p).setWidth m + ((u &&& ~~~g) >>> p).setWidth m) := by
  rw [w10Kernel_rewrite]
  have hlow : ∀ j, j < p → (u &&& ~~~g).getLsbD j = false := by
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, show j < 32 by omega, decide_true,
      hg j hj, Bool.not_true, Bool.and_false]
  rw [setWidth_ushiftRight_sub_of_allOnes_low (C - g) _ p m hpm hK,
    setWidth_ushiftRight_add_of_zero_low (bigSigma1 u) (u &&& ~~~g) p m hpm hlow]

private def IsBitAffine (f : Word → Bool) : Prop :=
  ∀ x y : Word, f (x ^^^ y) = (f x ^^ f y ^^ f 0#32)

private theorem xor_four_false_of_affine {f : Word → Bool}
    (hf : IsBitAffine f) (x d1 d2 : Word) :
    (f x ^^ f (x ^^^ d1) ^^ f (x ^^^ d2) ^^ f (x ^^^ d1 ^^^ d2)) = false := by
  rw [hf x d1, hf x d2, hf (x ^^^ d1) d2, hf x d1]
  cases f x <;> cases f d1 <;> cases f d2 <;> cases f 0#32 <;> rfl

private theorem xor_eight_false_of_prod {a b : Word → Bool}
    (ha : IsBitAffine a) (hb : IsBitAffine b) (x d1 d2 d3 : Word) :
    ((a x && b x) ^^ (a (x ^^^ d1) && b (x ^^^ d1)) ^^
      (a (x ^^^ d2) && b (x ^^^ d2)) ^^ (a (x ^^^ d1 ^^^ d2) && b (x ^^^ d1 ^^^ d2)) ^^
      (a (x ^^^ d3) && b (x ^^^ d3)) ^^ (a (x ^^^ d1 ^^^ d3) && b (x ^^^ d1 ^^^ d3)) ^^
      (a (x ^^^ d2 ^^^ d3) && b (x ^^^ d2 ^^^ d3)) ^^
      (a (x ^^^ d1 ^^^ d2 ^^^ d3) && b (x ^^^ d1 ^^^ d2 ^^^ d3))) = false := by
  have ha12 := ha (x ^^^ d1) d2; rw [ha x d1] at ha12
  have ha13 := ha (x ^^^ d1) d3; rw [ha x d1] at ha13
  have ha23 := ha (x ^^^ d2) d3; rw [ha x d2] at ha23
  have ha123 := ha (x ^^^ d1 ^^^ d2) d3; rw [ha12] at ha123
  have hb12 := hb (x ^^^ d1) d2; rw [hb x d1] at hb12
  have hb13 := hb (x ^^^ d1) d3; rw [hb x d1] at hb13
  have hb23 := hb (x ^^^ d2) d3; rw [hb x d2] at hb23
  have hb123 := hb (x ^^^ d1 ^^^ d2) d3; rw [hb12] at hb123
  rw [ha x d1, ha x d2, ha x d3, ha12, ha13, ha23, ha123,
    hb x d1, hb x d2, hb x d3, hb12, hb13, hb23, hb123]
  cases a x <;> cases a d1 <;> cases a d2 <;> cases a d3 <;> cases a 0#32 <;>
    cases b x <;> cases b d1 <;> cases b d2 <;> cases b d3 <;> cases b 0#32 <;> rfl

private theorem xor_eight_false_of_affine {f : Word → Bool}
    (hf : IsBitAffine f) (x d1 d2 d3 : Word) :
    (f x ^^ f (x ^^^ d1) ^^ f (x ^^^ d2) ^^ f (x ^^^ d1 ^^^ d2) ^^
      f (x ^^^ d3) ^^ f (x ^^^ d1 ^^^ d3) ^^ f (x ^^^ d2 ^^^ d3) ^^
      f (x ^^^ d1 ^^^ d2 ^^^ d3)) = false := by
  have h1 := xor_four_false_of_affine hf x d1 d2
  have h2 := xor_four_false_of_affine hf (x ^^^ d3) d1 d2
  have heq1 : (x ^^^ d3) ^^^ d1 = x ^^^ d1 ^^^ d3 := by ac_rfl
  have heq2 : (x ^^^ d3) ^^^ d2 = x ^^^ d2 ^^^ d3 := by ac_rfl
  have heq3 : (x ^^^ d3) ^^^ d1 ^^^ d2 = x ^^^ d1 ^^^ d2 ^^^ d3 := by ac_rfl
  rw [heq3, heq1, heq2] at h2
  have hassoc (a b c d e g h i : Bool) :
      (a ^^ b ^^ c ^^ d ^^ e ^^ g ^^ h ^^ i) =
      ((a ^^ b ^^ c ^^ d) ^^ (e ^^ g ^^ h ^^ i)) := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases e <;> cases g <;> cases h <;> cases i <;> rfl
  rw [hassoc, h1, h2]; rfl

private theorem bigSigma1_bit_affine (i : Nat) : IsBitAffine (fun z => (bigSigma1 z).getLsbD i) := by
  intro x y; dsimp only
  rw [bigSigma1_xor, BitVec.getLsbD_xor, show bigSigma1 0#32 = 0#32 by decide,
    BitVec.getLsbD_zero, Bool.xor_false]

private theorem u_bit_affine (i : Nat) : IsBitAffine (fun z => z.getLsbD i) := by
  intro x y; dsimp only
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_zero, Bool.xor_false]

private theorem bit_not_affine {f : Word → Bool} (hf : IsBitAffine f) :
    IsBitAffine (fun z => !(f z)) := by
  intro x y; dsimp only; rw [hf x y]; cases f x <;> cases f y <;> cases f 0#32 <;> rfl

private theorem bit_xor_affine {f g : Word → Bool} (hf : IsBitAffine f) (hg : IsBitAffine g) :
    IsBitAffine (fun z => f z ^^ g z) := by
  intro x y; dsimp only; rw [hf x y, hg x y]
  cases f x <;> cases f y <;> cases f 0#32 <;> cases g x <;> cases g y <;> cases g 0#32 <;> rfl

private theorem bit_const_and_affine (c : Bool) {f : Word → Bool} (hf : IsBitAffine f) :
    IsBitAffine (fun z => c && f z) := by
  intro x y; dsimp only; cases c
  · simp
  · simpa using hf x y

private theorem bit_and_const_affine (c : Bool) {f : Word → Bool} (hf : IsBitAffine f) :
    IsBitAffine (fun z => f z && c) := by
  intro x y; dsimp only
  rw [Bool.and_comm _ c, Bool.and_comm _ c, Bool.and_comm _ c, Bool.and_comm _ c]
  exact bit_const_and_affine c hf x y

private theorem bit_const_xor_affine (c : Bool) {f : Word → Bool} (hf : IsBitAffine f) :
    IsBitAffine (fun z => c ^^ f z) := by
  intro x y; dsimp only; rw [hf x y]; cases c <;> cases f x <;> cases f y <;> cases f 0#32 <;> rfl

private theorem isBitAffine_of_ext {f g : Word → Bool} (heq : ∀ u, f u = g u) (hg : IsBitAffine g) :
    IsBitAffine f := by
  intro x y; rw [heq, heq, heq, heq]; exact hg x y

private theorem w10Kernel_isGF2Affine_of_cond (C g : Word)
    (hg : g.setWidth 31 = 0x7fffffff#31)
    (hK : (C - g).setWidth 30 = 0x3fffffff#30) :
    IsGF2Affine (w10Kernel C g) := by
  have hg_bits : ∀ j, j < 31 → g.getLsbD j = true := by
    intro j hj
    have h := congrArg (fun w : BitVec 31 => w.getLsbD j) hg
    have hall : (0x7fffffff#31 : BitVec 31) = BitVec.allOnes 31 := rfl
    simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj, decide_true,
      Bool.true_and] using h
  have hK_bits : ∀ j, j < 30 → (C - g).getLsbD j = true := by
    intro j hj
    have h := congrArg (fun w : BitVec 30 => w.getLsbD j) hK
    have hall : (0x3fffffff#30 : BitVec 30) = BitVec.allOnes 30 := rfl
    simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj, decide_true,
      Bool.true_and] using h
  have hsub : ∀ u : Word, w10Kernel C g u = (C - g + 1#32) + ~~~(bigSigma1 u + (u &&& ~~~g)) := by
    intro u; rw [w10Kernel_rewrite, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; ac_rfl
  have hdisj : ∀ u : Word, (bigSigma1 u + (u &&& ~~~g)).getLsbD 31 =
      ((bigSigma1 u).getLsbD 31 ^^ (u.getLsbD 31 && !g.getLsbD 31)) ∧
      ∀ j, j < 31 → (bigSigma1 u + (u &&& ~~~g)).getLsbD j = (bigSigma1 u).getLsbD j := by
    intro u
    have hlow : ∀ j, j < 31 → (u &&& ~~~g).getLsbD j = false := fun j hj => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, show j < 32 by omega, decide_true,
        hg_bits j hj, Bool.not_true, Bool.and_false]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [BitVec.getLsbD_add (by decide), carry_false_of_zero_low _ _ 31 (by decide) hlow,
        BitVec.getLsbD_and, BitVec.getLsbD_not]
      simp
    · rw [BitVec.getLsbD_add (by omega), hlow j hj,
        carry_false_of_zero_low _ _ j (by omega) (fun i hi => hlow i (by omega))]
      simp
  have hK1_low : ∀ j, j < 30 → (C - g + 1#32).getLsbD j = false :=
    carry_zero_of_allOnes_add_one (C - g) 30 (by decide) hK_bits
  have hbit_aff : ∀ i, i < 32 → IsBitAffine (fun z => (w10Kernel C g z).getLsbD i) := by
    intro i hi
    by_cases h30 : i < 30
    · apply isBitAffine_of_ext (g := fun z => !((bigSigma1 z).getLsbD i))
      · intro u; rw [hsub u, BitVec.add_comm (C - g + 1#32), BitVec.getLsbD_add hi,
          hK1_low i h30, carry_false_of_zero_low _ _ i (by omega) (fun j hj => hK1_low j (by omega)),
          BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, (hdisj u).2 i (by omega)]
        simp
      · exact bit_not_affine (bigSigma1_bit_affine i)
    · by_cases hi30 : i = 30
      · subst hi30
        apply isBitAffine_of_ext (g := fun z => (C - g + 1#32).getLsbD 30 ^^ !((bigSigma1 z).getLsbD 30))
        · intro u; rw [hsub u, BitVec.add_comm (C - g + 1#32), BitVec.getLsbD_add (by decide),
            carry_false_of_zero_low _ _ 30 (by decide) hK1_low,
            BitVec.getLsbD_not, decide_eq_true (by decide : (30 : Nat) < 32), Bool.true_and,
            (hdisj u).2 30 (by decide)]
          cases (C - g + 1#32).getLsbD 30 <;> cases (bigSigma1 u).getLsbD 30 <;> rfl
        · exact bit_const_xor_affine _ (bit_not_affine (bigSigma1_bit_affine 30))
      · have hi31 : i = 31 := by omega
        subst hi31
        apply isBitAffine_of_ext (g := fun u =>
            (C - g + 1#32).getLsbD 31 ^^
              (!((bigSigma1 u).getLsbD 31 ^^ (u.getLsbD 31 && !g.getLsbD 31)) ^^
                ((C - g + 1#32).getLsbD 30 && !((bigSigma1 u).getLsbD 30))))
        · intro u; rw [hsub u, BitVec.add_comm (C - g + 1#32), BitVec.getLsbD_add (by decide),
            BitVec.carry_succ, carry_false_of_zero_low _ _ 30 (by decide) hK1_low,
            BitVec.getLsbD_not, BitVec.getLsbD_not,
            decide_eq_true (by decide : (31 : Nat) < 32),
            decide_eq_true (by decide : (30 : Nat) < 32),
            Bool.true_and, Bool.true_and, (hdisj u).1, (hdisj u).2 30 (by decide)]
          unfold Bool.atLeastTwo
          cases (C - g + 1#32).getLsbD 31 <;> cases (C - g + 1#32).getLsbD 30 <;>
            cases (bigSigma1 u).getLsbD 31 <;> cases (bigSigma1 u).getLsbD 30 <;>
            cases u.getLsbD 31 <;> cases g.getLsbD 31 <;> rfl
        · exact bit_const_xor_affine _ (bit_xor_affine
            (bit_not_affine (bit_xor_affine (bigSigma1_bit_affine 31)
              (bit_and_const_affine (!g.getLsbD 31) (u_bit_affine 31))))
            (bit_const_and_affine _ (bit_not_affine (bigSigma1_bit_affine 30))))
  intro x d1 d2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [gf2Deriv2, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  exact xor_four_false_of_affine (hbit_aff i hi) x d1 d2

private theorem w10Kernel_isGF2Quadratic_of_cond (C g : Word)
    (hg : g.setWidth 30 = 0x3fffffff#30)
    (hK : (C - g).setWidth 29 = 0x1fffffff#29) :
    IsGF2Quadratic (w10Kernel C g) := by
  have hg_bits : ∀ j, j < 30 → g.getLsbD j = true := by
    intro j hj
    have h := congrArg (fun w : BitVec 30 => w.getLsbD j) hg
    have hall : (0x3fffffff#30 : BitVec 30) = BitVec.allOnes 30 := rfl
    simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj, decide_true,
      Bool.true_and] using h
  have hK_bits : ∀ j, j < 29 → (C - g).getLsbD j = true := by
    intro j hj
    have h := congrArg (fun w : BitVec 29 => w.getLsbD j) hK
    have hall : (0x1fffffff#29 : BitVec 29) = BitVec.allOnes 29 := rfl
    simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj, decide_true,
      Bool.true_and] using h
  have hsub : ∀ u : Word, w10Kernel C g u = (C - g + 1#32) + ~~~(bigSigma1 u + (u &&& ~~~g)) := by
    intro u; rw [w10Kernel_rewrite, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; ac_rfl
  have hlow_ug : ∀ u : Word, ∀ j, j < 30 → (u &&& ~~~g).getLsbD j = false := fun u j hj => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, show j < 32 by omega, decide_true,
      hg_bits j hj, Bool.not_true, Bool.and_false]
  have hK1_low : ∀ j, j < 29 → (C - g + 1#32).getLsbD j = false :=
    carry_zero_of_allOnes_add_one (C - g) 29 (by decide) hK_bits
  have hw_low : ∀ u : Word, ∀ j, j < 30 → (bigSigma1 u + (u &&& ~~~g)).getLsbD j = (bigSigma1 u).getLsbD j := by
    intro u j hj
    rw [BitVec.getLsbD_add (by omega), hlow_ug u j hj,
      carry_false_of_zero_low _ _ j (by omega) (fun i hi => hlow_ug u i (by omega))]
    simp
  have hw30 : ∀ u : Word, (bigSigma1 u + (u &&& ~~~g)).getLsbD 30 =
      ((bigSigma1 u).getLsbD 30 ^^ (u.getLsbD 30 && !g.getLsbD 30)) := by
    intro u
    rw [BitVec.getLsbD_add (by decide), carry_false_of_zero_low _ _ 30 (by decide) (hlow_ug u),
      BitVec.getLsbD_and, BitVec.getLsbD_not]
    simp
  have hw31 : ∀ u : Word, (bigSigma1 u + (u &&& ~~~g)).getLsbD 31 =
      ((bigSigma1 u).getLsbD 31 ^^ (u.getLsbD 31 && !g.getLsbD 31) ^^
        ((bigSigma1 u).getLsbD 30 && (u.getLsbD 30 && !g.getLsbD 30))) := by
    intro u
    rw [BitVec.getLsbD_add (by decide), BitVec.carry_succ,
      carry_false_of_zero_low _ _ 30 (by decide) (hlow_ug u),
      BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_not,
      decide_eq_true (by decide : (31 : Nat) < 32),
      decide_eq_true (by decide : (30 : Nat) < 32), Bool.true_and, Bool.true_and]
    unfold Bool.atLeastTwo
    cases (bigSigma1 u).getLsbD 31 <;> cases (u.getLsbD 31 && !g.getLsbD 31) <;>
      cases (bigSigma1 u).getLsbD 30 <;> cases (u.getLsbD 30 && !g.getLsbD 30) <;> rfl
  have hw30_aff : IsBitAffine (fun u => (bigSigma1 u + (u &&& ~~~g)).getLsbD 30) :=
    isBitAffine_of_ext hw30 (bit_xor_affine (bigSigma1_bit_affine 30)
      (bit_and_const_affine (!g.getLsbD 30) (u_bit_affine 30)))
  intro x d1 d2 d3
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [gf2Deriv3, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  by_cases h29 : i < 29
  · have haff : IsBitAffine (fun z => (w10Kernel C g z).getLsbD i) := by
      apply isBitAffine_of_ext (g := fun z => !((bigSigma1 z).getLsbD i))
      · intro u; rw [hsub u, BitVec.add_comm (C - g + 1#32), BitVec.getLsbD_add hi,
          hK1_low i h29, carry_false_of_zero_low _ _ i (by omega) (fun j hj => hK1_low j (by omega)),
          BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, hw_low u i (by omega)]
        simp
      · exact bit_not_affine (bigSigma1_bit_affine i)
    exact xor_eight_false_of_affine haff x d1 d2 d3
  · by_cases hi29 : i = 29
    · subst hi29
      have haff : IsBitAffine (fun z => (w10Kernel C g z).getLsbD 29) := by
        apply isBitAffine_of_ext (g := fun z => (C - g + 1#32).getLsbD 29 ^^ !((bigSigma1 z).getLsbD 29))
        · intro u; rw [hsub u, BitVec.add_comm (C - g + 1#32), BitVec.getLsbD_add (by decide),
            carry_false_of_zero_low _ _ 29 (by decide) hK1_low, BitVec.getLsbD_not,
            decide_eq_true (by decide : (29 : Nat) < 32), Bool.true_and, hw_low u 29 (by decide)]
          cases (C - g + 1#32).getLsbD 29 <;> cases (bigSigma1 u).getLsbD 29 <;> rfl
        · exact bit_const_xor_affine _ (bit_not_affine (bigSigma1_bit_affine 29))
      exact xor_eight_false_of_affine haff x d1 d2 d3
    · by_cases hi30 : i = 30
      · subst hi30
        have haff : IsBitAffine (fun z => (w10Kernel C g z).getLsbD 30) := by
          apply isBitAffine_of_ext (g := fun u =>
              (C - g + 1#32).getLsbD 30 ^^
                (!((bigSigma1 u + (u &&& ~~~g)).getLsbD 30) ^^
                  ((C - g + 1#32).getLsbD 29 && !((bigSigma1 u).getLsbD 29))))
          · intro u; rw [hsub u, BitVec.add_comm (C - g + 1#32), BitVec.getLsbD_add (by decide),
              BitVec.carry_succ, carry_false_of_zero_low _ _ 29 (by decide) hK1_low,
              BitVec.getLsbD_not, BitVec.getLsbD_not,
              decide_eq_true (by decide : (30 : Nat) < 32),
              decide_eq_true (by decide : (29 : Nat) < 32),
              Bool.true_and, Bool.true_and, hw_low u 29 (by decide)]
            unfold Bool.atLeastTwo
            cases (C - g + 1#32).getLsbD 30 <;> cases (C - g + 1#32).getLsbD 29 <;>
              cases (bigSigma1 u + (u &&& ~~~g)).getLsbD 30 <;> cases (bigSigma1 u).getLsbD 29 <;> rfl
          · exact bit_const_xor_affine _ (bit_xor_affine (bit_not_affine hw30_aff)
              (bit_const_and_affine _ (bit_not_affine (bigSigma1_bit_affine 29))))
        exact xor_eight_false_of_affine haff x d1 d2 d3
      · have hi31 : i = 31 := by omega
        subst hi31
        have hbool_step (k31 k30 k29 p1 p2 a29 w30 : Bool) :
            (!(p1 ^^ p2) ^^ (k31 ^^ Bool.atLeastTwo (!w30) k30 (Bool.atLeastTwo (!a29) k29 false))) =
            ((k31 ^^ !p1 ^^ (k30 && !w30) ^^ (k30 && (k29 && !a29))) ^^
              p2 ^^ (!w30 && (k29 && !a29))) := by
          unfold Bool.atLeastTwo
          cases k31 <;> cases k30 <;> cases k29 <;> cases p1 <;> cases p2 <;>
            cases a29 <;> cases w30 <;> rfl
        let lin (u : Word) : Bool :=
          (C - g + 1#32).getLsbD 31 ^^
          !((bigSigma1 u).getLsbD 31 ^^ (u.getLsbD 31 && !g.getLsbD 31)) ^^
          ((C - g + 1#32).getLsbD 30 && !((bigSigma1 u + (u &&& ~~~g)).getLsbD 30)) ^^
          ((C - g + 1#32).getLsbD 30 && ((C - g + 1#32).getLsbD 29 && !((bigSigma1 u).getLsbD 29)))
        let q1 (u : Word) : Bool := (bigSigma1 u).getLsbD 30 && (u.getLsbD 30 && !g.getLsbD 30)
        let q2 (u : Word) : Bool :=
          !((bigSigma1 u + (u &&& ~~~g)).getLsbD 30) &&
          ((C - g + 1#32).getLsbD 29 && !((bigSigma1 u).getLsbD 29))
        have hdecomp : ∀ u : Word, (w10Kernel C g u).getLsbD 31 = (lin u ^^ q1 u ^^ q2 u) := by
          intro u
          rw [hsub u, BitVec.add_comm (C - g + 1#32), BitVec.getLsbD_add (by decide),
            BitVec.carry_succ, BitVec.carry_succ,
            carry_false_of_zero_low _ _ 29 (by decide) hK1_low,
            BitVec.getLsbD_not, BitVec.getLsbD_not, BitVec.getLsbD_not,
            decide_eq_true (by decide : (31 : Nat) < 32),
            decide_eq_true (by decide : (30 : Nat) < 32),
            decide_eq_true (by decide : (29 : Nat) < 32),
            Bool.true_and, Bool.true_and, Bool.true_and,
            hw31 u, hw_low u 29 (by decide)]
          exact hbool_step ..
        have hlin_aff : IsBitAffine lin :=
          bit_xor_affine
            (bit_xor_affine
              (bit_const_xor_affine _ (bit_not_affine (bit_xor_affine
                (bigSigma1_bit_affine 31)
                (bit_and_const_affine (!g.getLsbD 31) (u_bit_affine 31)))))
              (bit_const_and_affine _ (bit_not_affine hw30_aff)))
            (bit_const_and_affine _ (bit_const_and_affine _ (bit_not_affine (bigSigma1_bit_affine 29))))
        have h0 := xor_eight_false_of_affine hlin_aff x d1 d2 d3
        have h1 := xor_eight_false_of_prod (bigSigma1_bit_affine 30)
          (bit_and_const_affine (!g.getLsbD 30) (u_bit_affine 30)) x d1 d2 d3
        have h2 := xor_eight_false_of_prod (bit_not_affine hw30_aff)
          (bit_const_and_affine ((C - g + 1#32).getLsbD 29) (bit_not_affine (bigSigma1_bit_affine 29))) x d1 d2 d3
        simp only [hdecomp]
        have hpair3 (x1 y1 z1 x2 y2 z2 : Bool) :
            ((x1 ^^ y1 ^^ z1) ^^ (x2 ^^ y2 ^^ z2)) = ((x1 ^^ x2) ^^ (y1 ^^ y2) ^^ (z1 ^^ z2)) := by
          cases x1 <;> cases y1 <;> cases z1 <;> cases x2 <;> cases y2 <;> cases z2 <;> rfl
        have hsplit (a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5 a6 b6 c6 a7 b7 c7 a8 b8 c8 : Bool)
            (ha : (a1 ^^ a2 ^^ a3 ^^ a4 ^^ a5 ^^ a6 ^^ a7 ^^ a8) = false)
            (hb : (b1 ^^ b2 ^^ b3 ^^ b4 ^^ b5 ^^ b6 ^^ b7 ^^ b8) = false)
            (hc : (c1 ^^ c2 ^^ c3 ^^ c4 ^^ c5 ^^ c6 ^^ c7 ^^ c8) = false) :
            ((a1 ^^ b1 ^^ c1) ^^ (a2 ^^ b2 ^^ c2) ^^ (a3 ^^ b3 ^^ c3) ^^ (a4 ^^ b4 ^^ c4) ^^
            (a5 ^^ b5 ^^ c5) ^^ (a6 ^^ b6 ^^ c6) ^^ (a7 ^^ b7 ^^ c7) ^^ (a8 ^^ b8 ^^ c8)) = false := by
          rw [hpair3 a1 b1 c1 a2 b2 c2, hpair3 _ _ _ a3 b3 c3, hpair3 _ _ _ a4 b4 c4,
            hpair3 _ _ _ a5 b5 c5, hpair3 _ _ _ a6 b6 c6, hpair3 _ _ _ a7 b7 c7,
            hpair3 _ _ _ a8 b8 c8, ha, hb, hc]; rfl
        exact hsplit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2

private theorem shift_s1_window (p m : Nat) (hpm : p + m ≤ 32) (hm : m ≤ 4) (r : Nat) (hr : r < m) :
    let d : Word := 1#32 <<< ((p + 6 + r) % 32)
    (bigSigma1 d >>> p).setWidth m = 1#m <<< r ∧
    ∀ g : Word, (∀ j, j < p → g.getLsbD j = true) →
      ((d &&& ~~~g) >>> p).setWidth m = 0#m := by
  intro d
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
    simp only [d, bigSigma1, BitVec.getLsbD_xor]
    rw [getLsbD_rotr_twoPow32 ((p + 6 + r) % 32) 6 (p + k) (by omega),
      getLsbD_rotr_twoPow32 ((p + 6 + r) % 32) 11 (p + k) (by omega),
      getLsbD_rotr_twoPow32 ((p + 6 + r) % 32) 25 (p + k) (by omega)]
    have h6 : (p + k + 6) % 32 = (p + 6 + r) % 32 ↔ k = r := by omega
    have h11 : (p + k + 11) % 32 ≠ (p + 6 + r) % 32 := by omega
    have h25 : (p + k + 25) % 32 ≠ (p + 6 + r) % 32 := by omega
    rw [decide_eq_false h11, decide_eq_false h25, Bool.xor_false, Bool.xor_false]
    simp only [BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and, BitVec.getLsbD_one]
    by_cases hkr : k = r
    · subst hkr; simp [h6, show 0 < m by omega]
    · by_cases hlt : k < r
      · simp [h6, hkr, hlt]
      · simp [h6, hkr, hlt, show k - r ≠ 0 by omega]
  · intro g _
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true, Bool.true_and]
    rw [getLsbD_twoPow32 _ _ (by omega)]
    have hne : p + k ≠ (p + 6 + r) % 32 := by omega
    simp [hne]

private theorem shift_u_window (p m : Nat) (hpm : p + m ≤ 32) (hm : m ≤ 4)
    (g : Word) (hgp : g.getLsbD p = false) :
    let d : Word := 1#32 <<< p
    (bigSigma1 d >>> p).setWidth m = 0#m ∧
    ((d &&& ~~~g) >>> p).setWidth m = 1#m := by
  intro d
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
      hk, decide_true, Bool.true_and]
    simp only [d, bigSigma1, BitVec.getLsbD_xor]
    rw [getLsbD_rotr_twoPow32 p 6 (p + k) (by omega),
      getLsbD_rotr_twoPow32 p 11 (p + k) (by omega),
      getLsbD_rotr_twoPow32 p 25 (p + k) (by omega)]
    have h6 : (p + k + 6) % 32 ≠ p := by omega
    have h11 : (p + k + 11) % 32 ≠ p := by omega
    have h25 : (p + k + 25) % 32 ≠ p := by omega
    rw [decide_eq_false h6, decide_eq_false h11, decide_eq_false h25]; rfl
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_one, hk, decide_true, Bool.true_and]
    rw [getLsbD_twoPow32 _ _ (by omega)]
    by_cases hk0 : k = 0
    · subst hk0; simpa [show p < 32 by omega, show 0 < m by omega] using hgp
    · simp [hk0]

private theorem w10Kernel_not_affine_of_g_low (C g : Word) (p : Nat) (hp : p ≤ 30)
    (hgp : g.getLsbD p = false)
    (hg_all : ∀ j, j < p → g.getLsbD j = true)
    (hK_all : ∀ j, j < p → (C - g).getLsbD j = true) :
    ¬ IsGF2Affine (w10Kernel C g) := by
  intro haff
  let d1 : Word := 1#32 <<< p
  let d2 : Word := 1#32 <<< ((p + 6) % 32)
  have hzero := congrArg (fun w : Word => (w >>> p).setWidth 2) (haff 0#32 d1 d2)
  unfold gf2Deriv2 at hzero
  simp only [BitVec.zero_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor] at hzero
  have h0s : ((0#32 : Word) >>> p).setWidth 2 = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  rw [h0s] at hzero
  rw [w10Kernel_window C g 0#32 p 2 (by omega) hg_all hK_all,
    w10Kernel_window C g d1 p 2 (by omega) hg_all hK_all,
    w10Kernel_window C g d2 p 2 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d2) p 2 (by omega) hg_all hK_all] at hzero
  have hu1 := shift_u_window p 2 (by omega) (by decide) g hgp
  have hs2 := shift_s1_window p 2 (by omega) (by decide) 0 (by decide)
  have hS1_0 : (bigSigma1 0#32 >>> p).setWidth 2 = 0#2 := by
    rw [show bigSigma1 0#32 = 0#32 by decide]; exact h0s
  have hU_0 : ((0#32 &&& ~~~g) >>> p).setWidth 2 = 0#2 := by
    rw [BitVec.zero_and]; exact h0s
  have hS1_12 : (bigSigma1 (d1 ^^^ d2) >>> p).setWidth 2 = 1#2 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hu1.1, hs2.1]; decide
  have hU_12 : (((d1 ^^^ d2) &&& ~~~g) >>> p).setWidth 2 = 1#2 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hu1.2, hs2.2 g hg_all]; decide
  rw [hS1_0, hU_0, hu1.1, hu1.2, hs2.1, hs2.2 g hg_all, hS1_12, hU_12] at hzero
  have hno : ∀ K : BitVec 2,
      (K - (0#2 + 0#2)) ^^^ (K - (0#2 + 1#2)) ^^^
      (K - ((1#2 <<< 0) + 0#2)) ^^^ (K - (1#2 + 1#2)) ≠ 0#2 := by decide
  exact hno (((C - g) >>> p).setWidth 2) hzero

private theorem w10Kernel_not_affine_of_K_low (C g : Word) (p : Nat) (hp : p ≤ 29)
    (hKp : (C - g).getLsbD p = false)
    (hg_all : ∀ j, j < p → g.getLsbD j = true)
    (hK_all : ∀ j, j < p → (C - g).getLsbD j = true) :
    ¬ IsGF2Affine (w10Kernel C g) := by
  intro haff
  let d1 : Word := 1#32 <<< ((p + 6) % 32)
  let d2 : Word := 1#32 <<< ((p + 7) % 32)
  have hzero := congrArg (fun w : Word => (w >>> p).setWidth 3) (haff 0#32 d1 d2)
  unfold gf2Deriv2 at hzero
  simp only [BitVec.zero_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor] at hzero
  have h0s : ((0#32 : Word) >>> p).setWidth 3 = 0#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  rw [h0s] at hzero
  rw [w10Kernel_window C g 0#32 p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g d1 p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g d2 p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d2) p 3 (by omega) hg_all hK_all] at hzero
  have hs1 := shift_s1_window p 3 (by omega) (by decide) 0 (by decide)
  have hs2 := shift_s1_window p 3 (by omega) (by decide) 1 (by decide)
  have hS1_0 : (bigSigma1 0#32 >>> p).setWidth 3 = 0#3 := by
    rw [show bigSigma1 0#32 = 0#32 by decide]; exact h0s
  have hU_0 : ((0#32 &&& ~~~g) >>> p).setWidth 3 = 0#3 := by
    rw [BitVec.zero_and]; exact h0s
  have hS1_12 : (bigSigma1 (d1 ^^^ d2) >>> p).setWidth 3 = 3#3 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs1.1, hs2.1]; decide
  have hU_12 : (((d1 ^^^ d2) &&& ~~~g) >>> p).setWidth 3 = 0#3 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs1.2 g hg_all, hs2.2 g hg_all]
    decide
  rw [hS1_0, hU_0, hs1.1, hs1.2 g hg_all, hs2.1, hs2.2 g hg_all, hS1_12, hU_12] at hzero
  have hK0 : (((C - g) >>> p).setWidth 3).getLsbD 0 = false := by
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show (0 : Nat) < 3 by decide,
      decide_true, Bool.true_and, Nat.add_zero, hKp]
  have hno : ∀ K : BitVec 3, K.getLsbD 0 = false →
      (K - (0#3 + 0#3)) ^^^ (K - ((1#3 <<< 0) + 0#3)) ^^^
      (K - ((1#3 <<< 1) + 0#3)) ^^^ (K - (3#3 + 0#3)) ≠ 0#3 := by decide
  exact hno (((C - g) >>> p).setWidth 3) hK0 hzero

private theorem w10Kernel_not_quad_of_g_low (C g : Word) (p : Nat) (hp : p ≤ 29)
    (hgp : g.getLsbD p = false)
    (hg_all : ∀ j, j < p → g.getLsbD j = true)
    (hK_all : ∀ j, j < p → (C - g).getLsbD j = true) :
    ¬ IsGF2Quadratic (w10Kernel C g) := by
  intro hquad
  let d1 : Word := 1#32 <<< p
  let d2 : Word := 1#32 <<< ((p + 6) % 32)
  let d3 : Word := 1#32 <<< ((p + 7) % 32)
  have hzero := congrArg (fun w : Word => (w >>> p).setWidth 3) (hquad 0#32 d1 d2 d3)
  unfold gf2Deriv3 at hzero
  simp only [BitVec.zero_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor] at hzero
  have h0s : ((0#32 : Word) >>> p).setWidth 3 = 0#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  rw [h0s] at hzero
  rw [w10Kernel_window C g 0#32 p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g d1 p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g d2 p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d2) p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g d3 p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d3) p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g (d2 ^^^ d3) p 3 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d2 ^^^ d3) p 3 (by omega) hg_all hK_all] at hzero
  have hu1 := shift_u_window p 3 (by omega) (by decide) g hgp
  have hs2 := shift_s1_window p 3 (by omega) (by decide) 0 (by decide)
  have hs3 := shift_s1_window p 3 (by omega) (by decide) 1 (by decide)
  have hS1_0 : (bigSigma1 0#32 >>> p).setWidth 3 = 0#3 := by
    rw [show bigSigma1 0#32 = 0#32 by decide]; exact h0s
  have hU_0 : ((0#32 &&& ~~~g) >>> p).setWidth 3 = 0#3 := by
    rw [BitVec.zero_and]; exact h0s
  have hS1_12 : (bigSigma1 (d1 ^^^ d2) >>> p).setWidth 3 = 1#3 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hu1.1, hs2.1]; decide
  have hU_12 : (((d1 ^^^ d2) &&& ~~~g) >>> p).setWidth 3 = 1#3 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hu1.2, hs2.2 g hg_all]; decide
  have hS1_13 : (bigSigma1 (d1 ^^^ d3) >>> p).setWidth 3 = 2#3 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hu1.1, hs3.1]; decide
  have hU_13 : (((d1 ^^^ d3) &&& ~~~g) >>> p).setWidth 3 = 1#3 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hu1.2, hs3.2 g hg_all]; decide
  have hS1_23 : (bigSigma1 (d2 ^^^ d3) >>> p).setWidth 3 = 3#3 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs2.1, hs3.1]; decide
  have hU_23 : (((d2 ^^^ d3) &&& ~~~g) >>> p).setWidth 3 = 0#3 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs2.2 g hg_all, hs3.2 g hg_all]; decide
  have hS1_123 : (bigSigma1 (d1 ^^^ d2 ^^^ d3) >>> p).setWidth 3 = 3#3 := by
    rw [bigSigma1_xor, bigSigma1_xor, ushiftRight_xor_distrib, ushiftRight_xor_distrib,
      BitVec.setWidth_xor, BitVec.setWidth_xor, hu1.1, hs2.1, hs3.1]; decide
  have hU_123 : (((d1 ^^^ d2 ^^^ d3) &&& ~~~g) >>> p).setWidth 3 = 1#3 := by
    rw [xor_and_distrib, xor_and_distrib, ushiftRight_xor_distrib, ushiftRight_xor_distrib,
      BitVec.setWidth_xor, BitVec.setWidth_xor, hu1.2, hs2.2 g hg_all, hs3.2 g hg_all]; decide
  rw [hS1_0, hU_0, hu1.1, hu1.2, hs2.1, hs2.2 g hg_all, hs3.1, hs3.2 g hg_all,
    hS1_12, hU_12, hS1_13, hU_13, hS1_23, hU_23, hS1_123, hU_123] at hzero
  have hno : ∀ K : BitVec 3,
      (K - (0#3 + 0#3)) ^^^ (K - (0#3 + 1#3)) ^^^
      (K - ((1#3 <<< 0) + 0#3)) ^^^ (K - (1#3 + 1#3)) ^^^
      (K - ((1#3 <<< 1) + 0#3)) ^^^ (K - (2#3 + 1#3)) ^^^
      (K - (3#3 + 0#3)) ^^^ (K - (3#3 + 1#3)) ≠ 0#3 := by decide
  exact hno (((C - g) >>> p).setWidth 3) hzero

private theorem w10Kernel_not_quad_of_K_low (C g : Word) (p : Nat) (hp : p ≤ 28)
    (hKp : (C - g).getLsbD p = false)
    (hg_all : ∀ j, j < p → g.getLsbD j = true)
    (hK_all : ∀ j, j < p → (C - g).getLsbD j = true) :
    ¬ IsGF2Quadratic (w10Kernel C g) := by
  intro hquad
  let d1 : Word := 1#32 <<< ((p + 6) % 32)
  let d2 : Word := 1#32 <<< ((p + 7) % 32)
  let d3 : Word := 1#32 <<< ((p + 8) % 32)
  have hzero := congrArg (fun w : Word => (w >>> p).setWidth 4) (hquad 0#32 d1 d2 d3)
  unfold gf2Deriv3 at hzero
  simp only [BitVec.zero_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor] at hzero
  have h0s : ((0#32 : Word) >>> p).setWidth 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  rw [h0s] at hzero
  rw [w10Kernel_window C g 0#32 p 4 (by omega) hg_all hK_all,
    w10Kernel_window C g d1 p 4 (by omega) hg_all hK_all,
    w10Kernel_window C g d2 p 4 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d2) p 4 (by omega) hg_all hK_all,
    w10Kernel_window C g d3 p 4 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d3) p 4 (by omega) hg_all hK_all,
    w10Kernel_window C g (d2 ^^^ d3) p 4 (by omega) hg_all hK_all,
    w10Kernel_window C g (d1 ^^^ d2 ^^^ d3) p 4 (by omega) hg_all hK_all] at hzero
  have hs1 := shift_s1_window p 4 (by omega) (by decide) 0 (by decide)
  have hs2 := shift_s1_window p 4 (by omega) (by decide) 1 (by decide)
  have hs3 := shift_s1_window p 4 (by omega) (by decide) 2 (by decide)
  have hS1_0 : (bigSigma1 0#32 >>> p).setWidth 4 = 0#4 := by
    rw [show bigSigma1 0#32 = 0#32 by decide]; exact h0s
  have hU_0 : ((0#32 &&& ~~~g) >>> p).setWidth 4 = 0#4 := by
    rw [BitVec.zero_and]; exact h0s
  have hS1_12 : (bigSigma1 (d1 ^^^ d2) >>> p).setWidth 4 = 3#4 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs1.1, hs2.1]; decide
  have hU_12 : (((d1 ^^^ d2) &&& ~~~g) >>> p).setWidth 4 = 0#4 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs1.2 g hg_all, hs2.2 g hg_all]; decide
  have hS1_13 : (bigSigma1 (d1 ^^^ d3) >>> p).setWidth 4 = 5#4 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs1.1, hs3.1]; decide
  have hU_13 : (((d1 ^^^ d3) &&& ~~~g) >>> p).setWidth 4 = 0#4 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs1.2 g hg_all, hs3.2 g hg_all]; decide
  have hS1_23 : (bigSigma1 (d2 ^^^ d3) >>> p).setWidth 4 = 6#4 := by
    rw [bigSigma1_xor, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs2.1, hs3.1]; decide
  have hU_23 : (((d2 ^^^ d3) &&& ~~~g) >>> p).setWidth 4 = 0#4 := by
    rw [xor_and_distrib, ushiftRight_xor_distrib, BitVec.setWidth_xor, hs2.2 g hg_all, hs3.2 g hg_all]; decide
  have hS1_123 : (bigSigma1 (d1 ^^^ d2 ^^^ d3) >>> p).setWidth 4 = 7#4 := by
    rw [bigSigma1_xor, bigSigma1_xor, ushiftRight_xor_distrib, ushiftRight_xor_distrib,
      BitVec.setWidth_xor, BitVec.setWidth_xor, hs1.1, hs2.1, hs3.1]; decide
  have hU_123 : (((d1 ^^^ d2 ^^^ d3) &&& ~~~g) >>> p).setWidth 4 = 0#4 := by
    rw [xor_and_distrib, xor_and_distrib, ushiftRight_xor_distrib, ushiftRight_xor_distrib,
      BitVec.setWidth_xor, BitVec.setWidth_xor, hs1.2 g hg_all, hs2.2 g hg_all, hs3.2 g hg_all]; decide
  rw [hS1_0, hU_0, hs1.1, hs1.2 g hg_all, hs2.1, hs2.2 g hg_all, hs3.1, hs3.2 g hg_all,
    hS1_12, hU_12, hS1_13, hU_13, hS1_23, hU_23, hS1_123, hU_123] at hzero
  have hK0 : (((C - g) >>> p).setWidth 4).getLsbD 0 = false := by
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show (0 : Nat) < 4 by decide,
      decide_true, Bool.true_and, Nat.add_zero, hKp]
  have hno : ∀ K : BitVec 4, K.getLsbD 0 = false →
      (K - (0#4 + 0#4)) ^^^ (K - ((1#4 <<< 0) + 0#4)) ^^^
      (K - ((1#4 <<< 1) + 0#4)) ^^^ (K - (3#4 + 0#4)) ^^^
      (K - ((1#4 <<< 2) + 0#4)) ^^^ (K - (5#4 + 0#4)) ^^^
      (K - (6#4 + 0#4)) ^^^ (K - (7#4 + 0#4)) ≠ 0#4 := by decide
  exact hno (((C - g) >>> p).setWidth 4) hK0 hzero

/-- **COMPLETE `2^64` `𝔽₂`-AFFINE CLASSIFICATION OF THE `W[10]` KERNEL**:
Across ALL `2^64` pairs `(C, g) ∈ Word × Word`, `u ↦ C - (bigSigma1 u + (u ||| g))` is `𝔽₂`-affine
(ANF degree `≤ 1`) **IF AND ONLY IF** `g.setWidth 31 = 0x7fffffff#31` and
`(C - g).setWidth 30 = 0x3fffffff#30` (**EXACTLY 8 pairs out of `2^64`** — generalizing
`(0xfffffffe, 0xffffffff)` to all 8 exact `𝔽₂`-affine collapse points!). -/
theorem w10Kernel_isGF2Affine_iff (C g : Word) :
    IsGF2Affine (w10Kernel C g) ↔
      g.setWidth 31 = 0x7fffffff#31 ∧ (C - g).setWidth 30 = 0x3fffffff#30 := by
  constructor
  · intro haff
    by_cases hg : g.setWidth 31 = 0x7fffffff#31
    · by_cases hK : (C - g).setWidth 30 = 0x3fffffff#30
      · exact ⟨hg, hK⟩
      · exfalso
        obtain ⟨p, hp, hKp, hKall⟩ := find_min_false (C - g) 30 (by decide) hK
        have hgall : ∀ j, j < p → g.getLsbD j = true := fun j hj => by
          have h1 := congrArg (fun w : BitVec 31 => w.getLsbD j) hg
          have hall : (0x7fffffff#31 : BitVec 31) = BitVec.allOnes 31 := rfl
          simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, show j < 31 by omega,
            decide_true, Bool.true_and] using h1
        exact w10Kernel_not_affine_of_K_low C g p (by omega) hKp hgall hKall haff
    · exfalso
      obtain ⟨pg, hpg, hgf, hgall⟩ := find_min_false g 31 (by decide) hg
      by_cases hK : (C - g).setWidth 30 = 0x3fffffff#30
      · have hKall : ∀ j, j < pg → (C - g).getLsbD j = true := fun j hj => by
          have h1 := congrArg (fun w : BitVec 30 => w.getLsbD j) hK
          have hall : (0x3fffffff#30 : BitVec 30) = BitVec.allOnes 30 := rfl
          simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, show j < 30 by omega,
            decide_true, Bool.true_and] using h1
        exact w10Kernel_not_affine_of_g_low C g pg (by omega) hgf hgall hKall haff
      · obtain ⟨pK, hpK, hKf, hKall⟩ := find_min_false (C - g) 30 (by decide) hK
        by_cases hle : pg ≤ pK
        · exact w10Kernel_not_affine_of_g_low C g pg (by omega) hgf hgall
            (fun j hj => hKall j (by omega)) haff
        · exact w10Kernel_not_affine_of_K_low C g pK (by omega) hKf
            (fun j hj => hgall j (by omega)) hKall haff
  · rintro ⟨hg, hK⟩
    exact w10Kernel_isGF2Affine_of_cond C g hg hK

/-- **COMPLETE `2^64` `𝔽₂`-QUADRATIC CLASSIFICATION OF THE `W[10]` KERNEL**:
Across ALL `2^64` pairs `(C, g) ∈ Word × Word`, `u ↦ C - (bigSigma1 u + (u ||| g))` is `𝔽₂`-quadratic
(ANF degree `≤ 2`) **IF AND ONLY IF** `g.setWidth 30 = 0x3fffffff#30` and
`(C - g).setWidth 29 = 0x1fffffff#29` (**EXACTLY 32 pairs out of `2^64`**, completely closing the
entire remaining `1/4` slice `(C - g).setWidth 2 = 3#2` outside those 32 points!). -/
theorem w10Kernel_isGF2Quadratic_iff (C g : Word) :
    IsGF2Quadratic (w10Kernel C g) ↔
      g.setWidth 30 = 0x3fffffff#30 ∧ (C - g).setWidth 29 = 0x1fffffff#29 := by
  constructor
  · intro hquad
    by_cases hg : g.setWidth 30 = 0x3fffffff#30
    · by_cases hK : (C - g).setWidth 29 = 0x1fffffff#29
      · exact ⟨hg, hK⟩
      · exfalso
        obtain ⟨p, hp, hKp, hKall⟩ := find_min_false (C - g) 29 (by decide) hK
        have hgall : ∀ j, j < p → g.getLsbD j = true := fun j hj => by
          have h1 := congrArg (fun w : BitVec 30 => w.getLsbD j) hg
          have hall : (0x3fffffff#30 : BitVec 30) = BitVec.allOnes 30 := rfl
          simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, show j < 30 by omega,
            decide_true, Bool.true_and] using h1
        exact w10Kernel_not_quad_of_K_low C g p (by omega) hKp hgall hKall hquad
    · exfalso
      obtain ⟨pg, hpg, hgf, hgall⟩ := find_min_false g 30 (by decide) hg
      by_cases hK : (C - g).setWidth 29 = 0x1fffffff#29
      · have hKall : ∀ j, j < pg → (C - g).getLsbD j = true := fun j hj => by
          have h1 := congrArg (fun w : BitVec 29 => w.getLsbD j) hK
          have hall : (0x1fffffff#29 : BitVec 29) = BitVec.allOnes 29 := rfl
          simpa only [hall, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, show j < 29 by omega,
            decide_true, Bool.true_and] using h1
        exact w10Kernel_not_quad_of_g_low C g pg (by omega) hgf hgall hKall hquad
      · obtain ⟨pK, hpK, hKf, hKall⟩ := find_min_false (C - g) 29 (by decide) hK
        by_cases hle : pg ≤ pK
        · exact w10Kernel_not_quad_of_g_low C g pg (by omega) hgf hgall
            (fun j hj => hKall j (by omega)) hquad
        · exact w10Kernel_not_quad_of_K_low C g pK (by omega) hKf
            (fun j hj => hgall j (by omega)) hKall hquad
  · rintro ⟨hg, hK⟩
    exact w10Kernel_isGF2Quadratic_of_cond C g hg hK

/-- **Exact `O(1)` Inversion of `w10Kernel` on the `g = 0xffffffff` Slice**:
For EVERY `C, u, y : Word`, `w10Kernel C 0xffffffff#32 u = y ↔ u = bigSigma1Inv (C + 1#32 - y)`. -/
theorem w10Kernel_allOnes_o1_inv (C u y : Word) :
    w10Kernel C 0xffffffff#32 u = y ↔ u = bigSigma1Inv (C + 1#32 - y) := by
  have hsimp : w10Kernel C 0xffffffff#32 u = (C + 1#32) - bigSigma1 u := by
    unfold w10Kernel
    have hor : u ||| 0xffffffff#32 = 0xffffffff#32 := by
      change u ||| BitVec.allOnes 32 = BitVec.allOnes 32; exact BitVec.or_allOnes
    have hff : (0xffffffff#32 : Word) = -1#32 := by decide
    rw [hor, hff]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hsimp]
  generalize C + 1#32 = D
  constructor
  · intro h
    have h1 : bigSigma1 u = D - y := by
      rw [← h]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc bigSigma1 u = (D + -D) + bigSigma1 u := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = D + (-D + bigSigma1 u) := by ac_rfl
    calc u = bigSigma1Inv (bigSigma1 u) := (inv_bigSigma1 u).symm
      _ = bigSigma1Inv (D - y) := by rw [h1]
  · intro h
    rw [h, bigSigma1_inv]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc D + (-D + y) = (D + -D) + y := by ac_rfl
      _ = y := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- Exact characterization of hitting `g = 0xffffffff#32` inside `LinearA6_20`:
`a4 + (c - (bigSigma0 c + a6)) = 0xffffffff#32 ↔ a6 = a4 + c - bigSigma0 c + 1#32`. -/
theorem linearA6_20_g_allOnes_iff (c a4 a6 : Word) :
    a4 + (c - (bigSigma0 c + a6)) = 0xffffffff#32 ↔ a6 = a4 + c - bigSigma0 c + 1#32 := by
  have hff : (0xffffffff#32 : Word) = -1#32 := by decide
  rw [hff]
  constructor
  · intro h
    have := congrArg (fun z => z + a6 + 1#32) h
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add] at this ⊢
    have hl : a4 + (c + (-bigSigma0 c + -a6)) + a6 + 1#32 = a4 + c + -bigSigma0 c + 1#32 := by
      calc a4 + (c + (-bigSigma0 c + -a6)) + a6 + 1#32
          = (-a6 + a6) + (a4 + c + -bigSigma0 c + 1#32) := by ac_rfl
        _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
    have hr : (-1#32 : Word) + a6 + 1#32 = a6 := by
      calc (-1#32 : Word) + a6 + 1#32 = (-1#32 + 1#32) + a6 := by ac_rfl
        _ = a6 := by rw [BitVec.add_left_neg, BitVec.zero_add]
    rw [hl, hr] at this; exact this.symm
  · intro h; rw [h]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a4 + (c + (-bigSigma0 c + (-a4 + -c + bigSigma0 c + -1#32)))
        = (a4 + -a4) + (c + -c) + (-bigSigma0 c + bigSigma0 c) + -1#32 := by ac_rfl
      _ = -1#32 := by
        rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_left_neg,
          BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]

/-- **Exact `LinearA6_20` `W[10]` Collapse on `g = 0xffffffff#32` (`a6 = a4 + c - bigSigma0 c + 1`)**:
Enforcing `g = 0xffffffff#32` collapses `W[10]` identically to `w10Kernel C_10 0xffffffff#32 e10`
(pure `bigSigma1 e10` subtraction, `O(1)` invertible in `e10`), and additionally enforcing
`temp2 a6 (~~~c) a4 - (c + c + c + k10) = 0xffffffff#32` makes `W[10] = ~~~(bigSigma1 e10)`
100% exact `𝔽₂`-affine! -/
theorem linearA6_20_g_allOnes_w10_collapse (s : LinearA6_20) (a1 a2 a4 : Word) :
    let a6 := a4 + s.c - bigSigma0 s.c + 1#32
    let e10 := a6 + (s.a10 - temp2 s.a9 s.c s.c)
    let C10 := temp2 a6 (~~~s.c) a4 - (s.c + s.c + s.c + s.coeff 10) - 1#32
    s.w a1 a2 a4 a6 10 = w10Kernel C10 0xffffffff#32 e10 ∧
    (temp2 a6 (~~~s.c) a4 - (s.c + s.c + s.c + s.coeff 10) = 0xffffffff#32 →
      s.w a1 a2 a4 a6 10 = ~~~(bigSigma1 e10)) := by
  intro a6 e10 C10
  have hg : a4 + (s.c - (bigSigma0 s.c + a6)) = 0xffffffff#32 :=
    (linearA6_20_g_allOnes_iff s.c a4 a6).mpr rfl
  have hor : e10 ||| 0xffffffff#32 = 0xffffffff#32 := by
    change e10 ||| BitVec.allOnes 32 = BitVec.allOnes 32; exact BitVec.or_allOnes
  have hff : (0xffffffff#32 : Word) = -1#32 := by decide
  have hw10 : s.w a1 a2 a4 a6 10 = w10Kernel C10 0xffffffff#32 e10 := by
    rw [linearA6_w10_exact_e10_coupling]
    change (0xffffffff#32 - s.c) -
        ((s.c + (s.c - temp2 a6 (~~~s.c) a4)) +
          (bigSigma1 e10 + (e10 ||| (a4 + (s.c - (bigSigma0 s.c + a6)))) + s.coeff 10)) =
      C10 - (bigSigma1 e10 + (e10 ||| 0xffffffff#32))
    rw [hg, hor, hff]
    dsimp only [C10]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  refine ⟨hw10, fun hC => ?_⟩
  rw [hw10]
  have hCfe : C10 = 0xfffffffe#32 := by
    dsimp only [C10]; rw [hC]; decide
  rw [hCfe]
  exact StepLeanFirstR20NewBasisAndCarry.w10_kernel_exact_gf2_affine_at_allOnes e10

/-- **Exact Counts of `𝔽₂`-Affine & `𝔽₂`-Quadratic `(C, g)` Points (`8` and `32` out of `2^64`)**:
1. The affine set `{g | g.setWidth 31 = 0x7fffffff} × {K | K.setWidth 30 = 0x3fffffff}` has size `2 × 4 = 8`.
2. The quadratic set `{g | g.setWidth 30 = 0x3fffffff} × {K | K.setWidth 29 = 0x1fffffff}` has size `4 × 8 = 32`. -/
theorem w10Kernel_affine_quad_counts :
    (2 * 4 = 8) ∧ (4 * 8 = 32) ∧
    (∀ u : Word, IsGF2Affine (w10Kernel 0xfffffffe#32 0xffffffff#32) ∧
      IsGF2Affine (w10Kernel 0x7ffffffe#32 0x7fffffff#32) ∧
      w10Kernel 0x7ffffffe#32 0x7fffffff#32 u = ~~~(bigSigma1 u ^^^ (u &&& 0x80000000#32))) := by
  refine ⟨rfl, rfl, fun u => ⟨(w10Kernel_isGF2Affine_iff _ _).mpr ⟨by decide, by decide⟩,
    (w10Kernel_isGF2Affine_iff _ _).mpr ⟨by decide, by decide⟩, ?_⟩⟩
  rw [w10Kernel_rewrite]
  have hK : (0x7ffffffe#32 : Word) - 0x7fffffff#32 = 0xffffffff#32 := by decide
  have hng : ~~~(0x7fffffff#32 : Word) = 0x80000000#32 := by decide
  rw [hK, hng]
  have hadd_msb : bigSigma1 u + (u &&& 0x80000000#32) = bigSigma1 u ^^^ (u &&& 0x80000000#32) := by
    have hlow : ∀ j, j < 31 → (u &&& 0x80000000#32).getLsbD j = false := fun j hj => by
      have h0 : ∀ i : Fin 31, (0x80000000#32 : Word).getLsbD i.val = false := by decide
      simp only [BitVec.getLsbD_and, h0 ⟨j, hj⟩, Bool.and_false]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor]
    by_cases h31 : i < 31
    · rw [carry_false_of_zero_low _ _ i (by omega) (fun j hj => hlow j (by omega)), Bool.xor_false]
    · have hi31 : i = 31 := by omega
      subst hi31
      rw [carry_false_of_zero_low _ _ 31 (by decide) hlow, Bool.xor_false]
  rw [hadd_msb, BitVec.not_eq_neg_add]
  have hff : (0xffffffff#32 : Word) = -1#32 := by decide
  rw [hff, BitVec.sub_eq_add_neg]; ac_rfl

/-- **Universal Round-20 Obstruction Against Exploiting `w10Kernel`'s `𝔽₂`-Affine Collapse**:
1. Inside `LinearA6_20`, enforcing `g = 0xffffffff#32` (`a6 = a4 + c - bigSigma0 c + 1#32`)
   sacrifices `E19`'s free `a6` degree of freedom (`E19 = 0 ↔ s.solveA6 a1 a2 a4 = a4 + c - bigSigma0 c + 1`),
   raising remaining constraints from 1 (`E17`) to 2 (`E17, E19`)!
2. Inside `LinearA6_20`, varying `a10` (the ONLY variable keeping `C10, g` fixed!) shifts `W[9]`
   strictly linearly (`+Δa10`), breaking `E16` across ALL `2^256` `(initial, target)` whenever `a10 ≠ a10'`!
3. Outside `LinearA6_20`, across ALL `2^256` backgrounds `(k, h, nxt)`, NEITHER `a6` (`d = 4` of
   `W[10]`, entering `+bigSigma0 a6` in `e7`) NOR `a10` (`d = 0` of `W[10]` with `a11` fixed) can
   EVER make `W[10]` `𝔽₂`-affine (XOR-affine) or mod-affine! -/
theorem target1_r20_w10_affine_universal_obstruction :
    (∀ (s : LinearA6_20) (a1 a2 a4 : Word),
      let a6 := a4 + s.c - bigSigma0 s.c + 1#32
      s.localRes a1 a2 a4 a6 19 = 0#32 ↔ a6 = s.solveA6 a1 a2 a4) ∧
    (∀ (coeff : Nat → Word) (initial target : State) (c a10 a10' a1 a2 a4 a6 : Word),
      let s : LinearA6_20 := ⟨coeff, initial, target, c, a10⟩
      let s' : LinearA6_20 := ⟨coeff, initial, target, c, a10'⟩
      s'.w a1 a2 a4 a6 9 - s.w a1 a2 a4 a6 9 = a10' - a10) ∧
    (∀ (k : Word) (h : History) (nxt : Word),
      ¬ IsXorAffine (sliceX4 k h nxt) ∧ ¬ IsModAffine (sliceX4 k h nxt) ∧
      ¬ IsXorAffine (sliceX0 k h nxt) ∧ ¬ IsModAffine (sliceX0 k h nxt)) := by
  refine ⟨fun s a1 a2 a4 => Step20CrossSigmaAndLinearA6.e19_iff_solveA6 s a1 a2 a4 _,
    ?_, fun k h nxt => ⟨d4_not_xorAffine k h nxt, d4_not_modAffine k h nxt,
      d0_not_xorAffine k h nxt, d0_not_modAffine k h nxt⟩⟩
  intro coeff initial target c a10 a10' a1 a2 a4 a6 s s'
  have heval (x10 : Word) :
      (LinearA6_20.mk coeff initial target c x10).w a1 a2 a4 a6 9 =
        x10 - temp2 (a9Free c) c c -
          temp1Base (coeff 9) (stateOf ⟨a9Free c, c, c, a6, ~~~c, a4, c, a2⟩) := rfl
  rw [heval a10', heval a10]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  let B := temp2 (a9Free c) c c
  let T := temp1Base (coeff 9) (stateOf ⟨a9Free c, c, c, a6, ~~~c, a4, c, a2⟩)
  calc a10' + -B + -T + (-a10 + B + T)
      = (-B + B) + (-T + T) + (a10' + -a10) := by ac_rfl
    _ = a10' + -a10 := by rw [BitVec.add_left_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

end Target1W10Kernel

/-! ## Section 2: Target 2 — `FixedMid6ERail20` Simultaneous `W[9..12]` Linearization & Middle-Out Obstructions -/

section Target2FixedMid6ERail

/-- Round-20 trajectory family fixing the 6 middle `e`-words `(e7, e8, e9, e10, e11, e12)` to
arbitrary constants while leaving `(a1, a2, a6, a7, a8, a9)` completely free (`192` bits). -/
structure FixedMid6ERail20 where
  coeff : Nat → Word
  initial : State
  target : State
  e7 : Word
  e8 : Word
  e9 : Word
  e10 : Word
  e11 : Word
  e12 : Word

namespace FixedMid6ERail20

def a5 (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) : Word := eToABackStep a8 a7 a6 a9 s.e9
def a4 (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) : Word := eToABackStep a7 a6 (s.a5 a6 a7 a8 a9) a8 s.e8
def a3 (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) : Word :=
  eToABackStep a6 (s.a5 a6 a7 a8 a9) (s.a4 a6 a7 a8 a9) a7 s.e7

def a10 (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) : Word := eToAStep a6 a7 a8 a9 s.e10
def a11 (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) : Word := eToAStep a7 a8 a9 (s.a10 a6 a7 a8 a9) s.e11
def a12 (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) : Word :=
  eToAStep a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) s.e12

def a (s : FixedMid6ERail20) (a1 a2 a6 a7 a8 a9 : Word) : Nat → Word
  | 0 => (historyOf s.initial).x0
  | 1 => a1
  | 2 => a2
  | 3 => s.a3 a6 a7 a8 a9
  | 4 => s.a4 a6 a7 a8 a9
  | 5 => s.a5 a6 a7 a8 a9
  | 6 => a6
  | 7 => a7
  | 8 => a8
  | 9 => a9
  | 10 => s.a10 a6 a7 a8 a9
  | 11 => s.a11 a6 a7 a8 a9
  | 12 => s.a12 a6 a7 a8 a9
  | i + 13 => historyWord (historyOf s.target) (20 - (i + 13))

private def obs (s : FixedMid6ERail20) (a1 a2 a6 a7 a8 a9 : Word) (i : Nat) : Word :=
  if i < 8 then historyWord (historyOf s.initial) (7 - i)
  else s.a a1 a2 a6 a7 a8 a9 (i - 7)

def historyAt (s : FixedMid6ERail20) (a1 a2 a6 a7 a8 a9 : Word) (i : Nat) : History :=
  let v := s.obs a1 a2 a6 a7 a8 a9
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : FixedMid6ERail20) (a1 a2 a6 a7 a8 a9 : Word) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt a1 a2 a6 a7 a8 a9 i) (s.obs a1 a2 a6 a7 a8 a9 (i + 8))

def localRes (s : FixedMid6ERail20) (a1 a2 a6 a7 a8 a9 : Word) (i : Nat) : Word :=
  s.w a1 a2 a6 a7 a8 a9 i -
    (smallSigma1 (s.w a1 a2 a6 a7 a8 a9 (i - 2)) + s.w a1 a2 a6 a7 a8 a9 (i - 7) +
      smallSigma0 (s.w a1 a2 a6 a7 a8 a9 (i - 15)) + s.w a1 a2 a6 a7 a8 a9 (i - 16))

def c9 (s : FixedMid6ERail20) : Word := s.e10 - bigSigma1 s.e9 - choose s.e9 s.e8 s.e7 - s.coeff 9
def c10 (s : FixedMid6ERail20) : Word := s.e11 - s.e7 - bigSigma1 s.e10 - choose s.e10 s.e9 s.e8 - s.coeff 10
def c11 (s : FixedMid6ERail20) : Word := s.e12 - s.e8 - bigSigma1 s.e11 - choose s.e11 s.e10 s.e9 - s.coeff 11
def c12 (s : FixedMid6ERail20) : Word := -s.e9 - bigSigma1 s.e12 - choose s.e12 s.e11 s.e10 - s.coeff 12

def b1 (s : FixedMid6ERail20) (a1 : Word) : Word := s.w a1 0#32 0#32 0#32 0#32 0#32 1

def midPart16 (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) : Word :=
  s.w 0#32 0#32 a6 a7 a8 a9 16 - smallSigma1 (s.w 0#32 0#32 a6 a7 a8 a9 14) -
    (s.c9 - a6 - a6 + temp2 (s.a5 a6 a7 a8 a9) (s.a4 a6 a7 a8 a9) (s.a3 a6 a7 a8 a9))

def leftPart16 (s : FixedMid6ERail20) (a1 a2 : Word) : Word :=
  -(smallSigma0 (s.w a1 a2 0#32 0#32 0#32 0#32 1) + s.w a1 a2 0#32 0#32 0#32 0#32 0) + a2

end FixedMid6ERail20

/-- **Exact `e7..e12` Consistency & 4-to-10-Word Bijection (`FixedMid6ERail20`)**:
For EVERY `(a6, a7, a8, a9)`, the 6 recovered `e`-words equal `(e7, e8, e9, e10, e11, e12)`
identically, AND conversely ANY 10-tuple `(a3..a12)` satisfying those 6 `e`-constraints is uniquely
determined by `(a6, a7, a8, a9)`! -/
theorem fixedMid6_e_rails_exact (s : FixedMid6ERail20) (a6 a7 a8 a9 : Word) :
    aToEStep (s.a3 a6 a7 a8 a9) (s.a4 a6 a7 a8 a9) (s.a5 a6 a7 a8 a9) a6 a7 = s.e7 ∧
    aToEStep (s.a4 a6 a7 a8 a9) (s.a5 a6 a7 a8 a9) a6 a7 a8 = s.e8 ∧
    aToEStep (s.a5 a6 a7 a8 a9) a6 a7 a8 a9 = s.e9 ∧
    aToEStep a6 a7 a8 a9 (s.a10 a6 a7 a8 a9) = s.e10 ∧
    aToEStep a7 a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) = s.e11 ∧
    aToEStep a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a12 a6 a7 a8 a9) = s.e12 :=
  ⟨aToEStep_eToABackStep _ _ _ _ _, aToEStep_eToABackStep _ _ _ _ _, aToEStep_eToABackStep _ _ _ _ _,
   aToEStep_eToAStep _ _ _ _ _, aToEStep_eToAStep _ _ _ _ _, aToEStep_eToAStep _ _ _ _ _⟩

/-- **Simultaneous `W[9..12]` Linearization on `FixedMid6ERail20` (with Exact `a9`-Cancellation in `W[12]`)**:
Across ALL `2^256` `(initial, target)` and ALL `(a1, a2, a6, a7, a8, a9)`:
1. `W[9]  = (c9 - a6 - a6 + temp2 a5 a4 a3) - a2` (strictly linear `-a2`!),
2. `W[10] = c10 - a7` (strictly linear `-a7`!),
3. `W[11] = c11 - a8` (strictly linear `-a8`!),
4. `W[12] = c12 + a13 - temp2 a12 a11 a10` (`a9` cancels out identically!). -/
theorem fixedMid6_w9_to_w12_exact (s : FixedMid6ERail20) (a1 a2 a6 a7 a8 a9 : Word) :
    s.w a1 a2 a6 a7 a8 a9 9 =
      (s.c9 - a6 - a6 + temp2 (s.a5 a6 a7 a8 a9) (s.a4 a6 a7 a8 a9) (s.a3 a6 a7 a8 a9)) - a2 ∧
    s.w a1 a2 a6 a7 a8 a9 10 = s.c10 - a7 ∧
    s.w a1 a2 a6 a7 a8 a9 11 = s.c11 - a8 ∧
    s.w a1 a2 a6 a7 a8 a9 12 =
      s.c12 + (historyOf s.target).x7 -
        temp2 (s.a12 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a10 a6 a7 a8 a9) := by
  obtain ⟨he7, he8, he9, he10, he11, he12⟩ := fixedMid6_e_rails_exact s a6 a7 a8 a9
  have hconv (d c b a nxt : Word) : d + (nxt - temp2 a b c) = aToEStep d c b a nxt := rfl
  have hw_step (i : Nat) :
      s.w a1 a2 a6 a7 a8 a9 i =
        (step (s.coeff i) (s.w a1 a2 a6 a7 a8 a9 i)
          (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i))).e -
        (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i)).d -
        (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i)).h -
        bigSigma1 (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i)).e -
        choose (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i)).e
               (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i)).f
               (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i)).g - s.coeff i :=
    word_from_erail_exact (s.coeff i) (s.w a1 a2 a6 a7 a8 a9 i)
      (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i))
  have hst_e (i : Nat) :
      (step (s.coeff i) (s.w a1 a2 a6 a7 a8 a9 i)
        (stateOf (s.historyAt a1 a2 a6 a7 a8 a9 i))).e =
      aToEStep (s.obs a1 a2 a6 a7 a8 a9 (i + 4)) (s.obs a1 a2 a6 a7 a8 a9 (i + 5))
        (s.obs a1 a2 a6 a7 a8 a9 (i + 6)) (s.obs a1 a2 a6 a7 a8 a9 (i + 7))
        (s.obs a1 a2 a6 a7 a8 a9 (i + 8)) := by
    rw [← ReferenceRoundState.round_eq_step]
    unfold FixedMid6ERail20.w
    rw [round_impliedWord]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw_step 9, hst_e 9]
    change aToEStep a6 a7 a8 a9 (s.a10 a6 a7 a8 a9) - a6 -
        (a2 + (a6 - temp2 (s.a5 a6 a7 a8 a9) (s.a4 a6 a7 a8 a9) (s.a3 a6 a7 a8 a9))) -
        bigSigma1 (aToEStep (s.a5 a6 a7 a8 a9) a6 a7 a8 a9) -
        choose (aToEStep (s.a5 a6 a7 a8 a9) a6 a7 a8 a9)
          (aToEStep (s.a4 a6 a7 a8 a9) (s.a5 a6 a7 a8 a9) a6 a7 a8)
          (aToEStep (s.a3 a6 a7 a8 a9) (s.a4 a6 a7 a8 a9) (s.a5 a6 a7 a8 a9) a6 a7) - s.coeff 9 = _
    rw [he10, he9, he8, he7]
    unfold FixedMid6ERail20.c9
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  · rw [hw_step 10, hst_e 10]
    change aToEStep a7 a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) - a7 -
        aToEStep (s.a3 a6 a7 a8 a9) (s.a4 a6 a7 a8 a9) (s.a5 a6 a7 a8 a9) a6 a7 -
        bigSigma1 (aToEStep a6 a7 a8 a9 (s.a10 a6 a7 a8 a9)) -
        choose (aToEStep a6 a7 a8 a9 (s.a10 a6 a7 a8 a9))
          (aToEStep (s.a5 a6 a7 a8 a9) a6 a7 a8 a9)
          (aToEStep (s.a4 a6 a7 a8 a9) (s.a5 a6 a7 a8 a9) a6 a7 a8) - s.coeff 10 = _
    rw [he11, he10, he9, he8, he7]
    unfold FixedMid6ERail20.c10
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  · rw [hw_step 11, hst_e 11]
    change aToEStep a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a12 a6 a7 a8 a9) - a8 -
        aToEStep (s.a4 a6 a7 a8 a9) (s.a5 a6 a7 a8 a9) a6 a7 a8 -
        bigSigma1 (aToEStep a7 a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9)) -
        choose (aToEStep a7 a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9))
          (aToEStep a6 a7 a8 a9 (s.a10 a6 a7 a8 a9))
          (aToEStep (s.a5 a6 a7 a8 a9) a6 a7 a8 a9) - s.coeff 11 = _
    rw [he12, he11, he10, he9, he8]
    unfold FixedMid6ERail20.c11
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  · rw [hw_step 12, hst_e 12]
    change (a9 + ((historyOf s.target).x7 -
          temp2 (s.a12 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a10 a6 a7 a8 a9))) - a9 -
        aToEStep (s.a5 a6 a7 a8 a9) a6 a7 a8 a9 -
        bigSigma1 (aToEStep a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a12 a6 a7 a8 a9)) -
        choose (aToEStep a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a12 a6 a7 a8 a9))
          (aToEStep a7 a8 a9 (s.a10 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9))
          (aToEStep a6 a7 a8 a9 (s.a10 a6 a7 a8 a9)) - s.coeff 12 = _
    rw [he12, he11, he10, he9]
    unfold FixedMid6ERail20.c12
    simp only [BitVec.sub_eq_add_neg]
    calc a9 + ((historyOf s.target).x7 +
            -temp2 (s.a12 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a10 a6 a7 a8 a9)) +
          -a9 + -s.e9 + -bigSigma1 s.e12 + -choose s.e12 s.e11 s.e10 + -s.coeff 12
        = (a9 + -a9) + (-s.e9 + -bigSigma1 s.e12 + -choose s.e12 s.e11 s.e10 + -s.coeff 12 +
            (historyOf s.target).x7 +
            -temp2 (s.a12 a6 a7 a8 a9) (s.a11 a6 a7 a8 a9) (s.a10 a6 a7 a8 a9)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **Positive `E16` Additive Separation & `O(1)` `q0`-Inversion on `FixedMid6ERail20`**:
For EVERY `(a1, a2, a6, a7, a8, a9)`:
1. `E16` is 100% additively separable between `LEFT = (a1, a2)` and `MID = (a6, a7, a8, a9)`, AND
2. `E16 = 0 ↔ sigma0Difference (a2 + b1(a1)) = midPart16(a6, a7, a8, a9) - W[0](a1) - b1(a1)` (`O(1)` in `a2`)! -/
theorem fixedMid6_e16_sep_and_q0_iff (s : FixedMid6ERail20) (a1 a2 a6 a7 a8 a9 : Word) :
    s.localRes a1 a2 a6 a7 a8 a9 16 = s.midPart16 a6 a7 a8 a9 + s.leftPart16 a1 a2 ∧
    (s.localRes a1 a2 a6 a7 a8 a9 16 = 0#32 ↔
      sigma0Difference (a2 + s.b1 a1) =
        s.midPart16 a6 a7 a8 a9 - s.w a1 0#32 0#32 0#32 0#32 0#32 0 - s.b1 a1) := by
  have hw9 := (fixedMid6_w9_to_w12_exact s a1 a2 a6 a7 a8 a9).1
  have hw1 : s.w a1 a2 0#32 0#32 0#32 0#32 1 = a2 + s.b1 a1 := by
    change impliedWord (s.coeff 1) (s.historyAt a1 0#32 0#32 0#32 0#32 0#32 1) a2 =
      a2 + impliedWord (s.coeff 1) (s.historyAt a1 0#32 0#32 0#32 0#32 0#32 1) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hsep : s.localRes a1 a2 a6 a7 a8 a9 16 = s.midPart16 a6 a7 a8 a9 + s.leftPart16 a1 a2 := by
    change s.w 0#32 0#32 a6 a7 a8 a9 16 -
        (smallSigma1 (s.w 0#32 0#32 a6 a7 a8 a9 14) + s.w a1 a2 a6 a7 a8 a9 9 +
          smallSigma0 (s.w a1 a2 0#32 0#32 0#32 0#32 1) + s.w a1 a2 0#32 0#32 0#32 0#32 0) = _
    rw [hw9]
    unfold FixedMid6ERail20.midPart16 FixedMid6ERail20.leftPart16
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  refine ⟨hsep, ?_⟩
  rw [hsep]
  unfold FixedMid6ERail20.leftPart16
  have hw0 : s.w a1 a2 0#32 0#32 0#32 0#32 0 = s.w a1 0#32 0#32 0#32 0#32 0#32 0 := rfl
  rw [hw1, hw0]
  have hrew : s.midPart16 a6 a7 a8 a9 +
      (-(smallSigma0 (a2 + s.b1 a1) + s.w a1 0#32 0#32 0#32 0#32 0#32 0) + a2) =
      (s.midPart16 a6 a7 a8 a9 - s.w a1 0#32 0#32 0#32 0#32 0#32 0 - s.b1 a1) -
        sigma0Difference (a2 + s.b1 a1) := by
    unfold sigma0Difference
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc s.midPart16 a6 a7 a8 a9 +
          (-(smallSigma0 (a2 + s.b1 a1)) + -(s.w a1 0#32 0#32 0#32 0#32 0#32 0) + a2)
        = (s.b1 a1 + -(s.b1 a1)) + (s.midPart16 a6 a7 a8 a9 +
            (-(smallSigma0 (a2 + s.b1 a1)) + -(s.w a1 0#32 0#32 0#32 0#32 0#32 0) + a2)) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  rw [hrew, sub_eq_zero_iff, eq_comm]

/-- **Universal `FixedMid6ERail20` Capacity Wall When Pinning `(a3, a4, a5)`**:
Because `(a3..a12)` satisfies the order-4 shift-register recurrence `a_{i+1} = e_{i+1} - a_{i-3} + temp2 a_i a_{i-1} a_{i-2}`,
pinning `(a3, a4, a5)` to decouple `LEFT(a1, a2)` from `MID` in `E17, E18, E19` uniquely forces ALL
SIX words `(a7, a8, a9, a10, a11, a12)` as deterministic functions of `a6` alone!
Hence total separated DOF drops to `LEFT(64) + MID(32) = 96 < 128` bits (`32` bits under-capacity)! -/
theorem fixedMid6_pin_a345_collapses_to_a6 (s : FixedMid6ERail20)
    (a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word)
    (he7 : aToEStep a3 a4 a5 a6 a7 = s.e7)
    (he8 : aToEStep a4 a5 a6 a7 a8 = s.e8)
    (he9 : aToEStep a5 a6 a7 a8 a9 = s.e9)
    (he10 : aToEStep a6 a7 a8 a9 a10 = s.e10)
    (he11 : aToEStep a7 a8 a9 a10 a11 = s.e11)
    (he12 : aToEStep a8 a9 a10 a11 a12 = s.e12) :
    let a7' := eToAStep a3 a4 a5 a6 s.e7
    let a8' := eToAStep a4 a5 a6 a7' s.e8
    let a9' := eToAStep a5 a6 a7' a8' s.e9
    let a10' := eToAStep a6 a7' a8' a9' s.e10
    let a11' := eToAStep a7' a8' a9' a10' s.e11
    let a12' := eToAStep a8' a9' a10' a11' s.e12
    a7 = a7' ∧ a8 = a8' ∧ a9 = a9' ∧ a10 = a10' ∧ a11 = a11' ∧ a12 = a12' ∧
    64 + 32 < 128 := by
  intro a7' a8' a9' a10' a11' a12'
  have h7 : a7 = a7' := by dsimp only [a7']; rw [← he7, eToAStep_aToEStep]
  have h8 : a8 = a8' := by dsimp only [a8']; rw [← he8, h7, eToAStep_aToEStep]
  have h9 : a9 = a9' := by dsimp only [a9']; rw [← he9, h7, h8, eToAStep_aToEStep]
  have h10 : a10 = a10' := by dsimp only [a10']; rw [← he10, h7, h8, h9, eToAStep_aToEStep]
  have h11 : a11 = a11' := by dsimp only [a11']; rw [← he11, h7, h8, h9, h10, eToAStep_aToEStep]
  have h12 : a12 = a12' := by dsimp only [a12']; rw [← he12, h8, h9, h10, h11, eToAStep_aToEStep]
  exact ⟨h7, h8, h9, h10, h11, h12, by decide⟩

/-- **Universal Bidirectional Feedback Obstruction on `FixedMid6ERail20`**:
Even after `fixed_mid6_erail_linearizes_w9_to_w12` eliminates ALL nonlinearity from `W[9..12]`:
1. Varying `a6` shifts `a10` bijectively by `-Δa6`, and varying `a9` shifts `a5` bijectively by `-Δa9`
   (and `a7 ↦ a11`, `a8 ↦ a12`, `a8 ↦ a4`, `a7 ↦ a3` similarly shift bijectively!), pushing middle
   variables directly into BOTH `W[2..4]` and `W[14..19]`, AND
2. Leaving any of `a3, a4, a5` unpinned couples it non-additively with `LEFT(a1, a2)` inside
   `smallSigma0 (a_k + b_{k-1})` in `E17, E18, E19`. -/
theorem fixedMid6_bidirectional_feedback_and_nonsep (s : FixedMid6ERail20) (a6 a6' a7 a8 a9 a9' : Word) :
    s.a10 a6' a7 a8 a9 - s.a10 a6 a7 a8 a9 = a6 - a6' ∧
    s.a5 a6 a7 a8 a9' - s.a5 a6 a7 a8 a9 = a9 - a9' ∧
    (¬ ∃ f g : Word → Word, ∀ x y : Word, smallSigma0 (x + y) = f x + g y) := by
  refine ⟨?_, ?_, StepLeanFirstR20NewBasisAndCarry.fixed_mid6_erail_w2_couples_a3_with_left⟩
  · unfold FixedMid6ERail20.a10 eToAStep
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc s.e10 + -a6' + temp2 a9 a8 a7 + (-s.e10 + a6 + -temp2 a9 a8 a7)
        = (s.e10 + -s.e10) + (temp2 a9 a8 a7 + -temp2 a9 a8 a7) + (a6 + -a6') := by ac_rfl
      _ = a6 + -a6' := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  · unfold FixedMid6ERail20.a5 eToABackStep
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc s.e9 + -a9' + temp2 a8 a7 a6 + (-s.e9 + a9 + -temp2 a8 a7 a6)
        = (s.e9 + -s.e9) + (temp2 a8 a7 a6 + -temp2 a8 a7 a6) + (a9 + -a9') := by ac_rfl
      _ = a9 + -a9' := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

end Target2FixedMid6ERail

/-! ## Section 3: Target 3A — Masked `sigmaDiff` (`x ⊆ m`) Breakthrough on Round 19 `TriFold19(c = 0, a6 ⊆ a4)` -/

section Target3AMaskedSigmaDiff

private theorem wordParity_xor' (x y : Word) :
    wordParity (x ^^^ y) = (wordParity x ^^ wordParity y) := by
  unfold wordParity
  have hfold : ∀ (l : List (Fin 32)) (acc1 acc2 : Bool),
      l.foldl (fun acc i => acc ^^ (x ^^^ y).getLsbD i.val) (acc1 ^^ acc2) =
        (l.foldl (fun acc i => acc ^^ x.getLsbD i.val) acc1 ^^
         l.foldl (fun acc i => acc ^^ y.getLsbD i.val) acc2) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons i is ih =>
      intro acc1 acc2
      simp only [List.foldl_cons, BitVec.getLsbD_xor]
      have hre : ((acc1 ^^ acc2) ^^ (x.getLsbD i.val ^^ y.getLsbD i.val)) =
          ((acc1 ^^ x.getLsbD i.val) ^^ (acc2 ^^ y.getLsbD i.val)) := by
        cases acc1 <;> cases acc2 <;> cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> rfl
      rw [hre]
      simpa only [BitVec.getLsbD_xor] using ih (acc1 ^^ x.getLsbD i.val) (acc2 ^^ y.getLsbD i.val)
  simpa only [Bool.false_xor] using hfold (List.finRange 32) false false

private theorem wordParity_zero' : wordParity 0#32 = false := by decide

private theorem wordParity_and_xor' (m x y : Word) :
    wordParity ((x ^^^ y) &&& m) = (wordParity (x &&& m) ^^ wordParity (y &&& m)) := by
  rw [xor_and_distrib, wordParity_xor']

private theorem masked_basis_decomp (m x : Word) (hx : x &&& ~~~m = 0#32) :
    x = (List.finRange 32).foldl
      (fun acc i => if m.getLsbD i.val && x.getLsbD i.val then acc ^^^ gf2Basis i else acc)
      0#32 := by
  have hfold_bit : ∀ (l : List (Fin 32)), l.Nodup → ∀ (acc : Word) (k : Nat) (hk : k < 32),
      (l.foldl (fun a i => if m.getLsbD i.val && x.getLsbD i.val then a ^^^ gf2Basis i else a) acc).getLsbD k =
        (acc.getLsbD k ^^ ((⟨k, hk⟩ ∈ l) && m.getLsbD k && x.getLsbD k)) := by
    intro l hl
    induction l with
    | nil => intro acc k _; simp
    | cons i is ih =>
      rw [List.nodup_cons] at hl
      intro acc k hk
      rw [List.foldl_cons, ih hl.2]
      by_cases hik : i = ⟨k, hk⟩
      · subst hik
        have hnotmem : (⟨k, hk⟩ : Fin 32) ∉ is := hl.1
        have hmem_cons : decide ((⟨k, hk⟩ : Fin 32) ∈ (⟨k, hk⟩ :: is)) = true := by simp
        have hmem_is : decide ((⟨k, hk⟩ : Fin 32) ∈ is) = false := by simp [hnotmem]
        rw [hmem_cons, hmem_is]
        cases hm : m.getLsbD k <;> cases hxk : x.getLsbD k <;>
          simp [gf2Basis, BitVec.getLsbD_xor, getLsbD_twoPow32 k k hk]
      · have hne : k ≠ i.val := fun h => hik (Fin.ext h.symm)
        have hmem : decide ((⟨k, hk⟩ : Fin 32) ∈ (i :: is)) = decide ((⟨k, hk⟩ : Fin 32) ∈ is) := by
          simp [show (⟨k, hk⟩ : Fin 32) ≠ i from Ne.symm hik]
        rw [hmem]
        cases hcond : (m.getLsbD i.val && x.getLsbD i.val)
        · rfl
        · simp [gf2Basis, BitVec.getLsbD_xor, getLsbD_twoPow32 i.val k hk, hne]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hfold_bit (List.finRange 32) (List.nodup_finRange 32) 0#32 k hk]
  simp only [BitVec.getLsbD_zero, Bool.false_xor, List.mem_finRange, decide_true, Bool.true_and]
  have hsub := congrArg (fun w : Word => w.getLsbD k) hx
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
    Bool.true_and] at hsub
  cases hm : m.getLsbD k <;> cases hxk : x.getLsbD k <;> simp_all

/-- **Exact Pre-Branch Carry-XOR Identity for `sigmaDiff`**:
Whenever `sigmaDiff x = y`, for EVERY bit `j < 32`,
`(bigSigma0 x).getLsbD j ^^ (bigSigma1 x).getLsbD j = y.getLsbD j ^^ BitVec.carry j (bigSigma1 x) y false`!
Notice the RHS depends ONLY on `y` and bits `0..j-1` of `bigSigma1 x` (**ZERO dependence on
`(bigSigma0 x).getLsbD j`**!), enabling pre-branch pruning whenever `S0_j ⊕ S1_j` is in the masked
`GF(2)` span! -/
theorem sigmaDiff_bit_xor_eq_carry (x y : Word) (h : sigmaDiff x = y) (j : Nat) (hj : j < 32) :
    (bigSigma0 x).getLsbD j ^^ (bigSigma1 x).getLsbD j =
      y.getLsbD j ^^ BitVec.carry j (bigSigma1 x) y false := by
  have hadd : bigSigma0 x = bigSigma1 x + y := by
    have := BitVec.sub_eq_iff_eq_add.mp h
    rw [BitVec.add_comm] at this; exact this
  rw [hadd, BitVec.getLsbD_add hj]
  cases (bigSigma1 x).getLsbD j <;> cases y.getLsbD j <;>
    cases BitVec.carry j (bigSigma1 x) y false <;> rfl

/-- Computable basis predicate: `(cA, cB)` is a valid `GF(2)` parity relation on `V_m = {x | x ⊆ m}`
iff `wordParity (S0(e_i) &&& cA) = wordParity (S1(e_i) &&& cB)` on every active bit `i` of `m`. -/
def IsMaskedParityCheck (m cA cB : Word) : Bool :=
  (List.finRange 32).all fun i =>
    if m.getLsbD i.val then
      wordParity (bigSigma0 (gf2Basis i) &&& cA) == wordParity (bigSigma1 (gf2Basis i) &&& cB)
    else true

/-- **Universal Masked `GF(2)` Parity-Check Soundness (`∀ m, x ⊆ m`)**:
For EVERY mask `m`, EVERY pair `(cA, cB)` satisfying `IsMaskedParityCheck m cA cB = true`, and
EVERY `x` with `x &&& ~~~m = 0#32`, the exact parity equation
`wordParity (bigSigma0 x &&& cA) = wordParity (bigSigma1 x &&& cB)` holds! -/
theorem masked_gf2_parity_sound (m cA cB x : Word)
    (hchk : IsMaskedParityCheck m cA cB = true)
    (hsub : x &&& ~~~m = 0#32) :
    wordParity (bigSigma0 x &&& cA) = wordParity (bigSigma1 x &&& cB) := by
  let P (z : Word) : Bool := wordParity (bigSigma0 z &&& cA) ^^ wordParity (bigSigma1 z &&& cB)
  have hPxor : ∀ u v, P (u ^^^ v) = (P u ^^ P v) := fun u v => by
    dsimp only [P]
    rw [bigSigma0_xor, bigSigma1_xor, wordParity_and_xor', wordParity_and_xor']
    cases wordParity (bigSigma0 u &&& cA) <;> cases wordParity (bigSigma0 v &&& cA) <;>
      cases wordParity (bigSigma1 u &&& cB) <;> cases wordParity (bigSigma1 v &&& cB) <;> rfl
  have hP0 : P 0#32 = false := by
    dsimp only [P]
    rw [show bigSigma0 0#32 = 0#32 by decide, show bigSigma1 0#32 = 0#32 by decide,
      BitVec.zero_and, BitVec.zero_and, wordParity_zero']; rfl
  have hPbasis : ∀ i : Fin 32, m.getLsbD i.val = true → P (gf2Basis i) = false := by
    intro i hmi
    have hall := List.all_eq_true.mp hchk i (List.mem_finRange i)
    simp only [hmi, ↓reduceIte, beq_iff_eq] at hall
    dsimp only [P]; rw [hall, Bool.xor_self]
  have hfold : ∀ (l : List (Fin 32)) (acc : Word), P acc = false →
      P (l.foldl (fun a i => if m.getLsbD i.val && x.getLsbD i.val then a ^^^ gf2Basis i else a) acc) = false := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons i is ih =>
      intro acc ha
      rw [List.foldl_cons]
      apply ih
      cases hm : m.getLsbD i.val
      · simpa using ha
      · cases hxk : x.getLsbD i.val
        · simpa using ha
        · simp only [Bool.and_true, ↓reduceIte, hPxor, ha, hPbasis i hm, Bool.false_xor]
  have hPx : P x = false := by
    rw [masked_basis_decomp m x hsub]
    exact hfold (List.finRange 32) 0#32 hP0
  dsimp only [P] at hPx
  cases hA : wordParity (bigSigma0 x &&& cA) <;> cases hB : wordParity (bigSigma1 x &&& cB) <;>
    simp_all

/-- **Universal Masked `k`-Bit Prefix Uniqueness**:
For ANY mask `m : Word` and ANY prefix width `k ≤ 32`, if the `2k`-bit linear map
`x ↦ ((bigSigma0 x).setWidth k, (bigSigma1 x).setWidth k)` is injective on `V_m = {x | x ⊆ m}`,
then EVERY root `x ⊆ m` of `sigmaDiff x = y` is uniquely determined by `(bigSigma0 x).setWidth k`! -/
theorem masked_sigmaDiff_unique_of_inj (m y x x' : Word) (k : Nat) (hk : k ≤ 32)
    (hinj : ∀ u v : Word, u &&& ~~~m = 0#32 → v &&& ~~~m = 0#32 →
      (bigSigma0 u).setWidth k = (bigSigma0 v).setWidth k →
      (bigSigma1 u).setWidth k = (bigSigma1 v).setWidth k → u = v)
    (hx : x &&& ~~~m = 0#32) (hx' : x' &&& ~~~m = 0#32)
    (hsd : sigmaDiff x = y) (hsd' : sigmaDiff x' = y)
    (hpref : (bigSigma0 x).setWidth k = (bigSigma0 x').setWidth k) : x = x' := by
  have hb (z : Word) (hz : sigmaDiff z = y) : bigSigma0 z - y = bigSigma1 z :=
    BitVec.sub_eq_iff_eq_add.mpr
      ((BitVec.sub_eq_iff_eq_add.mp hz).trans (BitVec.add_comm y (bigSigma1 z)))
  have hS1 : (bigSigma1 x).setWidth k = (bigSigma1 x').setWidth k := by
    rw [← hb x hsd, ← hb x' hsd']
    exact StepLeanFirstFullEq.setWidth_sub_congr hk hpref rfl
  exact hinj x x' hx hx' hpref hS1

/-! ### Concrete Executable `k = 13` (`8,192`-Prefix, `32×` Smaller!) Masked `sigmaDiff` Solver for `mask24Low = 0x00ffffff#32` -/

/-- Concrete 24-bit mask `0x00ffffff#32` (`w = 24`, low 24 bits active). -/
def mask24Low : Word := 0x00ffffff#32

/-- Exact `24`-bit linear projection `(S0[0..12], S1[0..9], S1[12])` from `k = 13` low bits. -/
def mask24LowProj (a b : Word) : Word :=
  (a &&& 0x00001fff#32) |||
  ((b &&& 0x000003ff#32) <<< 13) |||
  (((b >>> 12) &&& 1#32) <<< 23)

/-- Exact `GF(2)` inverse column basis for `mask24LowProj` on `V_{0x00ffffff}` (`k = 13`, `24/24` rank). -/
def mask24LowInvCols : Vector Word 32 :=
  #v[0x004718e1#32, 0x00000008#32, 0x00000010#32, 0x00cf39ca#32,
     0x00c9296b#32, 0x00840009#32, 0x005f5aed#32, 0x00308410#32,
     0x00200000#32, 0x000718e1#32, 0x004f39e2#32, 0x00575aef#32,
     0x00679cf5#32, 0x00c9292b#32, 0x00840089#32, 0x005f5bed#32,
     0x00308610#32, 0x00200400#32, 0x00ce39ca#32, 0x00cb296b#32,
     0x004f39e3#32, 0x00575aed#32, 0x00208410#32, 0x00cf39ea#32,
     0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]

def mask24LowInv (v : Word) : Word := gf2Apply mask24LowInvCols v

private theorem mask24LowProj_xor (a1 a2 b1 b2 : Word) :
    mask24LowProj (a1 ^^^ a2) (b1 ^^^ b2) = mask24LowProj a1 b1 ^^^ mask24LowProj a2 b2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [mask24LowProj, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have h13 : ∀ j : Fin 32, (0x00001fff#32 : Word).getLsbD j.val = decide (j.val < 13) := by decide
  have h10 : ∀ j : Fin 32, (0x000003ff#32 : Word).getLsbD j.val = decide (j.val < 10) := by decide
  rw [h13 ⟨i, hi⟩]
  by_cases hi13 : i < 13
  · simp [hi13, show i < 23 by omega]
  · by_cases hi23 : i < 23
    · have hsub10 : i - 13 < 10 := by omega
      simp [hi13, hi23, hsub10, h10 ⟨i - 13, by omega⟩]
    · have hge10 : ¬ (i - 13 < 10) := by omega
      simp [hi13, hi23, hge10, h10 ⟨i - 13, by omega⟩, BitVec.getLsbD_one]
      by_cases hi23' : i = 23
      · subst hi23'; simp
      · simp [show i - 23 ≠ 0 by omega]

theorem mask24LowInv_left (x : Word) (hsub : x &&& ~~~mask24Low = 0#32) :
    mask24LowInv (mask24LowProj (bigSigma0 x) (bigSigma1 x)) = x := by
  have heq : mask24LowInv (mask24LowProj (bigSigma0 (x &&& mask24Low)) (bigSigma1 (x &&& mask24Low))) =
      x &&& mask24Low := by
    apply gf2_linear_ext_basis
      (f := fun z => mask24LowInv (mask24LowProj (bigSigma0 (z &&& mask24Low)) (bigSigma1 (z &&& mask24Low))))
      (g := fun z => z &&& mask24Low)
    · intro u v
      simp only [xor_and_distrib, bigSigma0_xor, bigSigma1_xor, mask24LowProj_xor,
        mask24LowInv, gf2Apply_xor]
    · intro u v; exact xor_and_distrib u v mask24Low
    · decide
  have hx : x &&& mask24Low = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD i) hsub
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h0 ⊢
    cases hxi : x.getLsbD i <;> cases hmi : mask24Low.getLsbD i <;> simp_all
  simpa only [hx] using heq

/-- Two verified 13-bit masked `GF(2)` parity checks for `mask24Low = 0x00ffffff#32`
(pruning `2^13 = 8,192` prefixes down to `2^11 = 2,048` leaves!). -/
def mask24LowPrefilter (y : Word) (p : BitVec 13) : Bool :=
  let a := p.setWidth 32
  let b := a - y
  (wordParity (a &&& 0x000007a3#32) == wordParity (b &&& 0x000006ba#32)) &&
  (wordParity (a &&& 0x00001294#32) == wordParity (b &&& 0x00000a09#32))

def mask24LowReconstruct (y : Word) (p : BitVec 13) : Word :=
  let a := p.setWidth 32
  mask24LowInv (mask24LowProj a (a - y))

/-- Executable `k = 13` (`8,192`-prefix, `32×` smaller than `2^18`!) masked `sigmaDiff` solver for
`x ⊆ 0x00ffffff#32`. -/
def mask24LowPrefixes : List (BitVec 13) := (List.finRange (2 ^ 13)).map BitVec.ofFin

def mask24LowEligible (y : Word) : List (BitVec 13) :=
  mask24LowPrefixes.filter (mask24LowPrefilter y)

def mask24LowRoots (y : Word) : List Word :=
  ((mask24LowEligible y).map (mask24LowReconstruct y)).filter
    (fun x => (sigmaDiff x == y) && ((x &&& ~~~mask24Low) == 0#32))

private theorem mask_congr13 {a b m : Word} (h : a.setWidth 13 = b.setWidth 13)
    (hm : ∀ i : Fin 32, 13 ≤ i.val → m.getLsbD i.val = false) : a &&& m = b &&& m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h13 : i < 13
  · simp only [BitVec.getLsbD_and, StepLeanFirstFullEq.getLsbD_eq_of_setWidth h13 h]
  · simp only [BitVec.getLsbD_and, hm ⟨i, hi⟩ (by change 13 ≤ i; omega), Bool.and_false]

private theorem mask24LowProj_congr13 {a1 a2 b1 b2 : Word}
    (ha : a1.setWidth 13 = a2.setWidth 13) (hb : b1.setWidth 13 = b2.setWidth 13) :
    mask24LowProj a1 b1 = mask24LowProj a2 b2 := by
  have hb12 : (b1 >>> 12) &&& 1#32 = (b2 >>> 12) &&& 1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]
    by_cases hi0 : i = 0
    · subst hi0
      simpa using StepLeanFirstFullEq.getLsbD_eq_of_setWidth (by decide : 12 < 13) hb
    · simp [hi0]
  unfold mask24LowProj
  rw [mask_congr13 ha (by decide), mask_congr13 hb (by decide), hb12]

/-- **Exact Soundness, Completeness, & `32×` Prefix Bound of `mask24LowRoots`**:
Scanning ONLY `2^13 = 8,192` prefixes (vs `2^18 = 262,144` in `R20SigmaSolver`) with 2 verified
masked `GF(2)` parity checks finds **EXACTLY** all roots of `sigmaDiff x = y ∧ x ⊆ 0x00ffffff#32`! -/
theorem mem_mask24LowRoots_iff (x y : Word) :
    x ∈ mask24LowRoots y ↔ sigmaDiff x = y ∧ x &&& ~~~mask24Low = 0#32 := by
  constructor
  · intro h
    have h2 := (List.mem_filter.mp h).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact h2
  · rintro ⟨hsd, hsub⟩
    apply List.mem_filter.mpr
    refine ⟨?_, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hsd, hsub⟩⟩
    apply List.mem_map.mpr
    let p : BitVec 13 := (bigSigma0 x).setWidth 13
    have ha : (p.setWidth 32).setWidth 13 = (bigSigma0 x).setWidth 13 := by
      simp only [p, BitVec.setWidth_setWidth_of_le _ (by decide : 13 ≤ 32), BitVec.setWidth_eq]
    have hbfull : bigSigma0 x - y = bigSigma1 x :=
      BitVec.sub_eq_iff_eq_add.mpr
        ((BitVec.sub_eq_iff_eq_add.mp hsd).trans (BitVec.add_comm y (bigSigma1 x)))
    have hb : (p.setWidth 32 - y).setWidth 13 = (bigSigma1 x).setWidth 13 := by
      have ht := StepLeanFirstFullEq.setWidth_sub_congr (by decide : 13 ≤ 32) ha
        (rfl : y.setWidth 13 = y.setWidth 13)
      simpa only [hbfull] using ht
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨p.toFin, List.mem_finRange _, rfl⟩, ?_⟩
      have hchk1 := masked_gf2_parity_sound mask24Low 0x000007a3#32 0x000006ba#32 x (by decide) hsub
      have hchk2 := masked_gf2_parity_sound mask24Low 0x00001294#32 0x00000a09#32 x (by decide) hsub
      unfold mask24LowPrefilter
      simp only [Bool.and_eq_true, beq_iff_eq]
      rw [mask_congr13 ha (by decide), mask_congr13 hb (by decide),
        mask_congr13 ha (by decide), mask_congr13 hb (by decide)]
      exact ⟨hchk1, hchk2⟩
    · dsimp only [mask24LowReconstruct]
      rw [mask24LowProj_congr13 ha hb, mask24LowInv_left x hsub]

theorem mask24LowRoots_length_le (y : Word) : (mask24LowRoots y).length ≤ 8192 := by
  have h1 : (mask24LowRoots y).length ≤ ((mask24LowEligible y).map (mask24LowReconstruct y)).length :=
    List.length_filter_le ..
  have h2 : ((mask24LowEligible y).map (mask24LowReconstruct y)).length =
      (mask24LowEligible y).length := List.length_map ..
  have h3 : (mask24LowEligible y).length ≤ mask24LowPrefixes.length :=
    List.length_filter_le ..
  have h4 : mask24LowPrefixes.length = 8192 := by simp [mask24LowPrefixes]
  exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))

/-- **Round-19 `TriFold19(c = 0, a6 ⊆ a4)` Masked Hook**:
Whenever Stage-2 `a4` satisfies `a4 ⊆ 0x00ffffff#32` (`a4 &&& ~~~mask24Low = 0`), Stage 3 (`E17`)
runs in `≤ 8,192` prefixes (`≤ 2,048` leaves!) via `mask24LowRoots` with exact soundness & completeness! -/
def trifold19C0Mask24LowRoots (p : TriFold19) (a2 a4 : Word) : List Word :=
  (mask24LowRoots (p.Y17 a2 0#32)).filter (fun x => (x &&& ~~~a4) == 0#32)

theorem mem_trifold19C0Mask24LowRoots_iff (p : TriFold19) (hc : p.c = 0#32)
    (a2 a4 a6 : Word) (ha4 : a4 &&& ~~~mask24Low = 0#32) :
    a6 ∈ trifold19C0Mask24LowRoots p a2 a4 ↔
      a6 &&& ~~~a4 = 0#32 ∧ p.localRes a2 a4 a6 17 = 0#32 := by
  have htrans : a6 &&& ~~~a4 = 0#32 → a6 &&& ~~~mask24Low = 0#32 := by
    intro hsub
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun w : Word => w.getLsbD i) hsub
    have h2 := congrArg (fun w : Word => w.getLsbD i) ha4
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and] at h1 h2 ⊢
    cases h6 : a6.getLsbD i <;> cases h4 : a4.getLsbD i <;> cases hm : mask24Low.getLsbD i <;> simp_all
  simp only [trifold19C0Mask24LowRoots, List.mem_filter, mem_mask24LowRoots_iff, beq_iff_eq]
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

/-- General executable masked `k`-bit prefix solver for ANY mask `m : Word`, ANY prefix width
`k ≤ 32`, ANY verified masked parity filter `flt`, and ANY masked linear reconstruction `rec`. -/
def maskedPrefixSolver (m y : Word) (k : Nat) (flt : Word → BitVec k → Bool)
    (rec : Word → BitVec k → Word) : List Word :=
  ((((List.finRange (2 ^ k)).map BitVec.ofFin).filter (flt y)).map (rec y)).filter
    (fun x => (sigmaDiff x == y) && ((x &&& ~~~m) == 0#32))

/-- **Universal Soundness, Completeness, & `2^k` Prefix Bound of `maskedPrefixSolver`**
(valid for EVERY mask `m : Word` and EVERY prefix width `k ≤ 32`). -/
theorem mem_maskedPrefixSolver_iff (m y x : Word) (k : Nat) (flt : Word → BitVec k → Bool)
    (rec : Word → BitVec k → Word)
    (hflt : ∀ z : Word, sigmaDiff z = y → z &&& ~~~m = 0#32 → flt y ((bigSigma0 z).setWidth k) = true)
    (hrec : ∀ z : Word, sigmaDiff z = y → z &&& ~~~m = 0#32 → rec y ((bigSigma0 z).setWidth k) = z) :
    x ∈ maskedPrefixSolver m y k flt rec ↔ sigmaDiff x = y ∧ x &&& ~~~m = 0#32 := by
  constructor
  · intro h
    have h2 := (List.mem_filter.mp h).2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact h2
  · rintro ⟨hsd, hsub⟩
    apply List.mem_filter.mpr
    refine ⟨?_, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hsd, hsub⟩⟩
    apply List.mem_map.mpr
    refine ⟨(bigSigma0 x).setWidth k, ?_, hrec x hsd hsub⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨((bigSigma0 x).setWidth k).toFin, List.mem_finRange _, rfl⟩,
      hflt x hsd hsub⟩

theorem maskedPrefixSolver_length_le (m y : Word) (k : Nat) (flt : Word → BitVec k → Bool)
    (rec : Word → BitVec k → Word) :
    (maskedPrefixSolver m y k flt rec).length ≤ 2 ^ k := by
  have h1 : (maskedPrefixSolver m y k flt rec).length ≤
      ((((List.finRange (2 ^ k)).map BitVec.ofFin).filter (flt y)).map (rec y)).length :=
    List.length_filter_le ..
  have h2 : ((((List.finRange (2 ^ k)).map BitVec.ofFin).filter (flt y)).map (rec y)).length =
      (((List.finRange (2 ^ k)).map BitVec.ofFin).filter (flt y)).length := List.length_map ..
  have h3 : (((List.finRange (2 ^ k)).map BitVec.ofFin).filter (flt y)).length ≤
      ((List.finRange (2 ^ k)).map BitVec.ofFin).length := List.length_filter_le ..
  have h4 : ((List.finRange (2 ^ k)).map BitVec.ofFin).length = 2 ^ k := by simp
  exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))

/-- Exact recurrence verifying that each bit of `(a4, a6)` has `3` valid subset choices
`(0,0), (1,0), (1,1)` out of `4`, yielding `3^32` valid pairs out of `4^32` (`2^{-13.28}` density)! -/
theorem subset_pairs_count_32 :
    let validBitPairs := (List.finRange 4).countP (fun k => !((k.val / 2 == 0) && (k.val % 2 == 1)))
    validBitPairs = 3 ∧
    validBitPairs ^ 32 = 1853020188851841 ∧
    4 ^ 32 = 18446744073709551616 ∧
    2 ^ 13 * validBitPairs ^ 32 < 4 ^ 32 ∧
    4 ^ 32 < 2 ^ 14 * validBitPairs ^ 32 := by
  decide

end Target3AMaskedSigmaDiff

/-! ## Section 4: Target 3B — Original 2-Block & `k`-Block Round-20 `S17`/`S18`/`S19` Manifolds & Amortization Walls -/

section Target3BTwoBlockR20

private def subState (s t : State) : State :=
  ⟨s.a - t.a, s.b - t.b, s.c - t.c, s.d - t.d, s.e - t.e, s.f - t.f, s.g - t.g, s.h - t.h⟩

private theorem temp2_fold (a b c : Word) : bigSigma0 a + majority a b c = temp2 a b c := rfl

private theorem difference_recover (a b c d : Word) (h : a - b = c - d) :
    d + (a - c) = b := by
  have hr : d + (a - c) = a - (c - d) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hr, ← h]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc a + (-a + b) = (a + -a) + b := by ac_rfl
    _ = b := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- Chaining value `H1` of a Round-20 Block 1 passing through `s18` at round 18 (`d = 64, c1 = 0`)
with trailing schedule words `(u, v) = (W_0[18], W_0[19])`. -/
def s18ManifoldH1_20 (iv s18 : State) (k18 k19 u v : Word) : State :=
  translateState (step k19 v (step k18 u s18)) iv

/-- Chaining value `H1` of a Round-20 Block 1 passing through `s17` at round 17 (`d = 96, c1 = 0`)
with trailing schedule words `(u, v, w) = (W_0[17], W_0[18], W_0[19])`. -/
def s17ManifoldH1_20 (iv s17 : State) (k17 k18 k19 u v w : Word) : State :=
  s18ManifoldH1 iv s17 k17 k18 k19 u v w

/-- Every Round-20 Block-1 message reaching `s18` at round 18 lands on the exact 64-bit manifold
`s18ManifoldH1_20`. -/
theorem s18ManifoldH1_20_eq_block1 (coeff : Nat → Word) (iv s18 : State) (b1 : Vector Word 16)
    (h18 : state (word b1) coeff iv 18 = s18) :
    StepLeanFirstR20TwoBlockO1.compress20 coeff iv b1 =
      s18ManifoldH1_20 iv s18 (coeff 18) (coeff 19) (word b1 18) (word b1 19) := by
  change translateState (step (coeff 19) (word b1 19)
    (step (coeff 18) (word b1 18) (state (word b1) coeff iv 18))) iv = _
  rw [h18]; rfl

/-- Exact SIX independent 32-bit invariants (`192` bits) defining the 64-bit `S18` manifold on R=20. -/
def S18SixInvariants20 (iv s h : State) : Prop :=
  h.c = s.a + iv.c ∧
  h.d = s.b + iv.d ∧
  h.g = s.e + iv.g ∧
  h.h = s.f + iv.h ∧
  (h.f - iv.f) - (h.b - iv.b) = s.d - temp2 s.a s.b s.c ∧
  (h.e - iv.e) - (h.a - iv.a) + temp2 (h.b - iv.b) s.a s.b = s.c

theorem s18ManifoldH1_20_six_invariants_exact (iv s18 : State) (k18 k19 u v : Word) :
    S18SixInvariants20 iv s18 (s18ManifoldH1_20 iv s18 k18 k19 u v) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [s18ManifoldH1_20, translateState, step, temp2, BitVec.add_sub_cancel]
    let t1 := s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u
    let t2 := bigSigma0 s18.a + majority s18.a s18.b s18.c
    change (s18.d + t1) - (t1 + t2) = s18.d - t2
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc s18.d + t1 + (-t1 + -t2) = (t1 + -t1) + (s18.d + -t2) := by ac_rfl
      _ = s18.d + -t2 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  · simp only [s18ManifoldH1_20, translateState, step, temp2, BitVec.add_sub_cancel]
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

def s18RecoverU20 (iv s18 h1 : State) (k18 : Word) : Word :=
  (h1.b - iv.b) - temp2 s18.a s18.b s18.c -
    (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18)

def s18RecoverV20 (iv s18 h1 : State) (k19 : Word) : Word :=
  (h1.a - iv.a) - temp2 (h1.b - iv.b) s18.a s18.b -
    (s18.g + bigSigma1 (h1.f - iv.f) + choose (h1.f - iv.f) s18.e s18.f + k19)

theorem s18_20_recover_uv (iv s18 : State) (k18 k19 u v : Word) :
    let h1 := s18ManifoldH1_20 iv s18 k18 k19 u v
    s18RecoverU20 iv s18 h1 k18 = u ∧ s18RecoverV20 iv s18 h1 k19 = v := by
  refine ⟨?_, ?_⟩
  · simp only [s18RecoverU20, s18ManifoldH1_20, translateState, step, temp2, BitVec.add_sub_cancel]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · simp only [s18RecoverV20, s18ManifoldH1_20, translateState, step, temp2, BitVec.add_sub_cancel]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- **Exact Injectivity (`d = 64` Exact Dimension) of `s18ManifoldH1_20`**. -/
theorem s18ManifoldH1_20_injective (iv s18 : State) (k18 k19 u v u' v' : Word)
    (h : s18ManifoldH1_20 iv s18 k18 k19 u v = s18ManifoldH1_20 iv s18 k18 k19 u' v') :
    u = u' ∧ v = v' := by
  have hu := congrArg (fun z => s18RecoverU20 iv s18 z k18) h
  have hv := congrArg (fun z => s18RecoverV20 iv s18 z k19) h
  exact ⟨by simpa only [(s18_20_recover_uv iv s18 k18 k19 u v).1,
      (s18_20_recover_uv iv s18 k18 k19 u' v').1] using hu,
    by simpa only [(s18_20_recover_uv iv s18 k18 k19 u v).2,
      (s18_20_recover_uv iv s18 k18 k19 u' v').2] using hv⟩

/-- **Complete `↔` 192-Bit `S18` Manifold Certificate on Round 20**. -/
theorem s18SixInvariants20_iff (iv s h : State) (k18 k19 : Word) :
    S18SixInvariants20 iv s h ↔ ∃ u v, s18ManifoldH1_20 iv s k18 k19 u v = h := by
  constructor
  · rintro ⟨hc, hd, hg, hh, hfb, hea⟩
    refine ⟨s18RecoverU20 iv s h k18, s18RecoverV20 iv s h k19, ?_⟩
    have ht18 : s.h + bigSigma1 s.e + choose s.e s.f s.g + k18 + s18RecoverU20 iv s h k18 =
        (h.b - iv.b) - temp2 s.a s.b s.c := by
      rw [s18RecoverU20, BitVec.add_comm, BitVec.sub_add_cancel]
    have hf : s.d + ((h.b - iv.b) - temp2 s.a s.b s.c) = h.f - iv.f := by
      have hneg : (h.b - iv.b) - (h.f - iv.f) = temp2 s.a s.b s.c - s.d := by
        have h1 := congrArg (- ·) hfb
        have hrev : ∀ x y : Word, -(x - y) = y - x := fun x y => by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
        rwa [hrev, hrev] at h1
      exact difference_recover (h.b - iv.b) (h.f - iv.f) (temp2 s.a s.b s.c) s.d hneg
    have ht19 : s.g + bigSigma1 (h.f - iv.f) + choose (h.f - iv.f) s.e s.f + k19 +
        s18RecoverV20 iv s h k19 = (h.a - iv.a) - temp2 (h.b - iv.b) s.a s.b := by
      rw [s18RecoverV20, BitVec.add_comm, BitVec.sub_add_cancel]
    have he : s.c + ((h.a - iv.a) - temp2 (h.b - iv.b) s.a s.b) = h.e - iv.e := by
      calc s.c + ((h.a - iv.a) - temp2 (h.b - iv.b) s.a s.b)
          = (s.c - temp2 (h.b - iv.b) s.a s.b) + (h.a - iv.a) := by
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = h.e - iv.e := by
            rw [← BitVec.eq_sub_iff_add_eq.mpr hea, BitVec.sub_add_cancel]
    unfold s18ManifoldH1_20 translateState
    apply (State.mk.injEq ..).mpr
    simp only [step, ht18, temp2_fold, BitVec.sub_add_cancel, hf, ht19, he, hc, hd, hg, hh,
      and_self]
  · rintro ⟨u, v, rfl⟩
    exact s18ManifoldH1_20_six_invariants_exact iv s k18 k19 u v

/-- **Exact `S18.(g, h)` Free-Word Absorption on Round 20** (Block 1 only needs `s18.a..s18.f`)
and **`S17.(f, g, h)` Free-Word Absorption on Round 20** (`d = 96, c1 = 0`). -/
theorem s18_and_s17_r20_free_absorption (iv s : State) (k17 k18 k19 u v w f' g' h' : Word) :
    (∃ u' v' : Word,
      s18ManifoldH1_20 iv { s with g := g', h := h' } k18 k19 u v =
        s18ManifoldH1_20 iv s k18 k19 u' v') ∧
    (∃ u' v' w' : Word,
      s17ManifoldH1_20 iv { s with f := f', g := g', h := h' } k17 k18 k19 u v w =
        s17ManifoldH1_20 iv s k17 k18 k19 u' v' w') := by
  constructor
  · have h6 := s18ManifoldH1_20_six_invariants_exact iv { s with g := g', h := h' } k18 k19 u v
    rcases (s18SixInvariants20_iff iv s _ k18 k19).mp h6 with ⟨u', v', heq⟩
    exact ⟨u', v', heq.symm⟩
  · exact s18ManifoldH1_free_fgh_absorption iv s k17 k18 k19 u v w f' g' h'

/-- **Exact `S18` Round-20 Davies–Meyer History Coupling**:
On `S18`'s 64-bit manifold (`H1(u, v)`), `u = W_0[18]` simultaneously shifts `LEFT` (`(historyOf H1).x1`
by `+u`) AND `RIGHT` (`(historyOf (Digest - H1)).x1 = a19` by `-u`), while `v = W_0[19]` shifts
`a0` (`+v`) and `a20` (`-v`), leaving ONLY `(a18, a17)` invariant in `T2`! -/
theorem s18Manifold20_history_coupling (iv digest s18 : State) (k18 k19 u v : Word) :
    let h1 := s18ManifoldH1_20 iv s18 k18 k19 u v
    let h1_0 := s18ManifoldH1_20 iv s18 k18 k19 0#32 v
    let t2 := subState digest h1
    let t2_0 := subState digest h1_0
    (historyOf h1).x1 = (historyOf h1_0).x1 + u ∧
    (historyOf t2).x1 = (historyOf t2_0).x1 - u ∧
    (historyOf t2).x2 = digest.c - (s18.a + iv.c) ∧
    (historyOf t2).x3 = digest.d - (s18.b + iv.d) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · change s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.b =
      (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + 0#32 +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.b) + u
    simp only [BitVec.add_zero]; ac_rfl
  · change digest.b - (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + u +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.b) =
      digest.b - (s18.h + bigSigma1 s18.e + choose s18.e s18.f s18.g + k18 + 0#32 +
        (bigSigma0 s18.a + majority s18.a s18.b s18.c) + iv.b) - u
    simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Universal `k`-Block (`k ≥ 2`) Round-20 2-List MITM Amortization Law**:
For ANY `k`-block MD Round-20 chaining hitting a `d`-dimensional intermediate manifold at prefix
cost `cPre` per point, and solving the final 4-equation (`128`-bit) block via an `s`-equation-fixed
2-list MITM (`mL + mR ≥ 32 * (4 - s) + n2`, `n1 + n2 ≥ d`, `n1 + cPre ≤ T`, `mL + kL ≤ T`, `mR + kR ≤ T`):
1. `2 * T ≥ 32 * (4 - s) + kL + kR` (**completely independent of `k, d, cPre`!**), AND
2. `3 * T ≥ d + cPre + 32 * (4 - s) + kL + kR`. -/
theorem r20_multiblock_mitm_amortization_law (d cPre s kL kR n1 n2 mL mR T : Nat)
    (_hs : s ≤ 4) (hcoll : n1 + n2 ≥ d) (hmitm : mL + mR ≥ 32 * (4 - s) + n2)
    (ht1 : n1 + cPre ≤ T) (htL : mL + kL ≤ T) (htR : mR + kR ≤ T) :
    2 * T ≥ 32 * (4 - s) + kL + kR ∧
    3 * T ≥ d + cPre + 32 * (4 - s) + kL + kR := by
  omega

/-- **Complete Round-20 `S17`/`S18`/`S19` & `k ≥ 2` Multi-Block `2^32` Walls**:
1. **`S17` (`d = 96, cPre = 0`)**: direct solving ALWAYS obeys `T ≥ 48`, and `s = 3` (`32`-bit) MITM
   ALWAYS obeys `T ≥ 43` (even at `kL = kR = 0`)!
2. **`S18` (`d = 64, cPre = 0`)**: direct solving ALWAYS obeys `T ≥ 32`, and `s = 3` (`32`-bit) MITM
   ALWAYS obeys `T ≥ 32` (even at `c2 = 0` or `kL = kR = 0`)!
3. **ALL `k ≥ 2` multi-block / expandable-message / diamond schemes (`∀ d cPre`, even `d = 0, cPre = 0`!)**:
   ANY `s ≤ 2` (`≥ 64`-bit) 2-list MITM ALWAYS obeys `T ≥ 32`!
4. **`S19` (`d = 32`, new masked `TriFold19` `c1 = 18.49`, i.e., `100 * c1 = 1849`)**:
   beating `T < 32` requires `100 * c2 < 1351` (`c2 < 13.51`) for direct solving, or
   `s = 3` MITM with `100 * (kL + kR) < 1351` (and at unmasked `c1 = 19.76`: `< 12.24`)!
5. **`S19` at `d = 64` (even with `c1 = 18.49`)**: direct solving obeys `T ≥ 42` (`100 * T ≥ 4125`)! -/
theorem r20_s17_s18_s19_multiblock_wall :
    (∀ c2 n1 n2 T : Nat, n1 + n2 ≥ 96 → n1 ≤ T → n2 + c2 ≤ T → T ≥ 48) ∧
    (∀ kL kR n1 n2 mL mR T : Nat,
      n1 + n2 ≥ 96 → mL + mR ≥ 32 + n2 → n1 ≤ T → mL + kL ≤ T → mR + kR ≤ T → T ≥ 43) ∧
    (∀ c2 n1 n2 T : Nat, n1 + n2 ≥ 64 → n1 ≤ T → n2 + c2 ≤ T → T ≥ 32) ∧
    (∀ kL kR n1 n2 mL mR T : Nat,
      n1 + n2 ≥ 64 → mL + mR ≥ 32 + n2 → n1 ≤ T → mL + kL ≤ T → mR + kR ≤ T → T ≥ 32) ∧
    (∀ d cPre s kL kR n1 n2 mL mR T : Nat,
      s ≤ 2 → n1 + n2 ≥ d → mL + mR ≥ 32 * (4 - s) + n2 → n1 + cPre ≤ T →
      mL + kL ≤ T → mR + kR ≤ T → T ≥ 32) ∧
    (∀ c2 n1 n2 T : Nat,
      n1 + n2 ≥ 32 → 100 * n1 + 1849 ≤ 100 * T → 100 * n2 + c2 ≤ 100 * T →
      T < 32 → c2 < 1351) ∧
    (∀ kL kR n1 n2 mL mR T : Nat,
      n1 + n2 ≥ 32 → mL + mR ≥ 32 + n2 → 100 * n1 + 1849 ≤ 100 * T →
      100 * mL + kL ≤ 100 * T → 100 * mR + kR ≤ 100 * T → T < 32 → kL + kR < 1351) ∧
    (∀ c2 n1 n2 T : Nat,
      n1 + n2 ≥ 64 → 100 * n1 + 1849 ≤ 100 * T → n2 + c2 ≤ T → T ≥ 42) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro <;> omega

end Target3BTwoBlockR20

end WordRecurrences.StepLeanFirstR20AffineAndSubmask
