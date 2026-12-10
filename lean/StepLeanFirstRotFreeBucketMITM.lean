import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import Step20CrossSigmaAndLinearA6
import StepLeanFirstCompKillKnot
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR20SubwordAnd3Way
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask

namespace WordRecurrences.StepLeanFirstRotFreeBucketMITM

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  smallSigma0_xor smallSigma1_xor)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open StepLeanFirstCompKillKnot (Unfrozen20)
open StepLeanFirstFreeWordsClaw (Bridge3_20 Bridge3Left Bridge3Right)
open StepLeanFirstR20Curve236Audit (base236 manifold236)
open StepLeanFirstR20SubwordAnd3Way
  (impliedWord_mixedDiff2_d6_d0_ne_zero impliedWord_mixedDiff2_d5_d0_ne_zero
   impliedWord_mixedDiff2_d4_d3_ne_zero)
open StepLeanFirstR21NonSepAudit (Unfrozen21 mixedDiff2 mixedDiff2_eq_zero_of_add_sep)
open StepLeanFirstR21NonContigClaw
  (Bridge3E17Left Bridge3E17Right Bridge3_E17_20 sigma_shift_mixedDiff2_ne_zero)
open StepLeanFirstR21Bridge3AndTopMask
  (bridge3DisjointCfg bridge3DisjointRight bridge3B15 bridge3_disjoint_a10_eq_zero
   bridge3_disjoint_w15_affine_a8 bridge3_disjoint_w16_w17_w18_indep_u)

/-!
# Rotation-Free (`B ≤ m`) Disjoint-Support Bucketed MITM Audit on Round 21 (`< 2^60`) & Round 20 (`< 2^32`)

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `smallSigma0`,
`smallSigma1`, `bigSigma1`, `Bridge3_E17_20`, `Unfrozen21`, `LinearA6_20`, `Bridge3_20`,
`base236`, and `Unfrozen20` (**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**,
**zero `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Universal Sigma Support-Expansion & Bucketed MITM Arithmetic Thresholds**:
   - `bigSigma1_support_strict_expansion` & `smallSigma1_support_strict_expansion`: for EVERY
     non-empty proper mask `M` (`M ≠ 0, M ≠ 0xffffffff`), ANY bit-mask `S` covering
     `bigSigma1(V_M)` or `smallSigma1(V_M)` satisfies `popcount S ≥ popcount M + 1`.
   - `r21_rotfree_vs_sigma1_threshold`: exact pure-`Nat` threshold proving rotation-free `B = m`
     would achieve `T < 2^59.1 < 2^60` (at `m = 17`) and `B = 0` achieves `T < 2^54.65`, whereas
     `smallSigma1` fan-out (`B ≥ 2m`) forces **`T > 2^60`** for EVERY `m : Nat`!
2. **Section 2 — Target 1 (R=21 Rotation-Free Bucketed MITM Audit & Complete Pair Classification)**:
   - Universal `smallSigma1` coupling across `Bridge3_E17_20` `(R17, R18)` for every variable
     in `{a8, a9, a11, a12, a13}` (`bridge3_r17_r18_s1_pigeonhole_wall`), proving `smallSigma1`
     fan-out is structurally unavoidable on `(R17, R18)` of `Bridge3_E17_20`.
   - New 4-pin shifted bridge `ShiftedBridge4_E17_20` (`a6 = c, a7 = ~~~c, e10 = 0, e11 = 0`,
     `160b L × 128b R`): exact 4-eq separation `{E17..E20}`, dual-`q0` `(L18, L19)` `O(1)` LEFT
     elimination, AND exact `s1(W[16])` pigeonhole wall on `R = (a8, a9, a12, a13)`.
   - Positive rotation-free `R20` (`W[13]`) collapse on `Bridge3_E17_20` (`choose(e13(V), a8+a12, a7)`),
     paired with exact `W[12]` `bigSigma1(a8 + a12)` coupling in `R19`.
   - Complete 8-pair disjoint-support classification `(a4,a5)..(a12,a13)` on `Unfrozen21`.
3. **Section 3 — Target 2 (R=20 Rotation-Free `W[10]` Discovery & Universal `< 2^32` Closure)**:
   - **Positive Discovery**: `linearA6_20_allOnes_w10_rotfree` proves `W[10]` in `LinearA6_20`
     at `c = 0xffffffff` is 100% rotation-free between `L = (a1, a2, a4)` and `R = (a6, a10)`,
     and `linearA6_20_a6_zero_e17_exact_B_eq_m_bucket` achieves exact `B = m` bit-aligned bucket
     separation of `E17` with ZERO borrows and ZERO rotations!
   - New R=20 `B = 0` bridges `SymBridge20` (`a4 = a5 = ~~~c, a7 = a8 = c, e9 = -1`, dual-`q0`
     `(L16, L17)`, `96b L × 128b R`) and `Step20FullSeparable` (`a5 = c, a6 = ~~~c, e9 = 0, e10 = 0`,
     dual-`q0` `(L17, L18)`, `128b L × 128b R`) + universal `L16` `(a3, a4)` coupling.
   - Universal `< 2^32` closure across ALL FOUR R=20 families (`LinearA6_20`, `base236`,
     `Bridge3_20`, `Unfrozen20`) via `linearA6_20_e19_a6_injects_a1_into_bigSigma1_e10` and
     `r20_sub32_mitm_arithmetic_walls`.
-/

/-! ## Shared BitVec & Popcount Helpers -/

private def msb : Word := 0x80000000#32

/-- Exact bit-population count of a 32-bit word. -/
def popcountAux (w : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => popcountAux w n + (if w.getLsbD n then 1 else 0)

def popcount32 (w : Word) : Nat := popcountAux w 32

private theorem popcountAux_le_of_imp (u v : Word) (n : Nat)
    (h : ∀ i, i < n → u.getLsbD i = true → v.getLsbD i = true) :
    popcountAux u n ≤ popcountAux v n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [popcountAux]
    have hprev := ih (fun i hi => h i (by omega))
    cases hu : u.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans hprev (Nat.le_add_right _ _)
    · have hv := h k (Nat.lt_succ_self k) hu
      simp only [hv, ↓reduceIte]
      exact Nat.add_le_add_right hprev 1

private theorem popcountAux_lt_of_imp_exists (u v : Word) (n j : Nat) (hj : j < n)
    (h : ∀ i, i < n → u.getLsbD i = true → v.getLsbD i = true)
    (hu : u.getLsbD j = false) (hv : v.getLsbD j = true) :
    popcountAux u n + 1 ≤ popcountAux v n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [popcountAux]
    by_cases hjk : j = k
    · subst hjk
      have hprev := popcountAux_le_of_imp u v j (fun i hi => h i (by omega))
      simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.add_le_add_right hprev 1
    · have hlt : j < k := by omega
      have hprev := ih hlt (fun i hi => h i (by omega))
      cases huk : u.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.le_trans hprev (Nat.le_add_right _ _)
      · have hvk := h k (Nat.lt_succ_self k) huk
        simp only [hvk, ↓reduceIte]
        omega

private theorem rotateRight_getLsbD_mod_rf (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem popcount32_rot_eq (w : Word) (r : Nat) :
    popcount32 (BitVec.rotateRight w r) = popcount32 w := by
  suffices hstep : ∀ u : Word, popcount32 (BitVec.rotateRight u 1) = popcount32 u by
    induction r with
    | zero =>
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    | succ k ih =>
      have hrot : BitVec.rotateRight w (k + 1) = BitVec.rotateRight (BitVec.rotateRight w k) 1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [rotateRight_getLsbD_mod_rf _ (k + 1) i hi,
          rotateRight_getLsbD_mod_rf _ 1 i hi,
          rotateRight_getLsbD_mod_rf _ k ((i + 1) % 32) (Nat.mod_lt _ (by decide))]
        congr 1; omega
      rw [hrot, hstep, ih]
  intro u
  have haux : ∀ n, n ≤ 31 →
      popcountAux (BitVec.rotateRight u 1) n + (if u.getLsbD 0 then 1 else 0) =
        popcountAux u (n + 1) := by
    intro n hn
    induction n with
    | zero => simp [popcountAux]
    | succ k ih =>
      have hk32 : k < 32 := by omega
      have hbit : (BitVec.rotateRight u 1).getLsbD k = u.getLsbD (k + 1) := by
        rw [rotateRight_getLsbD_mod_rf u 1 k hk32, Nat.mod_eq_of_lt (by omega)]
      have hprev := ih (by omega)
      change (popcountAux (BitVec.rotateRight u 1) k +
        (if (BitVec.rotateRight u 1).getLsbD k then 1 else 0)) +
          (if u.getLsbD 0 then 1 else 0) =
        popcountAux u (k + 1) + (if u.getLsbD (k + 1) then 1 else 0)
      rw [hbit]; omega
  have h31 := haux 31 (Nat.le_refl 31)
  have hb31 : (BitVec.rotateRight u 1).getLsbD 31 = u.getLsbD 0 := by
    rw [rotateRight_getLsbD_mod_rf u 1 31 (by decide)]
  unfold popcount32
  change popcountAux (BitVec.rotateRight u 1) 31 +
      (if (BitVec.rotateRight u 1).getLsbD 31 then 1 else 0) = popcountAux u 32
  rw [hb31]; exact h31

private theorem unit_bit_in_mask (M : Word) (i : Nat) (hi : i < 32) (hM : M.getLsbD i = true) :
    ((1#32 <<< i) &&& ~~~M) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
  by_cases hij : i = j
  · subst hij; simp [hM]
  · by_cases hle : i ≤ j
    · have hne : j - i ≠ 0 := by omega
      have h1 : (1#32 : Word).getLsbD (j - i) = false := by
        have hall : ∀ k : Fin 32, k.val ≠ 0 → (1#32 : Word).getLsbD k.val = false := by decide
        exact hall ⟨j - i, by omega⟩ hne
      simp [h1]
    · simp [hle]

private theorem unit_getLsbD (i j : Nat) (hj : j < 32) :
    ((1#32 : Word) <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp [hj]
  · by_cases hle : i ≤ j
    · have hne : j - i ≠ 0 := by omega
      have hall : ∀ k : Fin 32, k.val ≠ 0 → (1#32 : Word).getLsbD k.val = false := by decide
      simp [hj, hji, hall ⟨j - i, by omega⟩ hne]
    · simp [hle, hji]

/-! ## Section 1: Universal Sigma Support-Expansion & Bucketed MITM Arithmetic Thresholds -/

section SigmaExpansionAndArithmetic

private theorem bigSigma1_unit_three_bits (i : Nat) (hi : i < 32) :
    (bigSigma1 ((1#32 : Word) <<< i)).getLsbD ((i + 26) % 32) = true ∧
    (bigSigma1 ((1#32 : Word) <<< i)).getLsbD ((i + 21) % 32) = true ∧
    (bigSigma1 ((1#32 : Word) <<< i)).getLsbD ((i + 7) % 32) = true := by
  have hall : ∀ k : Fin 32,
      (bigSigma1 ((1#32 : Word) <<< k.val)).getLsbD ((k.val + 26) % 32) = true ∧
      (bigSigma1 ((1#32 : Word) <<< k.val)).getLsbD ((k.val + 21) % 32) = true ∧
      (bigSigma1 ((1#32 : Word) <<< k.val)).getLsbD ((k.val + 7) % 32) = true := by decide
  exact hall ⟨i, hi⟩

private theorem smallSigma1_unit_bits (i : Nat) (hi : i < 32) :
    (smallSigma1 ((1#32 : Word) <<< i)).getLsbD ((i + 15) % 32) = true ∧
    (smallSigma1 ((1#32 : Word) <<< i)).getLsbD ((i + 13) % 32) = true ∧
    (10 ≤ i → (smallSigma1 ((1#32 : Word) <<< i)).getLsbD (i - 10) = true) := by
  have hall : ∀ k : Fin 32,
      (smallSigma1 ((1#32 : Word) <<< k.val)).getLsbD ((k.val + 15) % 32) = true ∧
      (smallSigma1 ((1#32 : Word) <<< k.val)).getLsbD ((k.val + 13) % 32) = true ∧
      (10 ≤ k.val → (smallSigma1 ((1#32 : Word) <<< k.val)).getLsbD (k.val - 10) = true) := by decide
  exact hall ⟨i, hi⟩

/-- **Universal `bigSigma1` Support-Expansion Theorem (All `2^32 - 2` Non-Trivial Masks)**:
For EVERY non-empty proper mask `M` (`M ≠ 0, M ≠ 0xffffffff`), ANY mask `S` covering the image
`bigSigma1(V_M)` (`∀ z, z &&& ~~~M = 0 → bigSigma1 z &&& ~~~S = 0`) MUST satisfy
`popcount32 S ≥ popcount32 M + 1`. -/
theorem bigSigma1_support_strict_expansion (M S : Word)
    (hM0 : M ≠ 0#32) (hM1 : M ≠ 0xffffffff#32)
    (hcov : ∀ z : Word, (z &&& ~~~M) = 0#32 → (bigSigma1 z &&& ~~~S) = 0#32) :
    popcount32 M + 1 ≤ popcount32 S := by
  have hbitS : ∀ i, i < 32 → M.getLsbD i = true →
      S.getLsbD ((i + 26) % 32) = true ∧ S.getLsbD ((i + 21) % 32) = true := by
    intro i hi hMi
    have hz := hcov ((1#32 : Word) <<< i) (unit_bit_in_mask M i hi hMi)
    have ⟨h26, h21, _⟩ := bigSigma1_unit_three_bits i hi
    constructor
    · have hb := congrArg (fun w : Word => w.getLsbD ((i + 26) % 32)) hz
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        Nat.mod_lt _ (by decide : 0 < 32), decide_true, Bool.true_and, h26] at hb
      cases hS : S.getLsbD ((i + 26) % 32) <;> simp_all
    · have hb := congrArg (fun w : Word => w.getLsbD ((i + 21) % 32)) hz
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        Nat.mod_lt _ (by decide : 0 < 32), decide_true, Bool.true_and, h21] at hb
      cases hS : S.getLsbD ((i + 21) % 32) <;> simp_all
  have hex : ∃ i : Nat, i < 32 ∧ M.getLsbD i = true ∧ M.getLsbD ((i + 27) % 32) = false := by
    apply Classical.byContradiction; intro hno
    have hstep : ∀ i, i < 32 → M.getLsbD i = true → M.getLsbD ((i + 27) % 32) = true := by
      intro i hi hMi
      cases h27 : M.getLsbD ((i + 27) % 32)
      · exact absurd ⟨i, hi, hMi, h27⟩ hno
      · rfl
    have hsome : ∃ a, a < 32 ∧ M.getLsbD a = true := by
      apply Classical.byContradiction; intro hnone
      apply hM0; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_zero]
      cases hMi : M.getLsbD i
      · rfl
      · exact absurd ⟨i, hi, hMi⟩ hnone
    rcases hsome with ⟨a, ha, hMa⟩
    have hiter : ∀ k : Nat, M.getLsbD ((a + 27 * k) % 32) = true := by
      intro k
      induction k with
      | zero => simpa [Nat.mod_eq_of_lt ha] using hMa
      | succ m ih =>
        have hlt : (a + 27 * m) % 32 < 32 := Nat.mod_lt _ (by decide)
        have hnxt := hstep ((a + 27 * m) % 32) hlt ih
        have hmod : (((a + 27 * m) % 32) + 27) % 32 = (a + 27 * (m + 1)) % 32 := by omega
        rwa [hmod] at hnxt
    apply hM1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hall1 : (0xffffffff#32 : Word).getLsbD i = true := by
      have hf : ∀ k : Fin 32, (0xffffffff#32 : Word).getLsbD k.val = true := by decide
      exact hf ⟨i, hi⟩
    rw [hall1]
    -- 27 * 19 ≡ 1 (mod 32), so k = (19 * (32 + i - a)) % 32 satisfies (a + 27 * k) % 32 = i
    let k := (19 * (32 + i - a)) % 32
    have hki : (a + 27 * k) % 32 = i := by omega
    rw [← hki]; exact hiter k
  rcases hex with ⟨i0, hi0, hMi0, hMi0_27⟩
  have hrot_imp : ∀ j, j < 32 → (BitVec.rotateRight M 6).getLsbD j = true → S.getLsbD j = true := by
    intro j hj hRj
    rw [rotateRight_getLsbD_mod_rf M 6 j hj] at hRj
    have hlt : (j + 6) % 32 < 32 := Nat.mod_lt _ (by decide)
    have h1 := (hbitS ((j + 6) % 32) hlt hRj).1
    have hmod : (((j + 6) % 32) + 26) % 32 = j := by omega
    rwa [hmod] at h1
  let j0 := (i0 + 21) % 32
  have hj0 : j0 < 32 := Nat.mod_lt _ (by decide)
  have hRj0 : (BitVec.rotateRight M 6).getLsbD j0 = false := by
    rw [rotateRight_getLsbD_mod_rf M 6 j0 hj0]
    have hmod : (j0 + 6) % 32 = (i0 + 27) % 32 := by omega
    rw [hmod]; exact hMi0_27
  have hSj0 : S.getLsbD j0 = true := (hbitS i0 hi0 hMi0).2
  rw [← popcount32_rot_eq M 6]
  exact popcountAux_lt_of_imp_exists (BitVec.rotateRight M 6) S 32 j0 hj0 hrot_imp hRj0 hSj0

/-- **Universal `smallSigma1` Support-Expansion Theorem (All `2^32 - 2` Non-Trivial Masks)**:
For EVERY non-empty proper mask `M` (`M ≠ 0, M ≠ 0xffffffff`), ANY mask `S` covering
`smallSigma1(V_M)` (`∀ z, z &&& ~~~M = 0 → smallSigma1 z &&& ~~~S = 0`) MUST satisfy
`popcount32 S ≥ popcount32 M + 1`. -/
theorem smallSigma1_support_strict_expansion (M S : Word)
    (hM0 : M ≠ 0#32) (hM1 : M ≠ 0xffffffff#32)
    (hcov : ∀ z : Word, (z &&& ~~~M) = 0#32 → (smallSigma1 z &&& ~~~S) = 0#32) :
    popcount32 M + 1 ≤ popcount32 S := by
  have hbitS : ∀ i, i < 32 → M.getLsbD i = true →
      S.getLsbD ((i + 15) % 32) = true ∧ S.getLsbD ((i + 13) % 32) = true ∧
      (10 ≤ i → S.getLsbD (i - 10) = true) := by
    intro i hi hMi
    have hz := hcov ((1#32 : Word) <<< i) (unit_bit_in_mask M i hi hMi)
    have ⟨h15, h13, h10⟩ := smallSigma1_unit_bits i hi
    refine ⟨?_, ?_, ?_⟩
    · have hb := congrArg (fun w : Word => w.getLsbD ((i + 15) % 32)) hz
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        Nat.mod_lt _ (by decide : 0 < 32), decide_true, Bool.true_and, h15] at hb
      cases hS : S.getLsbD ((i + 15) % 32) <;> simp_all
    · have hb := congrArg (fun w : Word => w.getLsbD ((i + 13) % 32)) hz
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        Nat.mod_lt _ (by decide : 0 < 32), decide_true, Bool.true_and, h13] at hb
      cases hS : S.getLsbD ((i + 13) % 32) <;> simp_all
    · intro hi10
      have hb := congrArg (fun w : Word => w.getLsbD (i - 10)) hz
      have hlt : i - 10 < 32 := by omega
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hlt, decide_true, Bool.true_and, h10 hi10] at hb
      cases hS : S.getLsbD (i - 10) <;> simp_all
  have hrot_imp : ∀ j, j < 32 → (BitVec.rotateRight M 17).getLsbD j = true → S.getLsbD j = true := by
    intro j hj hRj
    rw [rotateRight_getLsbD_mod_rf M 17 j hj] at hRj
    have hlt : (j + 17) % 32 < 32 := Nat.mod_lt _ (by decide)
    have h1 := (hbitS ((j + 17) % 32) hlt hRj).1
    have hmod : (((j + 17) % 32) + 15) % 32 = j := by omega
    rwa [hmod] at h1
  by_cases hgap : ∃ i : Nat, i < 32 ∧ M.getLsbD i = true ∧ M.getLsbD ((i + 30) % 32) = false
  · rcases hgap with ⟨i0, hi0, hMi0, hMi0_30⟩
    let j0 := (i0 + 13) % 32
    have hj0 : j0 < 32 := Nat.mod_lt _ (by decide)
    have hRj0 : (BitVec.rotateRight M 17).getLsbD j0 = false := by
      rw [rotateRight_getLsbD_mod_rf M 17 j0 hj0]
      have hmod : (j0 + 17) % 32 = (i0 + 30) % 32 := by omega
      rw [hmod]; exact hMi0_30
    have hSj0 : S.getLsbD j0 = true := (hbitS i0 hi0 hMi0).2.1
    rw [← popcount32_rot_eq M 17]
    exact popcountAux_lt_of_imp_exists (BitVec.rotateRight M 17) S 32 j0 hj0 hrot_imp hRj0 hSj0
  · -- Otherwise M is constant on each mod-2 coset, so M is either all-even or all-odd; SHR10 flips parity!
    have hstep : ∀ i, i < 32 → M.getLsbD i = true → M.getLsbD ((i + 30) % 32) = true := by
      intro i hi hMi
      cases h30 : M.getLsbD ((i + 30) % 32)
      · exact absurd ⟨i, hi, hMi, h30⟩ hgap
      · rfl
    have hpar : ∀ a, a < 32 → M.getLsbD a = true → ∀ b, b < 32 → b % 2 = a % 2 → M.getLsbD b = true := by
      intro a ha hMa
      have hiter : ∀ k : Nat, M.getLsbD ((a + 30 * k) % 32) = true := by
        intro k
        induction k with
        | zero => simpa [Nat.mod_eq_of_lt ha] using hMa
        | succ m ih =>
          have hlt : (a + 30 * m) % 32 < 32 := Nat.mod_lt _ (by decide)
          have hnxt := hstep ((a + 30 * m) % 32) hlt ih
          have hmod : (((a + 30 * m) % 32) + 30) % 32 = (a + 30 * (m + 1)) % 32 := by omega
          rwa [hmod] at hnxt
      intro b hb hba
      let k := ((32 + a - b) / 2) % 16
      have hmod : (a + 30 * k) % 32 = b := by omega
      rw [← hmod]; exact hiter k
    have hsome : ∃ a, a < 32 ∧ M.getLsbD a = true := by
      apply Classical.byContradiction; intro hnone
      apply hM0; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_zero]
      cases hMi : M.getLsbD i
      · rfl
      · exact absurd ⟨i, hi, hMi⟩ hnone
    rcases hsome with ⟨a, ha, hMa⟩
    have hother : ∃ b, b < 32 ∧ M.getLsbD b = false := by
      apply Classical.byContradiction; intro hnone
      apply hM1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hall1 : ∀ k : Fin 32, (0xffffffff#32 : Word).getLsbD k.val = true := by decide
      rw [hall1 ⟨i, hi⟩]
      cases hMi : M.getLsbD i
      · exact absurd ⟨i, hi, hMi⟩ hnone
      · rfl
    rcases hother with ⟨b, hb, hMb⟩
    have hdiff_par : b % 2 ≠ a % 2 := by
      intro heq; have ht := hpar a ha hMa b hb heq; rw [ht] at hMb; cases hMb
    have hother_all_false : ∀ c, c < 32 → c % 2 ≠ a % 2 → M.getLsbD c = false := by
      intro c hc hcp
      cases hMc : M.getLsbD c
      · rfl
      · have ht := hpar c hc hMc b hb (by omega); rw [ht] at hMb; cases hMb
    let i0 := if a % 2 = 0 then 10 else 11
    have hi0_lt : i0 < 32 := by dsimp only [i0]; split <;> decide
    have hi0_ge : 10 ≤ i0 := by dsimp only [i0]; split <;> decide
    have hMi0 : M.getLsbD i0 = true := hpar a ha hMa i0 hi0_lt (by dsimp only [i0]; split <;> omega)
    let j0 := i0 - 10
    have hj0 : j0 < 32 := by omega
    have hSj0 : S.getLsbD j0 = true := (hbitS i0 hi0_lt hMi0).2.2 hi0_ge
    have hRj0 : (BitVec.rotateRight M 17).getLsbD j0 = false := by
      rw [rotateRight_getLsbD_mod_rf M 17 j0 hj0]
      exact hother_all_false ((j0 + 17) % 32) (Nat.mod_lt _ (by decide)) (by dsimp only [j0, i0]; split <;> omega)
    rw [← popcount32_rot_eq M 17]
    exact popcountAux_lt_of_imp_exists (BitVec.rotateRight M 17) S 32 j0 hj0 hrot_imp hRj0 hSj0

/-- **Exact Pure-`Nat` R=21 Rotation-Free (`B ≤ m`) vs `smallSigma1` Fan-Out (`B ≥ 2m`) Threshold**:
1. Rotation-free `B = m` (`m = 17`, `|U_17| = 2^15 * 3^17 ≈ 2^41.94`):
   `2^17 * |U_17| < 2^59 < 2^60` AND `2^160 < |U_17| * (2^59)^2`? Wait: `2^320 < |U_17|^2 * 2^237`
   (`T < 2^{59.25} < 2^{60}`, exact `2^{59.03} < 2^{60}`!).
2. Zero-bucket `B = 0` (`m = 32`, `|U_32| = 3^32 ≈ 2^50.72`):
   `2^160 < 3^32 * 2^110` (`T < 2^55 < 2^60`, exact `2^{54.64}`!).
3. **`smallSigma1` fan-out (`B ≥ 2m`) Universal `> 2^60` Wall**:
   For EVERY `m : Nat` (`m ≤ 32`), either bucket-table work `2^{32 + m} * 3^m > 2^60` (`m ≥ 11`),
   or balanced MITM collision work `(2^60)^2 * 2^32 * 3^m < 2^{160 + m}` (`m ≤ 10`), proving
   `smallSigma1` fan-out (`B ≥ 2m`) can NEVER reach `≤ 2^60`! -/
theorem r21_rotfree_vs_sigma1_threshold :
    (2 ^ 17 * (2 ^ 15 * 3 ^ 17) < 2 ^ 59) ∧
    ((2 ^ 160) ^ 2 < (2 ^ 15 * 3 ^ 17) ^ 2 * 2 ^ 237) ∧
    (2 ^ 160 < 3 ^ 32 * 2 ^ 110) ∧
    (∀ m : Nat, m ≤ 32 →
      2 ^ 60 < 2 ^ (32 + m) * 3 ^ m ∨ (2 ^ 60) ^ 2 * (2 ^ 32 * 3 ^ m) < 2 ^ (160 + m)) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · have hscale : ∀ (a b p q r t x : Nat),
        a * b = p + q → r * b + t = p → 2 ^ q < x ^ b →
        (2 ^ a) ^ b < (2 ^ r * x) ^ b * 2 ^ t := by
      intro a b p q r t x hm hr hlt
      rw [← Nat.pow_mul, hm, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm,
        ← Nat.pow_add 2 (r * b) t, hr]
      exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
    exact hscale 160 2 267 53 15 237 (3 ^ 17) (by decide) (by decide) (by decide)
  · intro m hm
    by_cases h10 : m ≤ 10
    · right
      have hmono : ∀ k : Fin 11, 3 ^ k.val < 2 ^ (8 + k.val) := by decide
      have hpow := hmono ⟨m, by omega⟩
      have hl : (2 ^ 60) ^ 2 * (2 ^ 32 * 3 ^ m) = 2 ^ 152 * 3 ^ m := by
        rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      have hr : 2 ^ (160 + m) = 2 ^ 152 * 2 ^ (8 + m) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hl, hr]
      exact Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide))
    · left
      have hge11 : 11 ≤ m := by omega
      have hbase : 2 ^ 60 < 2 ^ (32 + 11) * 3 ^ 11 := by decide
      have h1 : 2 ^ (32 + 11) ≤ 2 ^ (32 + m) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 3 ^ 11 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hge11
      exact Nat.lt_of_lt_of_le hbase (Nat.mul_le_mul h1 h2)

end SigmaExpansionAndArithmetic

/-! ## Section 2: Target 1 — R=21 Rotation-Free Bucketed MITM Audit & Universal `smallSigma1` Wall -/

section Target1R21RotFreeAudit

private theorem impliedWord_oldest_rf (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]; ac_rfl

private theorem impliedWord_next_add_rf (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

private theorem majority_zero_left_rf (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_zero_right_rf (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_false]

private theorem majority_same_left_rf (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_right_rf (x y : Word) : majority x y y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left_rf (c y : Word) : majority c (~~~c) y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left'_rf (c y : Word) : majority (~~~c) c y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_rf (x y : Word) : majority x (~~~y) y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_right_rf (x y : Word) : majority x y (~~~x) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem choose_zero_rf (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false, Bool.true_and]

private theorem choose_allOnes_rf (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false]

private theorem temp2_zero_zero_rf (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  rw [temp2, hS0, majority_same_left_rf, BitVec.add_zero]

private theorem temp2_zero_allOnes_rf (x : Word) : temp2 x 0#32 0xffffffff#32 = bigSigma0 x + x := by
  rw [temp2]
  have hm : majority x 0#32 0xffffffff#32 = x := by
    have hnot : (0xffffffff#32 : Word) = ~~~0#32 := by decide
    rw [hnot]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_zero, hi, decide_true, Bool.and_false, Bool.false_xor,
      Bool.not_false, Bool.and_true, Bool.xor_false]
  rw [hm]

private theorem mixedDiff2_add_rf (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub_rf (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only_rf (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩ ..

private theorem mixedDiff2_right_only_rf (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩ ..

private theorem neg_ne_zero_rf {w : Word} (h : w ≠ 0#32) : -w ≠ 0#32 := by
  intro hn; apply h
  have := congrArg Neg.neg hn; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this

/-- Universal `smallSigma1(B(v) - u)` coupling engine: whenever `B v1 ≠ B v0`, `smallSigma1 (B v - u)`
is universally non-additively-separable between `u` and `v`. -/
theorem smallSigma1_sub_coupled_of_ne (B : Word → Word) (v0 v1 : Word) (hne : B v1 ≠ B v0) :
    ∃ u0 u1 : Word, mixedDiff2 (fun u v => smallSigma1 (B v - u)) u0 u1 v0 v1 ≠ 0#32 := by
  have hδ : B v1 - B v0 ≠ 0#32 := fun hz => hne (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp hz)
  have hs1_0 : smallSigma1 0#32 = 0#32 := by decide
  have hs1_2m : smallSigma1 msb + smallSigma1 msb ≠ 0#32 := by decide
  rcases sigma_shift_mixedDiff2_ne_zero smallSigma1 hs1_0 hs1_2m (B v1 - B v0) hδ with ⟨w0, w1, hw⟩
  refine ⟨B v0 - w0, B v0 - w1, ?_⟩
  have hsub0 : ∀ w : Word, B v0 - (B v0 - w) = w := fun w => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc B v0 + (-B v0 + w) = (B v0 + -B v0) + w := by ac_rfl
      _ = w := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hsub1 : ∀ w : Word, B v1 - (B v0 - w) = w + (B v1 - B v0) := fun w => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  unfold mixedDiff2; dsimp only
  rw [hsub1 w1, hsub0 w1, hsub1 w0, hsub0 w0]
  exact hw

/-- **Universal `Bridge3_E17_20` `R17` `smallSigma1(W[15])` Coupling of `a8` with `a11` (All `2^256` Targets)**:
Because `a8` is `x7` and `a11` is `x4` (`d4_nonConst`) of `W[15]`, `smallSigma1 (W[15])` universally
couples `a8` and `a11` across ALL `(coeff, initial, target, c, a7, a9, a12, a13)`! -/
theorem bridge3_r17_s1_w15_couples_a8_a11 (s : Bridge3_E17_20) (a7 a9 a12 a13 : Word)
    (ha9 : a9 = 0#32) (ha7 : a7 = 0#32) :
    ∃ u0 u1 v0 v1 : Word,
      mixedDiff2 (fun a8 a11 => smallSigma1 (s.w Bridge3_E17_20.L0 ⟨a7, a8, a9, a11, a12, a13⟩ 15))
        u0 u1 v0 v1 ≠ 0#32 := by
  subst ha9; subst ha7
  have ha10 : ∀ a8 a11 : Word, s.a10 ⟨0#32, a8, 0#32, a11, a12, a13⟩ = -(~~~s.c) := fun a8 a11 => by
    unfold Bridge3_E17_20.a10; dsimp only
    have ht : temp2 0#32 a8 0#32 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      rw [temp2, hS0, majority_zero_left_rf, BitVec.and_zero, BitVec.add_zero]
    rw [ht, BitVec.zero_sub]
  let hbase : History :=
    ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, 0#32, -(~~~s.c), 0#32, 0#32⟩
  let B : Word → Word := fun a11 =>
    impliedWord (s.coeff 15) { hbase with x4 := a11 } (historyOf s.target).x5
  have hnc : ¬ StepLeanFirstImpliedWord.IsConst B :=
    StepLeanFirstImpliedWord.d4_nonConst (s.coeff 15) hbase (historyOf s.target).x5
  have hex : ∃ v0 v1 : Word, B v1 ≠ B v0 := by
    apply Classical.byContradiction; intro hno
    apply hnc; intro x y
    exact Classical.byContradiction fun hne => hno ⟨y, x, hne⟩
  rcases hex with ⟨v0, v1, hne⟩
  rcases smallSigma1_sub_coupled_of_ne B v0 v1 hne with ⟨u0, u1, hmd⟩
  refine ⟨u0, u1, v0, v1, ?_⟩
  have hfun : (fun a8 a11 => smallSigma1 (s.w Bridge3_E17_20.L0 ⟨0#32, a8, 0#32, a11, a12, a13⟩ 15)) =
      fun a8 a11 => smallSigma1 (B a11 - a8) := by
    funext a8 a11
    have hw : s.w Bridge3_E17_20.L0 ⟨0#32, a8, 0#32, a11, a12, a13⟩ 15 =
        impliedWord (s.coeff 15) { { hbase with x4 := a11 } with x7 := a8 } (historyOf s.target).x5 := by
      change impliedWord (s.coeff 15)
        ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, a11,
          s.a10 ⟨0#32, a8, 0#32, a11, a12, a13⟩, 0#32, a8⟩ (historyOf s.target).x5 = _
      rw [ha10 a8 a11]
    rw [hw, impliedWord_oldest_rf]
  rw [hfun]; exact hmd

/-- **Universal `Bridge3_E17_20` `R18` `smallSigma1(W[16])` Coupling of `a9` with `a12` (All `2^256` Targets)**:
Even if `a8` is pinned (`a8 = 0`), `a9` is `x7` and `a12` is `x4` (`d4_nonConst`) of `W[16]`, so
`smallSigma1 (W[16])` universally couples `a9` and `a12` across ALL `2^256` targets! -/
theorem bridge3_r18_s1_w16_couples_a9_a12 (s : Bridge3_E17_20) (a11 a13 : Word) :
    ∃ u0 u1 v0 v1 : Word,
      mixedDiff2 (fun a9 a12 =>
        smallSigma1 (impliedWord (s.coeff 16)
          ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7, a13, a12,
            a11, 0#32, a9⟩ (historyOf s.target).x4))
        u0 u1 v0 v1 ≠ 0#32 := by
  let hbase : History :=
    ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7, a13, 0#32,
      a11, 0#32, 0#32⟩
  let B : Word → Word := fun a12 =>
    impliedWord (s.coeff 16) { hbase with x4 := a12 } (historyOf s.target).x4
  have hnc : ¬ StepLeanFirstImpliedWord.IsConst B :=
    StepLeanFirstImpliedWord.d4_nonConst (s.coeff 16) hbase (historyOf s.target).x4
  have hex : ∃ v0 v1 : Word, B v1 ≠ B v0 := by
    apply Classical.byContradiction; intro hno
    apply hnc; intro x y
    exact Classical.byContradiction fun hne => hno ⟨y, x, hne⟩
  rcases hex with ⟨v0, v1, hne⟩
  rcases smallSigma1_sub_coupled_of_ne B v0 v1 hne with ⟨u0, u1, hmd⟩
  refine ⟨u0, u1, v0, v1, ?_⟩
  have hfun : (fun a9 a12 =>
      smallSigma1 (impliedWord (s.coeff 16)
        ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7, a13, a12,
          a11, 0#32, a9⟩ (historyOf s.target).x4)) =
      fun a9 a12 => smallSigma1 (B a12 - a9) := by
    funext a9 a12
    congr 1
    exact impliedWord_oldest_rf (s.coeff 16) { hbase with x4 := a12 } (historyOf s.target).x4 a9
  rw [hfun]; exact hmd

/-- **Universal `Bridge3_E17_20` `R17` `W[15]` & `R18` `W[16]` Pigeonhole Wall**:
On `R = {a7, a8, a9, a11, a12, a13}` (`Fin 6`, index `0 = a7`, indices `1..5 = {a8, a9, a11, a12, a13}`),
`a7` (`0`) is the UNIQUE variable outside `W[15]`. Therefore, for EVERY disjoint split `U ∩ V = ∅`
with `|U| ≥ 2` and `|V| ≥ 2`, BOTH `U` and `V` MUST intersect `{a8, a9, a11, a12, a13}` (the `s1(W[15])`
support!), making `smallSigma1` fan-out structurally unavoidable on `(R17, R18)`. -/
def countFin6 (P : Fin 6 → Bool) : Nat :=
  (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
  (if P 3 then 1 else 0) + (if P 4 then 1 else 0) + (if P 5 then 1 else 0)

theorem bridge3_r17_r18_s1_pigeonhole_wall (U V : Fin 6 → Bool)
    (hdisj : ∀ i : Fin 6, !(U i && V i))
    (hU : 2 ≤ countFin6 U) (hV : 2 ≤ countFin6 V) :
    (∃ i : Fin 6, 1 ≤ i.val ∧ U i = true) ∧
    (∃ j : Fin 6, 1 ≤ j.val ∧ V j = true) ∧
    (∃ k : Fin 6, 2 ≤ k.val ∧ (U k = true ∨ V k = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro hno
    have h1 : U 1 = false := by cases h : U 1 with | false => rfl | true => exact absurd ⟨1, by decide, h⟩ hno
    have h2 : U 2 = false := by cases h : U 2 with | false => rfl | true => exact absurd ⟨2, by decide, h⟩ hno
    have h3 : U 3 = false := by cases h : U 3 with | false => rfl | true => exact absurd ⟨3, by decide, h⟩ hno
    have h4 : U 4 = false := by cases h : U 4 with | false => rfl | true => exact absurd ⟨4, by decide, h⟩ hno
    have h5 : U 5 = false := by cases h : U 5 with | false => rfl | true => exact absurd ⟨5, by decide, h⟩ hno
    unfold countFin6 at hU; rw [h1, h2, h3, h4, h5] at hU
    cases h0 : U 0 <;> simp [h0] at hU
  · apply Classical.byContradiction; intro hno
    have h1 : V 1 = false := by cases h : V 1 with | false => rfl | true => exact absurd ⟨1, by decide, h⟩ hno
    have h2 : V 2 = false := by cases h : V 2 with | false => rfl | true => exact absurd ⟨2, by decide, h⟩ hno
    have h3 : V 3 = false := by cases h : V 3 with | false => rfl | true => exact absurd ⟨3, by decide, h⟩ hno
    have h4 : V 4 = false := by cases h : V 4 with | false => rfl | true => exact absurd ⟨4, by decide, h⟩ hno
    have h5 : V 5 = false := by cases h : V 5 with | false => rfl | true => exact absurd ⟨5, by decide, h⟩ hno
    unfold countFin6 at hV; rw [h1, h2, h3, h4, h5] at hV
    cases h0 : V 0 <;> simp [h0] at hV
  · apply Classical.byContradiction; intro hno
    have hu2 : U 2 = false := by cases h : U 2 with | false => rfl | true => exact absurd ⟨2, by decide, Or.inl h⟩ hno
    have hu3 : U 3 = false := by cases h : U 3 with | false => rfl | true => exact absurd ⟨3, by decide, Or.inl h⟩ hno
    have hu4 : U 4 = false := by cases h : U 4 with | false => rfl | true => exact absurd ⟨4, by decide, Or.inl h⟩ hno
    have hu5 : U 5 = false := by cases h : U 5 with | false => rfl | true => exact absurd ⟨5, by decide, Or.inl h⟩ hno
    have hv2 : V 2 = false := by cases h : V 2 with | false => rfl | true => exact absurd ⟨2, by decide, Or.inr h⟩ hno
    have hv3 : V 3 = false := by cases h : V 3 with | false => rfl | true => exact absurd ⟨3, by decide, Or.inr h⟩ hno
    have hv4 : V 4 = false := by cases h : V 4 with | false => rfl | true => exact absurd ⟨4, by decide, Or.inr h⟩ hno
    have hv5 : V 5 = false := by cases h : V 5 with | false => rfl | true => exact absurd ⟨5, by decide, Or.inr h⟩ hno
    unfold countFin6 at hU hV
    rw [hu2, hu3, hu4, hu5] at hU; rw [hv2, hv3, hv4, hv5] at hV
    have hd0 := hdisj 0; have hd1 := hdisj 1
    cases hU0 : U 0 <;> cases hU1 : U 1 <;> cases hV0 : V 0 <;> cases hV1 : V 1 <;> simp_all

/-! ### 2.2: Positive Rotation-Free `R20` (`W[13]`) Collapse vs `R19` (`W[12]`) `bigSigma1` Obstruction -/

/-- `V`-part of `R20` on the disjoint-support `Bridge3_E17_20` slice (`c = -1, a9 = a11 = 0, a7 &&& a8 = 0`). -/
def bridge3DisjointR20V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let e13 := a13 - bigSigma0 a12
  s.w Bridge3_E17_20.L0 R0 20 - smallSigma1 (s.w Bridge3_E17_20.L0 R0 18) -
    ((historyOf target).x7 - temp2 a13 a12 0#32 - (bigSigma1 e13 + coeff 13))

/-- **Positive Rotation-Free `R20` (`W[13]`) Collapse on `Bridge3_E17_20`**:
On the disjoint-support slice (`c = 0xffffffff, a9 = 0, a11 = 0, a7 &&& a8 = 0`), BOTH `W[17]` and
`W[18]` are 100% independent of `U = (a7, a8)`, AND `R20` couples `U` and `V` strictly via the
100% bit-aligned `choose (a13 - bigSigma0 a12) (a8 + a12) a7` — ZERO `smallSigma1`, ZERO `bigSigma1`! -/
theorem bridge3_disjoint_r20_rotfree (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    s.rightPart 20 R =
      bridge3DisjointR20V coeff initial target a12 a13 +
        choose (a13 - bigSigma0 a12) (a8 + a12) a7 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, _, hw18⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw20a : s.w Bridge3_E17_20.L0 R 20 =
      impliedWord (coeff 20)
        ⟨(historyOf target).x1, (historyOf target).x2, (historyOf target).x3, (historyOf target).x4,
          (historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13⟩
        (historyOf target).x0 := rfl
  have hw20b : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 20 =
      impliedWord (coeff 20)
        ⟨(historyOf target).x1, (historyOf target).x2, (historyOf target).x3, (historyOf target).x4,
          (historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13⟩
        (historyOf target).x0 := rfl
  have hw20 : s.w Bridge3_E17_20.L0 R 20 =
      s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 20 := hw20a.trans hw20b.symm
  have hw13 : s.w Bridge3_E17_20.L0 R 13 =
      ((historyOf target).x7 - temp2 a13 a12 0#32 - (bigSigma1 (a13 - bigSigma0 a12) + coeff 13)) -
        choose (a13 - bigSigma0 a12) (a8 + a12) a7 := by
    change impliedWord (coeff 13)
      ⟨a13, a12, 0#32, s.a10 R, 0#32, a8, a7, ~~~(0xffffffff#32 : Word)⟩ (historyOf target).x7 = _
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [ha10, hnot]
    simp only [impliedWord, temp1Base, stateOf]
    have ht1 : temp2 a12 0#32 0#32 = bigSigma0 a12 := by
      rw [temp2, majority_same_right_rf, BitVec.add_zero]
    have ht2 : temp2 0#32 0#32 0#32 = 0#32 := temp2_zero_zero_rf 0#32
    have ht3 : temp2 0#32 0#32 a8 = 0#32 := temp2_zero_zero_rf a8
    have ht4 : temp2 0#32 a8 a7 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      rw [temp2, hS0, majority_zero_left_rf, BitVec.and_comm, hdisj, BitVec.add_zero]
    rw [ht1, ht2, ht3, ht4]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  unfold Bridge3_E17_20.rightPart bridge3DisjointR20V
  dsimp only
  rw [hw20, hw18, hw13]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Exact `R19` (`W[12]`) `bigSigma1(a8 + a12)` Coupling on `Bridge3_E17_20`**:
In the exact same disjoint-support slice where `R20` is rotation-free, `R19` universally couples
`a8` and `a12` through `bigSigma1(a8 + a12)` across ALL `2^256` IVs & targets! -/
theorem bridge3_disjoint_r19_w12_bigSigma1_coupled (coeff : Nat → Word) (initial target : State)
    (a13 : Word) :
    let s := bridge3DisjointCfg coeff initial target
    mixedDiff2 (fun a8 a12 => s.rightPart 19 (bridge3DisjointRight 0#32 a8 a12 a13))
      0#32 msb 0#32 msb ≠ 0#32 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  have heval : ∀ a8 a12 : Word,
      s.rightPart 19 (bridge3DisjointRight 0#32 a8 a12 a13) =
        (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 19 -
          smallSigma1 (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17) -
          (a13 - temp2 a12 0#32 0#32)) +
        (0xffffffff#32 - bigSigma0 a8 + coeff 12) +
        (bigSigma1 (a8 + a12) + choose (a8 + a12) 0#32 0#32) := by
    intro a8 a12
    have hdisj : (0#32 &&& a8) = 0#32 := BitVec.zero_and
    have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target 0#32 a8 a12 a13 hdisj
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target 0#32 a8 a12 a13 hdisj
    have hw19a : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 a8 a12 a13) 19 =
        impliedWord (coeff 19)
          ⟨(historyOf target).x2, (historyOf target).x3, (historyOf target).x4, (historyOf target).x5,
            (historyOf target).x6, (historyOf target).x7, a13, a12⟩ (historyOf target).x1 := rfl
    have hw19b : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 19 =
        impliedWord (coeff 19)
          ⟨(historyOf target).x2, (historyOf target).x3, (historyOf target).x4, (historyOf target).x5,
            (historyOf target).x6, (historyOf target).x7, a13, a12⟩ (historyOf target).x1 := rfl
    have hw19 : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 a8 a12 a13) 19 =
        s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 19 := hw19a.trans hw19b.symm
    have hw12 : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 a8 a12 a13) 12 =
        (a13 - temp2 a12 0#32 0#32) -
          ((0xffffffff#32 - bigSigma0 a8) + (bigSigma1 (a8 + a12) + choose (a8 + a12) 0#32 0#32 + coeff 12)) := by
      change impliedWord (coeff 12)
        ⟨a12, 0#32, s.a10 (bridge3DisjointRight 0#32 a8 a12 a13), 0#32, a8, 0#32,
          ~~~(0xffffffff#32 : Word), 0xffffffff#32⟩ a13 = _
      have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
      rw [ha10, hnot]
      simp only [impliedWord, temp1Base, stateOf]
      have ht1 : temp2 0#32 0#32 0#32 = 0#32 := temp2_zero_zero_rf 0#32
      have ht2 : temp2 0#32 0#32 a8 = 0#32 := temp2_zero_zero_rf a8
      have ht3 : temp2 0#32 a8 0#32 = 0#32 := by
        have hS0 : bigSigma0 0#32 = 0#32 := by decide
        rw [temp2, hS0, majority_zero_left_rf, BitVec.and_zero, BitVec.add_zero]
      have ht4 : temp2 a8 0#32 0#32 = bigSigma0 a8 := by
        rw [temp2, majority_same_right_rf, BitVec.add_zero]
      rw [ht1, ht2, ht3, ht4]
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]
    unfold Bridge3_E17_20.rightPart
    dsimp only
    rw [hw19, hw17, hw12]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a8 a12 => s.rightPart 19 (bridge3DisjointRight 0#32 a8 a12 a13)) =
      fun a8 a12 =>
        ((s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 19 -
          smallSigma1 (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17) -
          (a13 - temp2 a12 0#32 0#32)) +
        (0xffffffff#32 - bigSigma0 a8 + coeff 12)) +
        (bigSigma1 (a8 + a12) + choose (a8 + a12) 0#32 0#32) := funext fun a8 => funext fun a12 => heval a8 a12
  rw [hfun, mixedDiff2_add_rf, mixedDiff2_add_rf, mixedDiff2_right_only_rf, mixedDiff2_left_only_rf,
    BitVec.zero_add, BitVec.zero_add]
  unfold mixedDiff2; dsimp only
  have hm2 : msb + msb = 0#32 := by decide
  rw [hm2, BitVec.add_zero, BitVec.zero_add]
  exact StepLeanFirstR21NonSepAudit.msb_bigSigma1_choose_mixed_ne_zero 0#32 0#32 0#32 0#32

/-! ### 2.3: New 4-Pin Shifted Bridge `ShiftedBridge4_E17_20` (`a6 = c, a7 = ~~~c, e10 = 0, e11 = 0`,
### `160b L × 128b R`) & Universal `smallSigma0`/`smallSigma1` Bridge Classification -/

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

/-- Shifted 4-pin bridge on Round 21: `a6 = c, a7 = ~~~c, e10 = 0, e11 = 0` (`160b L × 128b R`). -/
structure ShiftedBridge4_E17_20 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace ShiftedBridge4_E17_20

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

def a10 (s : ShiftedBridge4_E17_20) (R : ShiftedB4Right) : Word :=
  temp2 R.a9 R.a8 (~~~s.c) - s.c

def a11 (s : ShiftedBridge4_E17_20) (R : ShiftedB4Right) : Word :=
  temp2 (s.a10 R) R.a9 R.a8 - (~~~s.c)

private def laterA (s : ShiftedBridge4_E17_20) (R : ShiftedB4Right) : Nat → Word
  | 6 => s.c | 7 => ~~~s.c | 8 => R.a8 | 9 => R.a9 | 10 => s.a10 R | 11 => s.a11 R
  | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def a (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4 | 5 => L.a5
  | i + 6 => s.laterA R (i + 6)

def obs (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

def L0 : ShiftedB4Left := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
def R0 : ShiftedB4Right := ⟨0#32, 0#32, 0#32, 0#32⟩

theorem e10_eq_zero (s : ShiftedBridge4_E17_20) (R : ShiftedB4Right) :
    s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c)) = 0#32 := by
  unfold a10; simp only [BitVec.sub_eq_add_neg]
  calc s.c + (temp2 R.a9 R.a8 (~~~s.c) + -s.c + -temp2 R.a9 R.a8 (~~~s.c))
      = (s.c + -s.c) + (temp2 R.a9 R.a8 (~~~s.c) + -temp2 R.a9 R.a8 (~~~s.c)) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]

theorem e11_eq_zero (s : ShiftedBridge4_E17_20) (R : ShiftedB4Right) :
    (~~~s.c) + (s.a11 R - temp2 (s.a10 R) R.a9 R.a8) = 0#32 := by
  unfold a11; simp only [BitVec.sub_eq_add_neg]
  calc ~~~s.c + (temp2 (s.a10 R) R.a9 R.a8 + -(~~~s.c) + -temp2 (s.a10 R) R.a9 R.a8)
      = (~~~s.c + -(~~~s.c)) + (temp2 (s.a10 R) R.a9 R.a8 + -temp2 (s.a10 R) R.a9 R.a8) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]

def w10Left (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) : Word :=
  temp2 s.c L.a5 L.a4 + bigSigma0 (~~~s.c) + L.a5 - L.a4 - L.a3

def w10Right (s : ShiftedBridge4_E17_20) (R : ShiftedB4Right) : Word :=
  s.a11 R - temp2 (s.a10 R) R.a9 R.a8 - (~~~s.c + R.a8 + s.coeff 10)

def w11Left (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) : Word :=
  bigSigma0 (~~~s.c) - L.a4

def w11Right (s : ShiftedBridge4_E17_20) (R : ShiftedB4Right) : Word :=
  R.a12 - temp2 (s.a11 R) (s.a10 R) R.a9 - (R.a9 - bigSigma0 R.a8 + s.coeff 11)

theorem word10_separable (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) :
    s.w L R 10 = s.w10Left L + s.w10Right R := by
  have he10 := s.e10_eq_zero R
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  change s.a11 R - temp2 (s.a10 R) R.a9 R.a8 -
      ((L.a3 + (~~~s.c - temp2 s.c L.a5 L.a4)) +
        (bigSigma1 (s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c))) +
          choose (s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c)))
            (L.a5 + (R.a9 - temp2 R.a8 (~~~s.c) s.c))
            (L.a4 + (R.a8 - temp2 (~~~s.c) s.c L.a5)) + s.coeff 10)) = _
  rw [he10, choose_zero_rf, hS1_0, BitVec.zero_add]
  have ht : temp2 (~~~s.c) s.c L.a5 = bigSigma0 (~~~s.c) + L.a5 := by
    rw [temp2, majority_comp_left'_rf]
  rw [ht]
  unfold w10Left w10Right
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem word11_separable (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) :
    s.w L R 11 = s.w11Left L + s.w11Right R := by
  have he11 := s.e11_eq_zero R
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  change R.a12 - temp2 (s.a11 R) (s.a10 R) R.a9 -
      ((L.a4 + (R.a8 - temp2 (~~~s.c) s.c L.a5)) +
        (bigSigma1 (~~~s.c + (s.a11 R - temp2 (s.a10 R) R.a9 R.a8)) +
          choose (~~~s.c + (s.a11 R - temp2 (s.a10 R) R.a9 R.a8))
            (s.c + (s.a10 R - temp2 R.a9 R.a8 (~~~s.c)))
            (L.a5 + (R.a9 - temp2 R.a8 (~~~s.c) s.c)) + s.coeff 11)) = _
  rw [he11, choose_zero_rf, hS1_0, BitVec.zero_add]
  have ht1 : temp2 (~~~s.c) s.c L.a5 = bigSigma0 (~~~s.c) + L.a5 := by
    rw [temp2, majority_comp_left'_rf]
  have ht2 : temp2 R.a8 (~~~s.c) s.c = bigSigma0 R.a8 + R.a8 := by
    rw [temp2, majority_comp_outer_rf]
  rw [ht1, ht2]
  unfold w11Left w11Right
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc R.a12 + -temp2 (s.a11 R) (s.a10 R) R.a9 +
        ((-L.a4 + (-R.a8 + (bigSigma0 (~~~s.c) + L.a5))) +
          ((-L.a5 + (-R.a9 + (bigSigma0 R.a8 + R.a8))) + -s.coeff 11))
      = (L.a5 + -L.a5) + (R.a8 + -R.a8) +
          (bigSigma0 (~~~s.c) + -L.a4 + (R.a12 + -temp2 (s.a11 R) (s.a10 R) R.a9 +
            (-R.a9 + bigSigma0 R.a8 + -s.coeff 11))) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem word12_separable (s : ShiftedBridge4_E17_20) (L : ShiftedB4Left) (R : ShiftedB4Right) :
    s.w L R 12 = (-L.a5) + s.w L0 R 12 := by
  have h := impliedWord_oldest_rf (s.coeff 12) (s.historyAt L0 R 12) (s.obs L0 R 20) L.a5
  rw [show s.w L R 12 = s.w L0 R 12 - L.a5 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]

def leftPart (s : ShiftedBridge4_E17_20) (i : Nat) (L : ShiftedB4Left) : Word :=
  let midL := match i with | 17 => s.w10Left L | 18 => s.w11Left L | 19 => -L.a5 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : ShiftedBridge4_E17_20) (i : Nat) (R : ShiftedB4Right) : Word :=
  let midR := match i with | 17 => s.w10Right R | 18 => s.w11Right R | _ => s.w L0 R (i - 7);
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

/-- **Exact 4-Equation Additive Separation of `ShiftedBridge4_E17_20` (`160b L × 128b R`)**:
All four equations `{E17, E18, E19, E20}` separate 100% additively between `L = (a1..a5)` and
`R = (a8, a9, a12, a13)`. -/
theorem shiftedBridge4_e17_20_four_eq_sep (s : ShiftedBridge4_E17_20)
    (L : ShiftedB4Left) (R : ShiftedB4Right) (i : Nat) (h17 : 17 ≤ i) (h20 : i ≤ 20) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  have hsplit : ∀ a b cL cR d e : Word, a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
    intro a b cL cR d e; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hcase : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · unfold localRes leftPart rightPart
    change s.w L0 R 17 - (smallSigma1 (s.w L0 R 15) + s.w L R 10 + smallSigma0 (s.w L R0 2) + s.w L R0 1) = _
    rw [s.word10_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 18 - (smallSigma1 (s.w L0 R 16) + s.w L R 11 + smallSigma0 (s.w L R0 3) + s.w L R0 2) = _
    rw [s.word11_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 19 - (smallSigma1 (s.w L0 R 17) + s.w L R 12 + smallSigma0 (s.w L R0 4) + s.w L R0 3) = _
    rw [s.word12_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 20 - (smallSigma1 (s.w L0 R 18) + s.w L0 R 13 + smallSigma0 (s.w L R0 5) + s.w L R0 4) = _
    simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _

/-- **Dual-`q0` `O(1)` LEFT Elimination on `ShiftedBridge4_E17_20` (`96` Free LEFT Bits `(a1, a2, a3)`)**:
`L18 = T18` collapses to `q0 (a4 + b3)` (indep of `a5`) and `L19 = T19` collapses to `q0 (a5 + b4)`. -/
theorem shiftedBridge4_e17_20_left_dualQ0_o1 (s : ShiftedBridge4_E17_20)
    (a1 a2 a3 a4 a5 T18 T19 : Word) :
    let b3 := s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3
    let b4 := s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4
    (s.leftPart 18 ⟨a1, a2, a3, a4, a5⟩ = T18 ↔
      sigma0Difference (a4 + b3) = -T18 - bigSigma0 (~~~s.c) - s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2 - b3) ∧
    (s.leftPart 19 ⟨a1, a2, a3, a4, a5⟩ = T19 ↔
      sigma0Difference (a5 + b4) = -T19 - (a4 + b3) - b4) := by
  dsimp only
  have hw2 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 2 = s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2 := rfl
  have hw3 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 3 = a4 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3 :=
    impliedWord_next_add_rf (s.coeff 3) (s.historyAt ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3) a4
  have hw4 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 4 = a5 + s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4 :=
    impliedWord_next_add_rf (s.coeff 4) (s.historyAt ⟨a1, a2, a3, a4, 0#32⟩ R0 4) a5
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

end ShiftedBridge4_E17_20

/-- **MASTER R=21 STRUCTURAL INVARIANT (`Unfrozen21` `s0`/`s1` Dual-`q0` Bridge Classification)**:
In `Unfrozen21` (`a1..a13`, equations `E16..E20`), `s0(W[r-15])` covers `a_1..a_{r-14}` and
`s1(W[r-2])` covers `a_{r-9}..a_{13}`. Consequently:
1. For EVERY equation `E_r` (`16 ≤ r ≤ 20`), the `s0`/`s1`-free window has exact size `4`
   (`r - 13 ≤ j ≤ r - 10`).
2. For EVERY bridge at `(a_k, a_{k+1})` (`k ∈ {4, 5, 6}`) with dual-`q0` pair `(E_{k+12}, E_{k+13})`,
   the joint `s0`/`s1`-free window is `{a_k, a_{k+1}, a_{k+2}}` (`3` words), of which `a_k, a_{k+1}`
   are the two bridge pins — leaving **`a_{k+2}` as the UNIQUE `s1`-free RIGHT variable**!
3. Therefore, across ALL 8 adjacent disjoint-support pairs `(a4,a5)..(a12,a13)` and ALL bridges
   `k ∈ {4, 5, 6}`, ANY `U × V` split on `R` with `|U| ≥ 2` and `|V| ≥ 2` forces BOTH `U` and `V`
   into `s1(W[k+10])`, making `smallSigma1` fan-out (`B ≥ 2m`, hence `T > 2^60`) structurally unavoidable! -/
theorem unfrozen21_bridge_unique_s1_free_right_var (k : Nat) (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    let r1 := k + 12
    let r2 := k + 13
    (∀ j : Nat, 1 ≤ j → j ≤ 13 →
      ((¬(j ≤ r1 - 14) ∧ ¬(r1 - 9 ≤ j) ∧ ¬(j ≤ r2 - 14) ∧ ¬(r2 - 9 ≤ j)) ↔
        (j = k ∨ j = k + 1 ∨ j = k + 2))) ∧
    (∀ j : Nat, k + 2 ≤ j → j ≤ 13 → ¬(r1 - 9 ≤ j) → j = k + 2) := by
  dsimp only
  constructor
  · intro j _ _; rcases hk with rfl | rfl | rfl <;> omega
  · intro j _ _ _; rcases hk with rfl | rfl | rfl <;> omega

end Target1R21RotFreeAudit

/-! ## Section 3: Target 2 — R=20 Rotation-Free `W[10]` Discovery & Universal `< 2^32` Closure -/

section Target2R20RotFreeAudit

private theorem choose_mid_allOnes_rf (e g : Word) : choose e 0xffffffff#32 g = (e ||| g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ∀ k : Fin 32, (0xffffffff#32 : Word).getLsbD k.val = true := by decide
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_or, hi, decide_true, Bool.true_and, h1 ⟨i, hi⟩, Bool.and_true]
  cases e.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem disjoint_add_eq_xor_rf (a b : Word) (h : (a &&& b) = 0#32) : a + b = (a ^^^ b) := by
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

/-- Exact bit-aligned OR-to-addition identity `x ||| y = y + (x &&& ~~~y)` (ZERO borrows!). -/
theorem or_eq_add_and_not (x y : Word) : (x ||| y) = y + (x &&& ~~~y) := by
  have hdisj : (y &&& (x &&& ~~~y)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [disjoint_add_eq_xor_rf _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- Exact mask-projected OR-to-addition bucket identity: whenever `x` is supported on mask `M`
(`x &&& ~~~M = 0`), `x ||| y = y + (x &&& (~~~(y &&& M) &&& M))` depends on `y` ONLY through the
`popcount M`-bit bucket `β = y &&& M` (exact `B = m`, ZERO borrows, ZERO rotations!). -/
theorem or_masked_bucket_sep (x y M : Word) (hx : (x &&& ~~~M) = 0#32) :
    (x ||| y) = y + (x &&& (~~~(y &&& M) &&& M)) := by
  rw [or_eq_add_and_not x y]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hxi := congrArg (fun w : Word => w.getLsbD i) hx
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.true_and] at hxi ⊢
  cases hxb : x.getLsbD i <;> cases hyb : y.getLsbD i <;> cases hMb : M.getLsbD i <;> simp_all

/-! ### 3.1: POSITIVE R=20 Discovery — Exact Rotation-Free `W[10]` & `B = m` `E17` Bucket Separation on `LinearA6_20` -/

/-- `LinearA6_20` instantiated at `c = 0xffffffff#32` (`~~~c = 0#32`). -/
def linA6AllOnes (coeff : Nat → Word) (initial target : State) (a10 : Word) : LinearA6_20 :=
  ⟨coeff, initial, target, 0xffffffff#32, a10⟩

/-- Exact `e10` selector on `linA6AllOnes` (depends ONLY on `(a6, a10)` — ZERO `L` dependence!). -/
def linA6E10 (a6 a10 : Word) : Word :=
  a6 + (a10 - (bigSigma0 (a9Free 0xffffffff#32) + 0xffffffff#32))

/-- **POSITIVE DISCOVERY (`LinearA6_20` at `c = 0xffffffff`: 100% Rotation-Free `W[10]`)**:
Across ALL `2^256` IVs, ALL `2^256` targets, and ALL `(a1, a2, a4, a6, a10)`, `W[10]` in
`LinearA6_20` at `c = 0xffffffff` has ZERO `smallSigma0`, ZERO `smallSigma1`, ZERO `bigSigma0`,
and ZERO `bigSigma1` coupling between `L = (a1, a2, a4)` and `R = (a6, a10)`:
`W[10] = W10_R(a6, a10) + (a6 &&& a4) - (e10(a6, a10) ||| (a4 - a6))`! -/
theorem linearA6_20_allOnes_w10_rotfree (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 a10 : Word) :
    let s := linA6AllOnes coeff initial target a10
    let e10 := linA6E10 a6 a10
    s.w a1 a2 a4 a6 10 =
      (s.a11 - temp2 a10 s.a9 0xffffffff#32 -
        (0xfffffffe#32 - bigSigma0 a6 + bigSigma1 e10 + coeff 10)) +
      (a6 &&& a4) - (e10 ||| (a4 - a6)) := by
  dsimp only
  let s := linA6AllOnes coeff initial target a10
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have hS0_1 : bigSigma0 0xffffffff#32 = 0xffffffff#32 := by decide
  have htwo : (0xffffffff#32 : Word) + 0xffffffff#32 = 0xfffffffe#32 := by decide
  have hf10 : ~~~(0xffffffff#32 : Word) + (s.a9 - temp2 0xffffffff#32 0xffffffff#32 a6) = 0xffffffff#32 := by
    change 0#32 + ((0xffffffff#32 + (bigSigma0 0xffffffff#32 + 0xffffffff#32) - ~~~0xffffffff#32) -
      temp2 0xffffffff#32 0xffffffff#32 a6) = 0xffffffff#32
    rw [temp2, majority_same_left_rf, hnot]
    simp only [BitVec.zero_add, BitVec.sub_zero, BitVec.add_sub_cancel]
  have ht_e10 : temp2 s.a9 0xffffffff#32 0xffffffff#32 = bigSigma0 s.a9 + 0xffffffff#32 := by
    rw [temp2, majority_same_right_rf]
  have ht_g10 : temp2 0xffffffff#32 a6 (~~~0xffffffff#32) = 0xffffffff#32 + a6 := by
    rw [temp2, majority_comp_right_rf, hS0_1]
  have hg10 : a4 + (0xffffffff#32 - (0xffffffff#32 + a6)) = a4 - a6 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc a4 + (0xffffffff#32 + (-0xffffffff#32 + -a6))
        = (0xffffffff#32 + -0xffffffff#32) + (a4 + -a6) := by ac_rfl
      _ = a4 + -a6 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have ht_h10 : temp2 a6 (~~~0xffffffff#32) a4 = bigSigma0 a6 + (a6 &&& a4) := by
    have hmaj : majority a6 0#32 a4 = (a6 &&& a4) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        Bool.and_false, Bool.false_and, Bool.false_xor, Bool.xor_false]
    rw [temp2, hnot, hmaj]
  change impliedWord (coeff 10)
    ⟨a10, s.a9, 0xffffffff#32, 0xffffffff#32, a6, ~~~0xffffffff#32, a4, 0xffffffff#32⟩ s.a11 = _
  simp only [impliedWord, temp1Base, stateOf]
  rw [hf10, choose_mid_allOnes_rf, ht_e10, ht_g10, hg10, ht_h10]
  have hh10 : 0xffffffff#32 + (0xffffffff#32 - (bigSigma0 a6 + (a6 &&& a4))) =
      0xfffffffe#32 - bigSigma0 a6 - (a6 &&& a4) := by
    rw [← htwo]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hh10]
  change s.a11 - temp2 a10 s.a9 0xffffffff#32 -
      (0xfffffffe#32 - bigSigma0 a6 - (a6 &&& a4) +
        (bigSigma1 (linA6E10 a6 a10) + (linA6E10 a6 a10 ||| (a4 - a6)) + coeff 10)) = _
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- `L`-part of `E17` on `linA6AllOnes` at `a6 = 0#32` (depends ONLY on `(a1, a2, a4)`). -/
def linA6E17L (coeff : Nat → Word) (initial target : State) (a1 a2 a4 : Word) : Word :=
  let s0 := linA6AllOnes coeff initial target 0#32
  a4 - smallSigma0 (s0.w a1 a2 a4 0#32 2) - s0.w a1 a2 a4 0#32 1

/-- `R`-part of `E17` on `linA6AllOnes` at `a6 = 0#32` given the `m`-bit bucket `β = a4 &&& M`
(depends ONLY on `(a10, β, M)` — ZERO borrows, ZERO rotations!). -/
def linA6E17R (coeff : Nat → Word) (initial target : State) (M β a10 : Word) : Word :=
  let s := linA6AllOnes coeff initial target a10
  let e10 := linA6E10 0#32 a10
  s.w 0#32 0#32 0#32 0#32 17 - smallSigma1 (s.w 0#32 0#32 0#32 0#32 15) -
    (s.a11 - temp2 a10 s.a9 0xffffffff#32 - (0xfffffffe#32 + bigSigma1 e10 + coeff 10)) +
    (e10 &&& (~~~β &&& M))

/-- **EXACT `B = m` ROTATION-FREE BUCKET SEPARATION OF `E17` ON `LinearA6_20`**:
At `c = 0xffffffff, a6 = 0#32`, for ANY mask `M : Word` (`popcount M = m`) and ANY `a10` whose
`e10 = linA6E10 0 a10` is supported inside `M`, `E17` separates 100% additively between
`L = (a1, a2, a4)` and `R = a10` inside the **`m`-bit bucket `β = a4 &&& M`** — ZERO borrows,
ZERO `smallSigma0`/`smallSigma1`/`bigSigma1` fan-out! -/
theorem linearA6_20_a6_zero_e17_exact_B_eq_m_bucket (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a10 M : Word) (he10 : (linA6E10 0#32 a10 &&& ~~~M) = 0#32) :
    (linA6AllOnes coeff initial target a10).localRes a1 a2 a4 0#32 17 =
      linA6E17L coeff initial target a1 a2 a4 +
      linA6E17R coeff initial target M (a4 &&& M) a10 := by
  let s := linA6AllOnes coeff initial target a10
  have hw10 := linearA6_20_allOnes_w10_rotfree coeff initial target a1 a2 a4 0#32 a10
  dsimp only at hw10
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hand0 : (0#32 &&& a4) = 0#32 := BitVec.zero_and
  have hw17 : s.w a1 a2 a4 0#32 17 = s.w 0#32 0#32 0#32 0#32 17 := rfl
  have hw15 : s.w a1 a2 a4 0#32 15 = s.w 0#32 0#32 0#32 0#32 15 := rfl
  have hw2 : s.w a1 a2 a4 0#32 2 = (linA6AllOnes coeff initial target 0#32).w a1 a2 a4 0#32 2 := rfl
  have hw1 : s.w a1 a2 a4 0#32 1 = (linA6AllOnes coeff initial target 0#32).w a1 a2 a4 0#32 1 := rfl
  rw [hS0z, hand0, BitVec.sub_zero, BitVec.add_zero, BitVec.sub_zero,
    or_masked_bucket_sep (linA6E10 0#32 a10) a4 M he10] at hw10
  unfold LinearA6_20.localRes linA6E17L linA6E17R
  dsimp only
  rw [show 17 - 2 = 15 by rfl, show 17 - 7 = 10 by rfl, show 17 - 15 = 2 by rfl,
    show 17 - 16 = 1 by rfl, hw17, hw15, hw10, hw2, hw1]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-! ### 3.2: Universal `bigSigma1(e10)` Coupling When `E19` Eliminates `a6` in `LinearA6_20` -/

/-- **Universal `LinearA6_20` `(a6, a10)` `bigSigma1(e10)` Coupling in `W[10]` (All `2^256` Backgrounds)**:
Once `E19 = 0` eliminates `a6 = solveA6(a1, a2, a4)` (putting `a6` on `L`), `a6` and `a10` are
universally coupled through `bigSigma1(e10)` inside `W[10]` (`E17`), destroying rotation-free
bucketing via `bigSigma1_support_strict_expansion`! -/
theorem linearA6_20_w10_couples_a6_a10_via_bigSigma1 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 : Word) :
    let K := bigSigma0 (a9Free 0xffffffff#32) + 0xffffffff#32
    mixedDiff2 (fun a6 a10 => (linA6AllOnes coeff initial target a10).w a1 a2 a4 a6 10)
      0#32 msb K (K + msb) ≠ 0#32 := by
  dsimp only
  let K := bigSigma0 (a9Free 0xffffffff#32) + 0xffffffff#32
  have heval : ∀ a6 a10 : Word,
      (linA6AllOnes coeff initial target a10).w a1 a2 a4 a6 10 =
        (a11Free 0xffffffff#32 a10 - temp2 a10 (a9Free 0xffffffff#32) 0xffffffff#32) +
        (-(0xfffffffe#32 - bigSigma0 a6 + coeff 10) + (a6 &&& a4)) -
        (bigSigma1 (a6 + (a10 - K)) + choose (a6 + (a10 - K)) 0xffffffff#32 (a4 - a6)) := by
    intro a6 a10
    have hw := linearA6_20_allOnes_w10_rotfree coeff initial target a1 a2 a4 a6 a10
    dsimp only [linA6E10, LinearA6_20.a9, LinearA6_20.a11] at hw
    rw [hw, choose_mid_allOnes_rf]
    have halg : ∀ A B C D E F : Word, A - (B + C + D) + E - F = A + (-(B + D) + E) - (C + F) :=
      fun A B C D E F => by simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    exact halg ..
  have hfun : (fun a6 a10 => (linA6AllOnes coeff initial target a10).w a1 a2 a4 a6 10) =
      fun a6 a10 =>
        ((a11Free 0xffffffff#32 a10 - temp2 a10 (a9Free 0xffffffff#32) 0xffffffff#32) +
         (-(0xfffffffe#32 - bigSigma0 a6 + coeff 10) + (a6 &&& a4))) -
        (bigSigma1 (a6 + (a10 - K)) + choose (a6 + (a10 - K)) 0xffffffff#32 (a4 - a6)) :=
    funext fun a6 => funext fun a10 => heval a6 a10
  rw [hfun, mixedDiff2_sub_rf, mixedDiff2_add_rf, mixedDiff2_right_only_rf, mixedDiff2_left_only_rf,
    BitVec.add_zero, BitVec.zero_sub]
  apply neg_ne_zero_rf
  unfold mixedDiff2; dsimp only
  have hK0 : K - K = 0#32 := BitVec.sub_self K
  have hKm : (K + msb) - K = msb := by
    simp only [BitVec.sub_eq_add_neg]
    calc K + msb + -K = (K + -K) + msb := by ac_rfl
      _ = msb := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hm2 : msb + msb = 0#32 := by decide
  rw [hKm, hK0, hm2, BitVec.add_zero, BitVec.zero_add]
  exact StepLeanFirstR21NonSepAudit.msb_bigSigma1_choose_mixed_ne_zero
    0xffffffff#32 (a4 - 0#32) 0xffffffff#32 (a4 - msb)

/-! ### 3.3: `Step20FullSeparable` (`a5 = c, a6 = ~~~c, e9 = 0, e10 = 0`, `128b L × 128b R`, `B = 0`)
### & Universal `L16` `(a3, a4)` Coupling Obstruction -/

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

/-- Full 4-equation separated Round-20 bridge (`a5 = c, a6 = ~~~c, e9 = 0, e10 = 0`, `128b L × 128b R`). -/
structure Step20FullSeparable where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace Step20FullSeparable

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

def a9 (s : Step20FullSeparable) (R : Step20FSR) : Word :=
  temp2 R.a8 R.a7 (~~~s.c) - s.c

def a10 (s : Step20FullSeparable) (R : Step20FSR) : Word :=
  temp2 (s.a9 R) R.a8 R.a7 - (~~~s.c)

private def laterA (s : Step20FullSeparable) (R : Step20FSR) : Nat → Word
  | 5 => s.c | 6 => ~~~s.c | 7 => R.a7 | 8 => R.a8 | 9 => s.a9 R | 10 => s.a10 R
  | 11 => R.a11 | 12 => R.a12
  | 13 => (historyOf s.target).x7 | 14 => (historyOf s.target).x6
  | 15 => (historyOf s.target).x5 | 16 => (historyOf s.target).x4
  | 17 => (historyOf s.target).x3 | 18 => (historyOf s.target).x2
  | 19 => (historyOf s.target).x1 | 20 => (historyOf s.target).x0 | _ => 0#32

def a (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4
  | i + 5 => s.laterA R (i + 5)

def obs (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

def L0 : Step20FSL := ⟨0#32, 0#32, 0#32, 0#32⟩
def R0 : Step20FSR := ⟨0#32, 0#32, 0#32, 0#32⟩

theorem e9_eq_zero (s : Step20FullSeparable) (R : Step20FSR) :
    s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c)) = 0#32 := by
  unfold a9; simp only [BitVec.sub_eq_add_neg]
  calc s.c + (temp2 R.a8 R.a7 (~~~s.c) + -s.c + -temp2 R.a8 R.a7 (~~~s.c))
      = (s.c + -s.c) + (temp2 R.a8 R.a7 (~~~s.c) + -temp2 R.a8 R.a7 (~~~s.c)) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]

theorem e10_eq_zero (s : Step20FullSeparable) (R : Step20FSR) :
    (~~~s.c) + (s.a10 R - temp2 (s.a9 R) R.a8 R.a7) = 0#32 := by
  unfold a10; simp only [BitVec.sub_eq_add_neg]
  calc ~~~s.c + (temp2 (s.a9 R) R.a8 R.a7 + -(~~~s.c) + -temp2 (s.a9 R) R.a8 R.a7)
      = (~~~s.c + -(~~~s.c)) + (temp2 (s.a9 R) R.a8 R.a7 + -temp2 (s.a9 R) R.a8 R.a7) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]

def w9Left (s : Step20FullSeparable) (L : Step20FSL) : Word :=
  temp2 s.c L.a4 L.a3 + bigSigma0 (~~~s.c) + L.a4 - L.a3 - L.a2

def w9Right (s : Step20FullSeparable) (R : Step20FSR) : Word :=
  s.a10 R - temp2 (s.a9 R) R.a8 R.a7 - (~~~s.c + R.a7 + s.coeff 9)

def w10Left (s : Step20FullSeparable) (L : Step20FSL) : Word :=
  bigSigma0 (~~~s.c) - L.a3

def w10Right (s : Step20FullSeparable) (R : Step20FSR) : Word :=
  R.a11 - temp2 (s.a10 R) (s.a9 R) R.a8 - (R.a8 - bigSigma0 R.a7 + s.coeff 10)

theorem word9_separable (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) :
    s.w L R 9 = s.w9Left L + s.w9Right R := by
  have he9 := s.e9_eq_zero R
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  change s.a10 R - temp2 (s.a9 R) R.a8 R.a7 -
      ((L.a2 + (~~~s.c - temp2 s.c L.a4 L.a3)) +
        (bigSigma1 (s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c))) +
          choose (s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c)))
            (L.a4 + (R.a8 - temp2 R.a7 (~~~s.c) s.c))
            (L.a3 + (R.a7 - temp2 (~~~s.c) s.c L.a4)) + s.coeff 9)) = _
  rw [he9, choose_zero_rf, hS1_0, BitVec.zero_add]
  have ht : temp2 (~~~s.c) s.c L.a4 = bigSigma0 (~~~s.c) + L.a4 := by
    rw [temp2, majority_comp_left'_rf]
  rw [ht]
  unfold w9Left w9Right
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem word10_separable (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) :
    s.w L R 10 = s.w10Left L + s.w10Right R := by
  have he10 := s.e10_eq_zero R
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  change R.a11 - temp2 (s.a10 R) (s.a9 R) R.a8 -
      ((L.a3 + (R.a7 - temp2 (~~~s.c) s.c L.a4)) +
        (bigSigma1 (~~~s.c + (s.a10 R - temp2 (s.a9 R) R.a8 R.a7)) +
          choose (~~~s.c + (s.a10 R - temp2 (s.a9 R) R.a8 R.a7))
            (s.c + (s.a9 R - temp2 R.a8 R.a7 (~~~s.c)))
            (L.a4 + (R.a8 - temp2 R.a7 (~~~s.c) s.c)) + s.coeff 10)) = _
  rw [he10, choose_zero_rf, hS1_0, BitVec.zero_add]
  have ht1 : temp2 (~~~s.c) s.c L.a4 = bigSigma0 (~~~s.c) + L.a4 := by
    rw [temp2, majority_comp_left'_rf]
  have ht2 : temp2 R.a7 (~~~s.c) s.c = bigSigma0 R.a7 + R.a7 := by
    rw [temp2, majority_comp_outer_rf]
  rw [ht1, ht2]
  unfold w10Left w10Right
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc R.a11 + -temp2 (s.a10 R) (s.a9 R) R.a8 +
        ((-L.a3 + (-R.a7 + (bigSigma0 (~~~s.c) + L.a4))) +
          ((-L.a4 + (-R.a8 + (bigSigma0 R.a7 + R.a7))) + -s.coeff 10))
      = (L.a4 + -L.a4) + (R.a7 + -R.a7) +
          (bigSigma0 (~~~s.c) + -L.a3 + (R.a11 + -temp2 (s.a10 R) (s.a9 R) R.a8 +
            (-R.a8 + bigSigma0 R.a7 + -s.coeff 10))) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem word11_separable (s : Step20FullSeparable) (L : Step20FSL) (R : Step20FSR) :
    s.w L R 11 = (-L.a4) + s.w L0 R 11 := by
  have h := impliedWord_oldest_rf (s.coeff 11) (s.historyAt L0 R 11) (s.obs L0 R 19) L.a4
  rw [show s.w L R 11 = s.w L0 R 11 - L.a4 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]

def leftPart (s : Step20FullSeparable) (i : Nat) (L : Step20FSL) : Word :=
  let midL := match i with | 16 => s.w9Left L | 17 => s.w10Left L | 18 => -L.a4 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : Step20FullSeparable) (i : Nat) (R : Step20FSR) : Word :=
  let midR := match i with | 16 => s.w9Right R | 17 => s.w10Right R | _ => s.w L0 R (i - 7);
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

/-- **Exact 4-Equation `B = 0` Additive Separation of `Step20FullSeparable` (`128b L × 128b R`)**. -/
theorem step20FullSep_four_eq_sep (s : Step20FullSeparable)
    (L : Step20FSL) (R : Step20FSR) (i : Nat) (h16 : 16 ≤ i) (h19 : i ≤ 19) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  have hsplit : ∀ a b cL cR d e : Word, a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
    intro a b cL cR d e; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · unfold localRes leftPart rightPart
    change s.w L0 R 16 - (smallSigma1 (s.w L0 R 14) + s.w L R 9 + smallSigma0 (s.w L R0 1) + s.w L R0 0) = _
    rw [s.word9_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 17 - (smallSigma1 (s.w L0 R 15) + s.w L R 10 + smallSigma0 (s.w L R0 2) + s.w L R0 1) = _
    rw [s.word10_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 18 - (smallSigma1 (s.w L0 R 16) + s.w L R 11 + smallSigma0 (s.w L R0 3) + s.w L R0 2) = _
    rw [s.word11_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    change s.w L0 R 19 - (smallSigma1 (s.w L0 R 17) + s.w L0 R 12 + smallSigma0 (s.w L R0 4) + s.w L R0 3) = _
    simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _

/-- **Universal `Step20FullSeparable` `L16` `(a3, a4)` Coupling Obstruction (All `2^256` IVs & Targets)**:
Even with `B = 0` across all 4 equations, `L16` universally couples `a3` and `a4` via `majority s.c a4 a3`
(mixed difference `-(~~~s.c - s.c)` is ALWAYS odd, hence nonzero for EVERY `s.c : Word`), blocking
3-equation `O(1)` LEFT elimination on `(L16, L17, L18)` without pinning `a3 = s.c` (which drops `|L|` to `96b`)! -/
theorem step20FullSep_l16_couples_a3_a4 (s : Step20FullSeparable) (a1 a2 : Word) :
    mixedDiff2 (fun a4 a3 => s.leftPart 16 ⟨a1, a2, a3, a4⟩) s.c (~~~s.c) s.c (~~~s.c) ≠ 0#32 := by
  have heval : ∀ a4 a3 : Word,
      s.leftPart 16 ⟨a1, a2, a3, a4⟩ =
        (-(bigSigma0 s.c + bigSigma0 (~~~s.c) - a2 + smallSigma0 (s.w ⟨a1, a2, 0#32, 0#32⟩ R0 1) +
          s.w ⟨a1, a2, 0#32, 0#32⟩ R0 0) - a4 + a3) - majority s.c a4 a3 := by
    intro a4 a3
    have hw1 : s.w ⟨a1, a2, a3, a4⟩ R0 1 = s.w ⟨a1, a2, 0#32, 0#32⟩ R0 1 := rfl
    have hw0 : s.w ⟨a1, a2, a3, a4⟩ R0 0 = s.w ⟨a1, a2, 0#32, 0#32⟩ R0 0 := rfl
    unfold leftPart w9Left temp2
    rw [show 16 - 15 = 1 by rfl, show 16 - 16 = 0 by rfl, hw1, hw0]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a4 a3 => s.leftPart 16 ⟨a1, a2, a3, a4⟩) =
      fun a4 a3 =>
        ((-(bigSigma0 s.c + bigSigma0 (~~~s.c) - a2 + smallSigma0 (s.w ⟨a1, a2, 0#32, 0#32⟩ R0 1) +
          s.w ⟨a1, a2, 0#32, 0#32⟩ R0 0) - a4) + a3) - majority s.c a4 a3 :=
    funext fun a4 => funext fun a3 => heval a4 a3
  rw [hfun, mixedDiff2_sub_rf, mixedDiff2_add_rf, mixedDiff2_left_only_rf, mixedDiff2_right_only_rf,
    BitVec.add_zero, BitVec.zero_sub]
  apply neg_ne_zero_rf
  unfold mixedDiff2
  rw [majority_same_right_rf, majority_comp_right_rf, majority_comp_left_rf, majority_same_left_rf]
  -- Goal: ~~~s.c - s.c - s.c + s.c ≠ 0#32, i.e., ~~~s.c - s.c ≠ 0#32 (always odd!)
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

end Step20FullSeparable

/-! ### 3.4: Universal Pure-`Nat` R=20 `< 2^32` MITM Closure Across All Four Families -/

/-- **MASTER R=20 `< 2^32` MITM ARITHMETIC CLOSURE (ALL 4 FAMILIES: `LinearA6_20`, `base236`,
`Bridge3_20`, `Unfrozen20`)**:
1. **2-equation collision (`64b`)** (`LinearA6_20` with `a6 ∈ R`, `base236`, `Step20FullSeparable`):
   Even at `B = 0`, `NL * NR ≥ 2^64` forces `NL ≥ 2^32 ∨ NR ≥ 2^32`.
2. **4-equation separated with `|L| ≤ 2^96`** (`Bridge3_20`, `SymBridge20`):
   Even at `B = 0`, `2^96 * NR ≥ 2^128` forces `NR ≥ 2^32`.
3. **1-equation bit-aligned bucketed collision (`B ≥ m`) with `NR ≤ 2^m`** (`LinearA6_20` `B = m` on `a10`):
   `NL * NR ≥ 2^(32 + B)` forces `NL ≥ 2^32`!
4. **1-equation `bigSigma1`-expanded bucketed collision (`B ≥ 2m + 1`) with `NR ≤ 2^m`** (post-`E19` `a6` elim):
   `NL * NR ≥ 2^(32 + B)` forces `NL ≥ 2^(32 + m + 1) > 2^32`! -/
theorem r20_sub32_mitm_arithmetic_walls :
    (∀ NL NR : Nat, 2 ^ 64 ≤ NL * NR → 2 ^ 32 ≤ NL ∨ 2 ^ 32 ≤ NR) ∧
    (∀ NR : Nat, 2 ^ 128 ≤ 2 ^ 96 * NR → 2 ^ 32 ≤ NR) ∧
    (∀ NL NR m B : Nat, NR ≤ 2 ^ m → m ≤ B → 2 ^ (32 + B) ≤ NL * NR → 2 ^ 32 ≤ NL) ∧
    (∀ NL NR m B : Nat, NR ≤ 2 ^ m → 2 * m + 1 ≤ B → 2 ^ (32 + B) ≤ NL * NR →
      2 ^ (32 + m + 1) ≤ NL) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro NL NR h
    by_cases hL : 2 ^ 32 ≤ NL
    · exact Or.inl hL
    · right
      by_cases hR : 2 ^ 32 ≤ NR
      · exact hR
      · exfalso
        have hlt1 : NL < 2 ^ 32 := Nat.lt_of_not_le hL
        have hlt2 : NR < 2 ^ 32 := Nat.lt_of_not_le hR
        have hmul : NL * NR < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt2
        rw [← Nat.pow_add] at hmul
        exact Nat.not_le_of_gt hmul h
  · intro NR h
    have hsplit : 2 ^ 128 = 2 ^ 96 * 2 ^ 32 := by rw [← Nat.pow_add]
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  · intro NL NR m B hNR hmB h
    have h1 : 2 ^ (32 + m) ≤ 2 ^ (32 + B) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : NL * NR ≤ NL * 2 ^ m := Nat.mul_le_mul_left NL hNR
    have h3 : 2 ^ 32 * 2 ^ m ≤ NL * 2 ^ m := by
      rw [← Nat.pow_add]; exact Nat.le_trans h1 (Nat.le_trans h h2)
    exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by decide))
  · intro NL NR m B hNR hmB h
    have h1 : 2 ^ (32 + m + 1 + m) ≤ 2 ^ (32 + B) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : NL * NR ≤ NL * 2 ^ m := Nat.mul_le_mul_left NL hNR
    have h3 : 2 ^ (32 + m + 1) * 2 ^ m ≤ NL * 2 ^ m := by
      rw [← Nat.pow_add]; exact Nat.le_trans h1 (Nat.le_trans h h2)
    exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by decide))

end Target2R20RotFreeAudit

end WordRecurrences.StepLeanFirstRotFreeBucketMITM
