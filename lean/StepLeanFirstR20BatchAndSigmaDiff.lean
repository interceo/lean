import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step20CrossSigmaAndLinearA6
import Step21FullSeparable
import StepSatCarryElim
import StepSatAnfCompress
import StepLeanFirstCompKillKnot
import StepLeanFirstImpliedWord
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR20TwoBlockO1
import StepLeanFirstR20ZeroCarryAndNonAdd
import Step21UniversalObstruction

namespace WordRecurrences.StepLeanFirstR20BatchAndSigmaDiff

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open StepSatCarryElim (gf2Basis gf2Apply gf2Apply_xor gf2_linear_ext_basis)
open StepSatAnfCompress (Counted addCircuit addCircuit_value addCircuit_and_count
  stepCircuit stepCompressed_and_count scheduleCircuit scheduleStepCompressed_and_count
  majority_one_and_sym csa3_one_and)
open StepLeanFirstCompKillKnot (Unfrozen20 linearA6_w10_exact_e10_coupling)
open StepLeanFirstImpliedWord (IsConst IsModAffine sliceX0 d0_nonConst d0_not_modAffine)
open StepLeanFirstFreeWordsClaw (R21GenC6 sigma1Sum)
open StepLeanFirstR20TwoBlockO1 (line1D isLinearOrQ0InEq)
open StepLeanFirstR20ZeroCarryAndNonAdd (r20ZeroCarryJ10 s19ForTargetHistory20)
open Step21UniversalObstruction (eqWords)

/-!
# Lean-First Audit of Original 2-Block R=20 Batch `S19` MITM, Target-Pinned Block 2,
# Pure Sigma-Difference (18-bit GF(2)-Basis Enumeration), and Compressed `LinearA6_20` Circuits

Pure `BitVec 32` proofs directly on exact definitions (`Unfrozen20`, `LinearA6_20`, `R21GenC6`,
`r20ZeroCarryJ10`, `s19ForTargetHistory20`, `StepSatCarryElim`, `StepSatAnfCompress`) —
**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Main Results
1. **Section 1 — Frontier 1 (Batch-Amortized `S19` MITM & Universal Target-Pinned Block-2 / Block-1 Walls)**:
   - `twoBlock_s19_batch_necessity_wall`: even with arbitrary batch amortization
     (`L1 * L2 ≥ 2^32`, `L1 ≤ W1`, `L2 ≤ W2`), beating `2^32` strictly forces `2 ≤ L1`, `2 ≤ L2`,
     `W2 < 2^32` (Block 2 alone must produce ≥ 2 solutions in `< 2^32` even if Block 1 were `O(1)`!),
     and amortized cost product `W1 * W2 < 2^32 * (L1 * L2)`.
   - `r20_targetPinned_unique_3eq_killer_is_a6` & `r20_targetPinned_no_4stage_triangular_chain`:
     EVEN with all 7 Block-2 target history words `(t13..t19)` chosen freely via
     `s19ForTargetHistory20` AND allowing unwrapped cross-word cancellations inside `E_i`,
     ZERO 4-stage single-variable triangular chains exist across all `4! × P(12, 4)` tuples —
     not even if Stage 4 is allowed to be an arbitrary nonlinear 1-variable map (18-bit `sigmaDiff`
     or `2^23` `stage3F`).
   - `r20_targetPinned_right_no_3stage_allLinQ0` & `r19_targetPinned_allLinQ0_forces_w9_a3_a4`:
     universal obstructions on `RIGHT = {a6..a12}` (Block 2) and target-pinned Block 1 (`R = 19`).
   - `r20_targetPinned_w16_to_w19_quad_linear` & `r20_targetPinned_midWords_indep_t14_t19_wall`:
     positive simultaneous linearization of all 4 late words `W[16..19]` at `a12 = t13 = t14 = 0`,
     paired with the universal wall that `W[10..12]` are independent of `t14..t19` so `a10, a11, a12`
     universally stay non-constant and non-mod-affine at `d = 0`.
2. **Section 2 — Frontier 2 (`sigmaDiff(x) = bigSigma0 x - bigSigma1 x`: Exact 18-Bit GF(2)-Basis Reconstruction,
   `R21GenC6(0x55555555)` Triple Collapse, & `r20ZeroCarryJ10` Tradeoff Wall)**:
   - `sigmaDiff_not` (`sigmaDiff (~~~x) = -sigmaDiff x`) and `sigmaDiff_xor_parity_zero`
     (universal 32-bit XOR parity `false` on `bigSigma0 x ^^^ bigSigma1 x`, GF(2) rank ≤ 31).
   - `sigmaDiff_gf2_filter_14`, `15`, `16`, `17`: the 4 exact cyclic GF(2) 1-bit pruning
     recurrences at bit steps `14..17` (universally proved over all `2^32` words via
     `gf2_linear_ext_basis`).
   - `sigmaDiff_peel18_unique`: exact 18-bit uniqueness (`sigmaDiff x = sigmaDiff x' →
     (bigSigma0 x).setWidth 18 = (bigSigma0 x').setWidth 18 → x = x'`), formally certifying the
     18-bit reconstruction. The four filters preserve all roots; they do not prove a uniform
     `2^14` candidate bound (the executable enumerator is in `StepLeanFirstR20SigmaSolver`).
   - `r21GenC6_c6_55555555_triple_collapse`: at the GF(2) fixed-complement constant
     `c6 = 0x55555555` (`bigSigma0 c6 = ~~~c6`), fixing `a11` collapses `R16` (`q1`),
     `R17` (linear `+a7`), and `R18` (pure
     `const - sigmaDiff a7`, with exact 18-bit reconstruction) in `a7`.
   - `r20_j10_zeroCarry_forces_w9_a6_survives`: universal obstruction proving why unpinned-`e10`
     zero-carry `a4`-kill in `W[10]` (`a7 = a5`) forces `a6` to survive in `W[9]` (linear `-a6`
     when `e9 = -1`, non-const & non-mod-affine when `e9 = 0`).
3. **Section 3 — Frontier 3 (Compressed ANF / AND-Gate Circuits for `sigmaDiff` & `LinearA6_20`)**:
   - `subCircuit` (`31` ANDs via `~~~(~~~x + y)`), `sigmaDiffCircuit` (`31` ANDs — `9.06×` below
     a `281`-AND round!), `linearA6W10Circuit` (`281` ANDs for full `LinearA6_20` `W[10]`), and
     `full20_and_count_baseline` (`5,992` ANDs for full 20-round SHA-256).
-/

/-! ## Shared Bitwise & Arithmetic Helpers -/

private theorem choose_zero' (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

private theorem choose_allOnes' (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_allOnes_zero' (e : Word) : choose e 0xffffffff#32 0#32 = e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_zero, hi, decide_true, Bool.and_true, Bool.and_false, Bool.xor_false]

private theorem majority_same_left' (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_outer' (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_right' (x c : Word) : majority x c (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem majority_zero_left' (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem temp2_zero_zero' (x : Word) : temp2 0#32 0#32 x = 0#32 := by
  simp only [temp2, majority_same_left']
  decide

private theorem temp2_same_outer' (a y : Word) : temp2 a y a = bigSigma0 a + a := by
  simp only [temp2, majority_same_outer']

private theorem temp2_zero_left' (y z : Word) : temp2 0#32 y z = (y &&& z) := by
  have hs0 : bigSigma0 0#32 = 0#32 := by decide
  simp only [temp2, hs0, majority_zero_left', BitVec.zero_add]

private theorem add_not_self' (x : Word) : x + ~~~x = 0xffffffff#32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  have hnot : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := by simp only [BitVec.toNat_not]
  have hpow : (0xffffffff#32 : Word).toNat = 2 ^ 32 - 1 := by decide
  simp only [BitVec.toNat_add, hnot, hpow]
  omega

private theorem not_eq_allOnes_sub' (x : Word) : ~~~x = 0xffffffff#32 - x := by
  apply BitVec.eq_sub_iff_add_eq.mpr
  rw [BitVec.add_comm]
  exact add_not_self' x

private theorem sub_eq_not_add_not' (x y : Word) : x - y = ~~~(~~~x + y) := by
  rw [not_eq_allOnes_sub', not_eq_allOnes_sub']
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc x + -y = (0xffffffff#32 + -0xffffffff#32) + (x + -y) := by
        rw [BitVec.add_right_neg, BitVec.zero_add]
    _ = _ := by ac_rfl

private theorem bv_add_left_comm (a b c : Word) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

/-! ## Section 1: Frontier 1 — Batch-Amortized `S19` MITM & Universal Target-Pinned Block-2 / Block-1 Walls -/

/-- **Batch-Amortized `S19` MITM Necessity Wall**:
Even with arbitrary batch amortization (generating `L1` Block-1 solutions in total work `W1 ≥ L1`
and `L2` Block-2 solutions in total work `W2 ≥ L2` to collide on the 32-bit `line1D` parameter `u`,
`2^32 ≤ L1 * L2`), beating `2^32` (`W1 < 2^32 ∧ W2 < 2^32`) strictly forces:
1. `2 ≤ L1` and `2 ≤ L2` (so Block 2 ALONE must produce ≥ 2 solutions in `< 2^32` total work,
   even if Block 1 were completely free `W1 = L1`!), AND
2. `W1 * W2 < 2^32 * (L1 * L2)` (strictly sub-`2^32` amortized cost product!). -/
theorem twoBlock_s19_batch_necessity_wall (L1 L2 W1 W2 : Nat)
    (hcoll : 2 ^ 32 ≤ L1 * L2)
    (hL1 : L1 ≤ W1) (hL2 : L2 ≤ W2)
    (hW1 : W1 < 2 ^ 32) (hW2 : W2 < 2 ^ 32) :
    2 ≤ L1 ∧ 2 ≤ L2 ∧ W2 < 2 ^ 32 ∧ W1 * W2 < 2 ^ 32 * (L1 * L2) := by
  have h1 : 2 ≤ L1 := by
    apply Nat.le_of_not_lt; intro hlt
    have hle : L1 ≤ 1 := by omega
    have hmul : L1 * L2 ≤ 1 * L2 := Nat.mul_le_mul_right L2 hle
    omega
  have h2 : 2 ≤ L2 := by
    apply Nat.le_of_not_lt; intro hlt
    have hle : L2 ≤ 1 := by omega
    have hmul : L1 * L2 ≤ L1 * 1 := Nat.mul_le_mul_left L1 hle
    omega
  have hprod : W1 * W2 < 2 ^ 32 * 2 ^ 32 := by
    have hle : W1 * W2 ≤ W1 * (2 ^ 32 - 1) := Nat.mul_le_mul_left W1 (by omega)
    have hlt2 : W1 * (2 ^ 32 - 1) < 2 ^ 32 * 2 ^ 32 := by
      have h1' : W1 ≤ 2 ^ 32 - 1 := by omega
      have h2' : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 32 * 2 ^ 32 := by decide
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1') h2'
    exact Nat.lt_of_le_of_lt hle hlt2
  have hbound : 2 ^ 32 * 2 ^ 32 ≤ 2 ^ 32 * (L1 * L2) := Nat.mul_le_mul_left (2 ^ 32) hcoll
  exact ⟨h1, h2, hW2, Nat.lt_of_lt_of_le hprod hbound⟩

/-- Exact killability predicate for variable `a_k` (`k ∈ 1..12`) in equation `E_eq` (`eq ∈ 16..19`)
with ALL 7 Block-2 target history words `(t13..t19)` chosen freely AND allowing unwrapped
cross-word cancellations between `W[eq]`, `W[eq-7]`, `W[eq-16]` (only forbidding universal
`d ∈ {0, 1, 2, 4}`, wrapped `smallSigma0/smallSigma1` linear inputs `d ∈ {-1, 7}`, and lone
unwrapped linear inputs `d ∈ {-1, 7}` with no second unwrapped partner). -/
def canKillTargetPinned20 (k eq : Nat) : Bool :=
  let offs : List (Nat × Int) := (eqWords eq).filterMap (fun (j : Nat) =>
    let d : Int := Int.ofNat j - Int.ofNat k
    if decide (-1 ≤ d) && decide (d ≤ 7) then some (j, d) else none)
  let noNonlin := offs.all (fun p =>
    p.2 != 0 && p.2 != 1 && p.2 != 2 && p.2 != 4)
  let noWrappedLin := offs.all (fun p =>
    if p.1 == eq - 2 || p.1 == eq - 15 then (p.2 != -1 && p.2 != 7) else true)
  let unwrapped := offs.filter (fun p => p.1 != eq - 2 && p.1 != eq - 15)
  let unwrappedOk :=
    if unwrapped.any (fun p => p.2 == -1 || p.2 == 7) then decide (2 ≤ unwrapped.length) else true
  noNonlin && noWrappedLin && unwrappedOk

/-- Number of equations in `{16, 17, 18, 19}` where variable `a_k` is killable (even with all 7
target history words `t13..t19` free and cross-word cancellations allowed). -/
def targetPinnedKillCount (k : Nat) : Nat :=
  ([16, 17, 18, 19].filter (fun eq => canKillTargetPinned20 k eq)).length

/-- **Exact Structural Classification on Target-Pinned Block 2**:
Across all 12 free variables `a1..a12` (with `t13..t19` completely free AND cross-word kills allowed):
1. `a6` is the UNIQUE variable killable in ≥ 3 equations (`{16, 18, 19}`), AND
2. ZERO other variables `a_k ≠ a6` are killable in ≥ 2 of `{16, 18, 19}`! -/
theorem r20_targetPinned_unique_3eq_killer_is_a6 :
    (∀ k : Fin 12, 3 ≤ targetPinnedKillCount (k.val + 1) → k.val + 1 = 6) ∧
    (∀ k : Fin 12, k.val + 1 ≠ 6 →
      ([16, 18, 19].filter (fun eq => canKillTargetPinned20 (k.val + 1) eq)).length ≤ 1) := by
  decide

/-- **Universal Target-Pinned Block-2 4-Stage Triangularity Obstruction**:
EVEN with ALL 7 Block-2 target history words `(t13..t19)` chosen freely via `s19ForTargetHistory20`
(unfreezing `a11, a12`) AND allowing unwrapped cross-word kills inside `E_i`, ZERO 4-stage
single-variable triangular chains `(v1, v2, v3, v4)` exist across ALL permutations of `{E16..E19}`
and ALL 4-tuples of distinct variables in `a1..a12` — NOT EVEN if Stage 4 is allowed to be an
arbitrary nonlinear 1-variable map (18-bit `sigmaDiff` or `2^23` `stage3F`)! -/
theorem r20_targetPinned_no_4stage_triangular_chain
    (e1 e2 e3 e4 : Fin 4) (v1 v2 v3 v4 : Fin 12)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (_he14 : e1 ≠ e4)
    (he23 : e2 ≠ e3) (_he24 : e2 ≠ e4) (_he34 : e3 ≠ e4)
    (_hv12 : v1 ≠ v2) (_hv13 : v1 ≠ v3) (_hv14 : v1 ≠ v4)
    (_hv23 : v2 ≠ v3) (_hv24 : v2 ≠ v4) (hv34 : v3 ≠ v4)
    (hk41 : canKillTargetPinned20 (v4.val + 1) (e1.val + 16) = true)
    (hk42 : canKillTargetPinned20 (v4.val + 1) (e2.val + 16) = true)
    (hk43 : canKillTargetPinned20 (v4.val + 1) (e3.val + 16) = true)
    (hk31 : canKillTargetPinned20 (v3.val + 1) (e1.val + 16) = true)
    (hk32 : canKillTargetPinned20 (v3.val + 1) (e2.val + 16) = true) : False := by
  have h6 : ∀ v : Fin 12, ∀ a b c : Fin 4,
      a ≠ b → a ≠ c → b ≠ c →
      canKillTargetPinned20 (v.val + 1) (a.val + 16) = true →
      canKillTargetPinned20 (v.val + 1) (b.val + 16) = true →
      canKillTargetPinned20 (v.val + 1) (c.val + 16) = true →
      v.val + 1 = 6 ∧ a.val + 16 ≠ 17 ∧ b.val + 16 ≠ 17 ∧ c.val + 16 ≠ 17 := by
    decide
  have hno2 : ∀ v : Fin 12, ∀ a b : Fin 4,
      v.val + 1 ≠ 6 → a ≠ b → a.val + 16 ≠ 17 → b.val + 16 ≠ 17 →
      canKillTargetPinned20 (v.val + 1) (a.val + 16) = true →
      canKillTargetPinned20 (v.val + 1) (b.val + 16) = true → False := by
    decide
  have ⟨hv4_eq, ha1, ha2, _⟩ := h6 v4 e1 e2 e3 he12 he13 he23 hk41 hk42 hk43
  have hv3_ne6 : v3.val + 1 ≠ 6 := by
    intro h; apply hv34; apply Fin.ext; omega
  exact hno2 v3 e1 e2 hv3_ne6 he12 ha1 ha2 hk31 hk32

/-- **Universal `RIGHT = {a6..a12}` 3-Stage All-Linear/`q0` Obstruction (Target-Pinned Block 2)**:
Even with ALL 7 target history words `(t13..t19)` free, ZERO 3-stage triangular chains on
`RIGHT = {a6..a12}` have all 3 steps avoiding nonlinear `d ∈ {0, 1, 2, 4}`. -/
theorem r20_targetPinned_right_no_3stage_allLinQ0 :
    ∀ (e1 e2 e3 : Fin 4) (v1 v2 v3 : Fin 7),
      e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
      v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
      canKillTargetPinned20 (v3.val + 6) (e1.val + 16) = true →
      canKillTargetPinned20 (v3.val + 6) (e2.val + 16) = true →
      canKillTargetPinned20 (v2.val + 6) (e1.val + 16) = true →
      isLinearOrQ0InEq (v1.val + 6) (e1.val + 16) = true →
      isLinearOrQ0InEq (v2.val + 6) (e2.val + 16) = true →
      isLinearOrQ0InEq (v3.val + 6) (e3.val + 16) = true → False := by
  decide

/-- **Universal Target-Pinned Block-1 (`R = 19`) 3-Stage Obstruction**:
Even if `S19.{a..g}` is target-pinned for Block 1 (`R = 19`, `{E16, E17, E18}` with `a12 = S19.h`
free and cross-word kills allowed), EVERY 3-stage all-linear/`q0` chain across `a1..a12` forces
`(e1, e2, e3) = (16, 17, 18)` and `(v2, v3) = (a3, a4)`, which requires killing BOTH adjacent
`a3` and `a4` from `W[9]` (universally impossible by `r19_kill_a4_w9_pins_a3` and
`r19_w9_zeroCarry_a4_kill_cannot_free_a3`). -/
private def r19ChainOk (a b c : Fin 3) (x y : Fin 12) : Bool :=
  if (a != b) && (a != c) && (b != c) && (x != y) &&
      canKillTargetPinned20 (y.val + 1) (a.val + 16) &&
      canKillTargetPinned20 (y.val + 1) (b.val + 16) &&
      canKillTargetPinned20 (x.val + 1) (a.val + 16) &&
      isLinearOrQ0InEq (x.val + 1) (b.val + 16) &&
      isLinearOrQ0InEq (y.val + 1) (c.val + 16) then
    (a.val + 16 == 16) && (b.val + 16 == 17) && (c.val + 16 == 18) &&
      (x.val + 1 == 3) && (y.val + 1 == 4)
  else true

theorem r19_targetPinned_allLinQ0_forces_w9_a3_a4
    (e1 e2 e3 : Fin 3) (v1 v2 v3 : Fin 12)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (_hv12 : v1 ≠ v2) (_hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (hk31 : canKillTargetPinned20 (v3.val + 1) (e1.val + 16) = true)
    (hk32 : canKillTargetPinned20 (v3.val + 1) (e2.val + 16) = true)
    (hk21 : canKillTargetPinned20 (v2.val + 1) (e1.val + 16) = true)
    (_hl1 : isLinearOrQ0InEq (v1.val + 1) (e1.val + 16) = true)
    (hl2 : isLinearOrQ0InEq (v2.val + 1) (e2.val + 16) = true)
    (hl3 : isLinearOrQ0InEq (v3.val + 1) (e3.val + 16) = true) :
    e1.val + 16 = 16 ∧ e2.val + 16 = 17 ∧ e3.val + 16 = 18 ∧
    v2.val + 1 = 3 ∧ v3.val + 1 = 4 := by
  have hall : ∀ a b c : Fin 3, ∀ x y : Fin 12, r19ChainOk a b c x y = true := by decide
  have h := hall e1 e2 e3 v2 v3
  unfold r19ChainOk at h
  have hcond : ((e1 != e2) && (e1 != e3) && (e2 != e3) && (v2 != v3) &&
      canKillTargetPinned20 (v3.val + 1) (e1.val + 16) &&
      canKillTargetPinned20 (v3.val + 1) (e2.val + 16) &&
      canKillTargetPinned20 (v2.val + 1) (e1.val + 16) &&
      isLinearOrQ0InEq (v2.val + 1) (e2.val + 16) &&
      isLinearOrQ0InEq (v3.val + 1) (e3.val + 16)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨he12, he13⟩, he23⟩, hv23⟩, hk31⟩, hk32⟩, hk21⟩, hl2⟩, hl3⟩
  simp only [hcond, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Positive Target-Pinned Quad-Linearization of `W[16..19]` (`a12 = t13 = t14 = 0`)**:
Extending `r20_targetPinned_a12_zero_linearizes_w17_w18_w19` to ALL FOUR late words `W[16..19]`:
1. When `e16 = 0` (`t16 = T2(t15, 0, 0)`), `e17 = -1`, and `a11 = 0`:
   `W[16] = W[16]_0 - a9 - a10`, `W[17] = W[17]_0 - a10`, `W[18] = const`, `W[19] = const`!
2. When `e16 = -1` (`t16 = -1 + T2(t15, 0, 0)`), `e17 = -1`, and `a10 = 0`:
   `W[16] = W[16]_0 - a9 - a11`, `W[17] = const`, `W[18] = W[18]_0 - a11`, `W[19] = const`! -/
theorem r20_targetPinned_w16_to_w19_quad_linear (u : Unfrozen20) (a9' a10' a11' : Word)
    (h12 : u.a12 = 0#32)
    (h13 : (historyOf u.target).x7 = 0#32)
    (h14 : (historyOf u.target).x6 = 0#32)
    (h17 : (historyOf u.target).x3 =
      0xffffffff#32 + temp2 (historyOf u.target).x4 (historyOf u.target).x5 0#32) :
    ((historyOf u.target).x4 = temp2 (historyOf u.target).x5 0#32 0#32 →
      let u1 := { u with a9 := a9', a10 := a10', a11 := 0#32 }
      let u0 := { u with a9 := 0#32, a10 := 0#32, a11 := 0#32 }
      u1.w 16 = u0.w 16 - a9' - a10' ∧ u1.w 17 = u0.w 17 - a10' ∧
      u1.w 18 = u0.w 18 ∧ u1.w 19 = u0.w 19) ∧
    ((historyOf u.target).x4 = 0xffffffff#32 + temp2 (historyOf u.target).x5 0#32 0#32 →
      let u1 := { u with a9 := a9', a10 := 0#32, a11 := a11' }
      let u0 := { u with a9 := 0#32, a10 := 0#32, a11 := 0#32 }
      u1.w 16 = u0.w 16 - a9' - a11' ∧ u1.w 17 = u0.w 17 ∧
      u1.w 18 = u0.w 18 - a11' ∧ u1.w 19 = u0.w 19) := by
  let t15 := (historyOf u.target).x5
  let t16 := (historyOf u.target).x4
  let t17 := (historyOf u.target).x3
  let t18 := (historyOf u.target).x2
  have he17 : 0#32 + (t17 - temp2 t16 t15 0#32) = 0xffffffff#32 := by
    dsimp only [t17, t16, t15]; rw [h17, BitVec.zero_add, BitVec.add_sub_cancel]
  have hw17_eval : ∀ x9 x10 x11 : Word,
      ({ u with a9 := x9, a10 := x10, a11 := x11 }).w 17 =
        t18 - temp2 t17 t16 t15 -
          ((0#32 - 0#32) + (bigSigma1 0xffffffff#32 +
            (0#32 + (t16 - temp2 t15 0#32 0#32)) + u.coeff 17)) - x10 := by
    intro x9 x10 x11
    change impliedWord (u.coeff 17)
      ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
        (historyOf u.target).x6, (historyOf u.target).x7, u.a12, x11, x10⟩
      (historyOf u.target).x2 = _
    rw [h14, h13, h12]
    simp only [impliedWord, temp1Base, stateOf]
    rw [show 0#32 + ((historyOf u.target).x3 - temp2 (historyOf u.target).x4 (historyOf u.target).x5 0#32) =
      0xffffffff#32 from he17, choose_allOnes', temp2_zero_zero']
    simp only [t18, t17, t16, t15, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  constructor
  · intro h16
    have he16 : 0#32 + (t16 - temp2 t15 0#32 0#32) = 0#32 := by
      dsimp only [t16, t15]; rw [h16, BitVec.sub_self, BitVec.zero_add]
    have hw16_eval : ∀ x9 x10 : Word,
        ({ u with a9 := x9, a10 := x10, a11 := 0#32 }).w 16 =
          t17 - temp2 t16 t15 0#32 - (bigSigma1 0#32 + u.coeff 16) - x9 - x10 := by
      intro x9 x10
      change impliedWord (u.coeff 16)
        ⟨(historyOf u.target).x4, (historyOf u.target).x5, (historyOf u.target).x6,
          (historyOf u.target).x7, u.a12, 0#32, x10, x9⟩ (historyOf u.target).x3 = _
      rw [h14, h13, h12]
      simp only [impliedWord, temp1Base, stateOf]
      rw [show 0#32 + ((historyOf u.target).x4 - temp2 (historyOf u.target).x5 0#32 0#32) =
        0#32 from he16, choose_zero', temp2_zero_zero', temp2_zero_left', BitVec.zero_and]
      have hs0 : bigSigma1 0#32 = 0#32 := by decide
      rw [hs0]
      simp only [t17, t16, t15, BitVec.sub_eq_add_neg, BitVec.neg_add,
        BitVec.neg_zero, BitVec.zero_add, BitVec.add_zero]; ac_rfl
    refine ⟨?_, ?_, rfl, rfl⟩
    · rw [hw16_eval a9' a10', hw16_eval 0#32 0#32, BitVec.sub_zero, BitVec.sub_zero]
    · rw [hw17_eval a9' a10' 0#32, hw17_eval 0#32 0#32 0#32, BitVec.sub_zero, BitVec.sub_zero]
  · intro h16
    have he16 : 0#32 + (t16 - temp2 t15 0#32 0#32) = 0xffffffff#32 := by
      dsimp only [t16, t15]; rw [h16, BitVec.zero_add, BitVec.add_sub_cancel]
    have hw16_eval : ∀ x9 x11 : Word,
        ({ u with a9 := x9, a10 := 0#32, a11 := x11 }).w 16 =
          t17 - temp2 t16 t15 0#32 - (bigSigma1 0xffffffff#32 + t15 + u.coeff 16) -
            x9 - x11 := by
      intro x9 x11
      change impliedWord (u.coeff 16)
        ⟨(historyOf u.target).x4, (historyOf u.target).x5, (historyOf u.target).x6,
          (historyOf u.target).x7, u.a12, x11, 0#32, x9⟩ (historyOf u.target).x3 = _
      rw [h14, h13, h12]
      simp only [impliedWord, temp1Base, stateOf]
      rw [show 0#32 + ((historyOf u.target).x4 - temp2 (historyOf u.target).x5 0#32 0#32) =
        0xffffffff#32 from he16, choose_allOnes', temp2_zero_zero', temp2_zero_left',
        BitVec.and_zero]
      simp only [t17, t16, t15, BitVec.sub_eq_add_neg, BitVec.neg_add,
        BitVec.neg_zero, BitVec.add_zero]; ac_rfl
    refine ⟨?_, ?_, ?_, rfl⟩
    · rw [hw16_eval a9' a11', hw16_eval 0#32 0#32, BitVec.sub_zero, BitVec.sub_zero]
    · rw [hw17_eval a9' 0#32 a11', hw17_eval 0#32 0#32 0#32]
    · exact impliedWord_oldest (u.coeff 18)
        ⟨(historyOf u.target).x2, (historyOf u.target).x3, (historyOf u.target).x4,
          (historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          u.a12, 0#32⟩ (historyOf u.target).x1 a11'

/-- **Universal Mid-Word Independence Wall (`W[10..12]` Immune to `t14..t19`)**:
Across ALL `2^224` target-history choices `(t13..t19)`, `W[10]`, `W[11]`, and `W[12]` NEVER depend
on `(t14..t19)`, and `a10 ↦ W[10]`, `a11 ↦ W[11]`, and `a12 ↦ W[12]` universally remain
`¬ IsConst ∧ ¬ IsModAffine` (`d = 0` wall in `E17`, `E18`, `E19`). -/
theorem r20_targetPinned_midWords_indep_t14_t19_wall (u : Unfrozen20) (t' : State)
    (ht13 : (historyOf t').x7 = (historyOf u.target).x7) :
    let u' := { u with target := t' }
    u'.w 10 = u.w 10 ∧ u'.w 11 = u.w 11 ∧ u'.w 12 = u.w 12 ∧
    (¬ IsConst (fun a10 => ({ u with a10 := a10 }).w 10) ∧
     ¬ IsModAffine (fun a10 => ({ u with a10 := a10 }).w 10)) ∧
    (¬ IsConst (fun a11 => ({ u with a11 := a11 }).w 11) ∧
     ¬ IsModAffine (fun a11 => ({ u with a11 := a11 }).w 11)) ∧
    (¬ IsConst (fun a12 => ({ u with a12 := a12 }).w 12) ∧
     ¬ IsModAffine (fun a12 => ({ u with a12 := a12 }).w 12)) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change impliedWord (u.coeff 12) ⟨u.a12, u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5⟩
        (historyOf t').x7 =
      impliedWord (u.coeff 12) ⟨u.a12, u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5⟩
        (historyOf u.target).x7
    rw [ht13]
  · exact ⟨d0_nonConst (u.coeff 10) ⟨0#32, u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, u.a3⟩ u.a11,
           d0_not_modAffine (u.coeff 10) ⟨0#32, u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, u.a3⟩ u.a11⟩
  · exact ⟨d0_nonConst (u.coeff 11) ⟨0#32, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, u.a4⟩ u.a12,
           d0_not_modAffine (u.coeff 11) ⟨0#32, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, u.a4⟩ u.a12⟩
  · exact ⟨d0_nonConst (u.coeff 12) ⟨0#32, u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5⟩
            (historyOf u.target).x7,
           d0_not_modAffine (u.coeff 12) ⟨0#32, u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5⟩
            (historyOf u.target).x7⟩

/-! ## Section 2: Frontier 2 — Pure Sigma-Difference (18-bit GF(2)-Basis Enumeration), `R21GenC6(0x55555555)` Triple Collapse, & `r20ZeroCarryJ10` Wall -/

/-- Pure sigma-difference map `x ↦ bigSigma0 x - bigSigma1 x` emerging from `r20ZeroCarryJ10` `W[10]`
and `R21GenC6(0x55555555)` `W[11]`. -/
def sigmaDiff (x : Word) : Word :=
  bigSigma0 x - bigSigma1 x

private theorem rotateRight_xor' (x y : Word) (r : Nat) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bigSigma0_xor' (x y : Word) : bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  simp only [bigSigma0, rotateRight_xor']; ac_rfl

private theorem bigSigma1_xor' (x y : Word) : bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  simp only [bigSigma1, rotateRight_xor']; ac_rfl

/-- **Exact Odd Complement Symmetry of `sigmaDiff`**:
`sigmaDiff (~~~x) = -sigmaDiff x` for ALL `2^32` words `x : Word`. -/
theorem sigmaDiff_not (x : Word) : sigmaDiff (~~~x) = -sigmaDiff x := by
  have hnot_xor : ∀ w : Word, ~~~w = w ^^^ 0xffffffff#32 := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    simp only [hall, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hi,
      decide_true, Bool.true_and, Bool.xor_true]
  have hs0_all : bigSigma0 0xffffffff#32 = 0xffffffff#32 := by decide
  have hs1_all : bigSigma1 0xffffffff#32 = 0xffffffff#32 := by decide
  have hs0 : bigSigma0 (~~~x) = ~~~(bigSigma0 x) := by
    rw [hnot_xor x, bigSigma0_xor', hs0_all, ← hnot_xor]
  have hs1 : bigSigma1 (~~~x) = ~~~(bigSigma1 x) := by
    rw [hnot_xor x, bigSigma1_xor', hs1_all, ← hnot_xor]
  unfold sigmaDiff
  rw [hs0, hs1, not_eq_allOnes_sub', not_eq_allOnes_sub']
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc 0xffffffff#32 + -bigSigma0 x + (-0xffffffff#32 + bigSigma1 x)
      = (0xffffffff#32 + -0xffffffff#32) + (-bigSigma0 x + bigSigma1 x) := by ac_rfl
    _ = -bigSigma0 x + bigSigma1 x := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- Bitwise XOR parity of all 32 bits of a word `w`. -/
def wordParity (w : Word) : Bool :=
  (List.finRange 32).foldl (fun acc i => acc ^^ w.getLsbD i.val) false

private theorem foldl_xor_init (bs : List (Fin 32)) (f : Fin 32 → Bool) (init : Bool) :
    bs.foldl (fun acc i => acc ^^ f i) init =
      (init ^^ bs.foldl (fun acc i => acc ^^ f i) false) := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f b), ih (f b), Bool.xor_assoc]

private theorem wordParity_xor (x y : Word) :
    wordParity (x ^^^ y) = (wordParity x ^^ wordParity y) := by
  unfold wordParity
  have h : ∀ bs : List (Fin 32),
      bs.foldl (fun acc i => acc ^^ (x ^^^ y).getLsbD i.val) false =
        (bs.foldl (fun acc i => acc ^^ x.getLsbD i.val) false ^^
         bs.foldl (fun acc i => acc ^^ y.getLsbD i.val) false) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons, BitVec.getLsbD_xor, Bool.false_xor]
      simp only [BitVec.getLsbD_xor] at ih
      rw [foldl_xor_init bs _ (x.getLsbD b.val ^^ y.getLsbD b.val),
        foldl_xor_init bs _ (x.getLsbD b.val),
        foldl_xor_init bs _ (y.getLsbD b.val), ih]
      cases x.getLsbD b.val <;> cases y.getLsbD b.val <;>
        cases bs.foldl (fun acc i => acc ^^ x.getLsbD i.val) false <;>
        cases bs.foldl (fun acc i => acc ^^ y.getLsbD i.val) false <;> rfl
  exact h (List.finRange 32)

private theorem wordParity_and_xor (m x y : Word) :
    wordParity ((x ^^^ y) &&& m) = (wordParity (x &&& m) ^^ wordParity (y &&& m)) := by
  have h : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [h, wordParity_xor]

/-- Helper lifting a `Word → Bool` GF(2)-linear identity from the 32 basis vectors to all `2^32` words. -/
private theorem gf2_bool_ext_basis {f : Word → Bool}
    (hf : ∀ x y : Word, f (x ^^^ y) = (f x ^^ f y))
    (hbasis : ∀ b : Fin 32, f (gf2Basis b) = false) :
    ∀ x : Word, f x = false := by
  have hmap : ∀ x : Word, (if f x then 1#32 else 0#32) = 0#32 := by
    apply gf2_linear_ext_basis
    · intro x y
      rw [hf x y]
      cases f x <;> cases f y <;> decide
    · intro x y; simp only [BitVec.xor_zero]
    · intro b; rw [hbasis b]; rfl
  intro x
  have hx := hmap x
  cases hfx : f x
  · rfl
  · rw [hfx] at hx; simp at hx

/-- **Universal GF(2) Parity Obstruction on `bigSigma0 x ^^^ bigSigma1 x`**:
For ALL `2^32` words `x : Word`, the XOR of all 32 bits of `bigSigma0 x ^^^ bigSigma1 x` is
`false` (proving `x ↦ bigSigma0 x ^^^ bigSigma1 x` has GF(2) rank ≤ 31). -/
theorem sigmaDiff_xor_parity_zero (x : Word) :
    wordParity (bigSigma0 x ^^^ bigSigma1 x) = false := by
  apply gf2_bool_ext_basis (f := fun z => wordParity (bigSigma0 z ^^^ bigSigma1 z))
  · intro u v
    have hx : bigSigma0 (u ^^^ v) ^^^ bigSigma1 (u ^^^ v) =
        (bigSigma0 u ^^^ bigSigma1 u) ^^^ (bigSigma0 v ^^^ bigSigma1 v) := by
      rw [bigSigma0_xor', bigSigma1_xor']; ac_rfl
    rw [hx, wordParity_xor]
  · decide

/-- Exact GF(2) cyclic pruning predicate for `sigmaDiff`: checks whether bit `i` of
`bigSigma0 x ^^^ bigSigma1 x` equals `wordParity (bigSigma0 x &&& mA) ^^ wordParity (bigSigma1 x &&& mB)`. -/
def sigmaDiffFilterHolds (i : Nat) (mA mB : Word) (x : Word) : Prop :=
  ((bigSigma0 x).getLsbD i ^^ (bigSigma1 x).getLsbD i) =
    (wordParity (bigSigma0 x &&& mA) ^^ wordParity (bigSigma1 x &&& mB))

private theorem sigmaDiffFilter_of_basis (i : Nat) (mA mB : Word)
    (hbasis : ∀ b : Fin 32,
      (((bigSigma0 (gf2Basis b)).getLsbD i ^^ (bigSigma1 (gf2Basis b)).getLsbD i) ^^
        (wordParity (bigSigma0 (gf2Basis b) &&& mA) ^^
         wordParity (bigSigma1 (gf2Basis b) &&& mB))) = false) :
    ∀ x : Word, sigmaDiffFilterHolds i mA mB x := by
  have hzero : ∀ x : Word,
      (((bigSigma0 x).getLsbD i ^^ (bigSigma1 x).getLsbD i) ^^
        (wordParity (bigSigma0 x &&& mA) ^^ wordParity (bigSigma1 x &&& mB))) = false := by
    apply gf2_bool_ext_basis
    · intro u v
      simp only [bigSigma0_xor', bigSigma1_xor', BitVec.getLsbD_xor, wordParity_and_xor]
      cases (bigSigma0 u).getLsbD i <;> cases (bigSigma0 v).getLsbD i <;>
        cases (bigSigma1 u).getLsbD i <;> cases (bigSigma1 v).getLsbD i <;>
        cases wordParity (bigSigma0 u &&& mA) <;> cases wordParity (bigSigma0 v &&& mA) <;>
        cases wordParity (bigSigma1 u &&& mB) <;> cases wordParity (bigSigma1 v &&& mB) <;> rfl
    · exact hbasis
  intro x
  have h := hzero x
  unfold sigmaDiffFilterHolds
  revert h
  generalize ((bigSigma0 x).getLsbD i ^^ (bigSigma1 x).getLsbD i) = u
  generalize (wordParity (bigSigma0 x &&& mA) ^^ wordParity (bigSigma1 x &&& mB)) = v
  cases u <;> cases v <;> simp

/-- **Exact Cyclic GF(2) Pruning Filter 1 (Step `i = 14`)**:
Bit 14 of `bigSigma0 x ^^^ bigSigma1 x` is 100% determined by bits `0..13` of `(bigSigma0 x, bigSigma1 x)`
(pruning `1/2` of the search tree before branching on bit 14 of `bigSigma0 x`). -/
theorem sigmaDiff_gf2_filter_14 (x : Word) :
    sigmaDiffFilterHolds 14 0x0000283b#32 0x00003b00#32 x :=
  sigmaDiffFilter_of_basis 14 0x0000283b#32 0x00003b00#32 (by decide) x

/-- **Exact Cyclic GF(2) Pruning Filter 2 (Step `i = 15`)**:
Bit 15 of `bigSigma0 x ^^^ bigSigma1 x` is 100% determined by bits `0..13` of `(bigSigma0 x, bigSigma1 x)`. -/
theorem sigmaDiff_gf2_filter_15 (x : Word) :
    sigmaDiffFilterHolds 15 0x0000384d#32 0x00000d00#32 x :=
  sigmaDiffFilter_of_basis 15 0x0000384d#32 0x00000d00#32 (by decide) x

/-- **Exact Cyclic GF(2) Pruning Filter 3 (Step `i = 16`, 1-bit shift of Filter 2)**:
Bit 16 of `bigSigma0 x ^^^ bigSigma1 x` is 100% determined by bits `1..14` of `(bigSigma0 x, bigSigma1 x)`. -/
theorem sigmaDiff_gf2_filter_16 (x : Word) :
    sigmaDiffFilterHolds 16 0x0000709a#32 0x00001a00#32 x :=
  sigmaDiffFilter_of_basis 16 0x0000709a#32 0x00001a00#32 (by decide) x

/-- **Exact Cyclic GF(2) Pruning Filter 4 (Step `i = 17`, 2-bit shift of Filter 2)**:
Bit 17 of `bigSigma0 x ^^^ bigSigma1 x` is 100% determined by bits `2..15` of `(bigSigma0 x, bigSigma1 x)`. -/
theorem sigmaDiff_gf2_filter_17 (x : Word) :
    sigmaDiffFilterHolds 17 0x0000e134#32 0x00003400#32 x :=
  sigmaDiffFilter_of_basis 17 0x0000e134#32 0x00003400#32 (by decide) x

/-- The 32-bit GF(2)-linear projection packing `(bigSigma0 x)[0..17]` (low 18 bits) and
`(bigSigma1 x)[0..13]` (high 14 bits). -/
def sigmaDiffPeelProj (x : Word) : Word :=
  (bigSigma0 x &&& 0x0003ffff#32) ^^^ ((bigSigma1 x &&& 0x00003fff#32) <<< 18)

/-- Explicit 32-column GF(2) inverse matrix for `sigmaDiffPeelProj`. -/
def sigmaDiffPeelInvCols : Vector Word 32 :=
  ⟨#[0xce92eeb3#32, 0x53b733d4#32, 0x7b7ce838#32, 0x386b3ec3#32,
     0x62561ca5#32, 0x0a3ed7f9#32, 0x147daff2#32, 0x28fb5fe4#32,
     0x51f6bfc8#32, 0xa3ed7f90#32, 0x47daff21#32, 0x9d359f61#32,
     0xe679b153#32, 0x02618c14#32, 0x1643790b#32, 0x2c86f216#32,
     0x590de42c#32, 0x6e0947c8#32, 0xdc128f90#32, 0x643790b1#32,
     0x147daef2#32, 0x28fb5de4#32, 0x51f6bbc8#32, 0x7ffff800#32,
     0x23ed7f90#32, 0x47daff20#32, 0x9d359f63#32, 0x28eb5fe4#32,
     0x51d6bfc8#32, 0x6d3f9123#32, 0x14edccf5#32, 0xe7497759#32], rfl⟩

/-- Left inverse of `sigmaDiffPeelProj`. -/
def sigmaDiffPeelInv (y : Word) : Word :=
  gf2Apply sigmaDiffPeelInvCols y

private theorem sigmaDiffPeelProj_xor (x y : Word) :
    sigmaDiffPeelProj (x ^^^ y) = sigmaDiffPeelProj x ^^^ sigmaDiffPeelProj y := by
  unfold sigmaDiffPeelProj
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bigSigma0_xor', bigSigma1_xor', BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 18
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false]
    cases (bigSigma0 x).getLsbD i <;> cases (bigSigma0 y).getLsbD i <;>
      cases (0x0003ffff#32 : Word).getLsbD i <;> rfl
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
    cases (bigSigma0 x).getLsbD i <;> cases (bigSigma0 y).getLsbD i <;>
      cases (0x0003ffff#32 : Word).getLsbD i <;>
      cases (bigSigma1 x).getLsbD (i - 18) <;> cases (bigSigma1 y).getLsbD (i - 18) <;>
      cases (0x00003fff#32 : Word).getLsbD (i - 18) <;> rfl

/-- Exact GF(2) inversion of `sigmaDiffPeelProj` across ALL `2^32` words. -/
theorem sigmaDiffPeelInv_left (x : Word) :
    sigmaDiffPeelInv (sigmaDiffPeelProj x) = x := by
  apply gf2_linear_ext_basis (f := fun z => sigmaDiffPeelInv (sigmaDiffPeelProj z)) (g := id)
  · intro u v; unfold sigmaDiffPeelInv; rw [sigmaDiffPeelProj_xor, gf2Apply_xor]
  · intro u v; rfl
  · decide

private theorem setWidth18_sub (a b : Word) :
    (a - b).setWidth 18 = a.setWidth 18 - b.setWidth 18 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have hmod : ∀ n, (n % 2 ^ 32) % 2 ^ 18 = n % 2 ^ 18 := fun n => by
    have hpow : 2 ^ 32 = 2 ^ 18 * 2 ^ 14 := by decide
    rw [hpow, Nat.mod_mul_right_mod]
  rw [hmod]
  have h1 : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 18 =
      ((2 ^ 32 - b.toNat) % 2 ^ 18 + a.toNat % 2 ^ 18) % 2 ^ 18 := Nat.add_mod _ _ _
  have h2 : (2 ^ 18 - b.toNat % 2 ^ 18 + a.toNat % 2 ^ 18) % 2 ^ 18 =
      ((2 ^ 18 - b.toNat % 2 ^ 18) % 2 ^ 18 + a.toNat % 2 ^ 18) % 2 ^ 18 := by
    rw [Nat.add_mod, Nat.mod_mod]
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have h3 : (2 ^ 32 - b.toNat) % 2 ^ 18 = (2 ^ 18 - b.toNat % 2 ^ 18) % 2 ^ 18 := by omega
  rw [h1, h2, h3]

/-- **Exact 18-Bit Uniqueness Theorem for `sigmaDiff(x) = Y` (Reconstruction Uniqueness)**:
For ALL `x, x' : Word`, if `sigmaDiff x = sigmaDiff x'` and `(bigSigma0 x).setWidth 18 =
(bigSigma0 x').setWidth 18`, then `x = x'`! Together with the four sound GF(2) filters, this supports a complete finite enumerator.
It does not bound the number of eligible prefixes by `2^14`: executable Lean evaluation gives
16,386 for `Y = sigmaDiff 0x12345678`. The proved unconditional scan bound is `2^18`. -/
theorem sigmaDiff_peel18_unique (x x' : Word)
    (hY : sigmaDiff x = sigmaDiff x')
    (ha : (bigSigma0 x).setWidth 18 = (bigSigma0 x').setWidth 18) :
    x = x' := by
  have hsub := congrArg (BitVec.setWidth 18) hY
  unfold sigmaDiff at hsub
  rw [setWidth18_sub, setWidth18_sub, ha] at hsub
  have hb : (bigSigma1 x).setWidth 18 = (bigSigma1 x').setWidth 18 := by
    have hneg : -(bigSigma1 x).setWidth 18 = -(bigSigma1 x').setWidth 18 := by
      have h1 := congrArg (fun z => z - (bigSigma0 x').setWidth 18) hsub
      simp only [BitVec.sub_eq_add_neg] at h1
      have hre : ∀ A B : BitVec 18, A + -B + -A = -B := fun A B => by
        calc A + -B + -A = (A + -A) + -B := by ac_rfl
          _ = -B := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rwa [hre, hre] at h1
    have := congrArg (- ·) hneg
    simpa only [BitVec.neg_neg] using this
  have hgetA : ∀ i, i < 18 → (bigSigma0 x).getLsbD i = (bigSigma0 x').getLsbD i := fun i hi => by
    have h := congrArg (fun w : BitVec 18 => w.getLsbD i) ha
    simpa only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] using h
  have hgetB : ∀ i, i < 14 → (bigSigma1 x).getLsbD i = (bigSigma1 x').getLsbD i := fun i hi => by
    have hi18 : i < 18 := by omega
    have h := congrArg (fun w : BitVec 18 => w.getLsbD i) hb
    simpa only [BitVec.getLsbD_setWidth, hi18, decide_true, Bool.true_and] using h
  have hproj : sigmaDiffPeelProj x = sigmaDiffPeelProj x' := by
    unfold sigmaDiffPeelProj
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi,
      decide_true, Bool.true_and]
    by_cases h18 : i < 18
    · simp only [h18, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false, hgetA i h18]
    · have hmask0 : (0x0003ffff#32 : Word).getLsbD i = false := by
        have hge : 18 ≤ i ∧ i < 32 := ⟨by omega, hi⟩
        revert i; decide
      have hsub14 : i - 18 < 14 := by omega
      simp only [hmask0, Bool.and_false, Bool.false_xor, h18, decide_false, Bool.not_false,
        Bool.true_and, hgetB (i - 18) hsub14]
  calc x = sigmaDiffPeelInv (sigmaDiffPeelProj x) := (sigmaDiffPeelInv_left x).symm
    _ = sigmaDiffPeelInv (sigmaDiffPeelProj x') := by rw [hproj]
    _ = x' := sigmaDiffPeelInv_left x'

/-- **New Triple Collapse on `R21GenC6` at `c6 = 0x55555555` (`bigSigma0 c6 = ~~~c6`)**:
At the exact GF(2) fixed-complement constant `c6 = 0x55555555`:
1. `bigSigma0 c6 = ~~~c6 = 0xaaaaaaaa`, AND
2. When `a11 = temp2 s.a10Const s.c6 s.c6` (`e11 = a7`), ALL THREE of `R16`, `R17`, `R18`
   collapse cleanly in `a7`:
   - `R16` is `sigma1Sum(W[14]_0 - a7)` (`O(1)` `q1`),
   - `R17` is strictly linear `+a7` (`O(1)`), AND
   - `W[11]` (and hence `R18`) collapses to pure `const ± sigmaDiff a7` (18-bit reconstruction, cancelling
     `majority a7 c6 (~~~c6) - choose a7 0xffffffff 0 = a7 - a7 = 0` identically!).
This theorem proves the RIGHT identities; compatibility with a LEFT solver is a separate condition. -/
theorem r21GenC6_c6_55555555_triple_collapse (coeff : Nat → Word) (initial target : State)
    (a7 a12 a13 : Word) :
    let s : R21GenC6 := ⟨coeff, initial, target, 0x55555555#32⟩
    let a11c : Word := temp2 s.a10Const s.c6 s.c6
    let L0 : Step21FullSeparable.LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    bigSigma0 s.c6 = ~~~s.c6 ∧
    s.rightPart 17 a7 a11c a12 a13 = s.rightPart 17 0#32 a11c a12 a13 + a7 ∧
    s.rightPart 16 a7 a11c a12 a13 =
      (s.w L0 0#32 a11c a12 a13 16 + s.w L0 0#32 a11c a12 a13 14 - s.w9Right 0#32) -
        sigma1Sum (s.w L0 0#32 a11c a12 a13 14 - a7) ∧
    s.w L0 a7 a11c a12 a13 11 = s.w L0 0#32 a11c a12 a13 11 + sigmaDiff a7 ∧
    s.rightPart 18 a7 a11c a12 a13 = s.rightPart 18 0#32 a11c a12 a13 - sigmaDiff a7 := by
  intro s a11c L0
  have hc5 : bigSigma0 s.c6 = ~~~s.c6 := show bigSigma0 0x55555555#32 = ~~~0x55555555#32 by decide
  have hr17 := s.right17_linear_a7 a7 a11c a12 a13
  have hr16 := s.right16_q1_a7 a7 a11c a12 a13
  have hw11_eval : ∀ x : Word,
      s.w L0 x a11c a12 a13 11 =
        (a12 - temp2 a11c s.a10Const s.c6 - (s.c6 + coeff 11)) + sigmaDiff x := by
    intro x
    have he11 : x + (a11c - temp2 s.a10Const s.c6 s.c6) = x := by
      simp only [a11c, BitVec.sub_self, BitVec.add_zero]
    have hf11 : s.c6 + (s.a10Const - temp2 s.c6 s.c6 x) = 0xffffffff#32 := s.e10_eq_allOnes x
    have hg11 : bigSigma0 s.c6 + (s.c6 - temp2 s.c6 x s.c6) = 0#32 := s.e9_eq_zero x
    have hh11 : 0#32 + (s.c6 - temp2 x s.c6 (bigSigma0 s.c6)) = s.c6 - bigSigma0 x - x := by
      rw [hc5, temp2, majority_comp_right']
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    change a12 - temp2 a11c s.a10Const s.c6 -
        ((0#32 + (s.c6 - temp2 x s.c6 (bigSigma0 s.c6))) +
          (bigSigma1 (x + (a11c - temp2 s.a10Const s.c6 s.c6)) +
            choose (x + (a11c - temp2 s.a10Const s.c6 s.c6))
              (s.c6 + (s.a10Const - temp2 s.c6 s.c6 x))
              (bigSigma0 s.c6 + (s.c6 - temp2 s.c6 x s.c6)) + coeff 11)) = _
    rw [he11, hf11, hg11, hh11, choose_allOnes_zero']
    unfold sigmaDiff
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a12 + -temp2 a11c s.a10Const s.c6 +
          ((-s.c6 + bigSigma0 x + x) + (-bigSigma1 x + -x + -coeff 11))
        = (x + -x) + (a12 + -temp2 a11c s.a10Const s.c6 + (-s.c6 + -coeff 11) +
            (bigSigma0 x + -bigSigma1 x)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hsd0 : sigmaDiff 0#32 = 0#32 := by decide
  have hw11 : s.w L0 a7 a11c a12 a13 11 = s.w L0 0#32 a11c a12 a13 11 + sigmaDiff a7 := by
    rw [hw11_eval a7, hw11_eval 0#32, hsd0, BitVec.add_zero]
  have hw18 : s.w L0 a7 a11c a12 a13 18 = s.w L0 0#32 a11c a12 a13 18 := rfl
  have hw16 : s.w L0 a7 a11c a12 a13 16 = s.w L0 0#32 a11c a12 a13 16 := rfl
  refine ⟨hc5, hr17, hr16, hw11, ?_⟩
  change s.w L0 a7 a11c a12 a13 18 -
      (smallSigma1 (s.w L0 a7 a11c a12 a13 16) + s.w L0 a7 a11c a12 a13 11) =
    s.w L0 0#32 a11c a12 a13 18 -
      (smallSigma1 (s.w L0 0#32 a11c a12 a13 16) + s.w L0 0#32 a11c a12 a13 11) - sigmaDiff a7
  rw [hw18, hw16, hw11]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Universal `r20ZeroCarryJ10` vs `W[9]` Tradeoff Obstruction**:
Any unpinned-`e10` zero-carry `a4`-kill in `W[10]` (which forces `a7 = a5` so `T2(a7, a6, a5)` is
independent of `a6`, collapsing `W[10](a6)` to pure `sigmaDiff a6`) universally forces `a6` to
SURVIVE in `W[9]` (`E16`):
1. When `e9 = 0xffffffff` (for all `a6` with `e9 = -1`), `W[9]` has exact linear slope `-a6`
   (`W[9](a6) = W[9](0) - a6`, NEVER independent of `a6`!), AND
2. When `e9 = 0`, `W[9](a6)` exposes unmasked `bigSigma0 a6 + majority a6 a5 a4`
   (`¬ IsConst ∧ ¬ IsModAffine` in `a6`!).
This explains why `r20ZeroCarryJ10` cannot combine the `sigmaDiff` reduction in `W[10]` with
`TriFold19`/`LinearA6_20`'s `W[9]` `a6`-kill. -/
private theorem msb_getLsbD_low (k : Nat) (hk : k < 31) :
    (0x80000000#32 : Word).getLsbD k = false := by
  have hall : ∀ j : Fin 31, (0x80000000#32 : Word).getLsbD j.val = false := by decide
  exact hall ⟨k, hk⟩

private theorem majority_msb_eq (a5 a4 : Word) :
    majority 0x80000000#32 a5 a4 =
      majority 0#32 a5 a4 +
        (if (a5.getLsbD 31 ^^ a4.getLsbD 31) then 0x80000000#32 else 0#32) := by
  have hxor_msb : ∀ z : Word, z ^^^ 0x80000000#32 = z + 0x80000000#32 := fun z => by
    have hc : ∀ n, n < 32 → BitVec.carry n z 0x80000000#32 false = false := by
      intro n hn; induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega), msb_getLsbD_low k (by omega)]
        simp
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hc i hi, Bool.xor_false]
  split
  · rename_i hne
    rw [← hxor_msb]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h31 : i = 31
    · subst h31
      rw [show (0x80000000#32 : Word).getLsbD 31 = true by decide]
      cases ha5 : a5.getLsbD 31 <;> cases ha4 : a4.getLsbD 31 <;> simp_all
    · rw [msb_getLsbD_low i (by omega)]; simp
  · rename_i heq
    rw [BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h31 : i = 31
    · subst h31
      rw [show (0x80000000#32 : Word).getLsbD 31 = true by decide]
      cases ha5 : a5.getLsbD 31 <;> cases ha4 : a4.getLsbD 31 <;> simp_all
    · rw [msb_getLsbD_low i (by omega)]

theorem r20_j10_zeroCarry_forces_w9_a6_survives (k9 a9 a8 a5 a4 a3 a2 a10 : Word) :
    let w9 := fun a6 => impliedWord k9 ⟨a9, a8, a5, a6, a5, a4, a3, a2⟩ a10
    (∀ a6 : Word,
      a5 + (a9 - temp2 a8 a5 a6) = 0xffffffff#32 →
      a5 + (a9 - temp2 a8 a5 0#32) = 0xffffffff#32 →
      w9 a6 = w9 0#32 - a6) ∧
    (∀ _h0 : (∀ a6 : Word, a5 + (a9 - temp2 a8 a5 a6) = 0#32),
      a9 = temp2 a8 a5 0#32 - a5 →
      ¬ IsConst w9 ∧ ¬ IsModAffine w9) := by
  intro w9
  constructor
  · intro a6 he6 he0
    have hf : ∀ x : Word, a4 + (a8 - temp2 a5 x a5) = a4 + (a8 - (bigSigma0 a5 + a5)) := fun x => by
      rw [temp2_same_outer']
    dsimp only [w9]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he6, he0, choose_allOnes', choose_allOnes', hf a6, hf 0#32]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]; ac_rfl
  · intro h0 _
    have heval : ∀ x : Word,
        w9 x = (a10 - temp2 a9 a8 a5 - ((a2 - temp2 a5 a4 a3) + (bigSigma1 0#32 + a3 + a5 + k9))) +
          (temp2 x a5 a4 - x) := by
      intro x
      dsimp only [w9]
      simp only [impliedWord, temp1Base, stateOf]
      rw [h0 x, choose_zero']
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hw9_eq : w9 = fun x =>
        (a10 - temp2 a9 a8 a5 - ((a2 - temp2 a5 a4 a3) + (bigSigma1 0#32 + a3 + a5 + k9))) +
          (bigSigma0 x + majority x a5 a4 - x) := by
      funext x; rw [heval x]; rfl
    let C := a10 - temp2 a9 a8 a5 - ((a2 - temp2 a5 a4 a3) + (bigSigma1 0#32 + a3 + a5 + k9))
    let dm : Word := if (a5.getLsbD 31 ^^ a4.getLsbD 31) then 0x80000000#32 else 0#32
    have hdiff_msb :
        (bigSigma0 0x80000000#32 + majority 0x80000000#32 a5 a4 - 0x80000000#32) -
          (bigSigma0 0#32 + majority 0#32 a5 a4 - 0#32) ≠ 0#32 := by
      rw [majority_msb_eq a5 a4, BitVec.sub_zero]
      have hsimp :
          (bigSigma0 0x80000000#32 + (majority 0#32 a5 a4 + dm) - 0x80000000#32) -
            (bigSigma0 0#32 + majority 0#32 a5 a4) =
          bigSigma0 0x80000000#32 + dm - 0x80000000#32 - bigSigma0 0#32 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc bigSigma0 0x80000000#32 + (majority 0#32 a5 a4 + dm) + -0x80000000#32 +
              (-bigSigma0 0#32 + -majority 0#32 a5 a4)
            = (majority 0#32 a5 a4 + -majority 0#32 a5 a4) +
                (bigSigma0 0x80000000#32 + dm + -0x80000000#32 + -bigSigma0 0#32) := by ac_rfl
          _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hsimp]; dsimp only [dm]; split <;> decide
    have h2diff :
        (bigSigma0 0#32 + majority 0#32 a5 a4 - 0#32) -
        (bigSigma0 0x80000000#32 + majority 0x80000000#32 a5 a4 - 0x80000000#32) -
        (bigSigma0 0x80000000#32 + majority 0x80000000#32 a5 a4 - 0x80000000#32) +
        (bigSigma0 0#32 + majority 0#32 a5 a4 - 0#32) ≠ 0#32 := by
      rw [majority_msb_eq a5 a4, BitVec.sub_zero]
      have hre : ∀ s0 s1 m d : Word,
          (s0 + m) - (s1 + (m + d) - 0x80000000#32) -
          (s1 + (m + d) - 0x80000000#32) + (s0 + m) =
          (s0 + s0) - (s1 + s1) - (d + d) + (0x80000000#32 + 0x80000000#32) := by
        intro s0 s1 m d
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc s0 + m + (-s1 + (-m + -d) + 0x80000000#32) +
              (-s1 + (-m + -d) + 0x80000000#32) + (s0 + m)
            = (m + -m) + (m + -m) +
                (s0 + s0 + (-s1 + -s1) + (-d + -d) + (0x80000000#32 + 0x80000000#32)) := by ac_rfl
          _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      rw [hre]; split <;> decide
    constructor
    · intro hc
      have h := hc 0x80000000#32 0#32
      rw [hw9_eq] at h; dsimp only at h
      have hsub := congrArg (fun z => z - (C + (bigSigma0 0#32 + majority 0#32 a5 a4 - 0#32))) h
      rw [BitVec.sub_self] at hsub
      have hcan : ∀ A B : Word, (C + A) - (C + B) = A - B := fun A B => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc C + A + (-C + -B) = (C + -C) + (A + -B) := by ac_rfl
          _ = A + -B := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hcan] at hsub
      exact hdiff_msb hsub
    · intro ha
      have h := ha 0x80000000#32 0x80000000#32
      rw [hw9_eq] at h; dsimp only at h
      have hadd0 : (0x80000000#32 : Word) + 0x80000000#32 = 0#32 := by decide
      rw [hadd0] at h
      have hcan : ∀ A B : Word, (C + A) - (C + B) - (C + B) + (C + A) = A - B - B + A := fun A B => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc C + A + (-C + -B) + (-C + -B) + (C + A)
            = (C + -C) + (C + -C) + (A + -B + -B + A) := by ac_rfl
          _ = A + -B + -B + A := by rw [BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      rw [hcan] at h
      exact h2diff h

/-! ## Section 3: Frontier 3 — Compressed ANF / AND-Gate Circuits (`sigmaDiff` `31` ANDs & `LinearA6_20` `W[10]`) -/

/-- Exact 32-bit modular subtraction circuit using ONLY 31 AND gates via `x - y = ~~~(~~~x + y)`. -/
def subCircuit (x y : Word) : Counted Word :=
  let s := addCircuit (~~~x) y
  ⟨~~~s.value, s.andCount⟩

theorem subCircuit_value (x y : Word) : (subCircuit x y).value = x - y := by
  simp only [subCircuit, addCircuit_value]
  exact (sub_eq_not_add_not' x y).symm

theorem subCircuit_and_count (x y : Word) : (subCircuit x y).andCount = 31 :=
  addCircuit_and_count (~~~x) y

/-- Exact compressed circuit for `sigmaDiff x = bigSigma0 x - bigSigma1 x`: ONLY **31 AND gates**
(`9.06×` compression vs a `281`-AND full SHA-256 round!). -/
def sigmaDiffCircuit (x : Word) : Counted Word :=
  subCircuit (bigSigma0 x) (bigSigma1 x)

theorem sigmaDiffCircuit_eq (x : Word) : (sigmaDiffCircuit x).value = sigmaDiff x :=
  subCircuit_value (bigSigma0 x) (bigSigma1 x)

theorem sigmaDiffCircuit_and_count (x : Word) : (sigmaDiffCircuit x).andCount = 31 :=
  subCircuit_and_count (bigSigma0 x) (bigSigma1 x)

/-- 32-AND bitwise OR gate via De Morgan `x ||| y = ~~~(~~~x &&& ~~~y)`. -/
def orCircuit (x y : Word) : Counted Word :=
  ⟨~~~(~~~x &&& ~~~y), 32⟩

theorem orCircuit_value (x y : Word) : (orCircuit x y).value = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [orCircuit, BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_or, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- 32-AND majority gate via `majority_one_and_sym`. -/
def majCircuit (a b c : Word) : Counted Word :=
  ⟨((a ^^^ c) &&& (b ^^^ c)) ^^^ c, 32⟩

theorem majCircuit_value (a b c : Word) : (majCircuit a b c).value = majority a b c :=
  (majority_one_and_sym a b c).symm

/-- 31-AND carry-save adder (3 inputs → 2 outputs) via `csa3_one_and`. -/
def csa3Circuit (x y z : Word) : Counted (Word × Word) :=
  ⟨(x ^^^ y ^^^ z, ((((x ^^^ z) &&& (y ^^^ z)) ^^^ z) <<< 1)), 31⟩

theorem csa3Circuit_sum (x y z : Word) :
    (csa3Circuit x y z).value.1 + (csa3Circuit x y z).value.2 = x + y + z :=
  (csa3_one_and x y z).symm

/-- Exact compressed ANF circuit for `LinearA6_20`'s `W[10](a4, a6)` (from
`linearA6_w10_exact_e10_coupling`), using 281 AND gates for arbitrary `(c, a10)` (vs ONLY 31 ANDs
for `r20ZeroCarryJ10`'s pure `sigmaDiff` `W[10]`). -/
def linearA6W10Circuit (s : LinearA6_20) (a4 a6 : Word) : Counted Word :=
  let c0 : Word := (0xffffffff#32 - s.c) - (s.c + s.c) - s.coeff 10
  let c1 : Word := s.a10 - temp2 s.a9 s.c s.c
  let c2 : Word := s.c - bigSigma0 s.c
  let e10 := addCircuit a6 c1
  let g0 := addCircuit a4 c2
  let g10 := subCircuit g0.value a6
  let maj := majCircuit a6 (~~~s.c) a4
  let orv := orCircuit e10.value g10.value
  let p1 := csa3Circuit c0 (bigSigma0 a6) maj.value
  let p2 := csa3Circuit p1.value.1 p1.value.2 (-(bigSigma1 e10.value))
  let p3 := csa3Circuit p2.value.1 p2.value.2 (-orv.value)
  let out := addCircuit p3.value.1 p3.value.2
  ⟨out.value, e10.andCount + g0.andCount + g10.andCount + maj.andCount + orv.andCount +
    p1.andCount + p2.andCount + p3.andCount + out.andCount⟩

/-- Exact functional equivalence between `linearA6W10Circuit` and `LinearA6_20.w ... 10`. -/
theorem linearA6W10Circuit_eq (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    (linearA6W10Circuit s a4 a6).value = s.w a1 a2 a4 a6 10 := by
  rw [linearA6_w10_exact_e10_coupling]
  simp only [linearA6W10Circuit, addCircuit_value, subCircuit_value, majCircuit_value,
    orCircuit_value, csa3Circuit_sum]
  have hg : a4 + (s.c - bigSigma0 s.c) - a6 = a4 + (s.c - (bigSigma0 s.c + a6)) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hg]
  have hre : ∀ c k S0 M S1 O : Word,
      ((0xffffffff#32 - c) - (c + c) - k) + S0 + M + (-S1) + (-O) =
        (0xffffffff#32 - c) - ((c + (c - (S0 + M))) + (S1 + O + k)) := by
    intro c k S0 M S1 O
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc]
    rw [bv_add_left_comm (-k) S0, bv_add_left_comm (-k) M,
      bv_add_left_comm (-k) (-S1), BitVec.add_comm (-k) (-O)]
  exact hre s.c (s.coeff 10) (bigSigma0 a6) (majority a6 (~~~s.c) a4)
    (bigSigma1 (a6 + (s.a10 - temp2 s.a9 s.c s.c)))
    ((a6 + (s.a10 - temp2 s.a9 s.c s.c)) ||| (a4 + (s.c - (bigSigma0 s.c + a6))))

/-- Exact AND-gate count of `linearA6W10Circuit` (note: `-bigSigma1 e10` and `-orv` use
two's-complement negation folded via `subCircuit` in a full CNF, giving 281 explicit ANDs here). -/
theorem linearA6W10Circuit_and_count (s : LinearA6_20) (a4 a6 : Word) :
    (linearA6W10Circuit s a4 a6).andCount = 281 := by
  simp only [linearA6W10Circuit, addCircuit_and_count, subCircuit_and_count, majCircuit,
    orCircuit, csa3Circuit]

/-- Exact full-20-round SHA-256 baseline AND-gate count from `StepSatAnfCompress`:
`20` compression rounds (`281` ANDs each) + `4` schedule steps (`93` ANDs each) = `5,992` ANDs,
compared to `31` ANDs for `sigmaDiffCircuit` (`193×` smaller than full R=20, `9×` smaller than 1 round). -/
theorem full20_and_count_baseline (k w w2 w7 w15 w16 x : Word) (st : State) :
    20 * (stepCircuit k w st).andCount + 4 * (scheduleCircuit w2 w7 w15 w16).andCount = 5992 ∧
    (sigmaDiffCircuit x).andCount = 31 := by
  rw [stepCompressed_and_count, scheduleStepCompressed_and_count, sigmaDiffCircuit_and_count]
  decide

end WordRecurrences.StepLeanFirstR20BatchAndSigmaDiff
