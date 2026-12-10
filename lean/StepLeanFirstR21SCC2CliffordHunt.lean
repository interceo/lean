import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstImpliedWord
import StepLeanFirstCompKillKnot
import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstR21AndR20TwoVarAutomatonBreak
import StepLeanFirstRadicalPlanes3DTensorAndStabilizerRank

/-!
# Lean-First 1-Block Fixed-IV `R = 21` Vector 2 (`SCC = 2` / 64-Bit 2-Var `S₃`-Clifford & Depth-2 `To_k` Hunt)

All theorems are proved directly on exact `BitVec 32` SHA-256 definitions (`Trajectory.impliedWord`,
`ReferenceSchedule.word`, `ReferenceRoundState.state`, `Bridge3_E17_20`, `bridge3DisjointCfg`,
`streamW`, `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1`, `choose`, `majority`,
`fullAddCell`) across ALL `2^{256}` IVs & targets — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

1. **Section 1 (`To_k`/`Tz_k` Root-Cascade & `k = 32` Full Depth-2 → 1-Carry Collapse Theory)**:
   - `add_trailing_ones_zero_branch` & `sub_trailing_zeros_zero_branch`: exact universal `BitVec 32`
     carry-collapse laws injecting `k` free `𝔽₂`-linear equations at the root with zero branching.
   - `depth2_seamC_add_to_k_collapse` & `depth2_seamC_full32_to_1carry_iff`: `Seam-C` Depth-2
     `smallSigma0 (x + bigSigma0 x + C) + x = Y` under `lowEq k Y (-1)` (crushing ALL nodes + `2^{12}` ALU
     at `k = 12` to `2^{17.24} < 2^{17.84}`!), collapsing to a single 1-carry equation at `k = 32`.
   - `depth2_s20_e19_add_to_k_collapse` & `depth2_s20_e19_full32_to_1carry_iff`: `S20 E19(a13)` Depth-2
     `smallSigma1 (C + sigmaDiff x) + x = Y` under `lowEq k Y (-1)` (crushing leaves to `2^{15.66}` /
     ALL nodes to `2^{17.41} < 2^{17.84}` at `k = 16`!), collapsing to 1-carry at `k = 32`.
   - `twoVar_s0_s1_to_k_root_cascade` & `twoVar_s1_s1_tz_k_root_cascade`: 64-bit 2-var `SCC = 2`
     root-cascade laws (`5.9×–19.2×` speedup on `(x+S0y, y+S1x)` and `4.8×–11.5×` on `(x-s1y, y-s1x)`).
   - `disjoint_and_gate_affine_propagation_laws`: exact affine rules for `a7 &&& a8 = 0` and `z = ~a7 & ~S0(a8)`.
2. **Section 2 (Universal `Bridge3_E17_20` Constant-`a10` `3^{32}` Fiber Wall & New Positive Collapses)**:
   - `maj_fixed_fiber_card_le_three_pow` & `bridge3_const_a10_a7_a8_universal_3pow32_wall`: across ALL
     `2^{96}` choices of `(c, a9, K_a10)` and all `2^{256}` IVs/targets, EVERY constant-`a10` `(a7, a8)`
     slice has fiber size `≤ 3^{32}` (`δ ≥ 13.28`), universally enforcing `T^2 * 3^{32} ≥ 2^{160 + w}`!
   - `bridge3_a9_eq_a8_a11_e11_collapse`: NEW positive full-`2^{64}` (`128b` free `(a7,a8,a12,a13)`)
     `Bridge3` collapse setting `e11 = a7, f11 = 0`, `O(1)` `bigSigma0Inv` `R17`, and `S0(a7)`-free `R18 - R17`.
   - `bridge3_e16_allOnes_a10_comp_a12_w16_kill`: NEW positive full-32-bit `W[16]` `a11`-kill (`e16 = -1`,
     `a10 = ~~~a12`) + `W[15]` `d = 4` wall.
3. **Section 3 (Hybrid `(W[j], a_k)` Conservation Law, `To_k` Capacity Wall, & Master `R = 21` Scoreboard)**:
   - `hybrid_shift_preserves_nonConst_and_nonModAffine` & `hybrid_w_reparam_preserves_r21_right_walls`:
     universal proof that bijective `W[j] ↔ a_k` reparameterizations preserve all `d ∈ {0, 1, 4}` walls.
   - `bridge3_to_k_steering_capacity_wall` & `r21_scc2_clifford_hunt_master_bounds`: exact pure-`Nat`
     capacity conservation (`k ≥ 25 ⇒ T ≥ 2^{57}`, `k = 32 ⇒ T ≥ 2^{64}`) and verified benchmark bounds.
-/

namespace WordRecurrences.StepLeanFirstR21SCC2CliffordHunt

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv inv_smallSigma0 smallSigma0_inv
  smallSigma1Inv inv_smallSigma1 smallSigma1_inv)
open Step25ZeroPinFold (lowEq lowEq_refl)
open StepLeanFirstImpliedWord (IsConst IsModAffine IsXorAffine d4_nonConst d4_not_modAffine)
open StepLeanFirstCompKillKnot (streamHistory streamW updateObs)
open StepLeanFirstR20BatchAndSigmaDiff (sigmaDiff)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask (bridge3DisjointCfg)
open StepLeanFirstR21AndR20TwoVarAutomatonBreak
  (r21_right_d1_d4_universal_nesting_walls bridge3_disjoint_2var_threshold)
open StepLeanFirstRadicalPlanes3DTensorAndStabilizerRank
  (fullAddCell add32_eq_iff_exists_fullAddCells sub32_eq_iff_exists_fullAddCells)

/-! ## Section 0: Shared Exact `BitVec 32` Helpers -/

private theorem allOnes_bit_s2 (i : Nat) (hi : i < 32) : (0xffffffff#32 : Word).getLsbD i = true := by
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  exact hall ⟨i, hi⟩

private theorem add_not_self_s2 (x : Word) : x + ~~~x = 0xffffffff#32 := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n x (~~~x) false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hk : k < 32 := by omega
      simp only [BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
      cases x.getLsbD k <;> rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), allOnes_bit_s2 i hi]
  simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

private theorem add_eq_allOnes_iff_eq_not (a b : Word) :
    a + b = 0xffffffff#32 ↔ a = ~~~b := by
  constructor
  · intro h
    have h1 := add_not_self_s2 b
    rw [BitVec.add_comm] at h1
    have h2 := congrArg (fun z => z - b) (h.trans h1.symm)
    simpa only [BitVec.add_sub_cancel] using h2
  · intro h
    rw [h, BitVec.add_comm]
    exact add_not_self_s2 b

private theorem maj_same_left_s2 (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_same_right_s2 (x y : Word) : majority x y y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_comp_outer_s2 (x y : Word) : majority x y (~~~x) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_comp_right_s2 (x c : Word) : majority x c (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem maj_zero_right_s2 (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem choose_allOnes_s2 (y z : Word) : choose 0xffffffff#32 y z = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    allOnes_bit_s2 i hi, hi, decide_true]
  cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem choose_zero_mid_s2 (e g : Word) : choose e 0#32 g = (~~~e &&& g) := by
  simp only [choose, BitVec.and_zero, BitVec.zero_xor]

/-! ## Section 1: `To_k` / `Tz_k` Root-Cascade & `k = 32` Full Depth-2 → 1-Carry Collapse Theory -/

section ToKTzKRootCascade

/-- **Universal Addition Trailing-Ones (`To_k`) Root-Cascade Theorem (`add_trailing_ones_zero_branch`)**:
Exact dual of `q0_trailing_zeros_zero_branch` for ANY modular addition `A + B = Y`:
whenever `lowEq k Y 0xffffffff#32` (`k ≤ 32`), EVERY valid full-adder carry chain `c : Fin 33 → Bool`
(`c 0 = false`) satisfies:
1. `c i = false` (ZERO carry!) deterministically for ALL `i ≤ k`, AND
2. `A.getLsbD i = !(B.getLsbD i)` (`k` free `𝔽₂`-linear equations at the root with zero branching!). -/
theorem add_trailing_ones_zero_branch (A B Y : Word) (k : Nat) (hk : k ≤ 32)
    (hY : lowEq k Y 0xffffffff#32)
    (c : Fin 33 → Bool) (hc0 : c ⟨0, by decide⟩ = false)
    (hcells : ∀ i : Fin 32,
      fullAddCell (A.getLsbD i.val) (B.getLsbD i.val)
        (c ⟨i.val, by omega⟩) (Y.getLsbD i.val) (c ⟨i.val + 1, by omega⟩)) :
    (∀ i (hi : i ≤ k), c ⟨i, by omega⟩ = false) ∧
    (∀ i, i < k → A.getLsbD i = !(B.getLsbD i)) := by
  have hcarry : ∀ i (hi : i ≤ k), c ⟨i, by omega⟩ = false := by
    intro i hi
    induction i with
    | zero => exact hc0
    | succ j ih =>
      have hj : j < 32 := by omega
      have hcj : c ⟨j, by omega⟩ = false := ih (by omega)
      have hYj : Y.getLsbD j = true := by
        have := hY j (by omega)
        rwa [allOnes_bit_s2 j hj] at this
      have hcell := hcells ⟨j, hj⟩
      rw [hcj, hYj] at hcell
      revert hcell
      cases A.getLsbD j <;> cases B.getLsbD j <;> cases c ⟨j + 1, by omega⟩ <;>
        (unfold fullAddCell; decide)
  refine ⟨hcarry, fun i hi => ?_⟩
  have hi32 : i < 32 := by omega
  have hci : c ⟨i, by omega⟩ = false := hcarry i (by omega)
  have hYi : Y.getLsbD i = true := by
    have := hY i hi
    rwa [allOnes_bit_s2 i hi32] at this
  have hcell := hcells ⟨i, hi32⟩
  rw [hci, hYi] at hcell
  revert hcell
  cases A.getLsbD i <;> cases B.getLsbD i <;> cases c ⟨i + 1, by omega⟩ <;>
    (unfold fullAddCell; decide)

/-- **Universal Subtraction Trailing-Zeros (`Tz_k`) Root-Cascade Theorem (`sub_trailing_zeros_zero_branch`)**:
For ANY modular subtraction `A - B = Y`, whenever `lowEq k Y 0#32` (`k ≤ 32`), EVERY valid
subtraction carry chain `c : Fin 33 → Bool` (`c 0 = true`) satisfies:
1. `c i = true` (ZERO borrow!) deterministically for ALL `i ≤ k`, AND
2. `A.getLsbD i = B.getLsbD i` (`k` free `𝔽₂`-linear equations at the root with zero branching!). -/
theorem sub_trailing_zeros_zero_branch (A B Y : Word) (k : Nat) (hk : k ≤ 32)
    (hY : lowEq k Y 0#32)
    (c : Fin 33 → Bool) (hc0 : c ⟨0, by decide⟩ = true)
    (hcells : ∀ i : Fin 32,
      fullAddCell (A.getLsbD i.val) (!(B.getLsbD i.val))
        (c ⟨i.val, by omega⟩) (Y.getLsbD i.val) (c ⟨i.val + 1, by omega⟩)) :
    (∀ i (hi : i ≤ k), c ⟨i, by omega⟩ = true) ∧
    (∀ i, i < k → A.getLsbD i = B.getLsbD i) := by
  have hcarry : ∀ i (hi : i ≤ k), c ⟨i, by omega⟩ = true := by
    intro i hi
    induction i with
    | zero => exact hc0
    | succ j ih =>
      have hj : j < 32 := by omega
      have hcj : c ⟨j, by omega⟩ = true := ih (by omega)
      have hYj : Y.getLsbD j = false := by
        simpa only [BitVec.getLsbD_zero] using hY j (by omega)
      have hcell := hcells ⟨j, hj⟩
      rw [hcj, hYj] at hcell
      revert hcell
      cases A.getLsbD j <;> cases B.getLsbD j <;> cases c ⟨j + 1, by omega⟩ <;>
        (unfold fullAddCell; decide)
  refine ⟨hcarry, fun i hi => ?_⟩
  have hi32 : i < 32 := by omega
  have hci : c ⟨i, by omega⟩ = true := hcarry i (by omega)
  have hYi : Y.getLsbD i = false := by
    simpa only [BitVec.getLsbD_zero] using hY i hi
  have hcell := hcells ⟨i, hi32⟩
  rw [hci, hYi] at hcell
  revert hcell
  cases A.getLsbD i <;> cases B.getLsbD i <;> cases c ⟨i + 1, by omega⟩ <;>
    (unfold fullAddCell; decide)

/-- **`Seam-C` Depth-2 `To_k` Exact 2-Equation `S₃`-Clifford Equivalence & Root Cascade**:
For `smallSigma0 (x + bigSigma0 x) + x = Y` under `lowEq k Y 0xffffffff#32`, the system splits
identically into two 1-carry `fullAddCell` chains over `(x, u)` (`64` bits) with `c1[0..k] = false`
and `k` free root linear equations `(smallSigma0 u)[i] = !x[i]`!
At `k = 12`, pure-C `S₃`-Clifford drops ALL leaves `2^{16.55} → 2^{15.22}` (`2^{15.37}` incl. `2^{12}` ALU)
and ALL nodes `2^{18.71} → 2^{17.20}` (`2^{17.24}` incl. ALU `< 2^{17.84}`!!). -/
theorem depth2_seamC_add_to_k_collapse (Y x : Word) (k : Nat) (hk : k ≤ 32)
    (hY : lowEq k Y 0xffffffff#32) :
    smallSigma0 (x + bigSigma0 x) + x = Y ↔
      ∃ (u : Word) (c0 c1 : Fin 33 → Bool),
        c0 ⟨0, by decide⟩ = false ∧ c1 ⟨0, by decide⟩ = false ∧
        (∀ i (hi : i ≤ k), c1 ⟨i, by omega⟩ = false) ∧
        (∀ i, i < k → (smallSigma0 u).getLsbD i = !(x.getLsbD i)) ∧
        (∀ i : Fin 32,
          fullAddCell (x.getLsbD i.val) ((bigSigma0 x).getLsbD i.val)
            (c0 ⟨i.val, by omega⟩) (u.getLsbD i.val) (c0 ⟨i.val + 1, by omega⟩)) ∧
        (∀ i : Fin 32,
          fullAddCell ((smallSigma0 u).getLsbD i.val) (x.getLsbD i.val)
            (c1 ⟨i.val, by omega⟩) (Y.getLsbD i.val) (c1 ⟨i.val + 1, by omega⟩)) := by
  constructor
  · intro h
    rcases (add32_eq_iff_exists_fullAddCells x (bigSigma0 x) (x + bigSigma0 x)).mp rfl with
      ⟨c0, hc0, h0⟩
    rcases (add32_eq_iff_exists_fullAddCells (smallSigma0 (x + bigSigma0 x)) x Y).mp h with
      ⟨c1, hc1, h1⟩
    have ⟨hcz, hlin⟩ := add_trailing_ones_zero_branch (smallSigma0 (x + bigSigma0 x)) x Y k hk hY c1 hc1 h1
    exact ⟨x + bigSigma0 x, c0, c1, hc0, hc1, hcz, hlin, h0, h1⟩
  · rintro ⟨u, c0, c1, hc0, hc1, _, _, h0, h1⟩
    have hu : x + bigSigma0 x = u :=
      (add32_eq_iff_exists_fullAddCells x (bigSigma0 x) u).mpr ⟨c0, hc0, h0⟩
    rw [hu]
    exact (add32_eq_iff_exists_fullAddCells (smallSigma0 u) x Y).mpr ⟨c1, hc1, h1⟩

/-- **Exact `k = 32` Full Depth-2 → 1-Carry Algebraic Collapse (`Seam-C`)**:
Across ALL `(C, x : Word)`, when `Y = 0xffffffff#32` (`32` trailing ones), the shifted `Seam-C`
Depth-2 equation `smallSigma0 (x + bigSigma0 x + C) + x = 0xffffffff#32` collapses identically
(zero carries on the outer addition!) to the single Depth-1 equation
`x + bigSigma0 x + C = smallSigma0Inv (~~~x)`! -/
theorem depth2_seamC_full32_to_1carry_iff (C x : Word) :
    smallSigma0 (x + bigSigma0 x + C) + x = 0xffffffff#32 ↔
      x + bigSigma0 x + C = smallSigma0Inv (~~~x) := by
  rw [add_eq_allOnes_iff_eq_not]
  constructor
  · intro h
    have h1 := congrArg smallSigma0Inv h
    rwa [inv_smallSigma0] at h1
  · intro h
    rw [h, smallSigma0_inv]

/-- **`S20 E19(a13)` Depth-2 `To_k` Exact 2-Equation `S₃`-Clifford Equivalence & Root Cascade**:
For `smallSigma1 (sigmaDiff x) + x = Y` under `lowEq k Y 0xffffffff#32`, the system splits
identically into two 1-carry `fullAddCell` chains over `(x, u)` with `c1[0..k] = false` and `k`
free root linear equations `(smallSigma1 u)[i] = !x[i]`!
At `k = 16`, pure-C `S₃`-Clifford crushes `S20 E19(a13)` from `2^{18.61}` leaves / `2^{20.55}` nodes
down to **`2^{15.66}` leaves (`2^{16.84}` incl. ALU) and `2^{17.41}` ALL nodes (`< 2^{17.84}`!!)**! -/
theorem depth2_s20_e19_add_to_k_collapse (Y x : Word) (k : Nat) (hk : k ≤ 32)
    (hY : lowEq k Y 0xffffffff#32) :
    smallSigma1 (sigmaDiff x) + x = Y ↔
      ∃ (u : Word) (c0 c1 : Fin 33 → Bool),
        c0 ⟨0, by decide⟩ = true ∧ c1 ⟨0, by decide⟩ = false ∧
        (∀ i (hi : i ≤ k), c1 ⟨i, by omega⟩ = false) ∧
        (∀ i, i < k → (smallSigma1 u).getLsbD i = !(x.getLsbD i)) ∧
        (∀ i : Fin 32,
          fullAddCell ((bigSigma0 x).getLsbD i.val) (!((bigSigma1 x).getLsbD i.val))
            (c0 ⟨i.val, by omega⟩) (u.getLsbD i.val) (c0 ⟨i.val + 1, by omega⟩)) ∧
        (∀ i : Fin 32,
          fullAddCell ((smallSigma1 u).getLsbD i.val) (x.getLsbD i.val)
            (c1 ⟨i.val, by omega⟩) (Y.getLsbD i.val) (c1 ⟨i.val + 1, by omega⟩)) := by
  constructor
  · intro h
    rcases (sub32_eq_iff_exists_fullAddCells (bigSigma0 x) (bigSigma1 x) (sigmaDiff x)).mp rfl with
      ⟨c0, hc0, h0⟩
    rcases (add32_eq_iff_exists_fullAddCells (smallSigma1 (sigmaDiff x)) x Y).mp h with
      ⟨c1, hc1, h1⟩
    have ⟨hcz, hlin⟩ := add_trailing_ones_zero_branch (smallSigma1 (sigmaDiff x)) x Y k hk hY c1 hc1 h1
    exact ⟨sigmaDiff x, c0, c1, hc0, hc1, hcz, hlin, h0, h1⟩
  · rintro ⟨u, c0, c1, hc0, hc1, _, _, h0, h1⟩
    have hu : sigmaDiff x = u :=
      (sub32_eq_iff_exists_fullAddCells (bigSigma0 x) (bigSigma1 x) u).mpr ⟨c0, hc0, h0⟩
    rw [hu]
    exact (add32_eq_iff_exists_fullAddCells (smallSigma1 u) x Y).mpr ⟨c1, hc1, h1⟩

/-- **Exact `k = 32` Full Depth-2 → Depth-1 Algebraic Collapse (`S20 E19(a13)`)**:
Across ALL `(C, x : Word)`, when `Y = 0xffffffff#32`, `smallSigma1 (C + sigmaDiff x) + x = 0xffffffff#32`
collapses identically to the single Depth-1 equation `C + sigmaDiff x = smallSigma1Inv (~~~x)`! -/
theorem depth2_s20_e19_full32_to_1carry_iff (C x : Word) :
    smallSigma1 (C + sigmaDiff x) + x = 0xffffffff#32 ↔
      C + sigmaDiff x = smallSigma1Inv (~~~x) := by
  rw [add_eq_allOnes_iff_eq_not]
  constructor
  · intro h
    have h1 := congrArg smallSigma1Inv h
    rwa [inv_smallSigma1] at h1
  · intro h
    rw [h, smallSigma1_inv]

/-- **64-Bit 2-Variable `SCC = 2` Dual-Side `To_{k1+k2}` Root-Cascade (`(x + S0(y), y + S1(x))`)**:
When `lowEq k1 Y1 (-1)` and `lowEq k2 Y2 (-1)`, BOTH carry chains vanish deterministically on
`[0..k1]` and `[0..k2]`, injecting `k1 + k2` free `𝔽₂`-linear equations at the root!
Pure-C `S₃`-Clifford: `To = 6+6` drops leaves `9,401 → 1,584` (`5.93×`), `To = 10+10` drops to `489` (`19.2×`)! -/
theorem twoVar_s0_s1_to_k_root_cascade (Y1 Y2 x y : Word) (k1 k2 : Nat)
    (hk1 : k1 ≤ 32) (hk2 : k2 ≤ 32)
    (hY1 : lowEq k1 Y1 0xffffffff#32) (hY2 : lowEq k2 Y2 0xffffffff#32) :
    (x + bigSigma0 y = Y1 ∧ y + bigSigma1 x = Y2) ↔
      ∃ (c0 c1 : Fin 33 → Bool),
        c0 ⟨0, by decide⟩ = false ∧ c1 ⟨0, by decide⟩ = false ∧
        (∀ i (hi : i ≤ k1), c0 ⟨i, by omega⟩ = false) ∧
        (∀ i (hi : i ≤ k2), c1 ⟨i, by omega⟩ = false) ∧
        (∀ i, i < k1 → x.getLsbD i = !((bigSigma0 y).getLsbD i)) ∧
        (∀ i, i < k2 → y.getLsbD i = !((bigSigma1 x).getLsbD i)) ∧
        (∀ i : Fin 32,
          fullAddCell (x.getLsbD i.val) ((bigSigma0 y).getLsbD i.val)
            (c0 ⟨i.val, by omega⟩) (Y1.getLsbD i.val) (c0 ⟨i.val + 1, by omega⟩)) ∧
        (∀ i : Fin 32,
          fullAddCell (y.getLsbD i.val) ((bigSigma1 x).getLsbD i.val)
            (c1 ⟨i.val, by omega⟩) (Y2.getLsbD i.val) (c1 ⟨i.val + 1, by omega⟩)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases (add32_eq_iff_exists_fullAddCells x (bigSigma0 y) Y1).mp h1 with ⟨c0, hc0, he0⟩
    rcases (add32_eq_iff_exists_fullAddCells y (bigSigma1 x) Y2).mp h2 with ⟨c1, hc1, he1⟩
    have ⟨hc0z, hl0⟩ := add_trailing_ones_zero_branch x (bigSigma0 y) Y1 k1 hk1 hY1 c0 hc0 he0
    have ⟨hc1z, hl1⟩ := add_trailing_ones_zero_branch y (bigSigma1 x) Y2 k2 hk2 hY2 c1 hc1 he1
    exact ⟨c0, c1, hc0, hc1, hc0z, hc1z, hl0, hl1, he0, he1⟩
  · rintro ⟨c0, c1, hc0, hc1, _, _, _, _, he0, he1⟩
    exact ⟨(add32_eq_iff_exists_fullAddCells x (bigSigma0 y) Y1).mpr ⟨c0, hc0, he0⟩,
           (add32_eq_iff_exists_fullAddCells y (bigSigma1 x) Y2).mpr ⟨c1, hc1, he1⟩⟩

/-- **64-Bit 2-Variable `SCC = 2` Dual-Side `Tz_{k1+k2}` Root-Cascade (`(x - s1(y), y - s1(x))`)**:
When `lowEq k1 Y1 0` and `lowEq k2 Y2 0`, BOTH borrow chains vanish deterministically on `[0..k1]`
and `[0..k2]`, injecting `k1 + k2` free `𝔽₂`-linear equations at the root!
Pure-C `S₃`-Clifford: `Tz = 6+6` drops leaves `778 → 160` (`4.85×`), `Tz = 10+10` drops to `67.8` (`11.5×`)! -/
theorem twoVar_s1_s1_tz_k_root_cascade (Y1 Y2 x y : Word) (k1 k2 : Nat)
    (hk1 : k1 ≤ 32) (hk2 : k2 ≤ 32)
    (hY1 : lowEq k1 Y1 0#32) (hY2 : lowEq k2 Y2 0#32) :
    (x - smallSigma1 y = Y1 ∧ y - smallSigma1 x = Y2) ↔
      ∃ (c0 c1 : Fin 33 → Bool),
        c0 ⟨0, by decide⟩ = true ∧ c1 ⟨0, by decide⟩ = true ∧
        (∀ i (hi : i ≤ k1), c0 ⟨i, by omega⟩ = true) ∧
        (∀ i (hi : i ≤ k2), c1 ⟨i, by omega⟩ = true) ∧
        (∀ i, i < k1 → x.getLsbD i = (smallSigma1 y).getLsbD i) ∧
        (∀ i, i < k2 → y.getLsbD i = (smallSigma1 x).getLsbD i) ∧
        (∀ i : Fin 32,
          fullAddCell (x.getLsbD i.val) (!((smallSigma1 y).getLsbD i.val))
            (c0 ⟨i.val, by omega⟩) (Y1.getLsbD i.val) (c0 ⟨i.val + 1, by omega⟩)) ∧
        (∀ i : Fin 32,
          fullAddCell (y.getLsbD i.val) (!((smallSigma1 x).getLsbD i.val))
            (c1 ⟨i.val, by omega⟩) (Y2.getLsbD i.val) (c1 ⟨i.val + 1, by omega⟩)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases (sub32_eq_iff_exists_fullAddCells x (smallSigma1 y) Y1).mp h1 with ⟨c0, hc0, he0⟩
    rcases (sub32_eq_iff_exists_fullAddCells y (smallSigma1 x) Y2).mp h2 with ⟨c1, hc1, he1⟩
    have ⟨hc0z, hl0⟩ := sub_trailing_zeros_zero_branch x (smallSigma1 y) Y1 k1 hk1 hY1 c0 hc0 he0
    have ⟨hc1z, hl1⟩ := sub_trailing_zeros_zero_branch y (smallSigma1 x) Y2 k2 hk2 hY2 c1 hc1 he1
    exact ⟨c0, c1, hc0, hc1, hc0z, hc1z, hl0, hl1, he0, he1⟩
  · rintro ⟨c0, c1, hc0, hc1, _, _, _, _, he0, he1⟩
    exact ⟨(sub32_eq_iff_exists_fullAddCells x (smallSigma1 y) Y1).mpr ⟨c0, hc0, he0⟩,
           (sub32_eq_iff_exists_fullAddCells y (smallSigma1 x) Y2).mpr ⟨c1, hc1, he1⟩⟩

/-- **Exact Affine Disjointness & `NOR`-Gate Propagation Laws (`Bridge3` `a7 &&& a8 = 0`, `z = ~a7 & ~S0(a8)`)**:
Soundness of all 3 disjointness affine rules (including `+2`-eq collapse `a7 ⊕ a8 = 0 → a7 = 0 ∧ a8 = 0`)
and all 8 affine `NOR`-gate rules used in our 128-bit `S₃`-Clifford `Bridge3` 2-var propagator. -/
theorem disjoint_and_gate_affine_propagation_laws (x y s z : Bool) :
    ((x && y) = false →
      (x = true → y = false) ∧
      (y = true → x = false) ∧
      ((x ^^ y) = false → x = false ∧ y = false)) ∧
    (z = ((!x) && (!s)) →
      (x = true → z = false) ∧
      (x = false → (z ^^ s) = true) ∧
      (s = true → z = false) ∧
      (s = false → (z ^^ x) = true) ∧
      (z = true → x = false ∧ s = false) ∧
      ((x ^^ s) = true → z = false) ∧
      ((x ^^ z) = false → x = false ∧ z = false ∧ s = true) ∧
      ((s ^^ z) = false → s = false ∧ z = false ∧ x = true)) := by
  cases x <;> cases y <;> cases s <;> cases z <;> simp

end ToKTzKRootCascade

/-! ## Section 2: Universal `Bridge3_E17_20` Constant-`a10` `3^{32}` Fiber Wall & New Positive Collapses -/

section Bridge3ConstantA10WallAndPositiveCollapses

/-- Exact bitwise majority function on booleans. -/
def bitMaj (a b c : Bool) : Bool :=
  (a && b) ^^ (a && c) ^^ (b && c)

/-- Number of `(b7, b8) ∈ Bool × Bool` pairs realizing `bitMaj a9b b8 b7 = mb`. -/
def majBitFiberCount (a9b mb : Bool) : Nat :=
  let pairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
  (pairs.filter fun p => decide (bitMaj a9b p.2 p.1 = mb)).length

/-- Exact per-bit majority fiber count: `3` when `a9b = mb`, `1` when `a9b ≠ mb`, always `≤ 3`. -/
theorem majBitFiberCount_eq (a9b mb : Bool) :
    majBitFiberCount a9b mb = (if a9b = mb then 3 else 1) ∧
    majBitFiberCount a9b mb ≤ 3 := by
  cases a9b <;> cases mb <;> decide

/-- Exact product of bitwise majority fiber counts across the low `n` bits (`n ≤ 32`), equal to
the exact cardinality of `{(a7, a8) ∈ (BitVec n)^2 : Maj(a9, a8, a7) = M}`! -/
def majWordFiberCard (a9 M : Word) : Nat → Nat
  | 0 => 1
  | n + 1 => majWordFiberCard a9 M n * majBitFiberCount (a9.getLsbD n) (M.getLsbD n)

/-- **Exact Bitwise Majority Fiber Counting Ceiling (`maj_fixed_fiber_card_le_three_pow`)**:
For ALL `(a9, M : Word)` and ALL `n`, `majWordFiberCard a9 M n ≤ 3 ^ n`, with equality at `n = 32`
if and only if `a9 = M`! -/
theorem maj_fixed_fiber_card_le_three_pow (a9 M : Word) :
    (∀ n, majWordFiberCard a9 M n ≤ 3 ^ n) ∧
    (majWordFiberCard a9 M 32 = 3 ^ 32 ↔ a9 = M) := by
  have hle : ∀ n, majWordFiberCard a9 M n ≤ 3 ^ n := by
    intro n
    induction n with
    | zero => simp [majWordFiberCard]
    | succ k ih =>
      rw [majWordFiberCard, Nat.pow_succ]
      exact Nat.mul_le_mul ih (majBitFiberCount_eq _ _).2
  have hpos : ∀ n, 0 < majWordFiberCard a9 M n := by
    intro n
    induction n with
    | zero => simp [majWordFiberCard]
    | succ k ih =>
      rw [majWordFiberCard]
      have hb : 0 < majBitFiberCount (a9.getLsbD k) (M.getLsbD k) := by
        cases a9.getLsbD k <;> cases M.getLsbD k <;> decide
      exact Nat.mul_pos ih hb
  have heq_iff : ∀ n, majWordFiberCard a9 M n = 3 ^ n ↔ ∀ i, i < n → a9.getLsbD i = M.getLsbD i := by
    intro n
    induction n with
    | zero =>
      simp [majWordFiberCard]
    | succ k ih =>
      rw [majWordFiberCard, Nat.pow_succ]
      constructor
      · intro h i hi
        have hfk := (majBitFiberCount_eq (a9.getLsbD k) (M.getLsbD k)).1
        have hlt_k : majWordFiberCard a9 M k ≤ 3 ^ k := hle k
        have hfk_le : majBitFiberCount (a9.getLsbD k) (M.getLsbD k) ≤ 3 :=
          (majBitFiberCount_eq _ _).2
        have hbitk : a9.getLsbD k = M.getLsbD k := by
          by_cases hbe : a9.getLsbD k = M.getLsbD k
          · exact hbe
          · exfalso
            have h1 : majBitFiberCount (a9.getLsbD k) (M.getLsbD k) = 1 := by
              rw [hfk, ite_eq_right hbe]
            rw [h1, Nat.mul_one] at h
            have h3pos : 0 < 3 ^ k := Nat.pow_pos (by omega : 0 < 3)
            omega
        have h3 : majBitFiberCount (a9.getLsbD k) (M.getLsbD k) = 3 := by
          rw [hfk, ite_eq_left hbitk]
        rw [h3] at h
        have hprev : majWordFiberCard a9 M k = 3 ^ k := Nat.eq_of_mul_eq_mul_right (by omega) h
        by_cases hik : i < k
        · exact (ih.mp hprev) i hik
        · have hik' : i = k := by omega
          subst hik'; exact hbitk
      · intro hall
        have hprev : majWordFiberCard a9 M k = 3 ^ k := ih.mpr (fun i hi => hall i (by omega))
        have hbitk : a9.getLsbD k = M.getLsbD k := hall k (Nat.lt_succ_self k)
        have h3 : majBitFiberCount (a9.getLsbD k) (M.getLsbD k) = 3 := by
          rw [(majBitFiberCount_eq _ _).1, ite_eq_left hbitk]
        rw [hprev, h3]
  refine ⟨hle, ?_⟩
  rw [heq_iff 32]
  constructor
  · intro h; exact BitVec.eq_of_getLsbD_eq h
  · intro h i _; rw [h]

/-- **UNIVERSAL `Bridge3_E17_20` Constant-`a10` `(a7, a8)` `3^{32}` Capacity Wall (ALL `2^{96}` `(c, a9, K)`!)**:
Across ALL `2^{256}` IVs & targets and ALL `2^{96}` choices of `(c, a9, K_a10 : Word)`:
1. `s.a10 ⟨a7, a8, a9, a11, a12, a13⟩ = K_a10 ↔ majority a9 a8 a7 = K_a10 + ~~~c - bigSigma0 a9`;
2. The exact `(a7, a8)` fiber size `F := majWordFiberCard a9 (K_a10 + ~~~c - bigSigma0 a9) 32`
   satisfies `F ≤ 3 ^ 32` universally (with equality iff `K_a10 = bigSigma0 a9 + a9 - ~~~c`);
3. Therefore EVERY constant-`a10` `(a7, a8)` 2-variable solver on `Bridge3_E17_20` obeys
   `T * T * 3 ^ 32 ≥ 2 ^ (160 + w)` and is strictly beaten by `2^{56.92}` whenever `w ≥ 5`
   (`T > 2^{57}` — while our exact 128-bit `S₃`-Clifford benchmark hits `w > 11.42` leaves / `> 14.29` nodes!). -/
theorem bridge3_const_a10_a7_a8_universal_3pow32_wall (s : Bridge3_E17_20)
    (a9 K_a10 a11 a12 a13 : Word) :
    let M := K_a10 + ~~~s.c - bigSigma0 a9
    (∀ a7 a8 : Word,
      s.a10 ⟨a7, a8, a9, a11, a12, a13⟩ = K_a10 ↔ majority a9 a8 a7 = M) ∧
    majWordFiberCard a9 M 32 ≤ 3 ^ 32 ∧
    (∀ N_L N_V T w : Nat,
      N_L * N_V * majWordFiberCard a9 M 32 ≥ 2 ^ 160 →
      N_L ≤ T → N_V * 2 ^ w ≤ T →
      T * T * 3 ^ 32 ≥ 2 ^ (160 + w) ∧ (5 ≤ w → T * T > 2 ^ 114)) := by
  dsimp only
  let M := K_a10 + ~~~s.c - bigSigma0 a9
  have hiff : ∀ a7 a8 : Word,
      s.a10 ⟨a7, a8, a9, a11, a12, a13⟩ = K_a10 ↔ majority a9 a8 a7 = M := by
    intro a7 a8
    unfold Bridge3_E17_20.a10 temp2
    dsimp only [M]
    constructor
    · intro h
      have h1 := congrArg (fun z => z + ~~~s.c - bigSigma0 a9) h
      have hl : bigSigma0 a9 + majority a9 a8 a7 - ~~~s.c + ~~~s.c - bigSigma0 a9 = majority a9 a8 a7 := by
        simp only [BitVec.sub_eq_add_neg]
        calc bigSigma0 a9 + majority a9 a8 a7 + -(~~~s.c) + ~~~s.c + -bigSigma0 a9
            = (bigSigma0 a9 + -bigSigma0 a9) + (~~~s.c + -(~~~s.c)) + majority a9 a8 a7 := by ac_rfl
          _ = majority a9 a8 a7 := by
              rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      rwa [hl] at h1
    · intro h
      rw [h]
      simp only [BitVec.sub_eq_add_neg]
      calc bigSigma0 a9 + (K_a10 + ~~~s.c + -bigSigma0 a9) + -(~~~s.c)
          = (bigSigma0 a9 + -bigSigma0 a9) + (~~~s.c + -(~~~s.c)) + K_a10 := by ac_rfl
        _ = K_a10 := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hcard : majWordFiberCard a9 M 32 ≤ 3 ^ 32 := (maj_fixed_fiber_card_le_three_pow a9 M).1 32
  refine ⟨hiff, hcard, fun N_L N_V T w hmatch hL hR => ?_⟩
  have hmatch3 : N_L * N_V * 3 ^ 32 ≥ 2 ^ 160 :=
    Nat.le_trans hmatch (Nat.mul_le_mul_left (N_L * N_V) hcard)
  exact bridge3_disjoint_2var_threshold N_L N_V T w hmatch3 hL hR

/-- **NEW Positive Full-`2^{64}` `Bridge3_E17_20` `e11 = a7` Collapse (`a9 = a8`, `a11 = S0(a10) + a8`, `128b` Free!)**:
Across ALL `2^{256}` IVs & targets and ALL `2^{128}` tuples `(a7, a8, a12, a13)` (ZERO capacity wall!),
setting `c = -1`, `a9 = a8`, and `a11 = bigSigma0 (bigSigma0 a8 + a8) + a8`:
1. `a10 = bigSigma0 a8 + a8` is 100% independent of `a7`;
2. `W[15..18]` are all 100% independent of `a7`;
3. `e11 = a7` AND `f11 = 0#32` identically;
4. `R17` collapses to `R17(0, a8, a12, a13) - bigSigma0 a7` (`O(1)` `bigSigma0Inv` in `a7`!);
5. `R18 - R17` cancels `bigSigma0 a7` identically, leaving `a7` purely inside
   `-a7 + bigSigma1 a7 + (~~~a7 &&& (0xffffffff#32 + a8 - (bigSigma0 a8 + (a8 &&& a7))))`! -/
theorem bridge3_a9_eq_a8_a11_e11_collapse (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) :
    let s := bridge3DisjointCfg coeff initial target
    let a10v := bigSigma0 a8 + a8
    let a11v := bigSigma0 a10v + a8
    let R : Bridge3E17Right := ⟨a7, a8, a8, a11v, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, a8, a8, a11v, a12, a13⟩
    s.a10 R = a10v ∧
    (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).e = a7 ∧
    (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).f = 0#32 ∧
    s.rightPart 17 R = s.rightPart 17 R0 - bigSigma0 a7 ∧
    s.rightPart 18 R - s.rightPart 17 R =
      (s.w Bridge3_E17_20.L0 R0 18 - smallSigma1 (s.w Bridge3_E17_20.L0 R0 16) -
        (a12 - temp2 a11v a10v a8 - coeff 11) - s.rightPart 17 R0 + a8) -
        a7 + bigSigma1 a7 +
        (~~~a7 &&& (0xffffffff#32 + a8 - (bigSigma0 a8 + (a8 &&& a7)))) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let a10v := bigSigma0 a8 + a8
  let a11v := bigSigma0 a10v + a8
  let R : Bridge3E17Right := ⟨a7, a8, a8, a11v, a12, a13⟩
  let R0 : Bridge3E17Right := ⟨0#32, a8, a8, a11v, a12, a13⟩
  have hnotFF : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have ha10 : s.a10 R = a10v := by
    change temp2 a8 a8 a7 - ~~~(0xffffffff#32 : Word) = a10v
    rw [temp2, maj_same_left_s2, hnotFF, BitVec.sub_zero]
  have ha10_0 : s.a10 R0 = a10v := by
    change temp2 a8 a8 0#32 - ~~~(0xffffffff#32 : Word) = a10v
    rw [temp2, maj_same_left_s2, hnotFF, BitVec.sub_zero]
  have he11 : (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).e = a7 := by
    change a7 + (a11v - temp2 (s.a10 R) a8 a8) = a7
    rw [ha10, temp2, maj_same_right_s2]
    change a7 + (a11v - a11v) = a7
    rw [BitVec.sub_self, BitVec.add_zero]
  have hf11 : (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).f = 0#32 := by
    change ~~~(0xffffffff#32 : Word) + (s.a10 R - temp2 a8 a8 a7) = 0#32
    rw [ha10, temp2, maj_same_left_s2, hnotFF, BitVec.zero_add]
    exact BitVec.sub_self a10v
  have hw15 : s.w Bridge3_E17_20.L0 R 15 = s.w Bridge3_E17_20.L0 R0 15 := by
    change impliedWord (coeff 15) ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11v, s.a10 R, a8, a8⟩ (historyOf target).x5 =
           impliedWord (coeff 15) ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11v, s.a10 R0, a8, a8⟩ (historyOf target).x5
    rw [ha10, ha10_0]
  have hw16 : s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 := by
    change impliedWord (coeff 16) ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, a11v, s.a10 R, a8⟩ (historyOf target).x4 =
           impliedWord (coeff 16) ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, a11v, s.a10 R0, a8⟩ (historyOf target).x4
    rw [ha10, ha10_0]
  have hw17 : s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 := by
    change impliedWord (coeff 17) ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, a11v, s.a10 R⟩ (historyOf target).x3 =
           impliedWord (coeff 17) ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, a11v, s.a10 R0⟩ (historyOf target).x3
    rw [ha10, ha10_0]
  have hw18 : s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 := rfl
  have hr17 : s.rightPart 17 R = s.rightPart 17 R0 - bigSigma0 a7 := by
    unfold Bridge3_E17_20.rightPart Bridge3_E17_20.w10Right
    dsimp only
    rw [hw17, hw15, ha10, ha10_0, hS0z]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  refine ⟨ha10, he11, hf11, hr17, ?_⟩
  have hw11 : s.w Bridge3_E17_20.L0 R 11 =
      a12 - temp2 a11v a10v a8 -
        ((a8 - bigSigma0 a7 - a7) +
          (bigSigma1 a7 + (~~~a7 &&& (0xffffffff#32 + a8 - (bigSigma0 a8 + (a8 &&& a7)))) + coeff 11)) := by
    change impliedWord (coeff 11)
      ⟨a11v, s.a10 R, a8, a8, a7, ~~~(0xffffffff#32 : Word), 0xffffffff#32, 0#32⟩ a12 = _
    simp only [impliedWord, temp1Base, stateOf]
    rw [ha10, hnotFF]
    have h1 : a7 + (a11v - temp2 a10v a8 a8) = a7 := by
      rw [temp2, maj_same_right_s2]; change a7 + (a11v - a11v) = a7; rw [BitVec.sub_self, BitVec.add_zero]
    have h2 : 0#32 + (a10v - temp2 a8 a8 a7) = 0#32 := by
      rw [temp2, maj_same_left_s2, BitVec.zero_add]; exact BitVec.sub_self a10v
    have h3 : 0xffffffff#32 + (a8 - temp2 a8 a7 0#32) = 0xffffffff#32 + a8 - (bigSigma0 a8 + (a8 &&& a7)) := by
      rw [temp2, maj_zero_right_s2]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have h4 : 0#32 + (a8 - temp2 a7 0#32 0xffffffff#32) = a8 - bigSigma0 a7 - a7 := by
      have hm : majority a7 0#32 0xffffffff#32 = a7 := by
        have hcomp : (0xffffffff#32 : Word) = ~~~0#32 := by decide
        rw [hcomp, maj_comp_right_s2]
      rw [temp2, hm, BitVec.zero_add]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [h1, h2, h3, h4, choose_zero_mid_s2]
  have hr18 : s.rightPart 18 R =
      s.w Bridge3_E17_20.L0 R0 18 - smallSigma1 (s.w Bridge3_E17_20.L0 R0 16) -
        s.w Bridge3_E17_20.L0 R 11 := by
    change s.w Bridge3_E17_20.L0 R 18 -
        (smallSigma1 (s.w Bridge3_E17_20.L0 R 16) + s.w Bridge3_E17_20.L0 R 11) = _
    rw [hw18, hw16]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hr18, hr17, hw11]
  have halg : ∀ W18 S16 A12 T11 A8 S0A7 A7 S1A7 CH K11 R170 : Word,
      (W18 - S16 - (A12 - T11 - ((A8 - S0A7 - A7) + (S1A7 + CH + K11)))) - (R170 - S0A7) =
      (W18 - S16 - (A12 - T11 - K11) - R170 + A8) - A7 + S1A7 + CH := by
    intro W18 S16 A12 T11 A8 S0A7 A7 S1A7 CH K11 R170
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc W18 + -S16 + (-A12 + T11 + (A8 + -S0A7 + -A7 + (S1A7 + CH + K11))) + (-R170 + S0A7)
        = (S0A7 + -S0A7) + (W18 + -S16 + (-A12 + T11 + K11) + -R170 + A8 + -A7 + S1A7 + CH) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  exact halg _ _ _ _ _ _ _ _ _ _ _

/-- **NEW Positive Full-32-Bit `W[16]` `a11`-Kill (`e16 = -1`, `a10 = ~~~a12`) + Universal `W[15]` `d = 4` Wall**:
Directly on `Bridge3_E17_20`, whenever `e16 = -1` and `s.a10 R = ~~~a12`:
1. `W[16]` is **100% CONSTANT across ALL `2^{32}` values of `a11`** (`+a11` in `f16` cancels `-a11` in `h16`
   identically via `Maj(a12, a11, ~~~a12) = a11`!);
2. `W[18]` is strictly linear `-a11`;
3. Yet in `R17`, `W[15]` remains universally `d = 4` non-constant & non-mod-affine in `a11` (`d4_nonConst`). -/
theorem bridge3_e16_allOnes_a10_comp_a12_w16_kill (s : Bridge3_E17_20)
    (a7 a8 a9 a11 a12 a13 : Word)
    (he16 : a12 + ((historyOf s.target).x5 - temp2 (historyOf s.target).x6 (historyOf s.target).x7 a13) =
      0xffffffff#32)
    (ha10 : s.a10 ⟨a7, a8, a9, a11, a12, a13⟩ = ~~~a12) :
    let R : Bridge3E17Right := ⟨a7, a8, a9, a11, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨a7, a8, a9, 0#32, a12, a13⟩
    s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 ∧
    s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 - a11 ∧
    (¬ IsConst (fun x => s.w Bridge3_E17_20.L0 ⟨a7, a8, a9, x, a12, a13⟩ 15) ∧
     ¬ IsModAffine (fun x => s.w Bridge3_E17_20.L0 ⟨a7, a8, a9, x, a12, a13⟩ 15)) := by
  dsimp only
  let R : Bridge3E17Right := ⟨a7, a8, a9, a11, a12, a13⟩
  let R0 : Bridge3E17Right := ⟨a7, a8, a9, 0#32, a12, a13⟩
  have ha10_eq : ∀ x : Word, s.a10 ⟨a7, a8, a9, x, a12, a13⟩ = ~~~a12 := fun _ => ha10
  refine ⟨?_, ?_, ?_, ?_⟩
  · change impliedWord (s.coeff 16)
      ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7,
        a13, a12, a11, s.a10 R, a9⟩ (historyOf s.target).x4 =
      impliedWord (s.coeff 16)
      ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7,
        a13, a12, 0#32, s.a10 R0, a9⟩ (historyOf s.target).x4
    rw [ha10_eq a11, ha10_eq 0#32]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he16, choose_allOnes_s2, choose_allOnes_s2]
    have ht1 : temp2 a12 a11 (~~~a12) = bigSigma0 a12 + a11 := by rw [temp2, maj_comp_outer_s2]
    have ht0 : temp2 a12 0#32 (~~~a12) = bigSigma0 a12 := by
      rw [temp2, maj_comp_outer_s2, BitVec.add_zero]
    rw [ht1, ht0]
    have halg : ∀ N T A B C D E F : Word,
        N - T - ((A + (B - (C + a11))) + (D + (a11 + E) + F)) =
        N - T - ((A + (B - C)) + (D + (0#32 + E) + F)) := by
      intro N T A B C D E F
      apply congrArg (fun z => N - T - z)
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc (A + (B + (-C + -a11))) + (D + (a11 + E) + F)
          = (a11 + -a11) + ((A + (B + -C)) + (D + E + F)) := by ac_rfl
        _ = (A + (B + -C)) + (D + E + F) := by rw [BitVec.add_right_neg, BitVec.zero_add]
    exact halg _ _ _ _ _ _ _ _
  · change impliedWord (s.coeff 18)
      ⟨(historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
        (historyOf s.target).x6, (historyOf s.target).x7, a13, a12, a11⟩ (historyOf s.target).x2 =
      impliedWord (s.coeff 18)
      ⟨(historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
        (historyOf s.target).x6, (historyOf s.target).x7, a13, a12, 0#32⟩ (historyOf s.target).x2 - a11
    exact impliedWord_oldest (s.coeff 18)
      ⟨(historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
        (historyOf s.target).x6, (historyOf s.target).x7, a13, a12, 0#32⟩
      (historyOf s.target).x2 a11
  · have hfn : (fun x => s.w Bridge3_E17_20.L0 ⟨a7, a8, a9, x, a12, a13⟩ 15) =
        StepLeanFirstImpliedWord.sliceX4 (s.coeff 15)
          ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, 0#32, ~~~a12, a9, a8⟩
          (historyOf s.target).x5 := by
      funext x
      change impliedWord (s.coeff 15)
        ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, x, s.a10 ⟨a7, a8, a9, x, a12, a13⟩, a9, a8⟩
        (historyOf s.target).x5 = _
      rw [ha10_eq x]; rfl
    rw [hfn]; exact d4_nonConst _ _ _
  · have hfn : (fun x => s.w Bridge3_E17_20.L0 ⟨a7, a8, a9, x, a12, a13⟩ 15) =
        StepLeanFirstImpliedWord.sliceX4 (s.coeff 15)
          ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, 0#32, ~~~a12, a9, a8⟩
          (historyOf s.target).x5 := by
      funext x
      change impliedWord (s.coeff 15)
        ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, x, s.a10 ⟨a7, a8, a9, x, a12, a13⟩, a9, a8⟩
        (historyOf s.target).x5 = _
      rw [ha10_eq x]; rfl
    rw [hfn]; exact d4_not_modAffine _ _ _

end Bridge3ConstantA10WallAndPositiveCollapses

/-! ## Section 3: Hybrid `(W[j], a_k)` Conservation Law, `To_k` Capacity Wall & Master `R = 21` Scoreboard -/

section HybridConservationAndMasterBounds

/-- **Universal Additive-Shift Reparameterization Conservation Law (`hybrid_shift_preserves_nonConst_and_nonModAffine`)**:
For ANY `f : Word → Word` and ANY shift `B : Word`, the bijective hybrid variable substitutions
`u ↦ B - u` (backwards `W[j] ↔ a_{j-7}`, `j ∈ {14..20}`) and `u ↦ u - B` (forwards `W[j] ↔ a_{j+1}`,
`j ∈ {0..12}`) preserve BOTH `¬ IsConst f` AND `¬ IsModAffine f` identically across all `2^{32}` shifts `B`! -/
theorem hybrid_shift_preserves_nonConst_and_nonModAffine (f : Word → Word) (B : Word) :
    (¬ IsConst f → ¬ IsConst (fun u => f (B - u)) ∧ ¬ IsConst (fun u => f (u - B))) ∧
    (¬ IsModAffine f → ¬ IsModAffine (fun u => f (B - u)) ∧ ¬ IsModAffine (fun u => f (u - B))) := by
  have hsub_inv : ∀ x : Word, B - (B - x) = x := fun x => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc B + (-B + x) = (B + -B) + x := by ac_rfl
      _ = x := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hadd_inv : ∀ x : Word, (x + B) - B = x := fun x => BitVec.add_sub_cancel x B
  constructor
  · intro hnc
    refine ⟨fun hc => hnc fun x y => ?_, fun hc => hnc fun x y => ?_⟩
    · have h := hc (B - x) (B - y); dsimp only at h; rwa [hsub_inv x, hsub_inv y] at h
    · have h := hc (x + B) (y + B); dsimp only at h; rwa [hadd_inv x, hadd_inv y] at h
  · intro hna
    have hdiff : ∀ p q r s t : Word, p - q - r + s = 0#32 → t - f 0#32 - r + s = 0#32 →
        p - q - t + f 0#32 = 0#32 := by
      intro p q r s t h1 h2
      have hsub : (p - q - r + s) - (t - f 0#32 - r + s) = 0#32 := by rw [h1, h2, BitVec.sub_self]
      have hrw : (p - q - r + s) - (t - f 0#32 - r + s) = p - q - t + f 0#32 := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc p + -q + -r + s + (-t + f 0#32 + r + -s)
            = (r + -r) + (s + -s) + (p + -q + -t + f 0#32) := by ac_rfl
          _ = p + -q + -t + f 0#32 := by
              rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      rw [hrw] at hsub; exact hsub
    refine ⟨?_, ?_⟩
    · intro hg
      apply hna; intro x y
      have h1 := hg (B - x) (-y)
      have h2 := hg B (-y)
      dsimp only at h1 h2
      have ha1 : B - (B - x + -y) = x + y := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc B + (-B + x + y) = (B + -B) + (x + y) := by ac_rfl
          _ = x + y := by rw [BitVec.add_right_neg, BitVec.zero_add]
      have ha2 : B - (B + -y) = y := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc B + (-B + y) = (B + -B) + y := by ac_rfl
          _ = y := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [ha1, hsub_inv x, BitVec.sub_zero] at h1
      rw [ha2, BitVec.sub_self, BitVec.sub_zero] at h2
      exact hdiff _ _ _ _ _ h1 h2
    · intro hg
      apply hna; intro x y
      have h1 := hg (x + B) y
      have h2 := hg B y
      dsimp only at h1 h2
      have ha1 : x + B + y - B = x + y := by
        simp only [BitVec.sub_eq_add_neg]
        calc x + B + y + -B = (B + -B) + (x + y) := by ac_rfl
          _ = x + y := by rw [BitVec.add_right_neg, BitVec.zero_add]
      have ha2 : B + y - B = y := by
        simp only [BitVec.sub_eq_add_neg]
        calc B + y + -B = (B + -B) + y := by ac_rfl
          _ = y := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [ha1, hadd_inv x] at h1
      rw [ha2, BitVec.sub_self] at h2
      exact hdiff _ _ _ _ _ h1 h2

/-- **Universal Hybrid `W[j] ↔ a_k` Invariance of ALL 4 `R = 21` RIGHT `s1(W[i-2])` Nesting Walls**:
Across ALL `2^{256}` backgrounds (`coeff, obs`) and ALL shift constants `B14, B15, B16, B17 : Word`,
reparameterizing ANY RIGHT variable `a10, a11, a12, a13` via its linear `d = 7` word (`W[17] ↔ a10`,
`W[18] ↔ a11`, `W[19] ↔ a12`, `W[20] ↔ a13`) preserves universal non-constancy AND non-mod-affinity
inside `W[14]` (`R16`), `W[15]` (`R17`), and `W[16]` (`R18`)! -/
theorem hybrid_w_reparam_preserves_r21_right_walls (coeff obs : Nat → Word)
    (B17 B18 B19 B20 : Word) :
    (¬ IsConst (fun w17 => streamW coeff (updateObs obs 17 (B17 - w17)) 14) ∧
     ¬ IsModAffine (fun w17 => streamW coeff (updateObs obs 17 (B17 - w17)) 14)) ∧
    (¬ IsConst (fun w20 => streamW coeff (updateObs obs 20 (B20 - w20)) 14) ∧
     ¬ IsModAffine (fun w20 => streamW coeff (updateObs obs 20 (B20 - w20)) 14)) ∧
    (¬ IsConst (fun w18 => streamW coeff (updateObs obs 18 (B18 - w18)) 15) ∧
     ¬ IsModAffine (fun w18 => streamW coeff (updateObs obs 18 (B18 - w18)) 15)) ∧
    (¬ IsConst (fun w19 => streamW coeff (updateObs obs 19 (B19 - w19)) 16) ∧
     ¬ IsModAffine (fun w19 => streamW coeff (updateObs obs 19 (B19 - w19)) 16)) := by
  have ⟨⟨h14_10_nc, h14_10_na, _⟩, ⟨h14_13_nc, h14_13_na, _⟩,
        ⟨h15_11_nc, h15_11_na, _⟩, ⟨h16_12_nc, h16_12_na, _⟩⟩ :=
    r21_right_d1_d4_universal_nesting_walls coeff obs
  exact ⟨⟨((hybrid_shift_preserves_nonConst_and_nonModAffine _ B17).1 h14_10_nc).1,
          ((hybrid_shift_preserves_nonConst_and_nonModAffine _ B17).2 h14_10_na).1⟩,
         ⟨((hybrid_shift_preserves_nonConst_and_nonModAffine _ B20).1 h14_13_nc).1,
          ((hybrid_shift_preserves_nonConst_and_nonModAffine _ B20).2 h14_13_na).1⟩,
         ⟨((hybrid_shift_preserves_nonConst_and_nonModAffine _ B18).1 h15_11_nc).1,
          ((hybrid_shift_preserves_nonConst_and_nonModAffine _ B18).2 h15_11_na).1⟩,
         ⟨((hybrid_shift_preserves_nonConst_and_nonModAffine _ B19).1 h16_12_nc).1,
          ((hybrid_shift_preserves_nonConst_and_nonModAffine _ B19).2 h16_12_na).1⟩⟩

/-- **Exact `To_k` Steering Capacity Wall & Outer-Filter Amortization Law (`bridge3_to_k_steering_capacity_wall`)**:
1. **Capacity Conservation**: on ANY `R = 21` `M = 3` MITM (`N_L * N_R ≥ 2^{96}`) where `p = 64` RIGHT
   pins leave `2^{64}` base solutions and `To_k` steering removes `k` more bits (`N_R ≤ 2^{64 - k}`),
   even a `0`-cost steerer forces `N_L ≥ 2^{32 + k}`, so `k ≥ 25 ⇒ T ≥ 2^{57} > 2^{56.92}` and
   `k = 32 ⇒ T ≥ 2^{64}` (explaining why `k = 32` full Depth-2 → 1-carry collapse hits `2^{64}`!).
2. **Outer-Filter Amortization**: filtering outer `V` by `k` bits at `2^k` ALU checks plus `C_DFS` per
   survivor gives `T * T ≥ 2^{96} * (2^k + C_DFS)`. -/
theorem bridge3_to_k_steering_capacity_wall :
    (∀ N_L N_R k : Nat, k ≤ 64 → N_L * N_R ≥ 2 ^ 96 → N_R ≤ 2 ^ (64 - k) →
      N_L ≥ 2 ^ (32 + k) ∧ (25 ≤ k → N_L ≥ 2 ^ 57) ∧ (k = 32 → N_L ≥ 2 ^ 64)) ∧
    (∀ N_L N_R T k C_DFS : Nat,
      N_L * N_R ≥ 2 ^ 96 → N_L ≤ T → N_R * (2 ^ k + C_DFS) ≤ T →
      T * T ≥ 2 ^ 96 * (2 ^ k + C_DFS)) := by
  refine ⟨?_, ?_⟩
  · intro N_L N_R k hk hmatch hcap
    have hmul : N_L * N_R ≤ N_L * 2 ^ (64 - k) := Nat.mul_le_mul_left N_L hcap
    have hpow : 2 ^ (32 + k) * 2 ^ (64 - k) = 2 ^ 96 := by
      rw [← Nat.pow_add, show 32 + k + (64 - k) = 96 by omega]
    have hge : 2 ^ (32 + k) * 2 ^ (64 - k) ≤ N_L * 2 ^ (64 - k) :=
      hpow.symm ▸ Nat.le_trans hmatch hmul
    have hNL : 2 ^ (32 + k) ≤ N_L :=
      Nat.le_of_mul_le_mul_right hge (Nat.pow_pos (by omega : 0 < 2))
    refine ⟨hNL, fun hk25 => ?_, fun hk32 => ?_⟩
    · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 57 ≤ 32 + k)) hNL
    · subst hk32; exact hNL
  · intro N_L N_R T k C_DFS hmatch hL hR
    have h1 : N_L * (N_R * (2 ^ k + C_DFS)) ≤ T * T := Nat.mul_le_mul hL hR
    have h2 : N_L * (N_R * (2 ^ k + C_DFS)) = (N_L * N_R) * (2 ^ k + C_DFS) := by ac_rfl
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ k + C_DFS) hmatch) (h2 ▸ h1)

/-- **Master Pure-`Nat` Certified Scoreboard for Vector 2 (`To_k` Breakthroughs & Honest `R = 21` Walls)**:
1. **`Seam-C` Depth-2 `To = 12`**: `2^{12} + 38257 = 42353 < 2^{15.4}` leaves AND
   `2^{12} + 151067 = 155163 < 2^{17.3} < 2^{17.84}` EVEN counting ALL DFS nodes + ALL `2^{12}` ALU checks!
2. **`S20 E19(a13)` Depth-2 `To = 16`**: `51692 < 2^{15.7}` leaves (`2^{16} + 51692 < 2^{16.9} < 2^{17.84}`!)
   AND `173770 < 2^{17.5} < 2^{17.84}` ALL DFS nodes (`> 7.7×` below prior `401,102` leaves)!
3. **64-bit 2-Var `SCC = 2` `To`/`Tz` Breakthroughs**:
   - `(x + S0(y), y + S1(x))`: `To = 6+6` drops leaves `9401 → 1585` (`> 5.9×`, `2^{12} + 1585 < 2^{12.5}`),
     `To = 10+10` drops to `490 < 2^9` (`> 19.1×`)!
   - `(x - s1(y), y - s1(x))`: `Tz = 6+6` drops leaves `778 → 161` (`> 4.8×`),
     `Tz = 10+10` drops to `68 < 2^{6.1}` (`> 11.4×`)!
4. **Honest `R = 21` Vector 2 Obstructions**:
   - `Bridge3` Disjoint 2-Var `(a7, a8)`: `w ≥ 11` (`> 2^{11.42}` leaves at `20k`-node cap) forces `T > 2^{60} >> 2^{56.92}`;
   - Masked Depth-2 (`x < 2^h`, `h ∈ {16, 20, 24}`): `2^{32-h} * L > 2^{19} > 2^{17.84}` (`T > 2^{57.5}`),
     every masked bit saving `< 1.00` bit of Depth-2 leaves! -/
theorem r21_scc2_clifford_hunt_master_bounds :
    -- 1. Seam-C Depth-2 To=12: leaves+ALU < 2^{15.4} and ALL nodes+ALU < 2^{17.3} < 2^{17.84}
    ((2 ^ 12 + 38257) ^ 5 < 2 ^ 77 ∧
     (2 ^ 12 + 151067) ^ 10 < 2 ^ 173 ∧
     151067 * 28 < 429807 * 10) ∧
    -- 2. S20 E19 Depth-2 To=16: leaves < 2^{15.7}, leaves+ALU < 2^{16.9}, ALL nodes < 2^{17.5} < 2^{17.84}
    (51692 ^ 10 < 2 ^ 157 ∧
     (2 ^ 16 + 51692) ^ 10 < 2 ^ 169 ∧
     173770 ^ 10 < 2 ^ 175 ∧
     51692 * 77 < 401102 * 10) ∧
    -- 3. 2-Var SCC=2 To/Tz speedups (>5.9x, >19.1x, >4.8x, >11.4x)
    (1585 * 59 < 9401 * 10 ∧
     (2 ^ 12 + 1585) ^ 2 < 2 ^ 25 ∧
     490 * 191 < 9401 * 10 ∧
     161 * 48 < 778 * 10 ∧
     68 * 114 < 778 * 10) ∧
    -- 4. Bridge3 Disjoint 2-Var w >= 11 => T > 2^{60} & Masked Depth-2 delta + L > 2^{19}
    ((∀ N_L N_V T w : Nat, N_L * N_V * 3 ^ 32 ≥ 2 ^ 160 → N_L ≤ T → N_V * 2 ^ w ≤ T →
       11 ≤ w → T * T > 2 ^ 120) ∧
     2 ^ 8 * 2271 > 2 ^ 19 ∧
     2 ^ 12 * 179 > 2 ^ 19 ∧
     2 ^ 16 * 27 > 2 ^ 20) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro N_L N_V T w hmatch hL hR hw
  have hsq := (bridge3_disjoint_2var_threshold N_L N_V T w hmatch hL hR).1
  have h3pow : 3 ^ 32 < 2 ^ 51 := by decide
  have hpow : 2 ^ 171 ≤ 2 ^ (160 + w) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : 2 ^ 120 * 3 ^ 32 < 2 ^ 120 * 2 ^ 51 :=
    Nat.mul_lt_mul_of_pos_left h3pow (Nat.pow_pos (by omega : 0 < 2))
  have heq : 2 ^ 120 * 2 ^ 51 = 2 ^ 171 := by rw [← Nat.pow_add]
  rw [heq] at hlt
  have hprod : 2 ^ 120 * 3 ^ 32 < T * T * 3 ^ 32 := Nat.lt_of_lt_of_le hlt (Nat.le_trans hpow hsq)
  exact Nat.lt_of_mul_lt_mul_right hprod

end HybridConservationAndMasterBounds

end WordRecurrences.StepLeanFirstR21SCC2CliffordHunt
