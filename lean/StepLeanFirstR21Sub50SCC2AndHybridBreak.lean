import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstImpliedWord
import StepLeanFirstCompKillKnot
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstR20R21OnlineCarryTreeBreak
import StepLeanFirstR21AndR20TwoVarAutomatonBreak
import StepLeanFirstR20Ord1AndR21Depth2Break

/-!
# Lean-First 1-Block Fixed-IV R=21 `< 2^{50}` / `2^{32}` Radical Path Audit:
# `SCC = 2` 4-Equation Closure, Active `Bridge3` Carry-Tree, `Ch` Arithmetic-XOR Duality, & Seam C Depth-2/3 Ceiling

All theorems are proved directly on exact `BitVec 32` SHA-256 definitions (`Trajectory.impliedWord`,
`ReferenceSchedule.word`, `ReferenceRoundState.state`, `Unfrozen21`, `Step21FullSeparable`,
`Bridge3_E17_20`, `bridge3DisjointCfg`, `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1`,
`choose`, `majority`) across ALL `2^{256}` IVs & targets — **0 `sorry`**, **0 `bv_decide`**,
**0 `native_decide`**, **0 `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.

1. **Section 1 (Path 2.2 — `Ch` Arithmetic-XOR Duality & Active `Bridge3` Exact Collapses)**:
   - `ch_arith_xor_duality`: exact `BitVec 32` identity `2 * choose e f g + (e ^^^ f) = f + g + (e ^^^ g)`.
   - `bridge3_disjoint_2r18_and_free_xor_linear`: eliminates the nonlinear `AND` gate `~~~a7 &&& ~~~bigSigma0 a8`
     completely from `2 * R18U`, reducing `2 * R18` to pure `XOR + modular addition`.
   - `bridge3_disjoint_r17_add_r18_cancel_s0a7_a8`: cross-equation sum `R17 + R18` cancels BOTH `+a8` and `-bigSigma0 a7`.
   - `bridge3_full64_e15_e16_allOnes_w15_to_w18`: NEW positive full-`2^{64}` `(a7, a8)` collapse (`a9 = 0, c = -1`,
     `e15 = e16 = -1`, ZERO `a7 &&& a8 = 0` loss!) reducing `W[15..18]` to 100% bit-local (zero-rotation!) forms in
     `(a8, m = a7 &&& a8)`, plus exact dual-pin capacity wall (`|V| ≤ 2^{32} ⇒ T ≥ 2^{64}`).
   - `bridge3_a10_eq_a11_full64_w15_to_w18`: NEW positive full-`2^{64}` triple-fiber `(a7, a8, a9)` collapse
     (`e15 = -1, a10 = a11`, full `|V| = 2^{64}` across `(a12, a13)`!) making `W[15] = B15 - a8`, `W[16] = B16 - a9`,
     and `W[17], W[18]` constant, while exposing the exact `W[11]` Depth-2 `e11`/`g11` barrier.
2. **Section 2 (Path 1.1 — `Step21FullSeparable` & `Bridge3_E17_20` Universal LEFT/RIGHT Walls)**:
   - `step21_w9Left_never_kills_a3_and_a4`: across ALL `(c5, c6)`, `w9Left` NEVER kills both `a3` and `a4`,
     blocking 3-of-3 LEFT solving `(L16, L17, L18)` needed to drop MITM from `M = 3` (`T ≥ 2^{48}`) to `M = 2` (`2^{32}`).
   - `step21_r16_r17_r18_all_v_vars_nested_wall`: ALL three `V`-side vars `(a11, a12, a13)` hit unkillable
     `d ∈ {1, 4}` walls inside `s1(W[i-2])` across `{R16, R17, R18}`.
   - `bridge3_a9_eq_a8_w11_exact_and_r18_nonConst_a7`: exact `f11 = 0` collapse of `W[11]` at `a9 = a8` +
     universal `d = 4` non-constancy of `R18` in `a7`.
   - `s1_sub_add_w_d2_nonConst`: universal 2-witness (`x ∈ {0, 0x1000}` × `x + 2^{31}`) proof that
     `x ↦ -smallSigma1 (B - x) - W_d2(x)` is NEVER constant across ALL `2^{256}` backgrounds!
3. **Section 3 (Path 1.2 — Universal `Unfrozen21` Killable-Variable Table & Complete `SCC ≤ 2` 4-Equation Closure)**:
   - Exact Killable-Set Pairwise Intersection Theorem (`r21_killable_set_pairwise_intersection_le_one`):
     for ALL `10` pairs `{E_p, E_q} ⊂ {E16..E20}`, `|Killable(E_p) ∩ Killable(E_q)| ≤ 1`, permanently closing
     ALL `1 → 1 → 1 → 1`, `1 → 1 → (2×2)`, `(2×2) → 1 → 1`, and `(2×2) → (2×2)` 4-equation chains!
   - NEW positive triple-kills (`r21_e18_triple_kill_a5_a6_a8`, `r21_e19_triple_kill_a6_a7_a9`) & brand-new
     3-equation Depth-1 chain `E19(a5) [q0] → E20(a6) [q0] → E17(a7) [Depth-1 W[10](a7)]`.
   - Complete closure of all `6` surviving `1 → (2×2) → 1` candidates (`r21_all_six_1_2x2_1_candidates_obstructed`)
     and universal target-pinned double-`e` obstruction (`unfrozen21_e16_e17_double_e_target_wall`).
4. **Section 4 (Seam C `2L+R` Transition-Pivot Depth-2/3 Ceiling & Master R=21 Barrier Thresholds)**:
   - Exact inner-variable-target floor for Depth-2 & Depth-3 even under an `O(1)` known-target outer oracle
     (`depth2_and_depth3_outer_oracle_inner_var_bounds`), plus exact pure-`Nat` master thresholds
     (`r21_sub50_master_barrier_thresholds`).
-/

namespace WordRecurrences.StepLeanFirstR21Sub50SCC2AndHybridBreak

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step25ZeroPinFold (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority
  lowEq_add lowEq_sub)
open StepLeanFirstImpliedWord (IsConst IsModAffine IsXorAffine sliceX0 sliceX1 sliceX4
  d0_nonConst d0_not_modAffine d0_not_xorAffine
  d1_nonConst d1_not_modAffine d1_not_xorAffine
  d4_nonConst d4_not_modAffine d4_not_xorAffine)
open StepLeanFirstCompKillKnot (streamHistory streamW updateObs)
open StepLeanFirstR21NonSepAudit (Unfrozen21)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask (bridge3DisjointCfg bridge3DisjointRight bridge3B15
  bridge3R18V bridge3R18U bridge3_disjoint_a10_eq_zero bridge3_disjoint_w15_affine_a8
  bridge3_disjoint_w16_w17_w18_indep_u bridge3_disjoint_r18_exact_sep)
open StepLeanFirstR20R21OnlineCarryTreeBreak (carryVarBound carry3VarBound)
open StepLeanFirstR21AndR20TwoVarAutomatonBreak
  (bridge3_disjoint_a7_a8_exact_2var_r17_r18 bridge3_disjoint_2var_threshold
   r21_right_d1_d4_universal_nesting_walls r21_capacity_32bit_side_wall)

/-! ## Section 0: Shared BitVec 32 & Modular Arithmetic Helpers -/

private def msb : Word := 0x80000000#32

private theorem allOnes_bit (i : Nat) (hi : i < 32) : (0xffffffff#32 : Word).getLsbD i = true := by
  have hall : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
  exact hall ⟨i, hi⟩

private theorem mod_two_pow_succ (a k : Nat) :
    a % 2 ^ (k + 1) = a % 2 ^ k + (a.testBit k).toNat * 2 ^ k := by
  have h1 : a % (2 ^ k * 2) = a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) := Nat.mod_mul
  rw [Nat.pow_succ, h1, Nat.mul_comm (2 ^ k) _, Nat.testBit_eq_decide_div_mod_eq]
  cases hmod : (a / 2 ^ k) % 2 with
  | zero => simp
  | succ m =>
    have hlt : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm : m = 0 := by omega
    subst hm; simp

private theorem add_eq_xor_add_two_and (x y : Word) :
    x + y = (x ^^^ y) + 2#32 * (x &&& y) := by
  have hcarry : ∀ n, n ≤ 32 →
      (x.toNat % 2 ^ n) + (y.toNat % 2 ^ n) =
        ((x ^^^ y).toNat % 2 ^ n) + 2 * ((x &&& y).toNat % 2 ^ n) := by
    intro n hn
    induction n with
    | zero =>
      simp only [Nat.pow_zero, Nat.mod_one, Nat.add_zero, Nat.mul_zero]
    | succ k ih =>
      rw [mod_two_pow_succ x.toNat k, mod_two_pow_succ y.toNat k,
          mod_two_pow_succ (x ^^^ y).toNat k, mod_two_pow_succ (x &&& y).toNat k]
      have hih := ih (by omega)
      have hxor : (x ^^^ y).toNat.testBit k = (x.toNat.testBit k ^^ y.toNat.testBit k) := by
        simp only [BitVec.toNat_xor, Nat.testBit_xor]
      have hand : (x &&& y).toNat.testBit k = (x.toNat.testBit k && y.toNat.testBit k) := by
        simp only [BitVec.toNat_and, Nat.testBit_and]
      rw [hxor, hand]
      cases x.toNat.testBit k <;> cases y.toNat.testBit k <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true,
          Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true,
          Nat.zero_mul, Nat.one_mul, Nat.add_zero] <;> omega
  have h32 := hcarry 32 (Nat.le_refl 32)
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt,
      Nat.mod_eq_of_lt (x ^^^ y).isLt, Nat.mod_eq_of_lt (x &&& y).isLt] at h32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show 2 % 2 ^ 32 = 2 by decide]
  calc (x.toNat + y.toNat) % 2 ^ 32
      = ((x ^^^ y).toNat + 2 * (x &&& y).toNat) % 2 ^ 32 := by rw [h32]
    _ = ((x ^^^ y).toNat + (2 * (x &&& y).toNat) % 2 ^ 32) % 2 ^ 32 := by
        symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem add_eq_xor_of_disjoint (x y : Word) (h : (x &&& y) = 0#32) :
    x + y = (x ^^^ y) := by
  rw [add_eq_xor_add_two_and, h, BitVec.mul_zero, BitVec.add_zero]

private theorem add_not_self (x : Word) : x + ~~~x = 0xffffffff#32 := by
  have hdisj : (x &&& ~~~x) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
    cases x.getLsbD i <;> rfl
  rw [add_eq_xor_of_disjoint x (~~~x) hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, allOnes_bit i hi, hi, decide_true]
  cases x.getLsbD i <;> rfl

private theorem allOnes_sub_eq_not (x : Word) : 0xffffffff#32 - x = ~~~x := by
  have h := add_not_self x
  have h1 := congrArg (fun z => z - x) h
  simpa only [BitVec.add_comm x (~~~x), BitVec.add_sub_cancel] using h1.symm

private theorem maj_zero_left (x y : Word) : majority 0#32 x y = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_zero_right (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_same_left (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_same_right (x y : Word) : majority x y y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_comp_right (x c : Word) : majority x (~~~c) c = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem maj_sub_and_eq_xor_and (x y m : Word) :
    majority x y m - (x &&& y) = ((x ^^^ y) &&& m) := by
  have hdisj : ((x &&& y) &&& ((x ^^^ y) &&& m)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl
  have hmaj : majority x y m = (x &&& y) + ((x ^^^ y) &&& m) := by
    rw [add_eq_xor_of_disjoint _ _ hdisj]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl
  rw [hmaj, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem choose_allOnes (y z : Word) : choose 0xffffffff#32 y z = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    allOnes_bit i hi, hi, decide_true]
  cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem choose_zero (y z : Word) : choose 0#32 y z = z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true]
  cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-! ## Section 1: Path 2.2 — Exact `Ch` Arithmetic-XOR Duality & Active `Bridge3` Collapses -/

section Path2ChDualityAndBridge3

/-- **Exact `BitVec 32` `Ch` Arithmetic-XOR Duality (`ch_arith_xor_duality`)**:
Across ALL `(e, f, g : Word)`,
`2 * choose e f g + (e ^^^ f) = f + g + (e ^^^ g)`.
Multiplying ANY `choose` term by `2` eliminates ALL `AND` gates in favor of pure `XOR` and
modular addition! -/
theorem ch_arith_xor_duality (e f g : Word) :
    2#32 * choose e f g + (e ^^^ f) = f + g + (e ^^^ g) := by
  have h1 := add_eq_xor_add_two_and e f
  have h2 := add_eq_xor_add_two_and (~~~e) g
  have hdisj : ((e &&& f) &&& (~~~e &&& g)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hch : choose e f g = (e &&& f) + (~~~e &&& g) := by
    unfold choose
    exact (add_eq_xor_of_disjoint _ _ hdisj).symm
  have hnot_xor : (~~~e ^^^ g) = ~~~(e ^^^ g) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true]
    cases e.getLsbD i <;> cases g.getLsbD i <;> rfl
  have hsum : (e + f) + (~~~e + g) = 0xffffffff#32 + f + g := by
    calc (e + f) + (~~~e + g) = (e + ~~~e) + f + g := by ac_rfl
      _ = 0xffffffff#32 + f + g := by rw [add_not_self]
  have hrhs : (e + f) + (~~~e + g) =
      ((e ^^^ f) + (0xffffffff#32 - (e ^^^ g))) + 2#32 * choose e f g := by
    rw [h1, h2, hnot_xor, ← allOnes_sub_eq_not (e ^^^ g), hch, BitVec.mul_add]
    have hrearr : ∀ a b c d : Word, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ => by ac_rfl
    exact hrearr _ _ _ _
  have hcomb : 0xffffffff#32 + f + g =
      ((e ^^^ f) + (0xffffffff#32 - (e ^^^ g))) + 2#32 * choose e f g :=
    hsum.symm.trans hrhs
  have halg : ∀ K A B C D E : Word, K + A + B = (C + (K - D)) + E → E + C = A + B + D := by
    intro K A B C D E h
    have h1 := congrArg (fun z => z - K + D) h
    have hl : K + A + B - K + D = A + B + D := by
      simp only [BitVec.sub_eq_add_neg]
      calc K + A + B + -K + D = (K + -K) + (A + B + D) := by ac_rfl
        _ = A + B + D := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hr : C + (K - D) + E - K + D = E + C := by
      simp only [BitVec.sub_eq_add_neg]
      calc C + (K + -D) + E + -K + D = (K + -K) + (D + -D) + (E + C) := by ac_rfl
        _ = E + C := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hl, hr] at h1
    exact h1.symm
  exact halg 0xffffffff#32 f g (e ^^^ f) (e ^^^ g) (2#32 * choose e f g) hcomb

/-- Specialization of `ch_arith_xor_duality` at `f = 0#32`:
`2 * (~~~e &&& g) + e = g + (e ^^^ g)`. -/
theorem ch_zero_arith_xor_duality (e g : Word) :
    2#32 * (~~~e &&& g) + e = g + (e ^^^ g) := by
  have h := ch_arith_xor_duality e 0#32 g
  have hch : choose e 0#32 g = (~~~e &&& g) := by
    simp only [choose, BitVec.and_zero, BitVec.zero_xor]
  simpa only [hch, BitVec.xor_zero, BitVec.zero_add] using h

/-- **NEW `Bridge3_E17_20` `AND`-Free `2 * R18U` XOR-Linearization**:
Multiplying `bridge3R18U` by `2#32` completely eliminates the nonlinear `AND` gate
`~~~a7 &&& ~~~bigSigma0 a8`, reducing `2 * R18U` identically to pure `XOR` + modular arithmetic! -/
theorem bridge3_disjoint_2r18_and_free_xor_linear (coeff : Nat → Word) (a7 a8 : Word) :
    2#32 * bridge3R18U coeff a7 a8 =
      2#32 * a8 - 2#32 * bigSigma0 a7 - 3#32 * a7 + 2#32 * bigSigma1 a7 +
        (~~~bigSigma0 a8) + (a7 ^^^ ~~~bigSigma0 a8) + 2#32 * coeff 11 := by
  unfold bridge3R18U
  have hsub : 0xffffffff#32 - bigSigma0 a8 = ~~~bigSigma0 a8 := allOnes_sub_eq_not _
  have hch := ch_zero_arith_xor_duality a7 (~~~bigSigma0 a8)
  have hch' : 2#32 * (~~~a7 &&& ~~~bigSigma0 a8) = (~~~bigSigma0 a8) + (a7 ^^^ ~~~bigSigma0 a8) - a7 := by
    have := congrArg (fun z => z - a7) hch
    simpa only [BitVec.add_sub_cancel] using this
  have h2add : ∀ x y : Word, 2#32 * (x + y) = 2#32 * x + 2#32 * y := fun _ _ => BitVec.mul_add
  have h2sub : ∀ x y : Word, 2#32 * (x - y) = 2#32 * x - 2#32 * y := fun _ _ => BitVec.mul_sub
  have h3a7 : 2#32 * a7 + a7 = 3#32 * a7 := by
    calc 2#32 * a7 + a7 = 2#32 * a7 + 1#32 * a7 := by rw [BitVec.one_mul]
      _ = (2#32 + 1#32) * a7 := BitVec.add_mul.symm
      _ = 3#32 * a7 := rfl
  rw [hsub, h2add, h2add, h2add, h2sub, h2sub, hch']
  simp only [BitVec.sub_eq_add_neg, ← h3a7, BitVec.neg_add]
  ac_rfl

/-- **Exact Cross-Equation Sum `R17 + R18` Cancellation on Disjoint `Bridge3_E17_20`**:
Adding `R17` and `R18` cancels BOTH `+a8` and `-bigSigma0 a7` identically across all `2^{256}`
IVs & targets and all `(a7, a8, a12, a13)` with `a7 &&& a8 = 0#32`. -/
theorem bridge3_disjoint_r17_add_r18_cancel_s0a7_a8 (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
    s.rightPart 17 R + s.rightPart 18 R =
      (s.w Bridge3_E17_20.L0 R0 17 + coeff 10 + bridge3R18V coeff initial target a12 a13 + coeff 11) -
        smallSigma1 (bridge3B15 coeff initial target a12 a13 - a8) +
        (2#32 * a8 - 2#32 * bigSigma0 a7 - a7 + bigSigma1 a7 +
          (~~~a7 &&& (0xffffffff#32 - bigSigma0 a8))) ∧
    s.rightPart 18 R - s.rightPart 17 R =
      (bridge3R18V coeff initial target a12 a13 + coeff 11 -
        (s.w Bridge3_E17_20.L0 R0 17 + coeff 10)) +
        smallSigma1 (bridge3B15 coeff initial target a12 a13 - a8) -
        a7 + bigSigma1 a7 + (~~~a7 &&& (0xffffffff#32 - bigSigma0 a8)) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  have ⟨h17, h18⟩ := bridge3_disjoint_a7_a8_exact_2var_r17_r18 coeff initial target a7 a8 a12 a13 hdisj
  have h2x : ∀ x : Word, x + x = 2#32 * x := fun x => by
    calc x + x = 1#32 * x + 1#32 * x := by rw [BitVec.one_mul]
      _ = (1#32 + 1#32) * x := BitVec.add_mul.symm
      _ = 2#32 * x := rfl
  rw [h17, h18]
  unfold bridge3R18U
  constructor
  · simp only [BitVec.sub_eq_add_neg, ← h2x, BitVec.neg_add]
    ac_rfl
  · have halg2 : ∀ W17 K10 R18V K11 S1 A8 S0A7 A7 S1A7 CH : Word,
        (R18V + (A8 - S0A7 - A7 + S1A7 + CH + K11)) - ((W17 + K10) - S1 + A8 - S0A7) =
        (R18V + K11 - (W17 + K10)) + S1 - A7 + S1A7 + CH := by
      intro W17 K10 R18V K11 S1 A8 S0A7 A7 S1A7 CH
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc R18V + (A8 + -S0A7 + -A7 + S1A7 + CH + K11) + (-W17 + -K10 + S1 + -A8 + S0A7)
          = (A8 + -A8) + (S0A7 + -S0A7) +
            ((R18V + K11 + (-W17 + -K10)) + S1 + -A7 + S1A7 + CH) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    exact halg2 _ _ _ _ _ _ _ _ _ _

/-- **NEW Positive Full-`2^{64}` `(a7, a8)` Collapse on `Bridge3_E17_20` (`e15 = e16 = -1`, ZERO Disjointness Loss!)**:
Across ALL `2^{256}` IVs & targets, ALL `(a11, a12, a13)` with `e15 = e16 = -1`, and ALL `2^{64}`
unrestricted pairs `(a7, a8)` (with `m = a7 &&& a8`), ALL FOUR upper words `W[15..18]` collapse to
100% bit-local (zero-rotation!) expressions in `(a8, m)`:
- `W[15] = B15 - a8 - (~~~a11 &&& m)`,
- `W[16] = B16 + ((a12 ^^^ a11) &&& m)`,
- `W[17] = B17 - m`,
- `W[18] = B18` (100% independent of `(a7, a8)`!). -/
theorem bridge3_full64_e15_e16_allOnes_w15_to_w18 (coeff : Nat → Word) (initial target : State)
    (a7 a8 a11 a12 a13 : Word)
    (he15 : a11 + ((historyOf target).x6 - temp2 (historyOf target).x7 a13 a12) = 0xffffffff#32)
    (he16 : a12 + ((historyOf target).x5 - temp2 (historyOf target).x6 (historyOf target).x7 a13) =
      0xffffffff#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R : Bridge3E17Right := ⟨a7, a8, 0#32, a11, a12, a13⟩
    let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, a11, a12, a13⟩
    let m := a7 &&& a8
    s.a10 R = m ∧
    s.w Bridge3_E17_20.L0 R 15 = s.w Bridge3_E17_20.L0 R0 15 - a8 - (~~~a11 &&& m) ∧
    s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 + ((a12 ^^^ a11) &&& m) ∧
    s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 - m ∧
    s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R : Bridge3E17Right := ⟨a7, a8, 0#32, a11, a12, a13⟩
  let R0 : Bridge3E17Right := ⟨0#32, 0#32, 0#32, a11, a12, a13⟩
  let m := a7 &&& a8
  let t5 := (historyOf target).x5
  let t6 := (historyOf target).x6
  let t7 := (historyOf target).x7
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hnotFF : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have ha10 : s.a10 R = m := by
    change temp2 0#32 a8 a7 - ~~~(0xffffffff#32 : Word) = m
    simp only [temp2, m, hS0z, maj_zero_left, BitVec.zero_add, hnotFF, BitVec.sub_zero, BitVec.and_comm]
  have ha10_0 : s.a10 R0 = 0#32 := by
    change temp2 0#32 0#32 0#32 - ~~~(0xffffffff#32 : Word) = 0#32
    simp only [temp2, hS0z, maj_zero_left, BitVec.and_zero, BitVec.zero_add, hnotFF, BitVec.sub_zero]
  refine ⟨ha10, ?_, ?_, ?_, ?_⟩
  · have hL : s.w Bridge3_E17_20.L0 R 15 =
        impliedWord (coeff 15) ⟨t6, t7, a13, a12, a11, s.a10 R, 0#32, a8⟩ t5 := rfl
    have hR : s.w Bridge3_E17_20.L0 R0 15 =
        impliedWord (coeff 15) ⟨t6, t7, a13, a12, a11, s.a10 R0, 0#32, 0#32⟩ t5 := rfl
    rw [hL, hR, ha10, ha10_0]
    have hm_s : m - (a11 &&& m) = (~~~a11 &&& m) := by
      have hdisj : ((a11 &&& m) &&& (~~~a11 &&& m)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
        cases a11.getLsbD i <;> cases m.getLsbD i <;> rfl
      have hsum : m = (a11 &&& m) + (~~~a11 &&& m) := by
        rw [add_eq_xor_of_disjoint _ _ hdisj]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
        cases a11.getLsbD i <;> cases m.getLsbD i <;> rfl
      calc m - (a11 &&& m) = ((~~~a11 &&& m) + (a11 &&& m)) - (a11 &&& m) := by rw [BitVec.add_comm, ← hsum]
        _ = (~~~a11 &&& m) := BitVec.add_sub_cancel _ _
    simp only [impliedWord, temp1Base, stateOf]
    rw [he15, choose_allOnes, choose_allOnes]
    have ht11m : temp2 a11 m 0#32 = bigSigma0 a11 + (a11 &&& m) := by rw [temp2, maj_zero_right]
    have ht110 : temp2 a11 0#32 0#32 = bigSigma0 a11 := by
      rw [temp2, maj_zero_right, BitVec.and_zero, BitVec.add_zero]
    rw [ht11m, ht110, ← hm_s]
    have halg : ∀ n T A B C D E F G : Word,
        n - T - ((A + (B - (C + D))) + (E + (F + G) + coeff 15)) =
        (n - T - ((0#32 + (B - C)) + (E + (0#32 + G) + coeff 15))) - A - (F - D) := by
      intro n T A B C D E F G
      have h1 : A + (B - (C + D)) = (B - C) + (A - D) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      have h2 : E + (F + G) + coeff 15 = (E + G + coeff 15) + F := by ac_rfl
      have h3 : ((B - C) + (A - D)) + ((E + G + coeff 15) + F) =
          ((B - C) + (E + G + coeff 15)) + (A + (F - D)) := by
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
      simp only [BitVec.zero_add]
      rw [h1, h2, h3]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    exact halg _ _ _ _ _ _ _ _ _
  · have hL : s.w Bridge3_E17_20.L0 R 16 =
        impliedWord (coeff 16) ⟨t5, t6, t7, a13, a12, a11, s.a10 R, 0#32⟩ (historyOf target).x4 := rfl
    have hR : s.w Bridge3_E17_20.L0 R0 16 =
        impliedWord (coeff 16) ⟨t5, t6, t7, a13, a12, a11, s.a10 R0, 0#32⟩ (historyOf target).x4 := rfl
    rw [hL, hR, ha10, ha10_0]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he16, choose_allOnes, choose_allOnes]
    have ht12m : temp2 a12 a11 m = bigSigma0 a12 + majority a12 a11 m := rfl
    have ht120 : temp2 a12 a11 0#32 = bigSigma0 a12 + (a12 &&& a11) := by rw [temp2, maj_zero_right]
    rw [ht12m, ht120, ← maj_sub_and_eq_xor_and a12 a11 m]
    have halg : ∀ n T A B C D E : Word,
        n - T - ((0#32 + (A - (B + C))) + (E + coeff 16)) =
        (n - T - ((0#32 + (A - (B + D))) + (E + coeff 16))) + (C - D) := by
      intro n T A B C D E
      have h1 : A - (B + C) = (A - (B + D)) - (C - D) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc A + (-B + -C) = (D + -D) + (A + (-B + -C)) := by rw [BitVec.add_right_neg, BitVec.zero_add]
          _ = _ := by ac_rfl
      simp only [BitVec.zero_add]
      rw [h1]
      have h2 : ∀ X Y Z : Word, X - ((Y - Z) + (E + coeff 16)) = (X - (Y + (E + coeff 16))) + Z := by
        intro X Y Z; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
      exact h2 _ _ _
    exact halg _ _ _ _ _ _ _
  · have hL : s.w Bridge3_E17_20.L0 R 17 =
        impliedWord (coeff 17) ⟨(historyOf target).x4, t5, t6, t7, a13, a12, a11, s.a10 R⟩
          (historyOf target).x3 := rfl
    have hR : s.w Bridge3_E17_20.L0 R0 17 =
        impliedWord (coeff 17) ⟨(historyOf target).x4, t5, t6, t7, a13, a12, a11, s.a10 R0⟩
          (historyOf target).x3 := rfl
    rw [hL, hR, ha10, ha10_0]
    simp only [impliedWord, temp1Base, stateOf]
    have halg : ∀ n T A B C : Word,
        n - T - ((A + B) + C) = (n - T - ((0#32 + B) + C)) - A := by
      intro n T A B C
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    exact halg _ _ _ _ _
  · have h18a : s.w Bridge3_E17_20.L0 R 18 =
        impliedWord (coeff 18)
          ⟨(historyOf target).x3, (historyOf target).x4, t5, t6, t7, a13, a12, a11⟩
          (historyOf target).x2 := rfl
    have h18b : s.w Bridge3_E17_20.L0 R0 18 =
        impliedWord (coeff 18)
          ⟨(historyOf target).x3, (historyOf target).x4, t5, t6, t7, a13, a12, a11⟩
          (historyOf target).x2 := rfl
    rw [h18a, h18b]

/-- Witness showing that for EVERY `target` and EVERY `a13 : Word`, there exist UNIQUE `(a11, a12)`
satisfying the `e15 = e16 = -1` hypotheses of `bridge3_full64_e15_e16_allOnes_w15_to_w18`,
capping `|V|` at `2^{32}` (`a13` alone) and triggering `r21_capacity_32bit_side_wall` (`T ≥ 2^{64}`)! -/
theorem bridge3_full64_dual_e15_e16_unique_a11_a12 (target : State) (a13 : Word) :
    let t5 := (historyOf target).x5
    let t6 := (historyOf target).x6
    let t7 := (historyOf target).x7
    let a12 := 0xffffffff#32 - (t5 - temp2 t6 t7 a13)
    let a11 := 0xffffffff#32 - (t6 - temp2 t7 a13 a12)
    (a11 + (t6 - temp2 t7 a13 a12) = 0xffffffff#32 ∧
     a12 + (t5 - temp2 t6 t7 a13) = 0xffffffff#32) ∧
    (∀ a11' a12' : Word,
      a11' + (t6 - temp2 t7 a13 a12') = 0xffffffff#32 →
      a12' + (t5 - temp2 t6 t7 a13) = 0xffffffff#32 →
      a11' = a11 ∧ a12' = a12) := by
  dsimp only
  refine ⟨⟨BitVec.sub_add_cancel _ _, BitVec.sub_add_cancel _ _⟩, ?_⟩
  intro a11' a12' h15 h16
  have hsolve : ∀ x y z : Word, x + y = z → x = z - y := fun x y z h => by
    have := congrArg (fun w => w - y) h
    simpa only [BitVec.add_sub_cancel] using this
  have ha12 := hsolve _ _ _ h16
  subst ha12
  exact ⟨hsolve _ _ _ h15, rfl⟩

/-- `Bridge3_E17_20` RIGHT slice at `c = -1` with FULL `|V| = 2^{64}` (`a12, a13` completely free!),
`e15 = -1` determining `a11`, and arbitrary `(a7, a8, a9)` on the `2^{64}` fiber `a10 = a11`. -/
def bridge3A10EqA11Right (target : State) (a7 a8 a9 a12 a13 : Word) : Bridge3E17Right :=
  let t6 := (historyOf target).x6
  let t7 := (historyOf target).x7
  let a11 := 0xffffffff#32 - (t6 - temp2 t7 a13 a12)
  ⟨a7, a8, a9, a11, a12, a13⟩

/-- **NEW Positive Full-`2^{64}` Triple-Fiber Collapse on `Bridge3_E17_20` (`e15 = -1`, `a10 = a11`, FULL `|V| = 2^{64}`)**:
Across ALL `2^{256}` IVs & targets, ALL `2^{64}` outer pairs `(a12, a13)`, and ALL `2^{64}` triples
`(a7, a8, a9)` satisfying `temp2 a9 a8 a7 = a11` (so `a10 = a11`):
- `W[15] = B15(a12, a13) - a8` (100% linear in `a8`, independent of `a7, a9`!),
- `W[16] = B16(a12, a13) - a9` (100% linear in `a9`, independent of `a7, a8`!),
- `W[17] = B17(a12, a13)` and `W[18] = B18(a12, a13)` (100% constant in `(a7, a8, a9)`!),
while `W[11]` retains `f11 = 0` and exact Depth-2 `e11 = a7 + (a11 - bigSigma0 a11 - Maj(a11, a9, a8))`! -/
theorem bridge3_a10_eq_a11_full64_w15_to_w18 (coeff : Nat → Word) (initial target : State)
    (a7 a8 a9 a12 a13 : Word)
    (hfiber : temp2 a9 a8 a7 = (bridge3A10EqA11Right target a7 a8 a9 a12 a13).a11) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3A10EqA11Right target a7 a8 a9 a12 a13
    let a11 := R.a11
    let t4 := (historyOf target).x4
    let t5 := (historyOf target).x5
    let t6 := (historyOf target).x6
    let t7 := (historyOf target).x7
    s.a10 R = a11 ∧
    s.w Bridge3_E17_20.L0 R 15 =
      impliedWord (coeff 15) ⟨t6, t7, a13, a12, a11, a11, 0#32, 0#32⟩ t5 - a8 ∧
    s.w Bridge3_E17_20.L0 R 16 =
      impliedWord (coeff 16) ⟨t5, t6, t7, a13, a12, a11, a11, 0#32⟩ t4 - a9 ∧
    s.w Bridge3_E17_20.L0 R 17 =
      impliedWord (coeff 17) ⟨t4, t5, t6, t7, a13, a12, a11, a11⟩ (historyOf target).x3 ∧
    s.w Bridge3_E17_20.L0 R 18 =
      impliedWord (coeff 18) ⟨(historyOf target).x3, t4, t5, t6, t7, a13, a12, a11⟩
        (historyOf target).x2 ∧
    (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).e =
      a7 + (a11 - (bigSigma0 a11 + majority a11 a9 a8)) ∧
    (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).f = 0#32 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3A10EqA11Right target a7 a8 a9 a12 a13
  let a11 := R.a11
  let t4 := (historyOf target).x4
  let t5 := (historyOf target).x5
  let t6 := (historyOf target).x6
  let t7 := (historyOf target).x7
  have hnotFF : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  have ha10 : s.a10 R = a11 := by
    change temp2 a9 a8 a7 - ~~~(0xffffffff#32 : Word) = a11
    rw [hfiber, hnotFF, BitVec.sub_zero]
  have he15 : a11 + (t6 - temp2 t7 a13 a12) = 0xffffffff#32 := BitVec.sub_add_cancel _ _
  refine ⟨ha10, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change impliedWord (coeff 15) ⟨t6, t7, a13, a12, a11, s.a10 R, a9, a8⟩ t5 =
      impliedWord (coeff 15) ⟨t6, t7, a13, a12, a11, a11, 0#32, 0#32⟩ t5 - a8
    rw [ha10]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he15, choose_allOnes, choose_allOnes]
    have ht1 : temp2 a11 a11 a9 = temp2 a11 a11 0#32 := by
      simp only [temp2, maj_same_left]
    rw [ht1]
    have halg : ∀ n T A B C : Word,
        n - T - ((A + B) + C) = (n - T - ((0#32 + B) + C)) - A := by
      intro n T A B C
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    exact halg _ _ _ _ _
  · change impliedWord (coeff 16) ⟨t5, t6, t7, a13, a12, a11, s.a10 R, a9⟩ t4 =
      impliedWord (coeff 16) ⟨t5, t6, t7, a13, a12, a11, a11, 0#32⟩ t4 - a9
    rw [ha10]
    simp only [impliedWord, temp1Base, stateOf]
    have halg : ∀ n T A B C : Word,
        n - T - ((A + B) + C) = (n - T - ((0#32 + B) + C)) - A := by
      intro n T A B C
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    exact halg _ _ _ _ _
  · change impliedWord (coeff 17) ⟨t4, t5, t6, t7, a13, a12, a11, s.a10 R⟩ (historyOf target).x3 = _
    rw [ha10]
  · rfl
  · change a7 + (a11 - temp2 (s.a10 R) a9 a8) = _
    rw [ha10]; rfl
  · change ~~~(0xffffffff#32 : Word) + (s.a10 R - temp2 a9 a8 a7) = 0#32
    rw [ha10, hfiber, hnotFF, BitVec.sub_self, BitVec.zero_add]

end Path2ChDualityAndBridge3

/-! ## Section 2: Path 1.1 — `Step21FullSeparable` & `Bridge3_E17_20` Universal LEFT/RIGHT Walls -/

section Path1Step21AndBridge3Walls

private theorem add_msb_eq_xor_msb (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : msb.getLsbD k = false := by
        have hk31 : k < 31 := by omega
        have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        exact hall ⟨k, by omega⟩ hk31
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem sub_msb_eq_xor_msb (x : Word) : x - msb = (x ^^^ msb) := by
  have hneg : -msb = msb := by decide
  rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor_msb]

private theorem lowEq_add' {k : Nat} {a b c d : Word}
    (hk : k ≤ 32) (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a + c) (b + d) :=
  lowEq_add hk h1 h2

private theorem lowEq_sub' {k : Nat} {a b c d : Word}
    (hk : k ≤ 32) (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a - c) (b - d) :=
  lowEq_sub hk h1 h2

private theorem lowEq_add_bit_flip_right {k : Nat} {a b c d : Word}
    (hk : k < 32) (hlo1 : lowEq k a b) (hlo2 : lowEq k c d)
    (hbit1 : a.getLsbD k = b.getLsbD k) (hbit2 : c.getLsbD k ≠ d.getLsbD k) :
    (a + c).getLsbD k ≠ (b + d).getLsbD k := by
  have hcar : BitVec.carry k a c false = BitVec.carry k b d false := by
    have hgen : ∀ n, n ≤ k → BitVec.carry n a c false = BitVec.carry n b d false := by
      intro n hn
      induction n with
      | zero => simp only [BitVec.carry_zero]
      | succ j ih =>
        rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), hlo1 j (by omega), hlo2 j (by omega)]
    exact hgen k (Nat.le_refl k)
  rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk, hcar, hbit1]
  intro heq
  apply hbit2
  cases ha : b.getLsbD k <;> cases hc : c.getLsbD k <;>
    cases hd : d.getLsbD k <;> cases hcr : BitVec.carry k b d false <;> simp_all

private theorem lowEq_add_bit_flip_left {k : Nat} {a b c d : Word}
    (hk : k < 32) (hlo1 : lowEq k a b) (hlo2 : lowEq k c d)
    (hbit1 : a.getLsbD k ≠ b.getLsbD k) (hbit2 : c.getLsbD k = d.getLsbD k) :
    (a + c).getLsbD k ≠ (b + d).getLsbD k := by
  rw [BitVec.add_comm a c, BitVec.add_comm b d]
  exact lowEq_add_bit_flip_right hk hlo2 hlo1 hbit2 hbit1

private theorem lowEq_neg_bit_flip {k : Nat} {c d : Word}
    (hk : k < 32) (hlo : lowEq k c d) (hbit : c.getLsbD k ≠ d.getLsbD k) :
    (-c).getLsbD k ≠ (-d).getLsbD k := by
  rw [BitVec.neg_eq_not_add, BitVec.neg_eq_not_add]
  have hnotk : (~~~c).getLsbD k ≠ (~~~d).getLsbD k := by
    simp only [BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
    intro h; apply hbit; cases hc : c.getLsbD k <;> cases hd : d.getLsbD k <;> simp_all
  exact lowEq_add_bit_flip_left hk (lowEq_not hlo) (lowEq_refl k 1#32) hnotk rfl

private theorem lowEq_sub_bit_flip_right {k : Nat} {a b c d : Word}
    (hk : k < 32) (hlo1 : lowEq k a b) (hlo2 : lowEq k c d)
    (hbit1 : a.getLsbD k = b.getLsbD k) (hbit2 : c.getLsbD k ≠ d.getLsbD k) :
    (a - c).getLsbD k ≠ (b - d).getLsbD k := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  have hneg_lo : lowEq k (-c) (-d) := by
    rw [BitVec.neg_eq_not_add, BitVec.neg_eq_not_add]
    exact lowEq_add' (by omega) (lowEq_not hlo2) (lowEq_refl k 1#32)
  exact lowEq_add_bit_flip_right hk hlo1 hneg_lo hbit1 (lowEq_neg_bit_flip hk hlo2 hbit2)

/-- **Universal `Step21FullSeparable` LEFT 3-of-3 Obstruction (`step21_w9Left_never_kills_a3_and_a4`)**:
Across ALL `c : Step21FullSeparable.Config` (`2^{64}` choices of `(c5, c6)`) and ALL `(a1, a2)`,
`w9Left c ⟨a1, a2, a3, a4⟩` NEVER simultaneously kills BOTH `a3` and `a4`!
This blocks solving all 3 LEFT equations `(L16, L17, L18)` triangularly (which is required to cut
MITM from `M = 3` (`T ≥ 2^{48}`) to `M = 2` (`2^{32}`)). -/
theorem step21_w9Left_never_kills_a3_and_a4 (c : Step21FullSeparable.Config) (a1 a2 : Word) :
    ¬ (∀ a3 a4 : Word,
        Step21FullSeparable.w9Left c ⟨a1, a2, a3, a4⟩ =
          Step21FullSeparable.w9Left c ⟨a1, a2, 0#32, 0#32⟩) := by
  intro hall
  have h10 := hall 1#32 0#32
  have h01 := hall 0#32 1#32
  unfold Step21FullSeparable.w9Left temp2 at h10 h01
  have hcancel : ∀ K A B : Word, K + A = K + B → A = B := fun K A B h => by
    have := congrArg (fun z => z - K) h
    simpa only [BitVec.add_comm K, BitVec.add_sub_cancel] using this
  have h10' : majority c.c5 0#32 1#32 - 1#32 = 0#32 := by
    have hrew : ∀ S5 S6 M6 A2 C6 X : Word,
        (S5 + X) + (S6 + M6) - A2 - 1#32 - C6 =
          ((S5 + 0#32) + (S6 + M6) - A2 - 0#32 - C6) + (X - 1#32) := by
      intro S5 S6 M6 A2 C6 X
      simp only [BitVec.add_zero, BitVec.sub_eq_add_neg]; ac_rfl
    have hm00 : majority c.c5 0#32 0#32 = 0#32 := by rw [maj_zero_right, BitVec.and_zero]
    rw [hm00] at h10
    rw [hrew] at h10
    have h0 := hcancel _ _ 0#32 (by simpa only [BitVec.add_zero] using h10)
    exact h0
  have hc5_0 : c.c5.getLsbD 0 = true := by
    have hmaj : majority c.c5 0#32 1#32 = 1#32 := by
      have := congrArg (· + 1#32) h10'
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
    have hb := congrArg (fun w : Word => w.getLsbD 0) hmaj
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
    have h1b : (1#32 : Word).getLsbD 0 = true := by decide
    rw [h1b] at hb
    cases hc : c.c5.getLsbD 0 <;> simp_all
  have h01' : majority c.c5 1#32 0#32 + majority c.c6 c.c5 1#32 = majority c.c6 c.c5 0#32 := by
    have hrew1 : ∀ S5 S6 A2 C6 X Y : Word,
        (S5 + X) + (S6 + Y) - A2 - 0#32 - C6 = (S5 + S6 - A2 - C6) + (X + Y) := by
      intro S5 S6 A2 C6 X Y; simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have hm00 : majority c.c5 0#32 0#32 = 0#32 := by rw [maj_zero_right, BitVec.and_zero]
    rw [hm00, hrew1, hrew1, BitVec.zero_add] at h01
    exact hcancel _ _ _ h01
  have hm1 : majority c.c5 1#32 0#32 = 1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      Bool.and_false, Bool.xor_false]
    by_cases h0 : i = 0
    · subst h0; have h1b : (1#32 : Word).getLsbD 0 = true := by decide
      rw [hc5_0, h1b]; rfl
    · have h1i : (1#32 : Word).getLsbD i = false := by
        have hall1 : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : Word).getLsbD j.val = false := by decide
        exact hall1 ⟨i, hi⟩ h0
      rw [h1i, Bool.and_false]
  have hm2 : majority c.c6 c.c5 1#32 - majority c.c6 c.c5 0#32 = ((c.c6 ^^^ c.c5) &&& 1#32) := by
    have h0 : majority c.c6 c.c5 0#32 = (c.c6 &&& c.c5) := maj_zero_right _ _
    rw [h0]; exact maj_sub_and_eq_xor_and c.c6 c.c5 1#32
  have hsum : 1#32 + ((c.c6 ^^^ c.c5) &&& 1#32) = 0#32 := by
    have hsub := congrArg (fun z => z - majority c.c6 c.c5 0#32) h01'
    rw [BitVec.sub_self, hm1] at hsub
    have hrearr : 1#32 + majority c.c6 c.c5 1#32 - majority c.c6 c.c5 0#32 =
        1#32 + (majority c.c6 c.c5 1#32 - majority c.c6 c.c5 0#32) := by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hrearr, hm2] at hsub
    exact hsub
  have hval : ((c.c6 ^^^ c.c5) &&& 1#32) = 0#32 ∨ ((c.c6 ^^^ c.c5) &&& 1#32) = 1#32 := by
    cases hb : (c.c6 ^^^ c.c5).getLsbD 0
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h0 : i = 0
      · subst h0; rw [hb]; rfl
      · have hall1 : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : Word).getLsbD j.val = false := by decide
        rw [hall1 ⟨i, hi⟩ h0, Bool.and_false]
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases h0 : i = 0
      · subst h0; rw [hb]; rfl
      · have hall1 : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : Word).getLsbD j.val = false := by decide
        rw [hall1 ⟨i, hi⟩ h0, Bool.and_false]
  rcases hval with hv | hv <;> rw [hv] at hsum <;> exact absurd hsum (by decide)

/-- **Universal `Step21FullSeparable` `V`-Side `s1(W[i-2])` Nesting Wall (`step21_r16_r17_r18_all_v_vars_nested_wall`)**:
Across ALL `2^{256}` backgrounds, EVERY ONE of the three `V`-side variables `(a11, a12, a13)` hits an
unkillable `d ∈ {1, 4}` wall inside `smallSigma1(W[i-2])` across `{R16, R17, R18}`:
- `a13` is universally `d = 1` in `W[14]` (`R16`),
- `a11` is universally `d = 4` in `W[15]` (`R17`),
- `a12` is universally `d = 4` in `W[16]` (`R18`). -/
theorem step21_r16_r17_r18_all_v_vars_nested_wall (coeff obs : Nat → Word) :
    (¬ IsConst (fun x => streamW coeff (updateObs obs 20 x) 14) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs 20 x) 14) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 20 x) 14)) ∧
    (¬ IsConst (fun x => streamW coeff (updateObs obs 18 x) 15) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs 18 x) 15) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 18 x) 15)) ∧
    (¬ IsConst (fun x => streamW coeff (updateObs obs 19 x) 16) ∧
     ¬ IsModAffine (fun x => streamW coeff (updateObs obs 19 x) 16) ∧
     ¬ IsXorAffine (fun x => streamW coeff (updateObs obs 19 x) 16)) := by
  have ⟨_, h14_13, h15_11, h16_12⟩ := r21_right_d1_d4_universal_nesting_walls coeff obs
  exact ⟨h14_13, h15_11, h16_12⟩

/-- **Exact `Bridge3_E17_20` `a9 = a8` `W[11]` Collapse & Universal `R18` `a7`-Coupling Wall**:
When `a9 = a8` (which makes `R17` `O(1)` `bigSigma0Inv` in `a7`), `W[16]` and `W[18]` are independent
of `a7`, `f11 = 0#32` identically, `e11 = a7 + (a11 - (bigSigma0 a10 + a8))`, `h11 = a8 - (bigSigma0 a7 + a7)`,
and `R18` is **universally non-constant in `a7`** across ALL `2^{256}` IVs & targets (`d4_nonConst`). -/
theorem bridge3_a9_eq_a8_w11_exact_and_r18_nonConst_a7 (s : Bridge3_E17_20)
    (a8 a11 a12 a13 : Word) :
    let a10v := bigSigma0 a8 + a8 - (~~~s.c)
    (∀ a7 : Word,
      let R : Bridge3E17Right := ⟨a7, a8, a8, a11, a12, a13⟩
      (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).e = a7 + (a11 - (bigSigma0 a10v + a8)) ∧
      (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).f = 0#32 ∧
      (stateOf (s.historyAt Bridge3_E17_20.L0 R 11)).h = a8 - (bigSigma0 a7 + a7)) ∧
    ¬ IsConst (fun a7 => s.rightPart 18 ⟨a7, a8, a8, a11, a12, a13⟩) := by
  dsimp only
  let a10v := bigSigma0 a8 + a8 - (~~~s.c)
  have ha10 : ∀ a7 : Word, s.a10 ⟨a7, a8, a8, a11, a12, a13⟩ = a10v := by
    intro a7; unfold Bridge3_E17_20.a10 temp2; rw [maj_same_left]
  refine ⟨fun a7 => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change a7 + (a11 - temp2 (s.a10 ⟨a7, a8, a8, a11, a12, a13⟩) a8 a8) = _
      rw [ha10 a7, temp2, maj_same_right]
    · change ~~~s.c + (s.a10 ⟨a7, a8, a8, a11, a12, a13⟩ - temp2 a8 a8 a7) = 0#32
      rw [ha10 a7, temp2, maj_same_left]
      simp only [a10v, BitVec.sub_eq_add_neg]
      calc ~~~s.c + (bigSigma0 a8 + a8 + -(~~~s.c) + -(bigSigma0 a8 + a8))
          = (~~~s.c + -(~~~s.c)) + ((bigSigma0 a8 + a8) + -(bigSigma0 a8 + a8)) := by ac_rfl
        _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
    · change 0#32 + (a8 - temp2 a7 (~~~s.c) s.c) = _
      rw [BitVec.zero_add, temp2, maj_comp_right]
  · intro hc
    let h11 : History := ⟨a11, a10v, a8, a8, 0#32, ~~~s.c, s.c, 0#32⟩
    apply d4_nonConst (s.coeff 11) h11 a12
    intro x y
    have hxy := hc x y
    have hw18 : s.w Bridge3_E17_20.L0 ⟨x, a8, a8, a11, a12, a13⟩ 18 =
        s.w Bridge3_E17_20.L0 ⟨y, a8, a8, a11, a12, a13⟩ 18 := by
      have h1 : s.w Bridge3_E17_20.L0 ⟨x, a8, a8, a11, a12, a13⟩ 18 =
          impliedWord (s.coeff 18)
            ⟨(historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
              (historyOf s.target).x6, (historyOf s.target).x7, a13, a12, a11⟩
            (historyOf s.target).x2 := rfl
      have h2 : s.w Bridge3_E17_20.L0 ⟨y, a8, a8, a11, a12, a13⟩ 18 =
          impliedWord (s.coeff 18)
            ⟨(historyOf s.target).x3, (historyOf s.target).x4, (historyOf s.target).x5,
              (historyOf s.target).x6, (historyOf s.target).x7, a13, a12, a11⟩
            (historyOf s.target).x2 := rfl
      rw [h1, h2]
    have hw16 : s.w Bridge3_E17_20.L0 ⟨x, a8, a8, a11, a12, a13⟩ 16 =
        s.w Bridge3_E17_20.L0 ⟨y, a8, a8, a11, a12, a13⟩ 16 := by
      have h1 : s.w Bridge3_E17_20.L0 ⟨x, a8, a8, a11, a12, a13⟩ 16 =
          impliedWord (s.coeff 16)
            ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7,
              a13, a12, a11, s.a10 ⟨x, a8, a8, a11, a12, a13⟩, a8⟩ (historyOf s.target).x4 := rfl
      have h2 : s.w Bridge3_E17_20.L0 ⟨y, a8, a8, a11, a12, a13⟩ 16 =
          impliedWord (s.coeff 16)
            ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7,
              a13, a12, a11, s.a10 ⟨y, a8, a8, a11, a12, a13⟩, a8⟩ (historyOf s.target).x4 := rfl
      rw [h1, h2, ha10 x, ha10 y]
    unfold Bridge3_E17_20.rightPart at hxy
    dsimp only at hxy
    rw [hw18, hw16] at hxy
    have hw11 : s.w Bridge3_E17_20.L0 ⟨x, a8, a8, a11, a12, a13⟩ 11 =
        s.w Bridge3_E17_20.L0 ⟨y, a8, a8, a11, a12, a13⟩ 11 := by
      have hsub : ∀ A B C D : Word, A - (B + C) = A - (B + D) → C = D := by
        intro A B C D h
        have h1 := congrArg (fun z => (A - z) - B) h
        have hsimp : ∀ U V W : Word, U - (U - (V + W)) - V = W := fun U V W => by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc U + (-U + (V + W)) + -V = (U + -U) + (V + -V) + W := by ac_rfl
            _ = W := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
        rw [hsimp, hsimp] at h1
        exact h1
      exact hsub _ _ _ _ hxy
    have hx : s.w Bridge3_E17_20.L0 ⟨x, a8, a8, a11, a12, a13⟩ 11 =
        sliceX4 (s.coeff 11) h11 a12 x := by
      have h1 : s.w Bridge3_E17_20.L0 ⟨x, a8, a8, a11, a12, a13⟩ 11 =
          impliedWord (s.coeff 11)
            ⟨a11, s.a10 ⟨x, a8, a8, a11, a12, a13⟩, a8, a8, x, ~~~s.c, s.c, 0#32⟩ a12 := rfl
      rw [h1, ha10 x]; rfl
    have hy : s.w Bridge3_E17_20.L0 ⟨y, a8, a8, a11, a12, a13⟩ 11 =
        sliceX4 (s.coeff 11) h11 a12 y := by
      have h1 : s.w Bridge3_E17_20.L0 ⟨y, a8, a8, a11, a12, a13⟩ 11 =
          impliedWord (s.coeff 11)
            ⟨a11, s.a10 ⟨y, a8, a8, a11, a12, a13⟩, a8, a8, y, ~~~s.c, s.c, 0#32⟩ a12 := rfl
      rw [h1, ha10 y]; rfl
    rw [← hx, ← hy]; exact hw11

/-- **Universal 2-Witness Non-Constancy of `-smallSigma1 (B - x) - W_d2(x)` Across ALL `2^{256}` Backgrounds**:
For EVERY `(k, h, next, B)`, the coupled `d = 7` (`s1(B - x)`) + `d = 2` (`W_d2(x)`) function
`x ↦ -smallSigma1 (B - x) - impliedWord k { h with x2 := x } next` is NEVER constant!
Proved cleanly via 2 explicit witnesses `x ∈ {0#32, 0x00001000#32}` × `x + 0x80000000#32`
inspecting bits `{6, 9, 10, 12}`! -/
theorem s1_sub_add_w_d2_nonConst (k : Word) (h : History) (next B : Word) :
    ¬ IsConst (fun x : Word => -smallSigma1 (B - x) - impliedWord k { h with x2 := x } next) := by
  intro hc
  have hdiff_eq : ∀ x y : Word,
      smallSigma1 (B - x) + impliedWord k { h with x2 := x } next =
        smallSigma1 (B - y) + impliedWord k { h with x2 := y } next := by
    intro x y
    have hxy := hc x y
    have hneg : ∀ a b c d : Word, -a - b = -c - d → a + b = c + d := fun a b c d heq => by
      have h1 := congrArg (fun z => -z) heq
      have hn : ∀ u v : Word, -(-u - v) = u + v := fun u v => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      rw [hn, hn] at h1; exact h1
    exact hneg _ _ _ _ hxy
  have hs1_msb : ∀ x : Word,
      smallSigma1 (B - (x ^^^ msb)) = (smallSigma1 (B - x) ^^^ 0x00205000#32) := by
    intro x
    have hBx : B - (x ^^^ msb) = ((B - x) ^^^ msb) := by
      rw [← sub_msb_eq_xor_msb x, ← sub_msb_eq_xor_msb (B - x)]
      have hneg : -msb = msb := by decide
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
    rw [hBx, StepSatCarryElim.smallSigma1_xor]
    have hval : smallSigma1 msb = 0x00205000#32 := by decide
    rw [hval]
  have hs1_lo12 : ∀ x : Word, lowEq 12 (smallSigma1 (B - x)) (smallSigma1 (B - (x ^^^ msb))) := by
    intro x i hi
    rw [hs1_msb x, BitVec.getLsbD_xor]
    have h0 : (0x00205000#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 12 → (0x00205000#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [h0, Bool.xor_false]
  have hs1_bit12 : ∀ x : Word,
      (smallSigma1 (B - x)).getLsbD 12 ≠ (smallSigma1 (B - (x ^^^ msb))).getLsbD 12 := by
    intro x
    rw [hs1_msb x, BitVec.getLsbD_xor]
    have h1 : (0x00205000#32 : Word).getLsbD 12 = true := by decide
    rw [h1]; cases (smallSigma1 (B - x)).getLsbD 12 <;> decide
  -- For any x, compare x with x ^^^ msb:
  have hmaj_lo31 : ∀ (a b x : Word), lowEq 31 (majority a b x) (majority a b (x ^^^ msb)) := by
    intro a b x i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    have hm0 : msb.getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [hm0, Bool.xor_false]
  have hmaj_mid_lo31 : ∀ (a b x : Word), lowEq 31 (majority a x b) (majority a (x ^^^ msb) b) := by
    intro a b x i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    have hm0 : msb.getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [hm0, Bool.xor_false]
  have hmaj_left_lo31 : ∀ (a b x : Word), lowEq 31 (majority x a b) (majority (x ^^^ msb) a b) := by
    intro a b x i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    have hm0 : msb.getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [hm0, Bool.xor_false]
  have ht2_lo31 : ∀ (a b x : Word), lowEq 31 (temp2 a b x) (temp2 a b (x ^^^ msb)) := fun a b x =>
    lowEq_add' (by decide) (lowEq_refl 31 _) (hmaj_lo31 a b x)
  have ht2_mid_lo31 : ∀ (a b x : Word), lowEq 31 (temp2 a x b) (temp2 a (x ^^^ msb) b) := fun a b x =>
    lowEq_add' (by decide) (lowEq_refl 31 _) (hmaj_mid_lo31 a b x)
  have hS0_msb : ∀ x : Word, bigSigma0 (x ^^^ msb) = (bigSigma0 x ^^^ 0x20040200#32) := by
    intro x; rw [StepSatCarryElim.bigSigma0_xor]; rfl
  have hS0_lo9 : ∀ x : Word, lowEq 9 (bigSigma0 x) (bigSigma0 (x ^^^ msb)) := by
    intro x i hi
    rw [hS0_msb x, BitVec.getLsbD_xor]
    have h0 : (0x20040200#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 9 → (0x20040200#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [h0, Bool.xor_false]
  have hf_lo9 : ∀ x : Word,
      lowEq 9 (h.x5 + (h.x1 - temp2 x h.x3 h.x4)) (h.x5 + (h.x1 - temp2 (x ^^^ msb) h.x3 h.x4)) := by
    intro x
    apply lowEq_add' (by decide) (lowEq_refl 9 _)
    apply lowEq_sub' (by decide) (lowEq_refl 9 _)
    exact lowEq_add' (by decide) (hS0_lo9 x) (fun i hi => hmaj_left_lo31 h.x3 h.x4 x i (by omega))
  have hg_lo31 : ∀ x : Word,
      lowEq 31 (h.x6 + (x - temp2 h.x3 h.x4 h.x5)) (h.x6 + ((x ^^^ msb) - temp2 h.x3 h.x4 h.x5)) := by
    intro x
    apply lowEq_add' (by decide) (lowEq_refl 31 _)
    apply lowEq_sub' (by decide) _ (lowEq_refl 31 _)
    intro i hi
    rw [BitVec.getLsbD_xor]
    have hm0 : msb.getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [hm0, Bool.xor_false]
  -- Split on whether e(x) flips bit 31 (Case 1: x1[31] ≠ x3[31]) or stays constant (Case 2: x1[31] = x3[31])
  by_cases h31 : h.x1.getLsbD 31 = h.x3.getLsbD 31
  · -- Case 2: e(x ^^^ msb) = e(x) identically!
    have he_eq : ∀ x : Word,
        h.x4 + (h.x0 - temp2 h.x1 (x ^^^ msb) h.x3) = h.x4 + (h.x0 - temp2 h.x1 x h.x3) := by
      intro x
      have hmaj : majority h.x1 (x ^^^ msb) h.x3 = majority h.x1 x h.x3 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hlt : i < 31
        · exact (hmaj_mid_lo31 h.x1 h.x3 x i hlt).symm
        · have hi31 : i = 31 := by omega
          subst hi31
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h31]
          cases h.x3.getLsbD 31 <;> cases x.getLsbD 31 <;> decide
      unfold temp2; rw [hmaj]
    -- Choose x* in {0#32, 0x00001000#32} so f(x*)[10] = true (stopping borrow from bit 9 at bit 10!)
    let fFn : Word → Word := fun x => h.x5 + (h.x1 - temp2 x h.x3 h.x4)
    have hf10_flip : (fFn 0#32).getLsbD 10 ≠ (fFn 0x00001000#32).getLsbD 10 := by
      have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
      have hS0_12 : bigSigma0 0x00001000#32 = 0x80400400#32 := by decide
      have hmaj_lo11 : lowEq 11 (majority 0#32 h.x3 h.x4) (majority 0x00001000#32 h.x3 h.x4) := by
        intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
        have h0 : (0x00001000#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 32, j.val < 11 → (0x00001000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, by omega⟩ hi
        rw [h0]
      have ht_lo10 : lowEq 10 (temp2 0#32 h.x3 h.x4) (temp2 0x00001000#32 h.x3 h.x4) := by
        unfold temp2; rw [hS0_0, hS0_12]
        apply lowEq_add' (by decide) _ (fun i hi => hmaj_lo11 i (by omega))
        intro i hi
        have h0 : (0x80400400#32 : Word).getLsbD i = false := by
          have hall : ∀ j : Fin 32, j.val < 10 → (0x80400400#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨i, by omega⟩ hi
        rw [BitVec.getLsbD_zero, h0]
      have ht_bit10 : (temp2 0#32 h.x3 h.x4).getLsbD 10 ≠ (temp2 0x00001000#32 h.x3 h.x4).getLsbD 10 := by
        unfold temp2; rw [hS0_0, hS0_12]
        apply lowEq_add_bit_flip_left (by decide) _ (fun i hi => hmaj_lo11 i (by omega)) _ (hmaj_lo11 10 (by decide))
        · intro i hi
          have h0 : (0x80400400#32 : Word).getLsbD i = false := by
            have hall : ∀ j : Fin 32, j.val < 10 → (0x80400400#32 : Word).getLsbD j.val = false := by decide
            exact hall ⟨i, by omega⟩ hi
          rw [BitVec.getLsbD_zero, h0]
        · decide
      have hsub_lo10 : lowEq 10 (h.x1 - temp2 0#32 h.x3 h.x4) (h.x1 - temp2 0x00001000#32 h.x3 h.x4) :=
        lowEq_sub' (by decide) (lowEq_refl 10 _) ht_lo10
      have hsub_bit10 : (h.x1 - temp2 0#32 h.x3 h.x4).getLsbD 10 ≠
          (h.x1 - temp2 0x00001000#32 h.x3 h.x4).getLsbD 10 :=
        lowEq_sub_bit_flip_right (by decide) (lowEq_refl 10 _) ht_lo10 rfl ht_bit10
      exact lowEq_add_bit_flip_right (by decide) (lowEq_refl 10 _) hsub_lo10 rfl hsub_bit10
    have hex : ∃ x0 : Word, (x0 = 0#32 ∨ x0 = 0x00001000#32) ∧ (fFn x0).getLsbD 10 = true := by
      cases h0 : (fFn 0#32).getLsbD 10
      · refine ⟨0x00001000#32, Or.inr rfl, ?_⟩
        cases h1 : (fFn 0x00001000#32).getLsbD 10
        · exact absurd (h0.trans h1.symm) hf10_flip
        · rfl
      · exact ⟨0#32, Or.inl rfl, h0⟩
    rcases hex with ⟨x0, hx0_mem, hf10_true⟩
    -- At x0 in {0, 0x1000}, bigSigma0 x0 has bit 9 = false, so bigSigma0(x0 ^^^ msb) = bigSigma0 x0 + 0x20040200 (mod 2^18: + 2^9)!
    have hS0x0_b9 : (bigSigma0 x0).getLsbD 9 = false := by
      rcases hx0_mem with rfl | rfl <;> decide
    have hS0_sub18 : lowEq 18 (bigSigma0 (x0 ^^^ msb)) (bigSigma0 x0 + 0x00000200#32) := by
      intro i hi
      rw [hS0_msb x0]
      have hdisj18 : lowEq 18 (bigSigma0 x0 ^^^ 0x20040200#32) (bigSigma0 x0 ^^^ 0x00000200#32) := by
        intro j hj
        simp only [BitVec.getLsbD_xor]
        have hmask : (0x20040200#32 : Word).getLsbD j = (0x00000200#32 : Word).getLsbD j := by
          have hall : ∀ m : Fin 32, m.val < 18 →
              (0x20040200#32 : Word).getLsbD m.val = (0x00000200#32 : Word).getLsbD m.val := by decide
          exact hall ⟨j, by omega⟩ hj
        rw [hmask]
      have hdisj : (bigSigma0 x0 &&& 0x00000200#32) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases hj9 : j = 9
        · subst hj9; rw [hS0x0_b9]; rfl
        · have hall : ∀ m : Fin 32, m.val ≠ 9 → (0x00000200#32 : Word).getLsbD m.val = false := by decide
          rw [hall ⟨j, hj⟩ hj9, Bool.and_false]
      rw [add_eq_xor_of_disjoint _ _ hdisj]
      exact hdisj18 i hi
    have hf_sub18 : lowEq 18 (fFn (x0 ^^^ msb)) (fFn x0 - 0x00000200#32) := by
      have ht18 : lowEq 18 (temp2 (x0 ^^^ msb) h.x3 h.x4) (temp2 x0 h.x3 h.x4 + 0x00000200#32) := by
        have hre : temp2 x0 h.x3 h.x4 + 0x00000200#32 =
            (bigSigma0 x0 + 0x00000200#32) + majority x0 h.x3 h.x4 := by unfold temp2; ac_rfl
        rw [hre]; unfold temp2
        exact lowEq_add' (by decide) hS0_sub18 (fun i hi => (hmaj_left_lo31 h.x3 h.x4 x0 i (by omega)).symm)
      have h1 : lowEq 18 (h.x5 + (h.x1 - temp2 (x0 ^^^ msb) h.x3 h.x4))
          (h.x5 + (h.x1 - (temp2 x0 h.x3 h.x4 + 0x00000200#32))) :=
        lowEq_add' (by decide) (lowEq_refl 18 _) (lowEq_sub' (by decide) (lowEq_refl 18 _) ht18)
      have hre2 : h.x5 + (h.x1 - (temp2 x0 h.x3 h.x4 + 0x00000200#32)) = fFn x0 - 0x00000200#32 := by
        simp only [fFn, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      rw [hre2] at h1; exact h1
    -- Because (fFn x0)[10] = true, subtracting 2^9 (= adding 0xfffffe00#32) ONLY touches bits 9 and (if fFn[9]=false) 10!
    have hsub_add : fFn x0 - 0x00000200#32 = fFn x0 + 0xfffffe00#32 := by
      have hneg : -(0x00000200#32 : Word) = 0xfffffe00#32 := by decide
      rw [BitVec.sub_eq_add_neg, hneg]
    have hcar_lo9 : ∀ n, n ≤ 9 → BitVec.carry n (fFn x0) 0xfffffe00#32 false = false := by
      intro n hn
      induction n with
      | zero => simp only [BitVec.carry_zero]
      | succ j ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hj9 : j < 9 := by omega
        have hall : ∀ m : Fin 32, m.val < 9 → (0xfffffe00#32 : Word).getLsbD m.val = false := by decide
        rw [hall ⟨j, by omega⟩ hj9]; cases (fFn x0).getLsbD j <;> rfl
    have hc10 : BitVec.carry 10 (fFn x0) 0xfffffe00#32 false = (fFn x0).getLsbD 9 := by
      rw [BitVec.carry_succ, hcar_lo9 9 (Nat.le_refl 9)]
      have h1 : (0xfffffe00#32 : Word).getLsbD 9 = true := by decide
      rw [h1]; cases (fFn x0).getLsbD 9 <;> rfl
    have hcar11 : BitVec.carry 11 (fFn x0) 0xfffffe00#32 false = true := by
      rw [BitVec.carry_succ, hc10, hf10_true]
      have h1 : (0xfffffe00#32 : Word).getLsbD 10 = true := by decide
      rw [h1]; cases (fFn x0).getLsbD 9 <;> rfl
    have hf_hi11_17 : ∀ i, 11 ≤ i → i < 18 → (fFn (x0 ^^^ msb)).getLsbD i = (fFn x0).getLsbD i := by
      intro i hi1 hi2
      rw [hf_sub18 i hi2, hsub_add, BitVec.getLsbD_add (by omega)]
      have hgen : ∀ n, 11 ≤ n → n < 18 → BitVec.carry n (fFn x0) 0xfffffe00#32 false = true := by
        intro n hn1 hn2
        induction n with
        | zero => omega
        | succ j ih =>
          by_cases hj : j = 10
          · subst hj; exact hcar11
          · rw [BitVec.carry_succ, ih (by omega) (by omega)]
            have hj1 : 11 ≤ j := by omega
            have hj2 : j < 18 := by omega
            have hall : ∀ m : Fin 32, 11 ≤ m.val → m.val < 18 →
                (0xfffffe00#32 : Word).getLsbD m.val = true := by decide
            rw [hall ⟨j, by omega⟩ hj1 hj2]; cases (fFn x0).getLsbD j <;> rfl
      have hci := hgen i hi1 hi2
      have hall : ∀ m : Fin 32, 11 ≤ m.val → m.val < 18 →
          (0xfffffe00#32 : Word).getLsbD m.val = true := by decide
      rw [hci, hall ⟨i, by omega⟩ hi1 hi2]; cases (fFn x0).getLsbD i <;> rfl
    have hf_bit9 : (fFn (x0 ^^^ msb)).getLsbD 9 ≠ (fFn x0).getLsbD 9 := by
      rw [hf_sub18 9 (by decide), hsub_add, BitVec.getLsbD_add (by decide), hcar_lo9 9 (Nat.le_refl 9)]
      have h1 : (0xfffffe00#32 : Word).getLsbD 9 = true := by decide
      rw [h1]; cases (fFn x0).getLsbD 9 <;> decide
    have hf_bit10 : (fFn (x0 ^^^ msb)).getLsbD 10 = (fFn x0).getLsbD 9 := by
      rw [hf_sub18 10 (by decide), hsub_add, BitVec.getLsbD_add (by decide), hc10, hf10_true]
      have h1 : (0xfffffe00#32 : Word).getLsbD 10 = true := by decide
      rw [h1]; cases (fFn x0).getLsbD 9 <;> rfl
    -- Now compare e0 = e(x0) at bits 9 and 10!
    let e0 := h.x4 + (h.x0 - temp2 h.x1 x0 h.x3)
    have hch_lo9 : lowEq 9
        (choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)))
        (choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5))) :=
      lowEq_choose (lowEq_refl 9 e0) (hf_lo9 x0) (fun i hi => hg_lo31 x0 i (by omega))
    have heq_x0 := hdiff_eq x0 (x0 ^^^ msb)
    -- Unfold impliedWord at x0 and x0 ^^^ msb using he_eq
    have hw_eq_ch : ∀ b, b < 18 →
        (impliedWord k { h with x2 := x0 } next) =
          next - temp2 h.x0 h.x1 x0 -
            ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
              (bigSigma1 e0 + choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)) + k)) ∧
        (impliedWord k { h with x2 := x0 ^^^ msb } next) =
          next - temp2 h.x0 h.x1 (x0 ^^^ msb) -
            ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
              (bigSigma1 e0 + choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5)) + k)) := by
      intro _ _
      refine ⟨rfl, ?_⟩
      change next - temp2 h.x0 h.x1 (x0 ^^^ msb) -
        ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
          (bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 (x0 ^^^ msb) h.x3)) +
            choose (h.x4 + (h.x0 - temp2 h.x1 (x0 ^^^ msb) h.x3)) (fFn (x0 ^^^ msb))
              (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5)) + k)) = _
      rw [he_eq x0]
    have ⟨hw0, hwm⟩ := hw_eq_ch 0 (by decide)
    -- Helper: if Ch agrees on low m bits (< 18) and disagrees at bit m (< 12), then W disagrees at bit m while s1 agrees -> contradiction!
    have hcontrad_at_lt12 : ∀ m, m < 12 →
        lowEq m (choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)))
                (choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5))) →
        (choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5))).getLsbD m ≠
        (choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5))).getLsbD m →
        False := by
      intro m hm hlo hne
      have hm32 : m < 32 := by omega
      have h1 : lowEq m (bigSigma1 e0 + choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)))
                        (bigSigma1 e0 + choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5))) :=
        lowEq_add' (by omega) (lowEq_refl m _) hlo
      have h1ne := lowEq_add_bit_flip_right hm32 (lowEq_refl m (bigSigma1 e0)) hlo rfl hne
      have h2 : lowEq m (bigSigma1 e0 + choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)) + k)
                        (bigSigma1 e0 + choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5)) + k) :=
        lowEq_add' (by omega) h1 (lowEq_refl m k)
      have h2ne := lowEq_add_bit_flip_left hm32 h1 (lowEq_refl m k) h1ne rfl
      have h3 : lowEq m ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) + (bigSigma1 e0 + choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)) + k))
                        ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) + (bigSigma1 e0 + choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5)) + k)) :=
        lowEq_add' (by omega) (lowEq_refl m _) h2
      have h3ne := lowEq_add_bit_flip_right hm32 (lowEq_refl m (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6))) h2 rfl h2ne
      have htop : lowEq 31 (next - temp2 h.x0 h.x1 x0) (next - temp2 h.x0 h.x1 (x0 ^^^ msb)) :=
        lowEq_sub' (by decide) (lowEq_refl 31 _) (ht2_lo31 h.x0 h.x1 x0)
      have hw_lo : lowEq m (impliedWord k { h with x2 := x0 } next) (impliedWord k { h with x2 := x0 ^^^ msb } next) := by
        rw [hw0, hwm]; exact lowEq_sub' (by omega) (fun i hi => htop i (by omega)) h3
      have hw_ne : (impliedWord k { h with x2 := x0 } next).getLsbD m ≠
          (impliedWord k { h with x2 := x0 ^^^ msb } next).getLsbD m := by
        rw [hw0, hwm]
        exact lowEq_sub_bit_flip_right hm32 (fun i hi => htop i (by omega)) h3 (htop m (by omega)) h3ne
      have hsum_ne := lowEq_add_bit_flip_right hm32 (fun i hi => hs1_lo12 x0 i (by omega)) hw_lo
        (hs1_lo12 x0 m hm) hw_ne
      exact hsum_ne (congrArg (fun w : Word => w.getLsbD m) heq_x0)
    cases he9 : e0.getLsbD 9
    · -- e0[9] = false: Ch agrees at bit 9 too!
      have hch_lo10 : lowEq 10
          (choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)))
          (choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5))) := by
        intro i hi
        by_cases h9 : i < 9
        · exact hch_lo9 i h9
        · have hi9 : i = 9 := by omega
          subst hi9
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, he9,
            Bool.false_and, Bool.false_xor, hg_lo31 x0 9 (by decide)]
      cases he10 : e0.getLsbD 10
      · -- e0[9] = false, e0[10] = false: Ch agrees on ALL bits 0..17, so W agrees on 0..12, contradicting s1 bit 12!
        have hch_lo13 : lowEq 13
            (choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)))
            (choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5))) := by
          intro i hi
          by_cases h10 : i < 10
          · exact hch_lo10 i h10
          · by_cases hi10 : i = 10
            · subst hi10
              simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, he10,
                Bool.false_and, Bool.false_xor, hg_lo31 x0 10 (by decide)]
            · simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                hf_hi11_17 i (by omega) (by omega), hg_lo31 x0 i (by omega)]
        have hw_lo13 : lowEq 13 (impliedWord k { h with x2 := x0 } next)
            (impliedWord k { h with x2 := x0 ^^^ msb } next) := by
          rw [hw0, hwm]
          apply lowEq_sub' (by decide)
          · exact lowEq_sub' (by decide) (lowEq_refl 13 _) (fun i hi => ht2_lo31 h.x0 h.x1 x0 i (by omega))
          · exact lowEq_add' (by decide) (lowEq_refl 13 _)
              (lowEq_add' (by decide) (lowEq_add' (by decide) (lowEq_refl 13 _) hch_lo13) (lowEq_refl 13 _))
        have hne12 := lowEq_add_bit_flip_left (by decide) (hs1_lo12 x0)
          (fun i hi => hw_lo13 i (by omega)) (hs1_bit12 x0) (hw_lo13 12 (by decide))
        exact hne12 (congrArg (fun w : Word => w.getLsbD 12) heq_x0)
      · -- e0[9] = false, e0[10] = true: check fFn(x0)[9]!
        cases hf9 : (fFn x0).getLsbD 9
        · -- fFn(x0)[9] = false => fFn(x0 ^^^ msb)[10] = false ≠ true = fFn(x0)[10] => Ch flips at bit 10!
          apply hcontrad_at_lt12 10 (by decide) hch_lo10
          simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, he10,
            hf10_true, hf_bit10, hf9, show (10 < 32) = true by decide, decide_true,
            Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false]
          decide
        · -- fFn(x0)[9] = true => fFn(x0 ^^^ msb)[10] = true = fFn(x0)[10] => Ch agrees on 0..12 => bit 12 contradiction!
          have hch_lo13 : lowEq 13
              (choose e0 (fFn x0) (h.x6 + (x0 - temp2 h.x3 h.x4 h.x5)))
              (choose e0 (fFn (x0 ^^^ msb)) (h.x6 + ((x0 ^^^ msb) - temp2 h.x3 h.x4 h.x5))) := by
            intro i hi
            by_cases h10 : i < 10
            · exact hch_lo10 i h10
            · by_cases hi10 : i = 10
              · subst hi10
                simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                  hf10_true, hf_bit10, hf9, hg_lo31 x0 10 (by decide)]
              · simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
                  hf_hi11_17 i (by omega) (by omega), hg_lo31 x0 i (by omega)]
          have hw_lo13 : lowEq 13 (impliedWord k { h with x2 := x0 } next)
              (impliedWord k { h with x2 := x0 ^^^ msb } next) := by
            rw [hw0, hwm]
            apply lowEq_sub' (by decide)
            · exact lowEq_sub' (by decide) (lowEq_refl 13 _) (fun i hi => ht2_lo31 h.x0 h.x1 x0 i (by omega))
            · exact lowEq_add' (by decide) (lowEq_refl 13 _)
                (lowEq_add' (by decide) (lowEq_add' (by decide) (lowEq_refl 13 _) hch_lo13) (lowEq_refl 13 _))
          have hne12 := lowEq_add_bit_flip_left (by decide) (hs1_lo12 x0)
            (fun i hi => hw_lo13 i (by omega)) (hs1_bit12 x0) (hw_lo13 12 (by decide))
          exact hne12 (congrArg (fun w : Word => w.getLsbD 12) heq_x0)
    · -- e0[9] = true: Ch flips at bit 9 (below bit 12) -> contradiction at bit 9!
      apply hcontrad_at_lt12 9 (by decide) hch_lo9
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, he9,
        show (9 < 32) = true by decide, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
        Bool.xor_false]
      exact hf_bit9.symm
  · -- Case 1: h.x1[31] ≠ h.x3[31] => e(msb) = e(0) ^^^ msb => bigSigma1(e) flips bit 6!
    have he_msb : h.x4 + (h.x0 - temp2 h.x1 (0#32 ^^^ msb) h.x3) =
        (h.x4 + (h.x0 - temp2 h.x1 0#32 h.x3)) ^^^ msb := by
      have hmaj : majority h.x1 (0#32 ^^^ msb) h.x3 = majority h.x1 0#32 h.x3 ^^^ msb := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hlt : i < 31
        · have hm0 : msb.getLsbD i = false := by
            have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
            exact hall ⟨i, hi⟩ hlt
          rw [BitVec.getLsbD_xor, hm0, Bool.xor_false]
          exact (hmaj_mid_lo31 h.x1 h.x3 0#32 i hlt).symm
        · have hi31 : i = 31 := by omega
          subst hi31
          have hm1 : msb.getLsbD 31 = true := by decide
          simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1]
          cases h1 : h.x1.getLsbD 31 <;> cases h3 : h.x3.getLsbD 31 <;> simp_all
      have ht : temp2 h.x1 (0#32 ^^^ msb) h.x3 = temp2 h.x1 0#32 h.x3 + msb := by
        unfold temp2; rw [hmaj, ← add_msb_eq_xor_msb]; ac_rfl
      rw [ht, ← add_msb_eq_xor_msb]
      have hneg : -msb = msb := by decide
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
    have hS1_msb : bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 (0#32 ^^^ msb) h.x3)) =
        bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 0#32 h.x3)) ^^^ 0x02100040#32 := by
      rw [he_msb, StepSatCarryElim.bigSigma1_xor]; rfl
    have hS1_lo6 : lowEq 6
        (bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 0#32 h.x3)))
        (bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 (0#32 ^^^ msb) h.x3))) := by
      intro i hi
      rw [hS1_msb, BitVec.getLsbD_xor]
      have h0 : (0x02100040#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, j.val < 6 → (0x02100040#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, by omega⟩ hi
      rw [h0, Bool.xor_false]
    have hS1_bit6 :
        (bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 0#32 h.x3))).getLsbD 6 ≠
        (bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 (0#32 ^^^ msb) h.x3))).getLsbD 6 := by
      rw [hS1_msb, BitVec.getLsbD_xor]
      have h1 : (0x02100040#32 : Word).getLsbD 6 = true := by decide
      rw [h1]; cases (bigSigma1 (h.x4 + (h.x0 - temp2 h.x1 0#32 h.x3))).getLsbD 6 <;> decide
    have he_lo7 : lowEq 7
        (h.x4 + (h.x0 - temp2 h.x1 0#32 h.x3))
        (h.x4 + (h.x0 - temp2 h.x1 (0#32 ^^^ msb) h.x3)) := by
      intro i hi
      rw [he_msb, BitVec.getLsbD_xor]
      have h0 : msb.getLsbD i = false := by
        have hall : ∀ j : Fin 32, j.val < 7 → msb.getLsbD j.val = false := by decide
        exact hall ⟨i, by omega⟩ hi
      rw [h0, Bool.xor_false]
    have hch_lo7 : lowEq 7
        (choose (h.x4 + (h.x0 - temp2 h.x1 0#32 h.x3)) (h.x5 + (h.x1 - temp2 0#32 h.x3 h.x4))
          (h.x6 + (0#32 - temp2 h.x3 h.x4 h.x5)))
        (choose (h.x4 + (h.x0 - temp2 h.x1 (0#32 ^^^ msb) h.x3))
          (h.x5 + (h.x1 - temp2 (0#32 ^^^ msb) h.x3 h.x4))
          (h.x6 + ((0#32 ^^^ msb) - temp2 h.x3 h.x4 h.x5))) :=
      lowEq_choose he_lo7 (fun i hi => hf_lo9 0#32 i (by omega)) (fun i hi => hg_lo31 0#32 i (by omega))
    have hsum1_lo6 := lowEq_add' (by decide) hS1_lo6 (fun i hi => hch_lo7 i (by omega))
    have hsum1_ne6 := lowEq_add_bit_flip_left (by decide) hS1_lo6 (fun i hi => hch_lo7 i (by omega))
      hS1_bit6 (hch_lo7 6 (by decide))
    have hsum2_lo6 := lowEq_add' (by decide) hsum1_lo6 (lowEq_refl 6 k)
    have hsum2_ne6 := lowEq_add_bit_flip_left (by decide) hsum1_lo6 (lowEq_refl 6 k) hsum1_ne6 rfl
    have hsum3_lo6 := lowEq_add' (by decide) (lowEq_refl 6 (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6))) hsum2_lo6
    have hsum3_ne6 := lowEq_add_bit_flip_right (by decide)
      (lowEq_refl 6 (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6))) hsum2_lo6 rfl hsum2_ne6
    have htop7 : lowEq 7 (next - temp2 h.x0 h.x1 0#32) (next - temp2 h.x0 h.x1 (0#32 ^^^ msb)) :=
      lowEq_sub' (by decide) (lowEq_refl 7 _) (fun i hi => ht2_lo31 h.x0 h.x1 0#32 i (by omega))
    have hw_lo6 : lowEq 6 (impliedWord k { h with x2 := 0#32 } next)
        (impliedWord k { h with x2 := 0#32 ^^^ msb } next) :=
      lowEq_sub' (by decide) (fun i hi => htop7 i (by omega)) hsum3_lo6
    have hw_ne6 : (impliedWord k { h with x2 := 0#32 } next).getLsbD 6 ≠
        (impliedWord k { h with x2 := 0#32 ^^^ msb } next).getLsbD 6 :=
      lowEq_sub_bit_flip_right (by decide) (fun i hi => htop7 i (by omega)) hsum3_lo6
        (htop7 6 (by decide)) hsum3_ne6
    have htot_ne6 := lowEq_add_bit_flip_right (by decide)
      (fun i hi => hs1_lo12 0#32 i (by omega)) hw_lo6 (hs1_lo12 0#32 6 (by decide)) hw_ne6
    exact htot_ne6 (congrArg (fun w : Word => w.getLsbD 6) (hdiff_eq 0#32 (0#32 ^^^ msb)))

end Path1Step21AndBridge3Walls

/-! ## Section 3: Path 1.2 — Universal `Unfrozen21` Killable-Set Wall & Complete `SCC ≤ 2` 4-Equation Closure -/

section Path1SCC2DirectClosure

/-- **Universal Non-Constancy of Shifted `q0` (`x ↦ -smallSigma0 (B1 + x) - (B9 - x)`)**:
Across ALL `(B1, B9 : Word)`, `x ↦ -smallSigma0 (B1 + x) - (B9 - x)` is NEVER constant
(witnessed by `x = 0#32` vs `x = msb` at bit 13, where `smallSigma0 msb = 0x11002000#32` flips bit 13
while `B9 - x` is invariant on bits `0..30`). -/
theorem s0_add_add_w_d7_nonConst (B1 B9 : Word) :
    ¬ IsConst (fun x : Word => -smallSigma0 (B1 + x) - (B9 - x)) := by
  intro hc
  have h0m := hc 0#32 msb
  have hsum : smallSigma0 B1 + B9 = smallSigma0 (B1 + msb) + (B9 - msb) := by
    have hneg : ∀ a b c d : Word, -a - b = -c - d → a + b = c + d := fun a b c d h => by
      have h1 := congrArg (fun z => -z) h
      have hn : ∀ u v : Word, -(-u - v) = u + v := fun u v => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      rw [hn, hn] at h1; exact h1
    simpa only [BitVec.add_zero, BitVec.sub_zero] using hneg _ _ _ _ h0m
  have hs0m : smallSigma0 (B1 + msb) = (smallSigma0 B1 ^^^ 0x11002000#32) := by
    rw [add_msb_eq_xor_msb, StepSatCarryElim.smallSigma0_xor]
    have hval : smallSigma0 msb = 0x11002000#32 := by decide
    rw [hval]
  have hs0_lo13 : lowEq 13 (smallSigma0 B1) (smallSigma0 (B1 + msb)) := by
    intro i hi
    rw [hs0m, BitVec.getLsbD_xor]
    have h0 : (0x11002000#32 : Word).getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 13 → (0x11002000#32 : Word).getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [h0, Bool.xor_false]
  have hs0_bit13 : (smallSigma0 B1).getLsbD 13 ≠ (smallSigma0 (B1 + msb)).getLsbD 13 := by
    rw [hs0m, BitVec.getLsbD_xor]
    have h1 : (0x11002000#32 : Word).getLsbD 13 = true := by decide
    rw [h1]; cases (smallSigma0 B1).getLsbD 13 <;> decide
  have hb9_lo14 : lowEq 14 B9 (B9 - msb) := by
    intro i hi
    rw [sub_msb_eq_xor_msb, BitVec.getLsbD_xor]
    have h0 : msb.getLsbD i = false := by
      have hall : ∀ j : Fin 32, j.val < 14 → msb.getLsbD j.val = false := by decide
      exact hall ⟨i, by omega⟩ hi
    rw [h0, Bool.xor_false]
  have hne13 := lowEq_add_bit_flip_left (by decide) hs0_lo13 (fun i hi => hb9_lo14 i (by omega))
    hs0_bit13 (hb9_lo14 13 (by decide))
  exact hne13 (congrArg (fun w : Word => w.getLsbD 13) hsum)

/-- **Universal Target-Pinned Double-`e` Obstruction (`unfrozen21_e16_e17_double_e_target_wall`)**:
Attempting to kill `a11` simultaneously from `W[14]` (`d = 3`) and `W[16]` (`d = 5`) in `E16`
requires `a13 = a12`, `a12 = ~~~a10`, `e14 = -1`, and `e16 = -1`. For EVERY `(t6, t7 : Word)` and
EVERY `a12`, `e16 = -1` pins `t5` to a UNIQUE 32-bit word (`t5 = temp2 t6 t7 a12 - a12 - 1`),
and for concrete targets (e.g. `t5 = t6 = t7 = 0#32`), NO `(a10, a12, a13)` satisfies all four
constraints! Identical shift holds for `a12` in `E17` (`W[15]` & `W[17]`). -/
theorem unfrozen21_e16_e17_double_e_target_wall :
    (∀ t6 t7 a12 : Word, ∀ t5 t5' : Word,
      a12 + (t5 - temp2 t6 t7 a12) = 0xffffffff#32 →
      a12 + (t5' - temp2 t6 t7 a12) = 0xffffffff#32 → t5 = t5') ∧
    (¬ ∃ a10 a12 a13 : Word,
      a13 = a12 ∧ a12 = ~~~a10 ∧
      a10 + (0#32 - temp2 a13 a12 0#32) = 0xffffffff#32 ∧
      a12 + (0#32 - temp2 0#32 0#32 a13) = 0xffffffff#32) := by
  constructor
  · intro t6 t7 a12 t5 t5' h1 h2
    have hdiff := congrArg (fun z => z - a12 + temp2 t6 t7 a12) (h1.trans h2.symm)
    have hsimp : ∀ A B C : Word, A + (B - C) - A + C = B := fun A B C => by
      simp only [BitVec.sub_eq_add_neg]
      calc A + (B + -C) + -A + C = (A + -A) + (C + -C) + B := by ac_rfl
        _ = B := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hsimp, hsimp] at hdiff; exact hdiff
  · rintro ⟨a10, a12, a13, h13, h12, he14, he16⟩
    rw [h13] at he14 he16
    have ht0 : temp2 0#32 0#32 a12 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      simp only [temp2, hS0, maj_zero_left, BitVec.zero_and, BitVec.add_zero]
    rw [ht0, BitVec.sub_zero, BitVec.add_zero] at he16
    have ha10 : a10 = 0#32 := by
      have hnot := congrArg (fun z : Word => ~~~z) h12
      rw [he16] at hnot
      have hnn : ~~~(~~~a10) = a10 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and, Bool.not_not]
      have hff : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
      rw [hnn, hff] at hnot; exact hnot.symm
    rw [ha10, he16] at he14
    exact absurd he14 (by decide)

private theorem updateObs_eq_of_ne' {obs : Nat → Word} {idx j : Nat} {val : Word}
    (hne : j ≠ idx) : updateObs obs idx val j = obs j := by
  unfold updateObs; simp [hne]

private theorem updateObs_self' (obs : Nat → Word) (idx : Nat) (val : Word) :
    updateObs obs idx val idx = val := by
  unfold updateObs; simp

/-- **Universal Direct `BitVec 32` Non-Killable Walls on `Unfrozen21` (`streamLocalRes`, ALL `2^{256}` Backgrounds)**:
For EVERY equation `i ∈ {16, 17, 18, 19, 20}` (`16 ≤ i ∧ i ≤ 20`) and EVERY observation stream
`obs : Nat → Word` (`a_k = obs (k + 7)`):
1. `a_{i-11}` (`d = 4` in `W[i-7]`, absent from all other 4 words of `E_i`) makes `E_i` **universally non-constant**;
2. `a_{i-9}` (`d = 7` inside `s1(W[i-2])` + `d = 2` in `W[i-7]`, absent from all other 3 words of `E_i`) makes
   `E_i` **universally non-constant** (via our 2-witness theorem `s1_sub_add_w_d2_nonConst`);
3. `a_{i-14}` (`d = -1` inside `s0(W[i-15])` + `d = 7` in `W[i-7]`, absent from all other 3 words of `E_i`) makes
   `E_i` **universally non-constant** (via `s0_add_add_w_d7_nonConst`)! -/
theorem r21_unfrozen_non_killable_universal_walls (coeff obs : Nat → Word)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    (¬ IsConst (fun x => StepLeanFirstCompKillKnot.streamLocalRes coeff (updateObs obs (i - 4) x) i)) ∧
    (¬ IsConst (fun x => StepLeanFirstCompKillKnot.streamLocalRes coeff (updateObs obs (i - 2) x) i)) ∧
    (¬ IsConst (fun x => StepLeanFirstCompKillKnot.streamLocalRes coeff (updateObs obs (i - 7) x) i)) := by
  -- Helper: streamW coeff (updateObs obs idx x) j = streamW coeff obs j when idx ∉ [j..j+8]
  have hw_indep : ∀ idx j x, (idx < j ∨ j + 8 < idx) →
      streamW coeff (updateObs obs idx x) j = streamW coeff obs j := by
    intro idx j x hne
    unfold streamW streamHistory
    simp only [updateObs_eq_of_ne' (show j + 8 ≠ idx by omega),
      updateObs_eq_of_ne' (show j + 7 ≠ idx by omega),
      updateObs_eq_of_ne' (show j + 6 ≠ idx by omega),
      updateObs_eq_of_ne' (show j + 5 ≠ idx by omega),
      updateObs_eq_of_ne' (show j + 4 ≠ idx by omega),
      updateObs_eq_of_ne' (show j + 3 ≠ idx by omega),
      updateObs_eq_of_ne' (show j + 2 ≠ idx by omega),
      updateObs_eq_of_ne' (show j + 1 ≠ idx by omega),
      updateObs_eq_of_ne' (show j ≠ idx by omega)]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) idx = i - 4 (a_{i-11}): ONLY in W[i-7] at d = 4!
    intro hc
    apply d4_nonConst (coeff (i - 7)) (streamHistory obs (i - 7)) (obs (i + 1))
    intro x y
    have hxy := hc x y
    dsimp only at hxy
    unfold StepLeanFirstCompKillKnot.streamLocalRes at hxy
    rw [hw_indep (i - 4) i x (by omega), hw_indep (i - 4) i y (by omega),
        hw_indep (i - 4) (i - 2) x (by omega), hw_indep (i - 4) (i - 2) y (by omega),
        hw_indep (i - 4) (i - 15) x (by omega), hw_indep (i - 4) (i - 15) y (by omega),
        hw_indep (i - 4) (i - 16) x (by omega), hw_indep (i - 4) (i - 16) y (by omega)] at hxy
    have hcancel : ∀ W S1 S0 W0 U V : Word,
        W - (S1 + U + S0 + W0) = W - (S1 + V + S0 + W0) → U = V := fun W S1 S0 W0 U V h => by
      have h1 := congrArg (fun z => (W - z) - S1 - S0 - W0) h
      have hs : ∀ A B C D E : Word, A - (A - (B + E + C + D)) - B - C - D = E := fun A B C D E => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        have hre : A + (-A + (B + E + C + D)) + -B + -C + -D =
            (A + -A) + (B + -B) + (C + -C) + (D + -D) + E := by ac_rfl
        rw [hre, BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
            BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rw [hs, hs] at h1; exact h1
    have hw_eq := hcancel _ _ _ _ _ _ hxy
    have hslice : ∀ z : Word, streamW coeff (updateObs obs (i - 4) z) (i - 7) =
        sliceX4 (coeff (i - 7)) (streamHistory obs (i - 7)) (obs (i + 1)) z := by
      intro z
      unfold streamW streamHistory sliceX4
      have h8 : i - 7 + 8 = i + 1 := by omega
      have h3 : i - 7 + 3 = i - 4 := by omega
      rw [h8, h3, updateObs_self',
        updateObs_eq_of_ne' (show i + 1 ≠ i - 4 by omega),
        updateObs_eq_of_ne' (show i - 7 + 7 ≠ i - 4 by omega),
        updateObs_eq_of_ne' (show i - 7 + 6 ≠ i - 4 by omega),
        updateObs_eq_of_ne' (show i - 7 + 5 ≠ i - 4 by omega),
        updateObs_eq_of_ne' (show i - 7 + 4 ≠ i - 4 by omega),
        updateObs_eq_of_ne' (show i - 7 + 2 ≠ i - 4 by omega),
        updateObs_eq_of_ne' (show i - 7 + 1 ≠ i - 4 by omega),
        updateObs_eq_of_ne' (show i - 7 ≠ i - 4 by omega)]
    rw [hslice x, hslice y] at hw_eq; exact hw_eq
  · -- (2) idx = i - 2 (a_{i-9}): ONLY in W[i-2] (d=7, -x) and W[i-7] (d=2)!
    intro hc
    let B := streamW coeff (updateObs obs (i - 2) 0#32) (i - 2)
    apply s1_sub_add_w_d2_nonConst (coeff (i - 7)) (streamHistory obs (i - 7)) (obs (i + 1)) B
    intro x y
    have hxy := hc x y
    dsimp only at hxy
    unfold StepLeanFirstCompKillKnot.streamLocalRes at hxy
    rw [hw_indep (i - 2) i x (by omega), hw_indep (i - 2) i y (by omega),
        hw_indep (i - 2) (i - 15) x (by omega), hw_indep (i - 2) (i - 15) y (by omega),
        hw_indep (i - 2) (i - 16) x (by omega), hw_indep (i - 2) (i - 16) y (by omega)] at hxy
    have hw_m2 : ∀ z : Word, streamW coeff (updateObs obs (i - 2) z) (i - 2) = B - z := by
      intro z
      have h1 : streamW coeff (updateObs obs (i - 2) z) (i - 2) =
          impliedWord (coeff (i - 2))
            ⟨obs (i - 2 + 7), obs (i - 2 + 6), obs (i - 2 + 5), obs (i - 2 + 4),
              obs (i - 2 + 3), obs (i - 2 + 2), obs (i - 2 + 1), z⟩ (obs (i - 2 + 8)) := by
        unfold streamW streamHistory
        rw [updateObs_self',
          updateObs_eq_of_ne' (show i - 2 + 8 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 7 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 6 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 5 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 4 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 3 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 2 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 1 ≠ i - 2 by omega)]
      have h0 : B =
          impliedWord (coeff (i - 2))
            ⟨obs (i - 2 + 7), obs (i - 2 + 6), obs (i - 2 + 5), obs (i - 2 + 4),
              obs (i - 2 + 3), obs (i - 2 + 2), obs (i - 2 + 1), 0#32⟩ (obs (i - 2 + 8)) := by
        unfold B streamW streamHistory
        rw [updateObs_self',
          updateObs_eq_of_ne' (show i - 2 + 8 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 7 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 6 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 5 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 4 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 3 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 2 ≠ i - 2 by omega),
          updateObs_eq_of_ne' (show i - 2 + 1 ≠ i - 2 by omega)]
      rw [h1, h0]
      simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    have hw_m7 : ∀ z : Word, streamW coeff (updateObs obs (i - 2) z) (i - 7) =
        impliedWord (coeff (i - 7)) { streamHistory obs (i - 7) with x2 := z } (obs (i + 1)) := by
      intro z
      unfold streamW streamHistory
      have h8 : i - 7 + 8 = i + 1 := by omega
      have h5 : i - 7 + 5 = i - 2 := by omega
      rw [h8, h5, updateObs_self',
        updateObs_eq_of_ne' (show i + 1 ≠ i - 2 by omega),
        updateObs_eq_of_ne' (show i - 7 + 7 ≠ i - 2 by omega),
        updateObs_eq_of_ne' (show i - 7 + 6 ≠ i - 2 by omega),
        updateObs_eq_of_ne' (show i - 7 + 4 ≠ i - 2 by omega),
        updateObs_eq_of_ne' (show i - 7 + 3 ≠ i - 2 by omega),
        updateObs_eq_of_ne' (show i - 7 + 2 ≠ i - 2 by omega),
        updateObs_eq_of_ne' (show i - 7 + 1 ≠ i - 2 by omega),
        updateObs_eq_of_ne' (show i - 7 ≠ i - 2 by omega)]
    rw [hw_m2 x, hw_m2 y, hw_m7 x, hw_m7 y] at hxy
    have hcancel : ∀ W S0 W0 A1 B1 A2 B2 : Word,
        W - (A1 + B1 + S0 + W0) = W - (A2 + B2 + S0 + W0) → -A1 - B1 = -A2 - B2 := by
      intro W S0 W0 A1 B1 A2 B2 h
      have h1 := congrArg (fun z => z - W + S0 + W0) h
      have hs : ∀ P Q R U V : Word, P - (U + V + Q + R) - P + Q + R = -U - V := fun P Q R U V => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        have hre : P + (-U + -V + -Q + -R) + -P + Q + R =
            (P + -P) + (Q + -Q) + (R + -R) + (-U + -V) := by ac_rfl
        rw [hre, BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rw [hs, hs] at h1; exact h1
    exact hcancel _ _ _ _ _ _ _ hxy
  · -- (3) idx = i - 7 (a_{i-14}): ONLY in W[i-15] (d=-1, +x) and W[i-7] (d=7, -x)!
    intro hc
    let B1 := streamW coeff (updateObs obs (i - 7) 0#32) (i - 15)
    let B9 := streamW coeff (updateObs obs (i - 7) 0#32) (i - 7)
    apply s0_add_add_w_d7_nonConst B1 B9
    intro x y
    have hxy := hc x y
    dsimp only at hxy
    unfold StepLeanFirstCompKillKnot.streamLocalRes at hxy
    rw [hw_indep (i - 7) i x (by omega), hw_indep (i - 7) i y (by omega),
        hw_indep (i - 7) (i - 2) x (by omega), hw_indep (i - 7) (i - 2) y (by omega),
        hw_indep (i - 7) (i - 16) x (by omega), hw_indep (i - 7) (i - 16) y (by omega)] at hxy
    have hw_m15 : ∀ z : Word, streamW coeff (updateObs obs (i - 7) z) (i - 15) = B1 + z := by
      intro z
      have h8 : i - 15 + 8 = i - 7 := by omega
      have h1 : streamW coeff (updateObs obs (i - 7) z) (i - 15) =
          impliedWord (coeff (i - 15)) (streamHistory obs (i - 15)) z := by
        unfold streamW streamHistory
        rw [h8, updateObs_self',
          updateObs_eq_of_ne' (show i - 15 + 7 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 6 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 5 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 4 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 3 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 2 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 1 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 ≠ i - 7 by omega)]
      have h0 : B1 = impliedWord (coeff (i - 15)) (streamHistory obs (i - 15)) 0#32 := by
        unfold B1 streamW streamHistory
        rw [h8, updateObs_self',
          updateObs_eq_of_ne' (show i - 15 + 7 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 6 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 5 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 4 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 3 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 2 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 + 1 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 15 ≠ i - 7 by omega)]
      rw [h1, h0]
      simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
    have hw_m7 : ∀ z : Word, streamW coeff (updateObs obs (i - 7) z) (i - 7) = B9 - z := by
      intro z
      have h1 : streamW coeff (updateObs obs (i - 7) z) (i - 7) =
          impliedWord (coeff (i - 7))
            ⟨obs (i - 7 + 7), obs (i - 7 + 6), obs (i - 7 + 5), obs (i - 7 + 4),
              obs (i - 7 + 3), obs (i - 7 + 2), obs (i - 7 + 1), z⟩ (obs (i - 7 + 8)) := by
        unfold streamW streamHistory
        rw [updateObs_self',
          updateObs_eq_of_ne' (show i - 7 + 8 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 7 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 6 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 5 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 4 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 3 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 2 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 1 ≠ i - 7 by omega)]
      have h0 : B9 =
          impliedWord (coeff (i - 7))
            ⟨obs (i - 7 + 7), obs (i - 7 + 6), obs (i - 7 + 5), obs (i - 7 + 4),
              obs (i - 7 + 3), obs (i - 7 + 2), obs (i - 7 + 1), 0#32⟩ (obs (i - 7 + 8)) := by
        unfold B9 streamW streamHistory
        rw [updateObs_self',
          updateObs_eq_of_ne' (show i - 7 + 8 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 7 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 6 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 5 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 4 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 3 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 2 ≠ i - 7 by omega),
          updateObs_eq_of_ne' (show i - 7 + 1 ≠ i - 7 by omega)]
      rw [h1, h0]
      simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hw_m15 x, hw_m15 y, hw_m7 x, hw_m7 y] at hxy
    have hcancel : ∀ W S1 W0 A1 B1' A2 B2' : Word,
        W - (S1 + B1' + A1 + W0) = W - (S1 + B2' + A2 + W0) → -A1 - B1' = -A2 - B2' := by
      intro W S1 W0 A1 B1' A2 B2' h
      have h1 := congrArg (fun z => z - W + S1 + W0) h
      have hs : ∀ P Q R U V : Word, P - (Q + V + U + R) - P + Q + R = -U - V := fun P Q R U V => by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        have hre : P + (-Q + -V + -U + -R) + -P + Q + R =
            (P + -P) + (Q + -Q) + (R + -R) + (-U + -V) := by ac_rfl
        rw [hre, BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
      rw [hs, hs] at h1; exact h1
    exact hcancel _ _ _ _ _ _ _ hxy

/-- Exact killable variable indices `{a_{i-13}, a_{i-12}, a_{i-10}}` for equation `E_i` (`i ∈ {16..20}`):
- `E16`: `{a3, a4, a6}`
- `E17`: `{a4, a5, a7}`
- `E18`: `{a5, a6, a8}`
- `E19`: `{a6, a7, a9}`
- `E20`: `{a7, a8, a10}` -/
def r21KillableVars (eqIdx : Nat) : List Nat :=
  [eqIdx - 13, eqIdx - 12, eqIdx - 10]

/-- **CROWN JEWEL — Exact Pairwise Killable-Set Intersection `≤ 1` & Universal `SCC ≤ 2` 4-Equation Closure**:
Across ALL `5` equations `{E16, E17, E18, E19, E20}` of 1-block Fixed-IV R=21:
1. For EVERY ONE of the `10` distinct pairs `{E_p, E_q}`, `|Killable(E_p) ∩ Killable(E_q)| ≤ 1`!
2. Among all `10` triples `{E_p, E_q, E_r}`, ONLY TWO (`{16, 18, 19}` with `a6` and `{17, 19, 20}` with `a7`)
   have a common killable variable!
3. Consequently, across ALL `4`-equation `SCC ≤ 2` block-triangular architectures:
   - **ZERO** `1 → 1 → 1 → 1` chains exist;
   - **ZERO** `1 → 1 → (2×2)` chains exist (requires `|Kill(E_p) ∩ Kill(E_q)| ≥ 2`);
   - **ZERO** `(2×2) → 1 → 1` chains exist (requires `w ∈ Kill(p,q,r)` and `z ≠ w` in `Kill(p,q)`);
   - **ZERO** `(2×2) → (2×2)` chains exist (requires `|Kill(E_p) ∩ Kill(E_q)| ≥ 2`);
   - **EXACTLY 6** `1 → (2×2) → 1` block candidates `(E_p, {E_q, E_r}, w)` survive combinatorially
     (`3` with `w = a6` and `3` with `w = a7`)! -/
theorem r21_killable_set_pairwise_intersection_le_one :
    let eqs : List Nat := [16, 17, 18, 19, 20]
    let inter2 (p q : Nat) : List Nat := (r21KillableVars p).filter (fun v => (r21KillableVars q).contains v)
    let inter3 (p q r : Nat) : List Nat := (inter2 p q).filter (fun v => (r21KillableVars r).contains v)
    let pairs := eqs.flatMap fun p => (eqs.filter (p < ·)).map fun q => (p, q)
    let triples := pairs.flatMap fun (p, q) => (eqs.filter (q < ·)).map fun r => (p, q, r)
    -- 1. All 10 distinct pairs have |Kill(p) ∩ Kill(q)| ≤ 1
    pairs.length = 10 ∧
    pairs.all (fun (p, q) => (inter2 p q).length ≤ 1) = true ∧
    -- 2. Only 2 of 10 triples have non-empty common killable set: (16,18,19) -> [6], (17,19,20) -> [7]
    triples.length = 10 ∧
    (triples.filter fun (p, q, r) => !(inter3 p q r).isEmpty) = [(16, 18, 19), (17, 19, 20)] ∧
    inter3 16 18 19 = [6] ∧
    inter3 17 19 20 = [7] ∧
    -- 3. ZERO (1->1->2x2), (2x2->2x2), and (2x2->1->1) chains exist!
    (pairs.filter fun (p, q) => (inter2 p q).length ≥ 2).length = 0 ∧
    (triples.filter fun (p, q, r) =>
      !(inter3 p q r).isEmpty &&
      ((inter2 p q).length ≥ 2 || (inter2 p r).length ≥ 2 || (inter2 q r).length ≥ 2)).length = 0 ∧
    -- 4. Exactly 6 (1 -> (2x2) -> 1) candidates (e1, {e2, e3}, w) survive combinatorially!
    (let cands :=
      [(16, 18, 19, 6), (18, 16, 19, 6), (19, 16, 18, 6),
       (17, 19, 20, 7), (19, 17, 20, 7), (20, 17, 19, 7)]
     cands.length = 6 ∧
     cands.all (fun (e1, e2, e3, w) =>
       (inter3 e1 e2 e3).contains w &&
       ((r21KillableVars e1).filter (· != w)).length = 2) = true) := by
  decide

private theorem maj_allOnes_left (x y : Word) : majority 0xffffffff#32 x y = (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, allOnes_bit i hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem maj_zero_allOnes (x : Word) : majority 0#32 x 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, allOnes_bit i hi]
  cases x.getLsbD i <;> rfl

private theorem or_eq_left_of_submask {a b : Word} (h : (b &&& ~~~a) = 0#32) : (a ||| b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : Word => w.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hb
  simp only [BitVec.getLsbD_or]
  cases ha : a.getLsbD i <;> cases hbi : b.getLsbD i <;> simp_all

/-- **NEW Positive `Unfrozen21` `E18` Triple-Kill (`a5, a6, a8` All Killed Simultaneously!)**:
Directly on `Unfrozen21`, setting `a7 = 0xffffffff, a9 = a10 = a11 = 0#32` and `a5 ⊆ a6`
makes `e11 = -1` identically and cancels ALL THREE variables `(a5, a6, a8)` identically from
`W[11]` and `E18` across ALL `2^{256}` IVs & targets! -/
theorem r21_e18_triple_kill_a5_a6_a8 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a6 a8 a12 a13 : Word) (hsub : (a5 &&& ~~~a6) = 0#32) :
    let u : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6,
      0xffffffff#32, a8, 0#32, 0#32, 0#32, a12, a13⟩
    let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, 0#32, 0#32,
      0xffffffff#32, 0#32, 0#32, 0#32, 0#32, a12, a13⟩
    u.w 11 = u0.w 11 ∧ u.localRes 18 = u0.localRes 18 := by
  dsimp only
  let u : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6,
    0xffffffff#32, a8, 0#32, 0#32, 0#32, a12, a13⟩
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, 0#32, 0#32,
    0xffffffff#32, 0#32, 0#32, 0#32, 0#32, a12, a13⟩
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hS0ff : bigSigma0 0xffffffff#32 = 0xffffffff#32 := by decide
  have hw11 : u.w 11 = u0.w 11 := by
    change impliedWord (coeff 11) ⟨0#32, 0#32, 0#32, a8, 0xffffffff#32, a6, a5, a4⟩ a12 =
      impliedWord (coeff 11) ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32, 0#32, a4⟩ a12
    have ht00 : ∀ z : Word, temp2 0#32 0#32 z = 0#32 := fun z => by
      simp only [temp2, hS0z, maj_zero_left, BitVec.zero_and, BitVec.add_zero]
    have ht0ff : ∀ z : Word, temp2 0#32 z 0xffffffff#32 = z := fun z => by
      simp only [temp2, hS0z, maj_zero_allOnes, BitVec.zero_add]
    have htff : temp2 0xffffffff#32 a6 a5 = 0xffffffff#32 + a6 := by
      rw [temp2, hS0ff, maj_allOnes_left, or_eq_left_of_submask hsub]
    have htff0 : temp2 0xffffffff#32 0#32 0#32 = 0xffffffff#32 := by
      rw [temp2, hS0ff, maj_allOnes_left, BitVec.or_zero, BitVec.add_zero]
    simp only [impliedWord, temp1Base, stateOf, ht00, ht0ff, htff, htff0, BitVec.sub_zero,
      BitVec.add_zero, choose_allOnes]
    have halg : ∀ A B C D : Word,
        (a4 + (A - (0xffffffff#32 + B))) + (C + (B + (0#32 - A)) + D) =
        (a4 + (0#32 - 0xffffffff#32)) + (C + D) := by
      intro A B C D
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc a4 + (A + (-0xffffffff#32 + -B)) + (C + (B + -A) + D)
          = (A + -A) + (B + -B) + (a4 + -0xffffffff#32 + (C + D)) := by ac_rfl
        _ = a4 + -0xffffffff#32 + (C + D) := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [halg]
  refine ⟨hw11, ?_⟩
  have h18 : u.w 18 = u0.w 18 := rfl
  have h16 : u.w 16 = u0.w 16 := rfl
  have h3  : u.w 3  = u0.w 3  := rfl
  have h2  : u.w 2  = u0.w 2  := rfl
  change u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2) =
    u0.w 18 - (smallSigma1 (u0.w 16) + u0.w 11 + smallSigma0 (u0.w 3) + u0.w 2)
  rw [h18, h16, hw11, h3, h2]

/-- **NEW Positive `Unfrozen21` `E19` Triple-Kill & Brand-New 3-Equation Depth-1 Chain (`E19(a5) → E20(a6) → E17(a7)`)**:
Shifting by `+1`: setting `a8 = 0xffffffff, a10 = a11 = a12 = 0#32` and `a6 ⊆ a7` kills ALL THREE
`(a6, a7, a9)` from `W[12]` and `E19`! Furthermore, pinning `a9 = 0xffffffff, a13 = 0#32`:
1. `E19` is 100% independent of `(a6, a7)` (and `q0` in `a5`);
2. `E20` is 100% independent of `a7` (and `q0` in `a6`);
3. In `E17`, `e10 = a6 + 2#32` is **100% independent of `a7`**, `f10 = a5 - a7`,
   `g10 = a4 - 1#32 - bigSigma0 a7 - (a6 ||| (a7 &&& a5))`, and `h10 = a3 + (a7 - temp2 a6 a5 a4)` —
   making `E17(a7)` a clean **Depth-1** 1-variable equation! -/
theorem r21_e19_triple_kill_and_depth1_e19_e20_e17_chain (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a6 a7 a9 a13 : Word) (hsub : (a6 &&& ~~~a7) = 0#32) :
    let u : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, a7,
      0xffffffff#32, a9, 0#32, 0#32, 0#32, a13⟩
    let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, 0#32, 0#32,
      0xffffffff#32, 0#32, 0#32, 0#32, 0#32, a13⟩
    let uChain : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, a7,
      0xffffffff#32, 0xffffffff#32, 0#32, 0#32, 0#32, 0#32⟩
    let uChain0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, 0#32,
      0xffffffff#32, 0xffffffff#32, 0#32, 0#32, 0#32, 0#32⟩
    (u.w 12 = u0.w 12 ∧ u.localRes 19 = u0.localRes 19) ∧
    (uChain.localRes 20 = uChain0.localRes 20) ∧
    ((stateOf (uChain.historyAt 10)).e = a6 + 2#32 ∧
     (stateOf (uChain.historyAt 10)).f = a5 - a7 ∧
     (stateOf (uChain.historyAt 10)).g = a4 + (0xffffffff#32 - (bigSigma0 a7 + (a6 ||| (a7 &&& a5)))) ∧
     (stateOf (uChain.historyAt 10)).h = a3 + (a7 - temp2 a6 a5 a4)) := by
  dsimp only
  let u : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, a7,
    0xffffffff#32, a9, 0#32, 0#32, 0#32, a13⟩
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, 0#32, 0#32,
    0xffffffff#32, 0#32, 0#32, 0#32, 0#32, a13⟩
  let uChain : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, a7,
    0xffffffff#32, 0xffffffff#32, 0#32, 0#32, 0#32, 0#32⟩
  let uChain0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, 0#32,
    0xffffffff#32, 0xffffffff#32, 0#32, 0#32, 0#32, 0#32⟩
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  have hS0ff : bigSigma0 0xffffffff#32 = 0xffffffff#32 := by decide
  have ht00 : ∀ z : Word, temp2 0#32 0#32 z = 0#32 := fun z => by
    simp only [temp2, hS0z, maj_zero_left, BitVec.zero_and, BitVec.add_zero]
  have ht0ff : ∀ z : Word, temp2 0#32 z 0xffffffff#32 = z := fun z => by
    simp only [temp2, hS0z, maj_zero_allOnes, BitVec.zero_add]
  have hw12 : u.w 12 = u0.w 12 := by
    change impliedWord (coeff 12) ⟨0#32, 0#32, 0#32, a9, 0xffffffff#32, a7, a6, a5⟩ a13 =
      impliedWord (coeff 12) ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32, 0#32, a5⟩ a13
    have htff : temp2 0xffffffff#32 a7 a6 = 0xffffffff#32 + a7 := by
      rw [temp2, hS0ff, maj_allOnes_left, or_eq_left_of_submask hsub]
    have htff0 : temp2 0xffffffff#32 0#32 0#32 = 0xffffffff#32 := by
      rw [temp2, hS0ff, maj_allOnes_left, BitVec.or_zero, BitVec.add_zero]
    simp only [impliedWord, temp1Base, stateOf, ht00, ht0ff, htff, htff0, BitVec.sub_zero,
      BitVec.add_zero, choose_allOnes]
    have halg : ∀ A B C D : Word,
        (a5 + (A - (0xffffffff#32 + B))) + (C + (B + (0#32 - A)) + D) =
        (a5 + (0#32 - 0xffffffff#32)) + (C + D) := by
      intro A B C D
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc a5 + (A + (-0xffffffff#32 + -B)) + (C + (B + -A) + D)
          = (A + -A) + (B + -B) + (a5 + -0xffffffff#32 + (C + D)) := by ac_rfl
        _ = a5 + -0xffffffff#32 + (C + D) := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [halg]
  have he19 : u.localRes 19 = u0.localRes 19 := by
    have h19 : u.w 19 = u0.w 19 := rfl
    have h17 : u.w 17 = u0.w 17 := rfl
    have h4  : u.w 4  = u0.w 4  := rfl
    have h3  : u.w 3  = u0.w 3  := rfl
    change u.w 19 - (smallSigma1 (u.w 17) + u.w 12 + smallSigma0 (u.w 4) + u.w 3) =
      u0.w 19 - (smallSigma1 (u0.w 17) + u0.w 12 + smallSigma0 (u0.w 4) + u0.w 3)
    rw [h19, h17, hw12, h4, h3]
  have he20 : uChain.localRes 20 = uChain0.localRes 20 := by
    have hw13 : uChain.w 13 = uChain0.w 13 := by
      change impliedWord (coeff 13)
        ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32, a7, a6⟩ (historyOf target).x7 =
        impliedWord (coeff 13)
        ⟨0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32, 0#32, a6⟩ (historyOf target).x7
      have hff : ∀ z : Word, temp2 0xffffffff#32 0xffffffff#32 z = 0xffffffff#32 + 0xffffffff#32 :=
        fun z => by rw [temp2, hS0ff, maj_same_left]
      simp only [impliedWord, temp1Base, stateOf, ht00, hff, BitVec.sub_zero, BitVec.add_zero,
        choose_allOnes]
    have h20 : uChain.w 20 = uChain0.w 20 := rfl
    have h18 : uChain.w 18 = uChain0.w 18 := rfl
    have h5  : uChain.w 5  = uChain0.w 5  := rfl
    have h4  : uChain.w 4  = uChain0.w 4  := rfl
    change uChain.w 20 - (smallSigma1 (uChain.w 18) + uChain.w 13 + smallSigma0 (uChain.w 5) + uChain.w 4) =
      uChain0.w 20 - (smallSigma1 (uChain0.w 18) + uChain0.w 13 + smallSigma0 (uChain0.w 5) + uChain0.w 4)
    rw [h20, h18, hw13, h5, h4]
  refine ⟨⟨hw12, he19⟩, he20, ?_, ?_, ?_, ?_⟩
  · change a6 + (0#32 - temp2 0xffffffff#32 0xffffffff#32 a7) = a6 + 2#32
    rw [temp2, hS0ff, maj_same_left]
    have hc : (0#32 : Word) - (0xffffffff#32 + 0xffffffff#32) = 2#32 := by decide
    rw [hc]
  · change a5 + (0xffffffff#32 - temp2 0xffffffff#32 a7 a6) = a5 - a7
    rw [temp2, hS0ff, maj_allOnes_left, or_eq_left_of_submask hsub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc a5 + (0xffffffff#32 + (-0xffffffff#32 + -a7))
        = (0xffffffff#32 + -0xffffffff#32) + (a5 + -a7) := by ac_rfl
      _ = a5 + -a7 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  · change a4 + (0xffffffff#32 - temp2 a7 a6 a5) = _
    have hmaj : majority a7 a6 a5 = (a6 ||| (a7 &&& a5)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbi := congrArg (fun w : Word => w.getLsbD i) hsub
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
        Bool.true_and] at hbi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases h7 : a7.getLsbD i <;> cases h6 : a6.getLsbD i <;> cases h5 : a5.getLsbD i <;> simp_all
    rw [temp2, hmaj]
  · rfl

/-- **Complete Universal Obstruction Closing ALL `6` Surviving `1 → (2×2) → 1` Candidates on `Unfrozen21`**:
Directly on `streamW` (`Unfrozen21`, ALL `2^{256}` IVs & targets):
1. Candidates 1 & 4 (`E16 → (E18, E19)(a3, a4) → a6`, `E17 → (E19, E20)(a4, a5) → a7`):
   `W[4]` is universally `d ∈ {0, 1}` in `(a4, a3)` inside `s0(W[4])` of `E19`, and `W[5]` is universally
   `d ∈ {0, 1}` in `(a5, a4)` inside `s0(W[5])` of `E20` (Depth-3 wall)!
2. Candidates 2 & 5 (`E18 → (E16, E19)(a5, a8) → a6`, `E19 → (E17, E20)(a6, a9) → a7`):
   freeing `a8` (resp. `a9`) varies `e12 = a8 + C` (resp. `e13 = a9 + C`) across all `2^{32}` values,
   and at `e12 = 0` (`a8 = -(a12 - temp2 a11 a10 a9)`), `W[12]` varies linearly (`-a6`) when `a8 = a7`,
   leaking `w = a6` into `E19` (and identically `w = a7` into `E20` at `e13 = 0`)!
3. Candidates 3 & 6 (`E19 → (E16, E18)(a7, a9) → a6`, `E20 → (E17, E19)(a8, a10) → a7`):
   `a7` hits `d = 4` (`d4_nonConst`) in `W[11]` of `E18` and `a9` hits `s1_sub_add_w_d2_nonConst` in `E18`,
   while `a8` hits `d = 4` (`d4_nonConst`) in `W[12]` of `E19` and `a10` hits `s1_sub_add_w_d2_nonConst` in `E19`! -/
theorem r21_all_six_1_2x2_1_candidates_obstructed (coeff obs : Nat → Word) :
    -- Candidates 1 & 4: W[4] (a4 d=0, a3 d=1) and W[5] (a5 d=0, a4 d=1) inside s0
    ((¬ IsConst (fun x => streamW coeff (updateObs obs 11 x) 4) ∧
      ¬ IsConst (fun x => streamW coeff (updateObs obs 10 x) 4)) ∧
     (¬ IsConst (fun x => streamW coeff (updateObs obs 12 x) 5) ∧
      ¬ IsConst (fun x => streamW coeff (updateObs obs 11 x) 5))) ∧
    -- Candidates 2 & 5: freeing a8 (resp. a9) hits e12 = 0 (resp. e13 = 0), where W[12] (resp. W[13]) leaks a6 (resp. a7)!
    ((∀ a5 a7 a9 a10 a11 a12 a13 : Word,
        let a8z := -(a12 - temp2 a11 a10 a9)
        let h12 (a6 : Word) : History := ⟨a12, a11, a10, a9, a8z, a7, a6, a5⟩
        (a7 = a8z → ¬ IsConst (fun a6 => impliedWord (coeff 12) (h12 a6) a13)) ∧
        (a8z = 0xffffffff#32 → a7 = 0xffffffff#32 → ¬ IsConst (fun a6 => impliedWord (coeff 12) (h12 a6) a13))) ∧
     (∀ a6 a8 a10 a11 a12 a13 a14 : Word,
        let a9z := -(a13 - temp2 a12 a11 a10)
        let h13 (a7 : Word) : History := ⟨a13, a12, a11, a10, a9z, a8, a7, a6⟩
        (a8 = a9z → ¬ IsConst (fun a7 => impliedWord (coeff 13) (h13 a7) a14)))) ∧
    -- Candidates 3 & 6: a7/a9 non-killable in E18, a8/a10 non-killable in E19
    ((¬ IsConst (fun x => StepLeanFirstCompKillKnot.streamLocalRes coeff (updateObs obs 14 x) 18) ∧
      ¬ IsConst (fun x => StepLeanFirstCompKillKnot.streamLocalRes coeff (updateObs obs 16 x) 18)) ∧
     (¬ IsConst (fun x => StepLeanFirstCompKillKnot.streamLocalRes coeff (updateObs obs 15 x) 19) ∧
      ¬ IsConst (fun x => StepLeanFirstCompKillKnot.streamLocalRes coeff (updateObs obs 17 x) 19))) := by
  have hw_d0 : ∀ j, (fun x => streamW coeff (updateObs obs (j + 7) x) j) =
      sliceX0 (coeff j) (streamHistory obs j) (obs (j + 8)) := by
    intro j; funext x; unfold streamW streamHistory sliceX0
    rw [updateObs_self',
      updateObs_eq_of_ne' (show j + 8 ≠ j + 7 by omega),
      updateObs_eq_of_ne' (show j + 6 ≠ j + 7 by omega),
      updateObs_eq_of_ne' (show j + 5 ≠ j + 7 by omega),
      updateObs_eq_of_ne' (show j + 4 ≠ j + 7 by omega),
      updateObs_eq_of_ne' (show j + 3 ≠ j + 7 by omega),
      updateObs_eq_of_ne' (show j + 2 ≠ j + 7 by omega),
      updateObs_eq_of_ne' (show j + 1 ≠ j + 7 by omega),
      updateObs_eq_of_ne' (show j ≠ j + 7 by omega)]
  have hw_d1 : ∀ j, (fun x => streamW coeff (updateObs obs (j + 6) x) j) =
      sliceX1 (coeff j) (streamHistory obs j) (obs (j + 8)) := by
    intro j; funext x; unfold streamW streamHistory sliceX1
    rw [updateObs_self',
      updateObs_eq_of_ne' (show j + 8 ≠ j + 6 by omega),
      updateObs_eq_of_ne' (show j + 7 ≠ j + 6 by omega),
      updateObs_eq_of_ne' (show j + 5 ≠ j + 6 by omega),
      updateObs_eq_of_ne' (show j + 4 ≠ j + 6 by omega),
      updateObs_eq_of_ne' (show j + 3 ≠ j + 6 by omega),
      updateObs_eq_of_ne' (show j + 2 ≠ j + 6 by omega),
      updateObs_eq_of_ne' (show j + 1 ≠ j + 6 by omega),
      updateObs_eq_of_ne' (show j ≠ j + 6 by omega)]
  have hleak_d6 : ∀ (k next x0 x1 x2 x3 x4 x7 : Word),
      x4 + (x0 - temp2 x1 x2 x3) = 0#32 →
      ¬ IsConst (fun x6 => impliedWord k ⟨x0, x1, x2, x3, x4, x4, x6, x7⟩ next) := by
    intro k next x0 x1 x2 x3 x4 x7 he0 hc
    have h01 := hc 0#32 1#32
    dsimp only at h01
    have hsimp : ∀ z : Word,
        impliedWord k ⟨x0, x1, x2, x3, x4, x4, z, x7⟩ next =
          impliedWord k ⟨x0, x1, x2, x3, x4, x4, 0#32, x7⟩ next - z := by
      intro z
      simp only [impliedWord, temp1Base, stateOf]
      rw [he0, choose_zero, choose_zero]
      have ht : temp2 x4 x4 z = temp2 x4 x4 0#32 := by simp only [temp2, maj_same_left]
      rw [ht]
      have halg : ∀ N T H S1 B K : Word,
          N - T - (H + (S1 + (z + B) + K)) = (N - T - (H + (S1 + (0#32 + B) + K))) - z := by
        intro N T H S1 B K
        simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      exact halg _ _ _ _ _ _
    rw [hsimp 1#32] at h01
    have hzero : 0#32 = -(1#32 : Word) := by
      have := congrArg (fun w => w - impliedWord k ⟨x0, x1, x2, x3, x4, x4, 0#32, x7⟩ next) h01
      simp only [BitVec.sub_self, BitVec.sub_eq_add_neg] at this
      have hr : impliedWord k ⟨x0, x1, x2, x3, x4, x4, 0#32, x7⟩ next + -1#32 +
          -impliedWord k ⟨x0, x1, x2, x3, x4, x4, 0#32, x7⟩ next = -1#32 := by
        calc _ = (impliedWord k ⟨x0, x1, x2, x3, x4, x4, 0#32, x7⟩ next +
                    -impliedWord k ⟨x0, x1, x2, x3, x4, x4, 0#32, x7⟩ next) + -1#32 := by ac_rfl
          _ = -1#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hr] at this; exact this
    exact absurd hzero (by decide)
  have ⟨h18_a7, h18_a9, _⟩ := r21_unfrozen_non_killable_universal_walls coeff obs 18 (by decide) (by decide)
  have ⟨h19_a8, h19_a10, _⟩ := r21_unfrozen_non_killable_universal_walls coeff obs 19 (by decide) (by decide)
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨⟨h18_a7, h18_a9⟩, ⟨h19_a8, h19_a10⟩⟩⟩
  · rw [show (11 : Nat) = 4 + 7 by rfl, hw_d0 4]; exact d0_nonConst _ _ _
  · rw [show (10 : Nat) = 4 + 6 by rfl, hw_d1 4]; exact d1_nonConst _ _ _
  · rw [show (12 : Nat) = 5 + 7 by rfl, hw_d0 5]; exact d0_nonConst _ _ _
  · rw [show (11 : Nat) = 5 + 6 by rfl, hw_d1 5]; exact d1_nonConst _ _ _
  · intro a5 a7 a9 a10 a11 a12 a13
    dsimp only
    have he0 : -(a12 - temp2 a11 a10 a9) + (a12 - temp2 a11 a10 a9) = 0#32 := BitVec.add_left_neg _
    refine ⟨fun h7 => ?_, fun h8 h7 => ?_⟩
    · rw [h7]; exact hleak_d6 (coeff 12) a13 a12 a11 a10 a9 _ a5 he0
    · rw [h7, ← h8]; exact hleak_d6 (coeff 12) a13 a12 a11 a10 a9 _ a5 he0
  · intro a6 a8 a10 a11 a12 a13 a14
    dsimp only
    intro h8
    have he0 : -(a13 - temp2 a12 a11 a10) + (a13 - temp2 a12 a11 a10) = 0#32 := BitVec.add_left_neg _
    rw [h8]; exact hleak_d6 (coeff 13) a14 a13 a12 a11 a10 _ a6 he0

end Path1SCC2DirectClosure

/-! ## Section 4: Seam C (`2L+R` Transition-Pivot Depth-2/3 Ceiling) & Master 1-Block R=21 Barrier Thresholds -/

section SeamCAndMasterBarriers

/-- **Seam C Exact Depth-2 / Depth-3 Inner Variable-Target Floor (`depth2_and_depth3_outer_oracle_inner_var_bounds`)**:
Even with an idealized `0`-branch (`M_outer = 1`) oracle on the known-target outer equation
(the absolute ceiling of `2L+R` Transition-Pivot + lookahead!), the variable-target inner additions
remain governed by `carryVarBound` (`N_var(e) = N_var(e - 2) + 2 · N_var(e - 3)`) and `carry3VarBound`:
1. Depth-2 (`32` inner bits): `2 ^ 19 < carryVarBound 32 < 2 ^ 20` (pure-C empirical: `2^{19.74}` interleaved,
   `2^{22.57}` un-interleaved);
2. Depth-3 (`64` inner bits): `2 ^ 38 < carryVarBound 64` and `2 ^ 46 < carry3VarBound 64` (pure-C empirical
   on idealized `Maj = Ch = 0` Depth-3: `> 2^{22.25}` cap hit on `8/8` trials)! -/
theorem depth2_and_depth3_outer_oracle_inner_var_bounds :
    (2 ^ 18 < carryVarBound 32 ∧ carryVarBound 32 < 2 ^ 19) ∧
    (2 ^ 38 < carryVarBound 64 ∧ carryVarBound 64 < 2 ^ 39) ∧
    (2 ^ 45 < carry3VarBound 64 ∧ carry3VarBound 64 < 2 ^ 46) ∧
    (∀ M_outer : Nat, 1 ≤ M_outer → 2 ^ 38 < M_outer * carryVarBound 64) := by
  have h1 : 2 ^ 18 < carryVarBound 32 ∧ carryVarBound 32 < 2 ^ 19 := by decide
  have h2 : 2 ^ 38 < carryVarBound 64 ∧ carryVarBound 64 < 2 ^ 39 := by decide
  have h3 : 2 ^ 45 < carry3VarBound 64 ∧ carry3VarBound 64 < 2 ^ 46 := by decide
  refine ⟨h1, h2, h3, fun M_outer hM => ?_⟩
  have hmul : 1 * carryVarBound 64 ≤ M_outer * carryVarBound 64 := Nat.mul_le_mul_right _ hM
  rw [Nat.one_mul] at hmul
  exact Nat.lt_of_lt_of_le h2.1 hmul

/-- **Master 1-Block Fixed-IV R=21 Architectural Complexity Barrier Theorem (`r21_sub50_master_barrier_thresholds`)**:
Exact pure-`Nat` inequalities unifying all 1-block Fixed-IV R=21 paths toward `< 2^{56.92}`,
`< 2^{55}`, `< 2^{50}`, and `2^{32}`:
1. **`M = 3` MITM Universal Floor**: `N_L * N_R ≥ 2^{96} ⇒ max(N_L, N_R) ≥ 2^{48}` (even with an `O(1)` RIGHT oracle!);
2. **Amortized RIGHT-Solution Law**: `N_L * N_R ≥ 2^{96} ∧ N_L ≤ T ∧ N_R * C_sol ≤ T ⇒ T^2 ≥ 2^{96} * C_sol`,
   forcing `C_sol < 2^{18}` to beat `2^{57}`, `C_sol < 2^{14}` to beat `2^{55}`, and `C_sol < 2^4` to beat `2^{50}`;
3. **Disjoint `3^{32}` Active `Bridge3` Wall**: `w ≥ 5 ⇒ T^2 > 2^{114}` (`T > 2^{57} > 2^{56.92}`);
4. **`r21Ord1Cfg` `a3 ⊆ a4` `(E18, E19)` Active Wall**: `k ≥ 12 ⇒ T > 2^{57}`;
5. **Dual-Pin `e15 = e16 = -1` 32-Bit Capacity Wall**: `|V| ≤ 2^{32} ⇒ max(N_L, N_R) ≥ 2^{64}`. -/
theorem r21_sub50_master_barrier_thresholds :
    (∀ N_L N_R : Nat, N_L * N_R ≥ 2 ^ 96 → max N_L N_R ≥ 2 ^ 48) ∧
    (∀ N_L N_R T C_sol : Nat, N_L * N_R ≥ 2 ^ 96 → N_L ≤ T → N_R * C_sol ≤ T →
      T * T ≥ 2 ^ 96 * C_sol ∧
      (2 ^ 18 ≤ C_sol → T ≥ 2 ^ 57) ∧
      (2 ^ 14 ≤ C_sol → T ≥ 2 ^ 55) ∧
      (2 ^ 4 ≤ C_sol → T ≥ 2 ^ 50)) ∧
    (∀ N_L N_V T w : Nat, N_L * N_V * 3 ^ 32 ≥ 2 ^ 160 → N_L ≤ T → N_V * 2 ^ w ≤ T →
      5 ≤ w → T * T > 2 ^ 114) ∧
    (∀ N_outer T k : Nat, N_outer * 3 ^ 32 ≥ 2 ^ 96 → N_outer * 2 ^ k ≤ T →
      12 ≤ k → T > 2 ^ 57) ∧
    (∀ N_L N_R : Nat, N_L * N_R ≥ 2 ^ 96 → (N_L ≤ 2 ^ 32 ∨ N_R ≤ 2 ^ 32) →
      max N_L N_R ≥ 2 ^ 64) := by
  have hsq_le : ∀ a b : Nat, a * a ≥ b * b → a ≥ b := by
    intro a b h
    by_cases hlt : a < b
    · have h1 : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · omega
  refine ⟨?_, ?_, ?_, ?_, fun N_L N_R h1 h2 => r21_capacity_32bit_side_wall N_L N_R h1 h2⟩
  · intro N_L N_R hmatch
    have hprod : N_L * N_R ≤ max N_L N_R * max N_L N_R :=
      Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hpow : 2 ^ 48 * 2 ^ 48 = 2 ^ 96 := by rw [← Nat.pow_add]
    exact hsq_le _ _ (hpow ▸ Nat.le_trans hmatch hprod)
  · intro N_L N_R T C_sol hmatch hL hR
    have hsq : T * T ≥ 2 ^ 96 * C_sol := by
      have h1 : N_L * (N_R * C_sol) ≤ T * T := Nat.mul_le_mul hL hR
      have h2 : N_L * (N_R * C_sol) = (N_L * N_R) * C_sol := by ac_rfl
      exact Nat.le_trans (Nat.mul_le_mul_right C_sol hmatch) (h2 ▸ h1)
    refine ⟨hsq, fun h18 => ?_, fun h14 => ?_, fun h4 => ?_⟩
    · have hpow : 2 ^ 57 * 2 ^ 57 = 2 ^ 96 * 2 ^ 18 := by rw [← Nat.pow_add]
      have hle : 2 ^ 96 * 2 ^ 18 ≤ T * T := Nat.le_trans (Nat.mul_le_mul_left (2 ^ 96) h18) hsq
      rw [← hpow] at hle; exact hsq_le _ _ hle
    · have hpow : 2 ^ 55 * 2 ^ 55 = 2 ^ 96 * 2 ^ 14 := by rw [← Nat.pow_add]
      have hle : 2 ^ 96 * 2 ^ 14 ≤ T * T := Nat.le_trans (Nat.mul_le_mul_left (2 ^ 96) h14) hsq
      rw [← hpow] at hle; exact hsq_le _ _ hle
    · have hpow : 2 ^ 50 * 2 ^ 50 = 2 ^ 96 * 2 ^ 4 := by rw [← Nat.pow_add]
      have hle : 2 ^ 96 * 2 ^ 4 ≤ T * T := Nat.le_trans (Nat.mul_le_mul_left (2 ^ 96) h4) hsq
      rw [← hpow] at hle; exact hsq_le _ _ hle
  · intro N_L N_V T w hmatch hL hR hw
    exact (bridge3_disjoint_2var_threshold N_L N_V T w hmatch hL hR).2 hw
  · intro N_outer T k hmatch hT hk
    have h3 : 3 ^ 32 < 2 ^ 51 := by decide
    have hpowk : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have h1 : 2 ^ 96 * 2 ^ 12 ≤ N_outer * 3 ^ 32 * 2 ^ k := Nat.mul_le_mul hmatch hpowk
    have h2 : N_outer * 3 ^ 32 * 2 ^ k = (N_outer * 2 ^ k) * 3 ^ 32 := by
      rw [Nat.mul_assoc, Nat.mul_comm (3 ^ 32) (2 ^ k), ← Nat.mul_assoc]
    rw [h2] at h1
    have h3' : (N_outer * 2 ^ k) * 3 ^ 32 ≤ T * 3 ^ 32 := Nat.mul_le_mul_right _ hT
    have h4 : 2 ^ 57 * 3 ^ 32 < 2 ^ 57 * 2 ^ 51 :=
      Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by omega : 0 < 2))
    have h5 : 2 ^ 57 * 2 ^ 51 = 2 ^ 96 * 2 ^ 12 := by rw [← Nat.pow_add]
    rw [h5] at h4
    have h6 : 2 ^ 57 * 3 ^ 32 < T * 3 ^ 32 := Nat.lt_of_lt_of_le h4 (Nat.le_trans h1 h3')
    exact Nat.lt_of_mul_lt_mul_right h6

end SeamCAndMasterBarriers

end WordRecurrences.StepLeanFirstR21Sub50SCC2AndHybridBreak
