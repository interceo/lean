import StepLeanFirstR20CrosswordAudit

/-!
# Fixed-IV Round-20 Higher-Variable Curves (3-Var and 4-Var) & Universal 12-Word Additive Non-Separability

Pure `BitVec 32` proofs on exact `Unfrozen20` definitions (zero surrogate tables, zero `sorry`,
zero `bv_decide`, zero `Lean.ofReduceBool`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 (Angle 1A/1B/1C — Universal `(d5, d6)` Coupling Obstruction)**:
   Proves directly via exact mixed second differences `mixedDiff2` that `(a3, a4)` cannot decouple
   in `W[9]` (`E16`) and `(a4, a5)` cannot decouple in `W[10]` (`E17`) under either binary selector
   `e ∈ {0, 0xffffffff}`, blocking 3-variable adjacent repairs `(a2,a3,a4)`, `(a10,a3,a4)`, `(a3,a4,a5)`.
2. **Section 2 (Angle 1 Breakthrough — Zero-Target-Pin 3-Variable 2-of-4 Curve `(a2, a3, a6)`)**:
   Breaks the 1-equation ceiling of all 9 two-variable cross-word laws by constructing an explicit
   3-variable curve `(a2 = x, a3 = f(x), a6 = g(x))` that solves **BOTH `E16 = 0` AND `E19 = 0`**
   identically for all `2^32` values of `x` across ALL `2^256` IVs and ALL `2^256` targets (zero
   target pins), while simultaneously killing `a6` in `W[11]` (`E18`), and proves the exact `E18`
   bit-6 lock plus concrete `E17`/`E18` breaks showing it stops at 2 of 4 equations.
3. **Section 3 (Angle 2 Breakthrough — Universal 12-Vertex Hamiltonian Non-Separability & Wagner Gate)**:
   Proves all 11 universal coupling edges forming a single Hamiltonian path
   `a1 - a2 - a3 - a4 - a5 - a9 - a12 - a8 - a11 - a7 - a10 - a6`
   across `{E16, E17, E18, E19}` for EVERY `u : Unfrozen20` (zero pins), yielding:
   - NO nontrivial 2-way, 3-way, or 4-way additive partition of all 12 free words exists;
   - ANY `k`-way additive split of `{E16..E19}` requires pinning at least `k - 1` interior words
     (`≥ 2` pins for 3-way, `≥ 3` pins for Wagner 4-list).
-/

namespace WordRecurrences.StepLeanFirstR20HigherCurves

open StepLeanFirstFullEq
open StepLeanFirstCompKillKnot
open StepLeanFirstR20Joint
open StepLeanFirstR20CrosswordAudit
open StepSatCarryElim (smallSigma0_xor smallSigma1_xor smallSigma0Inv smallSigma1Inv
  smallSigma0_inv inv_smallSigma0 smallSigma1_inv inv_smallSigma1)

/-! ## Section 1: Exact Mixed Second Difference & Universal `(d5, d6)` Coupling Obstruction -/

/-- Exact 32-bit mixed second difference `F(u1,v1) - F(u1,v0) - F(u0,v1) + F(u0,v0)`. -/
def mixedDiff2 (F : Word → Word → Word) (u0 u1 v0 v1 : Word) : Word :=
  F u1 v1 - F u1 v0 - F u0 v1 + F u0 v0

/-- Any additively separable function `F u v = f u + g v` has identically zero `mixedDiff2`. -/
theorem mixedDiff2_eq_zero_of_add_sep {F : Word → Word → Word}
    (hsep : ∃ f g : Word → Word, ∀ u v, F u v = f u + g v) (u0 u1 v0 v1 : Word) :
    mixedDiff2 F u0 u1 v0 v1 = 0#32 := by
  rcases hsep with ⟨f, g, hfg⟩
  simp only [mixedDiff2, hfg, BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc (f u1 + g v1) + (-f u1 + -g v0) + (-f u0 + -g v1) + (f u0 + g v0)
      = (f u1 + -f u1) + (f u0 + -f u0) + (g v1 + -g v1) + (g v0 + -g v0) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem mixedDiff2_add (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩ u0 u1 v0 v1

private theorem mixedDiff2_right_only (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩ u0 u1 v0 v1

private theorem mixedDiff2_const (c u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ _ => c) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_left_only (fun _ => c) u0 u1 v0 v1

private theorem majority_left_h (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_right_h (x y : Word) : majority x y y = y := by
  simp only [majority, BitVec.and_self, BitVec.xor_self, BitVec.zero_xor]

private theorem majority_outer_h (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD j <;> cases y.getLsbD j <;> rfl

private theorem majority_comp_left_h (c y : Word) : majority c (~~~c) y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hj, decide_true, Bool.true_and]
  cases c.getLsbD j <;> cases y.getLsbD j <;> rfl

private theorem majority_comp_outer_h (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hj, decide_true, Bool.true_and]
  cases c.getLsbD j <;> cases y.getLsbD j <;> rfl

private theorem choose_zero_h (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

private theorem choose_allOnes_h (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem not_sub_self_ne_zero (c : Word) : ~~~c - c ≠ 0#32 := by
  intro h
  have h0 : (~~~c).getLsbD 0 = c.getLsbD 0 := by
    have heq : ~~~c = c := by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h
    rw [heq]
  simp only [BitVec.getLsbD_not, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and] at h0
  cases c.getLsbD 0 <;> simp at h0

private theorem mixedDiff2_majority_x5_x6 (c : Word) :
    mixedDiff2 (fun y z => majority c y z) c (~~~c) c (~~~c) = ~~~c - c := by
  simp only [mixedDiff2, majority_left_h, majority_right_h, majority_outer_h]
  simp only [BitVec.sub_eq_add_neg]
  calc ~~~c + -c + -c + c = (c + -c) + (~~~c + -c) := by ac_rfl
    _ = ~~~c + -c := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- Exact `(x5, x6)` closed form of `impliedWord` when `e = 0#32` and `x3 = x4`:
the ONLY cross-term is `+ majority h.x4 x5 x6`. -/
theorem impliedWord_d5_d6_e0_form (k : Word) (h : History) (nxt y z : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32) (h34 : h.x3 = h.x4) :
    impliedWord k { h with x5 := y, x6 := z } nxt =
      (nxt - temp2 h.x0 h.x1 h.x2 - h.x7 - h.x3 + bigSigma0 h.x4 -
        bigSigma1 0#32 - (h.x2 - (bigSigma0 h.x3 + h.x3)) - k) - z + majority h.x4 y z := by
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, choose_zero_h]
  simp only [temp2, ← h34, majority_left_h, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- Exact `(x5, x6)` closed form of `impliedWord` when `e = 0xffffffff#32`:
the ONLY cross-term is `+ majority h.x4 x5 x6` (no `x3 = x4` needed!). -/
theorem impliedWord_d5_d6_e1_form (k : Word) (h : History) (nxt y z : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32) :
    impliedWord k { h with x5 := y, x6 := z } nxt =
      (nxt - temp2 h.x0 h.x1 h.x2 - h.x7 - h.x3 + bigSigma0 h.x4 -
        bigSigma1 0xffffffff#32 - (h.x1 - temp2 h.x2 h.x3 h.x4) - k) - y + majority h.x4 y z := by
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, choose_allOnes_h]
  simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- **Universal `(d5, d6)` Coupling Obstruction (`e = 0#32, x3 = x4`)**:
`x5` and `x6` CANNOT be additively separated in `impliedWord` for ANY background. -/
theorem impliedWord_d5_d6_coupled_e0 (k : Word) (h : History) (nxt : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32) (h34 : h.x3 = h.x4) :
    mixedDiff2 (fun y z => impliedWord k { h with x5 := y, x6 := z } nxt)
      h.x4 (~~~h.x4) h.x4 (~~~h.x4) ≠ 0#32 := by
  have heq : mixedDiff2 (fun y z => impliedWord k { h with x5 := y, x6 := z } nxt)
      h.x4 (~~~h.x4) h.x4 (~~~h.x4) = ~~~h.x4 - h.x4 := by
    have hfun : (fun y z => impliedWord k { h with x5 := y, x6 := z } nxt) =
        fun y z => ((nxt - temp2 h.x0 h.x1 h.x2 - h.x7 - h.x3 + bigSigma0 h.x4 -
          bigSigma1 0#32 - (h.x2 - (bigSigma0 h.x3 + h.x3)) - k) - z) + majority h.x4 y z := by
      funext y z; exact impliedWord_d5_d6_e0_form k h nxt y z he h34
    rw [hfun, mixedDiff2_add, mixedDiff2_right_only, BitVec.zero_add, mixedDiff2_majority_x5_x6]
  rw [heq]; exact not_sub_self_ne_zero h.x4

/-- **Universal `(d5, d6)` Coupling Obstruction (`e = 0xffffffff#32`)**:
`x5` and `x6` CANNOT be additively separated in `impliedWord` for ANY background. -/
theorem impliedWord_d5_d6_coupled_e1 (k : Word) (h : History) (nxt : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32) :
    mixedDiff2 (fun y z => impliedWord k { h with x5 := y, x6 := z } nxt)
      h.x4 (~~~h.x4) h.x4 (~~~h.x4) ≠ 0#32 := by
  have heq : mixedDiff2 (fun y z => impliedWord k { h with x5 := y, x6 := z } nxt)
      h.x4 (~~~h.x4) h.x4 (~~~h.x4) = ~~~h.x4 - h.x4 := by
    have hfun : (fun y z => impliedWord k { h with x5 := y, x6 := z } nxt) =
        fun y z => ((nxt - temp2 h.x0 h.x1 h.x2 - h.x7 - h.x3 + bigSigma0 h.x4 -
          bigSigma1 0xffffffff#32 - (h.x1 - temp2 h.x2 h.x3 h.x4) - k) - y) + majority h.x4 y z := by
      funext y z; exact impliedWord_d5_d6_e1_form k h nxt y z he
    rw [hfun, mixedDiff2_add, mixedDiff2_left_only, BitVec.zero_add, mixedDiff2_majority_x5_x6]
  rw [heq]; exact not_sub_self_ne_zero h.x4

/-- **Candidates 1A & 1B Obstruction on `Unfrozen20` (`E16`)**: under `e9 = 0, a5 = a6`, `(a3, a4)`
is universally coupled in `E16` (mixed second difference equals `-(~~~a5 - a5) ≠ 0`). -/
theorem cand1A_1B_a3_a4_coupled_e16_e0 (u : Unfrozen20) (h56 : u.a6 = u.a5)
    (he9 : u.a5 + (u.a9 - temp2 u.a8 u.a7 u.a6) = 0#32) :
    mixedDiff2 (fun a4 a3 => (edit34 u a3 a4).localRes 16) u.a5 (~~~u.a5) u.a5 (~~~u.a5) ≠ 0#32 := by
  have hf (a4 a3 : Word) : (edit34 u a3 a4).localRes 16 =
      (u.w 16 - smallSigma1 (u.w 14) - smallSigma0 (u.w 1) - u.w 0) -
        impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10 := by
    have h0 : (edit34 u a3 a4).localRes 16 =
        u.w 16 - (smallSigma1 (u.w 14) + impliedWord (u.coeff 9)
          { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10 + smallSigma0 (u.w 1) + u.w 0) := rfl
    rw [h0]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hmd : mixedDiff2 (fun a4 a3 => (edit34 u a3 a4).localRes 16) u.a5 (~~~u.a5) u.a5 (~~~u.a5) =
      -mixedDiff2 (fun a4 a3 => impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10)
        u.a5 (~~~u.a5) u.a5 (~~~u.a5) := by
    have hfun : (fun a4 a3 => (edit34 u a3 a4).localRes 16) =
        fun a4 a3 => (u.w 16 - smallSigma1 (u.w 14) - smallSigma0 (u.w 1) - u.w 0) -
          impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10 := by
      funext a4 a3; exact hf a4 a3
    rw [hfun, mixedDiff2_sub, mixedDiff2_const, BitVec.zero_sub]
  rw [hmd]
  intro hneg
  have hzero : mixedDiff2 (fun a4 a3 => impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10)
      u.a5 (~~~u.a5) u.a5 (~~~u.a5) = 0#32 := by
    have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  exact impliedWord_d5_d6_coupled_e0 (u.coeff 9) (streamHistory u.obs 9) u.a10 he9 h56 hzero

/-- **Candidate 1C Obstruction on `Unfrozen20` (`E17`)**: under `e10 = 0, a6 = a7`, `(a4, a5)`
is universally coupled in `E17`. -/
theorem cand1C_a4_a5_coupled_e17_e0 (u : Unfrozen20) (h67 : u.a7 = u.a6)
    (he10 : u.a6 + (u.a10 - temp2 u.a9 u.a8 u.a7) = 0#32) :
    mixedDiff2 (fun a5 a4 => (edit45 u a4 a5).localRes 17) u.a6 (~~~u.a6) u.a6 (~~~u.a6) ≠ 0#32 := by
  have hf (a5 a4 : Word) : (edit45 u a4 a5).localRes 17 =
      (u.w 17 - smallSigma1 (u.w 15) - smallSigma0 (u.w 2) - u.w 1) -
        impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11 := by
    have h0 : (edit45 u a4 a5).localRes 17 =
        u.w 17 - (smallSigma1 (u.w 15) + impliedWord (u.coeff 10)
          { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11 + smallSigma0 (u.w 2) + u.w 1) := rfl
    rw [h0]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hmd : mixedDiff2 (fun a5 a4 => (edit45 u a4 a5).localRes 17) u.a6 (~~~u.a6) u.a6 (~~~u.a6) =
      -mixedDiff2 (fun a5 a4 => impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11)
        u.a6 (~~~u.a6) u.a6 (~~~u.a6) := by
    have hfun : (fun a5 a4 => (edit45 u a4 a5).localRes 17) =
        fun a5 a4 => (u.w 17 - smallSigma1 (u.w 15) - smallSigma0 (u.w 2) - u.w 1) -
          impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11 := by
      funext a5 a4; exact hf a5 a4
    rw [hfun, mixedDiff2_sub, mixedDiff2_const, BitVec.zero_sub]
  rw [hmd]
  intro hneg
  have hzero : mixedDiff2 (fun a5 a4 => impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11)
      u.a6 (~~~u.a6) u.a6 (~~~u.a6) = 0#32 := by
    have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  exact impliedWord_d5_d6_coupled_e0 (u.coeff 10) (streamHistory u.obs 10) u.a11 he10 h67 hzero

/-- **Candidates 1A & 1B Obstruction on `Unfrozen20` (`E16`, `e9 = 0xffffffff`)**: `(a3, a4)` is
universally coupled in `E16` without even needing `a5 = a6`. -/
theorem cand1A_1B_a3_a4_coupled_e16_e1 (u : Unfrozen20)
    (he9 : u.a5 + (u.a9 - temp2 u.a8 u.a7 u.a6) = 0xffffffff#32) :
    mixedDiff2 (fun a4 a3 => (edit34 u a3 a4).localRes 16) u.a5 (~~~u.a5) u.a5 (~~~u.a5) ≠ 0#32 := by
  have hf (a4 a3 : Word) : (edit34 u a3 a4).localRes 16 =
      (u.w 16 - smallSigma1 (u.w 14) - smallSigma0 (u.w 1) - u.w 0) -
        impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10 := by
    have h0 : (edit34 u a3 a4).localRes 16 =
        u.w 16 - (smallSigma1 (u.w 14) + impliedWord (u.coeff 9)
          { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10 + smallSigma0 (u.w 1) + u.w 0) := rfl
    rw [h0]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hmd : mixedDiff2 (fun a4 a3 => (edit34 u a3 a4).localRes 16) u.a5 (~~~u.a5) u.a5 (~~~u.a5) =
      -mixedDiff2 (fun a4 a3 => impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10)
        u.a5 (~~~u.a5) u.a5 (~~~u.a5) := by
    have hfun : (fun a4 a3 => (edit34 u a3 a4).localRes 16) =
        fun a4 a3 => (u.w 16 - smallSigma1 (u.w 14) - smallSigma0 (u.w 1) - u.w 0) -
          impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10 := by
      funext a4 a3; exact hf a4 a3
    rw [hfun, mixedDiff2_sub, mixedDiff2_const, BitVec.zero_sub]
  rw [hmd]
  intro hneg
  have hzero : mixedDiff2 (fun a4 a3 => impliedWord (u.coeff 9) { streamHistory u.obs 9 with x5 := a4, x6 := a3 } u.a10)
      u.a5 (~~~u.a5) u.a5 (~~~u.a5) = 0#32 := by
    have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  exact impliedWord_d5_d6_coupled_e1 (u.coeff 9) (streamHistory u.obs 9) u.a10 he9 hzero

/-- **Candidate 1C Obstruction on `Unfrozen20` (`E17`, `e10 = 0xffffffff`)**: `(a4, a5)` is
universally coupled in `E17` without even needing `a6 = a7`. -/
theorem cand1C_a4_a5_coupled_e17_e1 (u : Unfrozen20)
    (he10 : u.a6 + (u.a10 - temp2 u.a9 u.a8 u.a7) = 0xffffffff#32) :
    mixedDiff2 (fun a5 a4 => (edit45 u a4 a5).localRes 17) u.a6 (~~~u.a6) u.a6 (~~~u.a6) ≠ 0#32 := by
  have hf (a5 a4 : Word) : (edit45 u a4 a5).localRes 17 =
      (u.w 17 - smallSigma1 (u.w 15) - smallSigma0 (u.w 2) - u.w 1) -
        impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11 := by
    have h0 : (edit45 u a4 a5).localRes 17 =
        u.w 17 - (smallSigma1 (u.w 15) + impliedWord (u.coeff 10)
          { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11 + smallSigma0 (u.w 2) + u.w 1) := rfl
    rw [h0]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hmd : mixedDiff2 (fun a5 a4 => (edit45 u a4 a5).localRes 17) u.a6 (~~~u.a6) u.a6 (~~~u.a6) =
      -mixedDiff2 (fun a5 a4 => impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11)
        u.a6 (~~~u.a6) u.a6 (~~~u.a6) := by
    have hfun : (fun a5 a4 => (edit45 u a4 a5).localRes 17) =
        fun a5 a4 => (u.w 17 - smallSigma1 (u.w 15) - smallSigma0 (u.w 2) - u.w 1) -
          impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11 := by
      funext a5 a4; exact hf a5 a4
    rw [hfun, mixedDiff2_sub, mixedDiff2_const, BitVec.zero_sub]
  rw [hmd]
  intro hneg
  have hzero : mixedDiff2 (fun a5 a4 => impliedWord (u.coeff 10) { streamHistory u.obs 10 with x5 := a5, x6 := a4 } u.a11)
      u.a6 (~~~u.a6) u.a6 (~~~u.a6) = 0#32 := by
    have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  exact impliedWord_d5_d6_coupled_e1 (u.coeff 10) (streamHistory u.obs 10) u.a11 he10 hzero

/-! ## Section 2: Zero-Target-Pin 3-Variable 2-of-4 Curve `(a2 = x, a3 = f(x), a6 = g(x))` -/

/-- Simultaneous `d=3` kill (`x3`), linear `+x6` (`d=6`), and linear `-x7` (`d=7`) in a single
`impliedWord` under `x1 = x2`, `x4 = ~~~x2`, `x5 = ~~~x4`, `e = 0xffffffff`. -/
theorem impliedWord_kill_d3_linear_d6_pos_d7 (k : Word) (h : History) (nxt x3' x6' x7' : Word)
    (h12 : h.x1 = h.x2) (h42 : h.x4 = ~~~h.x2) (h54 : h.x5 = ~~~h.x4)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x3', x6 := x6', x7 := x7' } nxt =
      impliedWord k { h with x3 := 0#32, x6 := 0#32, x7 := 0#32 } nxt - x7' + x6' := by
  have he_z (z : Word) : h.x4 + (h.x0 - temp2 h.x1 h.x2 z) = 0xffffffff#32 := by
    simp only [temp2, ← h12, majority_left_h]; exact he
  have heval (a b c : Word) :
      impliedWord k { h with x3 := a, x6 := b, x7 := c } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (c - bigSigma0 h.x4 - b +
            (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - bigSigma0 h.x2)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf, he_z, choose_allOnes_h]
    have hm1 : majority h.x2 a h.x4 = a := by rw [h42]; exact majority_comp_outer_h h.x2 a
    have hm2 : majority h.x4 h.x5 b = b := by rw [h54]; exact majority_comp_left_h h.x4 b
    have ht1 : temp2 h.x2 a h.x4 = bigSigma0 h.x2 + a := by simp only [temp2, hm1]
    have ht2 : temp2 h.x4 h.x5 b = bigSigma0 h.x4 + b := by simp only [temp2, hm2]
    rw [ht1, ht2]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc nxt + -temp2 h.x0 h.x1 h.x2 +
          (-c + (-a + (bigSigma0 h.x4 + b)) +
            (-bigSigma1 0xffffffff#32 + (-h.x5 + (-h.x1 + (bigSigma0 h.x2 + a))) + -k))
        = (a + -a) + (nxt + -temp2 h.x0 h.x1 h.x2 +
            ((-c + bigSigma0 h.x4 + b) +
              (-bigSigma1 0xffffffff#32 + (-h.x5 + (-h.x1 + bigSigma0 h.x2)) + -k))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval x3' x6' x7', heval 0#32 0#32 0#32]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero,
    BitVec.zero_add, BitVec.add_zero]
  ac_rfl

def edit236 (u : Unfrozen20) (x y z : Word) : Unfrozen20 :=
  { u with a2 := x, a3 := y, a6 := z }

/-- The `a3 = f(x)` coordinate of our 3-variable `(a2, a3, a6)` curve: cancels `E16` identically. -/
def curve236A3 (u : Unfrozen20) (v16 x : Word) : Word :=
  x - smallSigma0 (x + (edit236 u 0#32 0#32 0#32).w 1) + v16

/-- The `a6 = g(x)` coordinate of our 3-variable `(a2, a3, a6)` curve: cancels `E19` identically. -/
def curve236A6 (u : Unfrozen20) (v16 x : Word) : Word :=
  let y := curve236A3 u v16 x
  smallSigma1 (u.w 17) + (edit236 u 0#32 0#32 0#32).w 12 +
    smallSigma0 ((edit236 u x y 0#32).w 4) + (edit236 u x y 0#32).w 3 - u.w 19

/-- Full 3-variable curve `(a2 = x, a3 = curve236A3 u v16 x, a6 = curve236A6 u v16 x)` on `Unfrozen20`. -/
def curve236 (u : Unfrozen20) (v16 x : Word) : Unfrozen20 :=
  edit236 u x (curve236A3 u v16 x) (curve236A6 u v16 x)

theorem curve236_e16_constant (u : Unfrozen20) (v16 x : Word)
    (h78 : u.a8 = u.a7) (h57 : u.a5 = ~~~u.a7) (h45 : u.a4 = ~~~u.a5)
    (he9 : u.a5 + (u.a9 - (bigSigma0 u.a8 + u.a8)) = 0xffffffff#32) :
    (curve236 u v16 x).localRes 16 =
      u.w 16 - (smallSigma1 (u.w 14) + (edit236 u 0#32 0#32 0#32).w 9 + v16 + u.w 0) := by
  have he : (curve236 u v16 x).localRes 16 =
      u.w 16 - (smallSigma1 (u.w 14) + (curve236 u v16 x).w 9 +
        smallSigma0 ((curve236 u v16 x).w 1) + u.w 0) := rfl
  have hw1 : (curve236 u v16 x).w 1 = x + (edit236 u 0#32 0#32 0#32).w 1 := by
    change impliedWord (u.coeff 1) (streamHistory u.obs 1) x =
      x + impliedWord (u.coeff 1) (streamHistory u.obs 1) 0#32
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hw9 : (curve236 u v16 x).w 9 =
      (edit236 u 0#32 0#32 0#32).w 9 - x + curve236A3 u v16 x :=
    impliedWord_kill_d3_linear_d6_pos_d7 (u.coeff 9) (streamHistory (edit236 u 0#32 0#32 0#32).obs 9)
      u.a10 (curve236A6 u v16 x) (curve236A3 u v16 x) x h78 h57 h45 he9
  rw [he, hw9, hw1]
  congr 1
  simp only [curve236A3, BitVec.sub_eq_add_neg]
  calc smallSigma1 (u.w 14) + ((edit236 u 0#32 0#32 0#32).w 9 + -x +
          (x + -smallSigma0 (x + (edit236 u 0#32 0#32 0#32).w 1) + v16)) +
        smallSigma0 (x + (edit236 u 0#32 0#32 0#32).w 1) + u.w 0
      = (x + -x) + (smallSigma0 (x + (edit236 u 0#32 0#32 0#32).w 1) +
          -smallSigma0 (x + (edit236 u 0#32 0#32 0#32).w 1)) +
        (smallSigma1 (u.w 14) + (edit236 u 0#32 0#32 0#32).w 9 + v16 + u.w 0) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem curve236_e19_zero (u : Unfrozen20) (v16 x : Word)
    (h78 : u.a8 = u.a7) (he12 : u.a8 + (u.a12 - temp2 u.a11 u.a10 u.a9) = 0#32) :
    (curve236 u v16 x).localRes 19 = 0#32 := by
  let y := curve236A3 u v16 x
  let z := curve236A6 u v16 x
  have he : (curve236 u v16 x).localRes 19 =
      u.w 19 - (smallSigma1 (u.w 17) + (edit236 u x y z).w 12 +
        smallSigma0 ((edit236 u x y 0#32).w 4) + (edit236 u x y 0#32).w 3) := rfl
  have hw12 : (edit236 u x y z).w 12 = (edit236 u 0#32 0#32 0#32).w 12 - z :=
    impliedWord_linear_d6_neg (u.coeff 12) (streamHistory (edit236 u 0#32 0#32 0#32).obs 12)
      (historyOf u.target).x7 z he12 h78
  rw [he, hw12]
  simp only [z, y, curve236A6, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc u.w 19 + (-smallSigma1 (u.w 17) + (-(edit236 u 0#32 0#32 0#32).w 12 +
        (smallSigma1 (u.w 17) + (edit236 u 0#32 0#32 0#32).w 12 +
          smallSigma0 ((edit236 u x (curve236A3 u v16 x) 0#32).w 4) +
          (edit236 u x (curve236A3 u v16 x) 0#32).w 3 + -u.w 19)) +
        -smallSigma0 ((edit236 u x (curve236A3 u v16 x) 0#32).w 4) +
        -(edit236 u x (curve236A3 u v16 x) 0#32).w 3)
      = (u.w 19 + -u.w 19) + (smallSigma1 (u.w 17) + -smallSigma1 (u.w 17)) +
        ((edit236 u 0#32 0#32 0#32).w 12 + -(edit236 u 0#32 0#32 0#32).w 12) +
        (smallSigma0 ((edit236 u x (curve236A3 u v16 x) 0#32).w 4) +
          -smallSigma0 ((edit236 u x (curve236A3 u v16 x) 0#32).w 4)) +
        ((edit236 u x (curve236A3 u v16 x) 0#32).w 3 +
          -(edit236 u x (curve236A3 u v16 x) 0#32).w 3) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

/-- **BREAKTHROUGH (Angle 1 — Zero-Target-Pin 3-Variable 2-of-4 Curve `(a2, a3, a6)`)**:
Unlike ALL 9 two-variable cross-word laws (which solve at most 1 of 4 equations without target pins),
the 3-variable curve `(a2 = x, a3 = curve236A3 u v16 x, a6 = curve236A6 u v16 x)` simultaneously
solves **BOTH `E16 = 0#32` AND `E19 = 0#32` identically for ALL `2^32` values of `x : Word`** across
**ALL `2^256` `initial` states, ALL `2^256` `target` states, ALL `coeff`, and ALL `(a1, a7, a10)`**! -/
theorem curve236_zero_target_pins_solves_e16_and_e19 (coeff : Nat → Word) (initial target : State)
    (a1 a7 a10 : Word) :
    ∃ (u : Unfrozen20) (v16 : Word),
      u.coeff = coeff ∧ u.initial = initial ∧ u.target = target ∧
      (∀ x : Word, (curve236 u v16 x).initial = initial ∧ (curve236 u v16 x).target = target) ∧
      (∀ x : Word, (curve236 u v16 x).localRes 16 = 0#32 ∧ (curve236 u v16 x).localRes 19 = 0#32) := by
  let a5 := ~~~a7
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 a7 + a7)
  let a11 := 0xffffffff#32 - a7 + temp2 a10 a9 a7
  let a12 := temp2 a11 a10 a9 - a7
  let u : Unfrozen20 := ⟨coeff, initial, target, a1, 0#32, 0#32, a7, a5, 0#32, a7, a7, a9, a10, a11, a12⟩
  have h45 : u.a4 = ~~~u.a5 := by
    change a7 = ~~~(~~~a7); exact BitVec.not_not.symm
  have he9 : u.a5 + (u.a9 - (bigSigma0 u.a8 + u.a8)) = 0xffffffff#32 := by
    change a5 + ((0xffffffff#32 - a5 + (bigSigma0 a7 + a7)) - (bigSigma0 a7 + a7)) = 0xffffffff#32
    rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have he12 : u.a8 + (u.a12 - temp2 u.a11 u.a10 u.a9) = 0#32 := by
    change a7 + ((temp2 a11 a10 a9 - a7) - temp2 a11 a10 a9) = 0#32
    simp only [BitVec.sub_eq_add_neg]
    calc a7 + (temp2 a11 a10 a9 + -a7 + -temp2 a11 a10 a9)
        = (a7 + -a7) + (temp2 a11 a10 a9 + -temp2 a11 a10 a9) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  let v16 := u.w 16 - (smallSigma1 (u.w 14) + (edit236 u 0#32 0#32 0#32).w 9 + u.w 0)
  refine ⟨u, v16, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun x => ⟨?_, curve236_e19_zero u v16 x rfl he12⟩⟩
  rw [curve236_e16_constant u v16 x rfl rfl h45 he9]
  simp only [v16, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc u.w 16 + (-smallSigma1 (u.w 14) + -(edit236 u 0#32 0#32 0#32).w 9 +
        (-u.w 16 + (smallSigma1 (u.w 14) + (edit236 u 0#32 0#32 0#32).w 9 + u.w 0)) + -u.w 0)
      = (u.w 16 + -u.w 16) + (smallSigma1 (u.w 14) + -smallSigma1 (u.w 14)) +
        ((edit236 u 0#32 0#32 0#32).w 9 + -(edit236 u 0#32 0#32 0#32).w 9) + (u.w 0 + -u.w 0) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

/-- Along `curve236`, `a6` is ALSO killed in `W[11]` (`e11 = 0xffffffff, a5 = ~~~a7`), so `E18`
collapses to `const - (smallSigma0 (W[3](x, f(x))) + W[2](x, f(x)))`. -/
theorem curve236_e18_two_word_collapse (u : Unfrozen20) (v16 x : Word)
    (h57 : u.a5 = ~~~u.a7) (he11 : u.a7 + (u.a11 - temp2 u.a10 u.a9 u.a8) = 0xffffffff#32) :
    (curve236 u v16 x).localRes 18 =
      u.w 18 - (smallSigma1 (u.w 16) + (edit236 u 0#32 0#32 0#32).w 11 +
        smallSigma0 ((edit236 u x (curve236A3 u v16 x) 0#32).w 3) +
        (edit236 u x (curve236A3 u v16 x) 0#32).w 2) := by
  have he : (curve236 u v16 x).localRes 18 =
      u.w 18 - (smallSigma1 (u.w 16) + (curve236 u v16 x).w 11 +
        smallSigma0 ((edit236 u x (curve236A3 u v16 x) 0#32).w 3) +
        (edit236 u x (curve236A3 u v16 x) 0#32).w 2) := rfl
  have hw11 : (curve236 u v16 x).w 11 = (edit236 u 0#32 0#32 0#32).w 11 :=
    impliedWord_kill_d5_comp (u.coeff 11) (streamHistory (edit236 u 0#32 0#32 0#32).obs 11)
      u.a12 (curve236A6 u v16 x) he11 h57
  rw [he, hw11]

/-- Universal bit-6 flip of `W[2]` along `curve236` under `x ↦ x ^^^ msb` (forcing `s0(W[3])` to
match a bit-6 flip if `E18` were invariant). -/
theorem curve236_e18_w2_bit6_flip (u : Unfrozen20) (v16 x : Word) :
    ((edit236 u (x ^^^ msb) (curve236A3 u v16 (x ^^^ msb)) 0#32).w 2).setWidth 6 =
      ((edit236 u x (curve236A3 u v16 x) 0#32).w 2).setWidth 6 ∧
    ((edit236 u (x ^^^ msb) (curve236A3 u v16 (x ^^^ msb)) 0#32).w 2).getLsbD 6 =
      !((edit236 u x (curve236A3 u v16 x) 0#32).w 2).getLsbD 6 := by
  let b1 := (edit236 u 0#32 0#32 0#32).w 1
  have hxb : (x ^^^ msb) + b1 = (x + b1) ^^^ msb := by rw [← add_msb_eq_xor, ← add_msb_eq_xor]; ac_rfl
  have hf7 : (curve236A3 u v16 (x ^^^ msb)).setWidth 7 = (curve236A3 u v16 x).setWidth 7 := by
    have hsub := sub_flip_preserve_right (k := 13) (by decide) (setWidth_xor_msb x 14 (by decide))
      (smallSigma0_xor_msb_flip13 (x + b1)).1 (smallSigma0_xor_msb_flip13 (x + b1)).2
    have h13 := (add_flip_preserve (k := 13) (by decide) hsub.1 hsub.2 (rfl : v16.setWidth 14 = _)).1
    have h13' : (curve236A3 u v16 (x ^^^ msb)).setWidth 13 = (curve236A3 u v16 x).setWidth 13 := by
      simp only [curve236A3]
      change (((x ^^^ msb) - smallSigma0 ((x ^^^ msb) + b1) + v16).setWidth 13) =
        ((x - smallSigma0 (x + b1) + v16).setWidth 13)
      rw [hxb]; exact h13
    exact setWidth_le_of_setWidth (by omega : 7 ≤ 13) h13'
  have hd0 := impliedWord_msb_d0_flip6 (u.coeff 2) (streamHistory (edit236 u x 0#32 0#32).obs 2) 0#32
  have hw2 (z y : Word) : (edit236 u z y 0#32).w 2 =
      y + impliedWord (u.coeff 2) (streamHistory (edit236 u z 0#32 0#32).obs 2) 0#32 := by
    change impliedWord (u.coeff 2) (streamHistory (edit236 u z 0#32 0#32).obs 2) y = _
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
  have hhist : streamHistory (edit236 u (x ^^^ msb) 0#32 0#32).obs 2 =
      { streamHistory (edit236 u x 0#32 0#32).obs 2 with
        x0 := (streamHistory (edit236 u x 0#32 0#32).obs 2).x0 ^^^ msb } := rfl
  rw [hw2, hw2, hhist]
  simpa only [BitVec.add_comm] using add_flip_preserve (k := 6) (by omega) hd0.1 hd0.2 hf7

/-- On the canonical zero-IV / zero-target instance, `curve236` solves `E16 = 0` and `E19 = 0`
identically while breaking BOTH `E17` and `E18` (showing it stops at 2 of 4 equations). -/
theorem curve236_canonical_breaks_e17_and_e18 :
    let zeroState : State := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    let a5 := ~~~(0#32 : Word)
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 0#32 + 0#32)
    let a11 := 0xffffffff#32 - 0#32 + temp2 0#32 a9 0#32
    let a12 := temp2 a11 0#32 a9 - 0#32
    let u : Unfrozen20 := ⟨fun _ => 0#32, zeroState, zeroState,
      0#32, 0#32, 0#32, 0#32, a5, 0#32, 0#32, 0#32, a9, 0#32, a11, a12⟩
    let v16 := u.w 16 - (smallSigma1 (u.w 14) + (edit236 u 0#32 0#32 0#32).w 9 + u.w 0)
    (curve236 u v16 msb).localRes 17 ≠ (curve236 u v16 0#32).localRes 17 ∧
    (curve236 u v16 msb).localRes 18 ≠ (curve236 u v16 0#32).localRes 18 := by
  decide

/-! ## Section 3: Universal 12-Vertex Hamiltonian Non-Separability & Wagner 4-List Cut Barrier -/

/-! ### 3A. Master Shift-Non-Additivity Engine (`smallSigma0` and `smallSigma1`) -/

private def mul2 : Nat → Word → Word
  | 0, x => x
  | m + 1, x => mul2 m x + mul2 m x

private theorem mul2_toNat (m : Nat) (x : Word) :
    (mul2 m x).toNat = (2 ^ m * x.toNat) % 2 ^ 32 := by
  induction m with
  | zero =>
    simp only [mul2, Nat.pow_zero, Nat.one_mul]
    exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ m ih =>
    simp only [mul2, BitVec.toNat_add, ih, Nat.add_mod_mod, Nat.mod_add_mod]
    have h2 : 2 ^ (m + 1) * x.toNat = 2 ^ m * x.toNat + 2 ^ m * x.toNat := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    rw [h2]

private theorem nat_factor_pow2_aux :
    ∀ (fuel n : Nat), n ≤ fuel → 0 < n → n < 2 ^ 32 →
      ∃ k q : Nat, k < 32 ∧ n = 2 ^ k * (2 * q + 1)
  | 0, n, hle, hpos, _ => by omega
  | fuel + 1, n, hle, hpos, hlt => by
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n / 2, by omega, by omega⟩
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_le : n / 2 ≤ fuel := by omega
      rcases nat_factor_pow2_aux fuel (n / 2) hhalf_le hhalf_pos (by omega) with ⟨k, q, _, hfact⟩
      have hn : n = 2 ^ (k + 1) * (2 * q + 1) := by
        have h1 : n = 2 * (n / 2) := by omega
        rw [h1, hfact, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
      have hk1 : k + 1 < 32 := by
        by_cases hlt32 : k + 1 < 32
        · exact hlt32
        · have hpow : 2 ^ 32 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hmul : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * (2 * q + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega
      exact ⟨k + 1, q, hk1, hn⟩

private theorem nat_factor_pow2 (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 32) :
    ∃ k q : Nat, k < 32 ∧ n = 2 ^ k * (2 * q + 1) :=
  nat_factor_pow2_aux n n (Nat.le_refl n) hpos hlt

private theorem exists_mul2_eq_msb (d : Word) (hd : d ≠ 0#32) :
    ∃ m : Nat, mul2 m d = msb := by
  have hpos : 0 < d.toNat := by
    by_cases h0 : d.toNat = 0
    · exfalso; apply hd; apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_ofNat] using h0
    · omega
  rcases nat_factor_pow2 d.toNat hpos d.isLt with ⟨k, q, hk, hfact⟩
  refine ⟨31 - k, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [mul2_toNat, hfact]
  have hpow : 2 ^ (31 - k) * (2 ^ k * (2 * q + 1)) = 2 ^ 31 + 2 ^ 32 * q := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 31 - k + k = 31 by omega, Nat.mul_add, Nat.mul_one]
    have : 2 ^ 31 * (2 * q) = 2 ^ 32 * q := by
      rw [← Nat.mul_assoc, show 2 ^ 31 * 2 = 2 ^ 32 by decide]
    rw [this, Nat.add_comm]
  rw [hpow, Nat.add_mul_mod_self_left]
  decide

/-- **Master Shift-Non-Additivity Lemma**: for ANY `σ : Word → Word` with `σ 0 = 0` and
`σ msb + σ msb ≠ 0`, and ANY distinct offsets `A ≠ B`, the map `(x, y) ↦ σ (y + x)` has a nonzero
mixed second difference across `x ∈ {A, B}`. -/
theorem sigma_shift_mixedDiff2_ne_zero (σ : Word → Word)
    (h0 : σ 0#32 = 0#32) (h2msb : σ msb + σ msb ≠ 0#32)
    {A B : Word} (hAB : A ≠ B) :
    ∃ y0 y1 : Word, mixedDiff2 (fun x y => σ (y + x)) A B y0 y1 ≠ 0#32 := by
  apply Classical.byContradiction
  intro hall
  have hzero : ∀ y0 y1 : Word, mixedDiff2 (fun x y => σ (y + x)) A B y0 y1 = 0#32 := by
    intro y0 y1
    apply Classical.byContradiction
    intro hne
    exact hall ⟨y0, y1, hne⟩
  let d : Word := B - A
  have hd : d ≠ 0#32 := by
    intro h
    apply hAB
    have h1 := BitVec.sub_eq_iff_eq_add.mp h
    simpa only [BitVec.zero_add] using h1.symm
  have hadd : ∀ z : Word, σ (z + d) = σ z + σ d := by
    intro z
    have hz := hzero (-A) (z - A)
    simp only [mixedDiff2] at hz
    have h1 : -A + A = 0#32 := BitVec.add_left_neg A
    have h2 : -A + B = d := by simp only [d, BitVec.sub_eq_add_neg]; ac_rfl
    have h3 : (z - A) + A = z := BitVec.sub_add_cancel z A
    have h4 : (z - A) + B = z + d := by simp only [d, BitVec.sub_eq_add_neg]; ac_rfl
    rw [h1, h2, h3, h4, h0, BitVec.add_zero] at hz
    have h5 : σ (z + d) - (σ d + σ z) = 0#32 := by
      simpa only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc] using hz
    have h6 := BitVec.sub_eq_iff_eq_add.mp h5
    simpa only [BitVec.zero_add, BitVec.add_comm] using h6
  have hmul : ∀ (m : Nat) (x : Word), σ (x + mul2 m d) = σ x + mul2 m (σ d) := by
    intro m
    induction m with
    | zero => intro x; exact hadd x
    | succ m ih =>
      intro x
      simp only [mul2]
      rw [← BitVec.add_assoc, ih, ih, BitVec.add_assoc]
  rcases exists_mul2_eq_msb d hd with ⟨m, hm⟩
  have hmsbeq : mul2 m (σ d) = σ msb := by
    have h := hmul m 0#32
    rw [BitVec.zero_add, h0, BitVec.zero_add, hm] at h
    exact h.symm
  have hcontra := hmul m msb
  rw [hm, hmsbeq] at hcontra
  have hmsb2 : msb + msb = 0#32 := by decide
  rw [hmsb2, h0] at hcontra
  exact h2msb hcontra.symm

theorem smallSigma0_shift_mixedDiff2_ne_zero {A B : Word} (hAB : A ≠ B) :
    ∃ y0 y1 : Word, mixedDiff2 (fun x y => smallSigma0 (y + x)) A B y0 y1 ≠ 0#32 :=
  sigma_shift_mixedDiff2_ne_zero smallSigma0 (by decide) (by decide) hAB

theorem smallSigma1_shift_mixedDiff2_ne_zero {A B : Word} (hAB : A ≠ B) :
    ∃ y0 y1 : Word, mixedDiff2 (fun x y => smallSigma1 (y + x)) A B y0 y1 ≠ 0#32 :=
  sigma_shift_mixedDiff2_ne_zero smallSigma1 (by decide) (by decide) hAB

private theorem smallSigma1_neg_shift_mixedDiff2_ne_zero {A B : Word} (hAB : A ≠ B) :
    ∃ y0 y1 : Word, mixedDiff2 (fun x y => smallSigma1 (-y + x)) A B y0 y1 ≠ 0#32 := by
  rcases smallSigma1_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  exact ⟨-y0, -y1, by simpa only [mixedDiff2, BitVec.neg_neg] using hne⟩

/-! ### 3B. Master `(d = 4, d = 0)` Bit-7 Coupling Engine -/

private theorem double_sub_bit7_of_flip6 {a b : Word}
    (h6 : a.setWidth 6 = b.setWidth 6) (hf : a.getLsbD 6 = !b.getLsbD 6) :
    (((a - b) + (a - b)).toNat / 128) % 2 = 1 := by
  have hmod6 : a.toNat % 64 = b.toNat % 64 := by
    have h := congrArg BitVec.toNat h6
    simpa only [BitVec.toNat_setWidth] using h
  have hbit6 : (a.toNat / 64) % 2 ≠ (b.toNat / 64) % 2 := by
    have ha : a.getLsbD 6 = decide ((a.toNat / 64) % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hb : b.getLsbD 6 = decide ((b.toNat / 64) % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    rw [ha, hb] at hf
    intro heq; rw [heq] at hf; cases decide ((b.toNat / 64) % 2 = 1) <;> simp at hf
  have haLt := a.isLt
  have hbLt := b.isLt
  have hsub : (a - b).toNat = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega
  have hadd : ((a - b) + (a - b)).toNat = ((a - b).toNat + (a - b).toNat) % 2 ^ 32 :=
    BitVec.toNat_add (a - b) (a - b)
  omega

private theorem mixedDiff2_mod256_zero {A1 B1 C0 D0 : Word}
    (hAB : A1.setWidth 8 = B1.setWidth 8) (hCD : C0.setWidth 8 = D0.setWidth 8) :
    (A1 - B1 - C0 + D0).toNat % 256 = 0 := by
  have h1 : A1.toNat % 256 = B1.toNat % 256 := by
    have h := congrArg BitVec.toNat hAB; simpa only [BitVec.toNat_setWidth] using h
  have h2 : C0.toNat % 256 = D0.toNat % 256 := by
    have h := congrArg BitVec.toNat hCD; simpa only [BitVec.toNat_setWidth] using h
  have hA := A1.isLt; have hB := B1.isLt; have hC := C0.isLt; have hD := D0.isLt
  have hs1 : (A1 - B1).toNat = (A1.toNat + (2 ^ 32 - B1.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega
  have hs2 : (A1 - B1 - C0).toNat = ((A1 - B1).toNat + (2 ^ 32 - C0.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub]; omega
  have hs3 : (A1 - B1 - C0 + D0).toNat = ((A1 - B1 - C0).toNat + D0.toNat) % 2 ^ 32 :=
    BitVec.toNat_add (A1 - B1 - C0) D0
  omega

/-- **Master `(d = 4, d = 0)` Bit-7 Coupling Lemma**: for EVERY `(k, h, nxt)` (zero pins!),
`(h.x4, h.x0)` has nonzero `mixedDiff2` in `impliedWord` at `(h.x4, h.x4 ^^^ msb, h.x0, h.x0 ^^^ msb)`. -/
theorem impliedWord_mixedDiff2_d4_d0_ne_zero (k : Word) (h : History) (nxt : Word) :
    mixedDiff2 (fun x y => impliedWord k { h with x4 := x, x0 := y } nxt)
      h.x4 (h.x4 ^^^ msb) h.x0 (h.x0 ^^^ msb) ≠ 0#32 := by
  let eFn (x y : Word) := x + (y - temp2 h.x1 h.x2 h.x3)
  let fFn (x : Word) := h.x5 + (h.x1 - temp2 h.x2 h.x3 x)
  let gFn (x : Word) := h.x6 + (h.x2 - temp2 h.x3 x h.x5)
  have hdecomp : (fun x y => impliedWord k { h with x4 := x, x0 := y } nxt) =
      fun x y =>
        ((nxt - h.x7 - h.x3 + temp2 x h.x5 h.x6 - k) + (-temp2 y h.x1 h.x2)) -
        (bigSigma1 (eFn x y) + choose (eFn x y) (fFn x) (gFn x)) := by
    funext x y
    have hlc : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by ac_rfl
    simp only [impliedWord, temp1Base, stateOf, eFn, fFn, gFn,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
      BitVec.add_comm, hlc, BitVec.add_assoc]
  rw [hdecomp, mixedDiff2_sub, mixedDiff2_add, mixedDiff2_left_only, mixedDiff2_right_only,
    BitVec.add_zero, BitVec.zero_sub, mixedDiff2_add]
  intro hneg
  have hsum :
      mixedDiff2 (fun x y => bigSigma1 (eFn x y)) h.x4 (h.x4 ^^^ msb) h.x0 (h.x0 ^^^ msb) +
      mixedDiff2 (fun x y => choose (eFn x y) (fFn x) (gFn x)) h.x4 (h.x4 ^^^ msb) h.x0 (h.x0 ^^^ msb) =
        0#32 := by
    have := congrArg Neg.neg hneg
    simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  let e0 := eFn h.x4 h.x0
  have he10 : eFn (h.x4 ^^^ msb) h.x0 = e0 ^^^ msb := by
    simp only [eFn, e0]
    rw [← add_msb_eq_xor h.x4, ← add_msb_eq_xor]; ac_rfl
  have he01 : eFn h.x4 (h.x0 ^^^ msb) = e0 ^^^ msb := by
    simp only [eFn, e0]
    rw [← add_msb_eq_xor h.x0, ← add_msb_eq_xor]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have he11 : eFn (h.x4 ^^^ msb) (h.x0 ^^^ msb) = e0 := by
    simp only [eFn, e0]
    rw [← add_msb_eq_xor h.x4, ← add_msb_eq_xor h.x0]
    simp only [BitVec.sub_eq_add_neg]
    have hm2 : msb + msb = 0#32 := by decide
    calc (h.x4 + msb) + ((h.x0 + msb) + -temp2 h.x1 h.x2 h.x3)
        = (msb + msb) + (h.x4 + (h.x0 + -temp2 h.x1 h.x2 h.x3)) := by ac_rfl
      _ = h.x4 + (h.x0 + -temp2 h.x1 h.x2 h.x3) := by rw [hm2, BitVec.zero_add]
  have hS1_eq :
      mixedDiff2 (fun x y => bigSigma1 (eFn x y)) h.x4 (h.x4 ^^^ msb) h.x0 (h.x0 ^^^ msb) =
        (bigSigma1 e0 - bigSigma1 (e0 ^^^ msb)) + (bigSigma1 e0 - bigSigma1 (e0 ^^^ msb)) := by
    simp only [mixedDiff2, he11, he10, he01, BitVec.sub_eq_add_neg]; ac_rfl
  have hU_bit7 :
      ((mixedDiff2 (fun x y => bigSigma1 (eFn x y)) h.x4 (h.x4 ^^^ msb) h.x0 (h.x0 ^^^ msb)).toNat / 128) % 2 = 1 := by
    rw [hS1_eq]
    have hfl := bigSigma1_xor_msb_flip6 e0
    exact double_sub_bit7_of_flip6 hfl.1.symm (by rw [hfl.2, Bool.not_not])
  have hV_mod :
      (mixedDiff2 (fun x y => choose (eFn x y) (fFn x) (gFn x)) h.x4 (h.x4 ^^^ msb) h.x0 (h.x0 ^^^ msb)).toNat % 256 = 0 := by
    simp only [mixedDiff2, he11, he10, he01]
    have he8 : (e0 ^^^ msb).setWidth 8 = e0.setWidth 8 := setWidth_xor_msb e0 8 (by omega)
    exact mixedDiff2_mod256_zero
      (setWidth_choose_congr (by omega) he8.symm rfl rfl)
      (setWidth_choose_congr (by omega) he8 rfl rfl)
  have hsum_nat := congrArg BitVec.toNat hsum
  rw [BitVec.toNat_add] at hsum_nat
  simp only [BitVec.toNat_ofNat] at hsum_nat
  omega

/-! ### 3C. Indexing `a1..a12`, Exact `AddSep4`, and All 11 Universal Coupling Edges -/

def setVar (u : Unfrozen20) (idx : Fin 12) (val : Word) : Unfrozen20 :=
  match idx.val with
  | 0 => { u with a1 := val }
  | 1 => { u with a2 := val }
  | 2 => { u with a3 := val }
  | 3 => { u with a4 := val }
  | 4 => { u with a5 := val }
  | 5 => { u with a6 := val }
  | 6 => { u with a7 := val }
  | 7 => { u with a8 := val }
  | 8 => { u with a9 := val }
  | 9 => { u with a10 := val }
  | 10 => { u with a11 := val }
  | _ => { u with a12 := val }

def setVar2 (u : Unfrozen20) (p q : Fin 12) (x y : Word) : Unfrozen20 :=
  setVar (setVar u p x) q y

/-- Exact 4-equation additive separability predicate on `Unfrozen20`: `(a_{p+1}, a_{q+1})` has
identically zero mixed second difference across ALL 4 equations `{E16, E17, E18, E19}`. -/
def AddSep4 (u : Unfrozen20) (p q : Fin 12) : Prop :=
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 16) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 17) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 18) x0 x1 y0 y1 = 0#32) ∧
  (∀ x0 x1 y0 y1, mixedDiff2 (fun x y => (setVar2 u p q x y).localRes 19) x0 x1 y0 y1 = 0#32)

private theorem mixedDiff2_swap (F : Word → Word → Word) (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun y x => F x y) y0 y1 x0 x1 = mixedDiff2 F x0 x1 y0 y1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg]; ac_rfl

private theorem addSep4_symm_of_comm {u : Unfrozen20} {p q : Fin 12}
    (hcomm : ∀ x y, setVar2 u p q x y = setVar2 u q p y x) (h : AddSep4 u p q) :
    AddSep4 u q p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0 x1 y0 y1
    have h1 := h.1 y0 y1 x0 x1
    rwa [← mixedDiff2_swap, show (fun y x => (setVar2 u p q x y).localRes 16) =
      (fun y x => (setVar2 u q p y x).localRes 16) from funext fun y => funext fun x => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1
    have h1 := h.2.1 y0 y1 x0 x1
    rwa [← mixedDiff2_swap, show (fun y x => (setVar2 u p q x y).localRes 17) =
      (fun y x => (setVar2 u q p y x).localRes 17) from funext fun y => funext fun x => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1
    have h1 := h.2.2.1 y0 y1 x0 x1
    rwa [← mixedDiff2_swap, show (fun y x => (setVar2 u p q x y).localRes 18) =
      (fun y x => (setVar2 u q p y x).localRes 18) from funext fun y => funext fun x => by rw [hcomm]] at h1
  · intro x0 x1 y0 y1
    have h1 := h.2.2.2 y0 y1 x0 x1
    rwa [← mixedDiff2_swap, show (fun y x => (setVar2 u p q x y).localRes 19) =
      (fun y x => (setVar2 u q p y x).localRes 19) from funext fun y => funext fun x => by rw [hcomm]] at h1

private theorem mixedDiff2_five_only_B {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hC : mixedDiff2 C x0 x1 y0 y1 = 0#32)
    (hD : mixedDiff2 D x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 B x0 x1 y0 y1 := by
  rw [mixedDiff2_sub, mixedDiff2_add, mixedDiff2_add, mixedDiff2_add, hA, hC, hD, hE]
  simp only [BitVec.add_zero, BitVec.zero_sub]

private theorem mixedDiff2_five_only_C {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hB : mixedDiff2 B x0 x1 y0 y1 = 0#32)
    (hD : mixedDiff2 D x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 C x0 x1 y0 y1 := by
  rw [mixedDiff2_sub, mixedDiff2_add, mixedDiff2_add, mixedDiff2_add, hA, hB, hD, hE]
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]

private theorem mixedDiff2_five_only_D {A B C D E : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (hA : mixedDiff2 A x0 x1 y0 y1 = 0#32) (hB : mixedDiff2 B x0 x1 y0 y1 = 0#32)
    (hC : mixedDiff2 C x0 x1 y0 y1 = 0#32) (hE : mixedDiff2 E x0 x1 y0 y1 = 0#32) :
    mixedDiff2 (fun x y => A x y - (B x y + C x y + D x y + E x y)) x0 x1 y0 y1 =
      -mixedDiff2 D x0 x1 y0 y1 := by
  rw [mixedDiff2_sub, mixedDiff2_add, mixedDiff2_add, mixedDiff2_add, hA, hB, hC, hE]
  simp only [BitVec.zero_add, BitVec.add_zero, BitVec.zero_sub]

private theorem neg_ne_zero_of_ne_zero {w : Word} (h : w ≠ 0#32) : -w ≠ 0#32 := by
  intro hn
  apply h
  have := congrArg Neg.neg hn
  simpa only [BitVec.neg_neg, BitVec.neg_zero] using this

private theorem impliedWord_linear_nxt (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem impliedWord_linear_x7 (k : Word) (h : History) (nxt z : Word) :
    impliedWord k { h with x7 := z } nxt = -z + impliedWord k { h with x7 := 0#32 } nxt := by
  rw [impliedWord_oldest k { h with x7 := 0#32 } nxt z]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

/-- Edge 1: `(a1, a2)` universally coupled in `E16` via `smallSigma0 (W[1])`. -/
theorem coupled_a1_a2 (u : Unfrozen20) : ¬ AddSep4 u ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro hsep
  let h1 (x : Word) : History := { streamHistory u.obs 1 with x0 := x }
  let f (x : Word) : Word := impliedWord (u.coeff 1) (h1 x) 0#32
  have hAB : f u.a1 ≠ f (u.a1 ^^^ msb) := by
    have hfl := impliedWord_msb_d0_flip6 (u.coeff 1) (streamHistory u.obs 1) 0#32
    exact (ne_of_flip_at hfl.2).symm
  rcases smallSigma0_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := hsep.1 u.a1 (u.a1 ^^^ msb) y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).localRes 16)
      u.a1 (u.a1 ^^^ msb) y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + f x)) u.a1 (u.a1 ^^^ msb) y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).localRes 16) =
        fun x y =>
          u.w 16 - (smallSigma1 (u.w 14) + (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ 0#32 y).w 9 +
            smallSigma0 (y + f x) + (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x 0#32).w 0) := by
      funext x y
      have he : (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x y).localRes 16 =
          u.w 16 - (smallSigma1 (u.w 14) + (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ 0#32 y).w 9 +
            smallSigma0 (impliedWord (u.coeff 1) (h1 x) y) +
            (setVar2 u ⟨0, by decide⟩ ⟨1, by decide⟩ x 0#32).w 0) := rfl
      rw [he, impliedWord_linear_nxt (u.coeff 1) (h1 x) y]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const ..) (mixedDiff2_const ..)
      (mixedDiff2_right_only ..) (mixedDiff2_left_only ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-- Edge 2: `(a2, a3)` universally coupled in `E17` via `smallSigma0 (W[2])`. -/
theorem coupled_a2_a3 (u : Unfrozen20) : ¬ AddSep4 u ⟨1, by decide⟩ ⟨2, by decide⟩ := by
  intro hsep
  let h2 (x : Word) : History := { streamHistory u.obs 2 with x0 := x }
  let f (x : Word) : Word := impliedWord (u.coeff 2) (h2 x) 0#32
  have hAB : f u.a2 ≠ f (u.a2 ^^^ msb) := by
    have hfl := impliedWord_msb_d0_flip6 (u.coeff 2) (streamHistory u.obs 2) 0#32
    exact (ne_of_flip_at hfl.2).symm
  rcases smallSigma0_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := hsep.2.1 u.a2 (u.a2 ^^^ msb) y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).localRes 17)
      u.a2 (u.a2 ^^^ msb) y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + f x)) u.a2 (u.a2 ^^^ msb) y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).localRes 17) =
        fun x y =>
          u.w 17 - (smallSigma1 (u.w 15) + (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ 0#32 y).w 10 +
            smallSigma0 (y + f x) + (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1) := by
      funext x y
      have he : (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x y).localRes 17 =
          u.w 17 - (smallSigma1 (u.w 15) + (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ 0#32 y).w 10 +
            smallSigma0 (impliedWord (u.coeff 2) (h2 x) y) +
            (setVar2 u ⟨1, by decide⟩ ⟨2, by decide⟩ x 0#32).w 1) := rfl
      rw [he, impliedWord_linear_nxt (u.coeff 2) (h2 x) y]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const ..) (mixedDiff2_const ..)
      (mixedDiff2_right_only ..) (mixedDiff2_left_only ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-- Edge 3: `(a3, a4)` universally coupled in `E18` via `smallSigma0 (W[3])`. -/
theorem coupled_a3_a4 (u : Unfrozen20) : ¬ AddSep4 u ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  intro hsep
  let h3 (x : Word) : History := { streamHistory u.obs 3 with x0 := x }
  let f (x : Word) : Word := impliedWord (u.coeff 3) (h3 x) 0#32
  have hAB : f u.a3 ≠ f (u.a3 ^^^ msb) := by
    have hfl := impliedWord_msb_d0_flip6 (u.coeff 3) (streamHistory u.obs 3) 0#32
    exact (ne_of_flip_at hfl.2).symm
  rcases smallSigma0_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := hsep.2.2.1 u.a3 (u.a3 ^^^ msb) y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).localRes 18)
      u.a3 (u.a3 ^^^ msb) y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + f x)) u.a3 (u.a3 ^^^ msb) y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).localRes 18) =
        fun x y =>
          u.w 18 - (smallSigma1 (u.w 16) + (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ 0#32 y).w 11 +
            smallSigma0 (y + f x) + (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2) := by
      funext x y
      have he : (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x y).localRes 18 =
          u.w 18 - (smallSigma1 (u.w 16) + (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ 0#32 y).w 11 +
            smallSigma0 (impliedWord (u.coeff 3) (h3 x) y) +
            (setVar2 u ⟨2, by decide⟩ ⟨3, by decide⟩ x 0#32).w 2) := rfl
      rw [he, impliedWord_linear_nxt (u.coeff 3) (h3 x) y]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const ..) (mixedDiff2_const ..)
      (mixedDiff2_right_only ..) (mixedDiff2_left_only ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-- Edge 4: `(a4, a5)` universally coupled in `E19` via `smallSigma0 (W[4])`. -/
theorem coupled_a4_a5 (u : Unfrozen20) : ¬ AddSep4 u ⟨3, by decide⟩ ⟨4, by decide⟩ := by
  intro hsep
  let h4 (x : Word) : History := { streamHistory u.obs 4 with x0 := x }
  let f (x : Word) : Word := impliedWord (u.coeff 4) (h4 x) 0#32
  have hAB : f u.a4 ≠ f (u.a4 ^^^ msb) := by
    have hfl := impliedWord_msb_d0_flip6 (u.coeff 4) (streamHistory u.obs 4) 0#32
    exact (ne_of_flip_at hfl.2).symm
  rcases smallSigma0_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := hsep.2.2.2 u.a4 (u.a4 ^^^ msb) y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).localRes 19)
      u.a4 (u.a4 ^^^ msb) y0 y1 =
      -mixedDiff2 (fun x y => smallSigma0 (y + f x)) u.a4 (u.a4 ^^^ msb) y0 y1 := by
    have hfun : (fun x y => (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).localRes 19) =
        fun x y =>
          u.w 19 - (smallSigma1 (u.w 17) + (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 12 +
            smallSigma0 (y + f x) + (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) := by
      funext x y
      have he : (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x y).localRes 19 =
          u.w 19 - (smallSigma1 (u.w 17) + (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ 0#32 y).w 12 +
            smallSigma0 (impliedWord (u.coeff 4) (h4 x) y) +
            (setVar2 u ⟨3, by decide⟩ ⟨4, by decide⟩ x 0#32).w 3) := rfl
      rw [he, impliedWord_linear_nxt (u.coeff 4) (h4 x) y]
    rw [hfun]
    exact mixedDiff2_five_only_D (mixedDiff2_const ..) (mixedDiff2_const ..)
      (mixedDiff2_right_only ..) (mixedDiff2_left_only ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-- Edge 5: `(a5, a9)` universally coupled in `E16` via `(d=4, d=0)` bit-7 flip in `W[9]`. -/
theorem coupled_a5_a9 (u : Unfrozen20) : ¬ AddSep4 u ⟨4, by decide⟩ ⟨8, by decide⟩ := by
  intro hsep
  have h0 := hsep.1 u.a5 (u.a5 ^^^ msb) u.a9 (u.a9 ^^^ msb)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ x y).localRes 16)
      u.a5 (u.a5 ^^^ msb) u.a9 (u.a9 ^^^ msb) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 9) { streamHistory u.obs 9 with x4 := x, x0 := y } u.a10)
        u.a5 (u.a5 ^^^ msb) u.a9 (u.a9 ^^^ msb) := by
    have hfun : (fun x y => (setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ x y).localRes 16) =
        fun x y =>
          (setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 16 -
            (smallSigma1 ((setVar2 u ⟨4, by decide⟩ ⟨8, by decide⟩ 0#32 y).w 14) +
              impliedWord (u.coeff 9) { streamHistory u.obs 9 with x4 := x, x0 := y } u.a10 +
              smallSigma0 (u.w 1) + u.w 0) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only ..) (mixedDiff2_right_only ..)
      (mixedDiff2_const ..) (mixedDiff2_const ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 9) (streamHistory u.obs 9) u.a10) h0

/-- Edge 6: `(a6, a10)` universally coupled in `E17` via `(d=4, d=0)` bit-7 flip in `W[10]`. -/
theorem coupled_a6_a10 (u : Unfrozen20) : ¬ AddSep4 u ⟨5, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep
  have h0 := hsep.2.1 u.a6 (u.a6 ^^^ msb) u.a10 (u.a10 ^^^ msb)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ x y).localRes 17)
      u.a6 (u.a6 ^^^ msb) u.a10 (u.a10 ^^^ msb) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 10) { streamHistory u.obs 10 with x4 := x, x0 := y } u.a11)
        u.a6 (u.a6 ^^^ msb) u.a10 (u.a10 ^^^ msb) := by
    have hfun : (fun x y => (setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ x y).localRes 17) =
        fun x y =>
          (setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 17 -
            (smallSigma1 ((setVar2 u ⟨5, by decide⟩ ⟨9, by decide⟩ 0#32 y).w 15) +
              impliedWord (u.coeff 10) { streamHistory u.obs 10 with x4 := x, x0 := y } u.a11 +
              smallSigma0 (u.w 2) + u.w 1) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only ..) (mixedDiff2_right_only ..)
      (mixedDiff2_const ..) (mixedDiff2_const ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 10) (streamHistory u.obs 10) u.a11) h0

/-- Edge 7: `(a7, a11)` universally coupled in `E18` via `(d=4, d=0)` bit-7 flip in `W[11]`. -/
theorem coupled_a7_a11 (u : Unfrozen20) : ¬ AddSep4 u ⟨6, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep
  have h0 := hsep.2.2.1 u.a7 (u.a7 ^^^ msb) u.a11 (u.a11 ^^^ msb)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ x y).localRes 18)
      u.a7 (u.a7 ^^^ msb) u.a11 (u.a11 ^^^ msb) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 11) { streamHistory u.obs 11 with x4 := x, x0 := y } u.a12)
        u.a7 (u.a7 ^^^ msb) u.a11 (u.a11 ^^^ msb) := by
    have hfun : (fun x y => (setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ x y).localRes 18) =
        fun x y =>
          (setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 18 -
            (smallSigma1 ((setVar2 u ⟨6, by decide⟩ ⟨10, by decide⟩ 0#32 y).w 16) +
              impliedWord (u.coeff 11) { streamHistory u.obs 11 with x4 := x, x0 := y } u.a12 +
              smallSigma0 (u.w 3) + u.w 2) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only ..) (mixedDiff2_right_only ..)
      (mixedDiff2_const ..) (mixedDiff2_const ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 11) (streamHistory u.obs 11) u.a12) h0

/-- Edge 8: `(a8, a12)` universally coupled in `E19` via `(d=4, d=0)` bit-7 flip in `W[12]`. -/
theorem coupled_a8_a12 (u : Unfrozen20) : ¬ AddSep4 u ⟨7, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep
  have h0 := hsep.2.2.2 u.a8 (u.a8 ^^^ msb) u.a12 (u.a12 ^^^ msb)
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ x y).localRes 19)
      u.a8 (u.a8 ^^^ msb) u.a12 (u.a12 ^^^ msb) =
      -mixedDiff2 (fun x y => impliedWord (u.coeff 12) { streamHistory u.obs 12 with x4 := x, x0 := y } (historyOf u.target).x7)
        u.a8 (u.a8 ^^^ msb) u.a12 (u.a12 ^^^ msb) := by
    have hfun : (fun x y => (setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ x y).localRes 19) =
        fun x y =>
          (setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 19 -
            (smallSigma1 ((setVar2 u ⟨7, by decide⟩ ⟨11, by decide⟩ 0#32 y).w 17) +
              impliedWord (u.coeff 12) { streamHistory u.obs 12 with x4 := x, x0 := y } (historyOf u.target).x7 +
              smallSigma0 (u.w 4) + u.w 3) := by
      funext x y; rfl
    rw [hfun]
    exact mixedDiff2_five_only_C (mixedDiff2_right_only ..) (mixedDiff2_right_only ..)
      (mixedDiff2_const ..) (mixedDiff2_const ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero (impliedWord_mixedDiff2_d4_d0_ne_zero (u.coeff 12) (streamHistory u.obs 12) (historyOf u.target).x7) h0

/-- Edge 9: `(a7, a10)` universally coupled in `E16` via `smallSigma1 (W[14])`. -/
theorem coupled_a7_a10 (u : Unfrozen20) : ¬ AddSep4 u ⟨6, by decide⟩ ⟨9, by decide⟩ := by
  intro hsep
  have hsep' := addSep4_symm_of_comm (fun _ _ => rfl) hsep
  let h14 (x : Word) : History := { streamHistory u.obs 14 with x4 := x, x7 := 0#32 }
  let f (x : Word) : Word := impliedWord (u.coeff 14) (h14 x) (historyOf u.target).x5
  have hAB : f u.a10 ≠ f (u.a10 ^^^ msb) := by
    have hfl := impliedWord_msb_d4_flip6 (u.coeff 14) (h14 u.a10) (historyOf u.target).x5
    exact (ne_of_flip_at hfl.2).symm
  rcases smallSigma1_neg_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := hsep'.1 u.a10 (u.a10 ^^^ msb) y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨6, by decide⟩ x y).localRes 16)
      u.a10 (u.a10 ^^^ msb) y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (-y + f x)) u.a10 (u.a10 ^^^ msb) y0 y1 := by
    let h9 (y : Word) : History := { streamHistory u.obs 9 with x2 := y }
    have hfun : (fun x y => (setVar2 u ⟨9, by decide⟩ ⟨6, by decide⟩ x y).localRes 16) =
        fun x y =>
          (setVar2 u ⟨9, by decide⟩ ⟨6, by decide⟩ x 0#32).w 16 -
            (smallSigma1 (-y + f x) + impliedWord (u.coeff 9) (h9 y) x +
              smallSigma0 (u.w 1) + u.w 0) := by
      funext x y
      have he : (setVar2 u ⟨9, by decide⟩ ⟨6, by decide⟩ x y).localRes 16 =
          (setVar2 u ⟨9, by decide⟩ ⟨6, by decide⟩ x 0#32).w 16 -
            (smallSigma1 (impliedWord (u.coeff 14) { h14 x with x7 := y } (historyOf u.target).x5) +
              impliedWord (u.coeff 9) (h9 y) x + smallSigma0 (u.w 1) + u.w 0) := rfl
      rw [he, impliedWord_linear_x7 (u.coeff 14) (h14 x) (historyOf u.target).x5 y]
    have hw9sep : mixedDiff2 (fun x y => impliedWord (u.coeff 9) (h9 y) x)
        u.a10 (u.a10 ^^^ msb) y0 y1 = 0#32 :=
      mixedDiff2_eq_zero_of_add_sep
        ⟨fun x => x, fun y => impliedWord (u.coeff 9) (h9 y) 0#32,
          fun x y => impliedWord_linear_nxt (u.coeff 9) (h9 y) x⟩ ..
    rw [hfun]
    exact mixedDiff2_five_only_B (mixedDiff2_left_only ..) hw9sep
      (mixedDiff2_const ..) (mixedDiff2_const ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-- Edge 10: `(a8, a11)` universally coupled in `E17` via `smallSigma1 (W[15])`. -/
theorem coupled_a8_a11 (u : Unfrozen20) : ¬ AddSep4 u ⟨7, by decide⟩ ⟨10, by decide⟩ := by
  intro hsep
  have hsep' := addSep4_symm_of_comm (fun _ _ => rfl) hsep
  let h15 (x : Word) : History := { streamHistory u.obs 15 with x4 := x, x7 := 0#32 }
  let f (x : Word) : Word := impliedWord (u.coeff 15) (h15 x) (historyOf u.target).x4
  have hAB : f u.a11 ≠ f (u.a11 ^^^ msb) := by
    have hfl := impliedWord_msb_d4_flip6 (u.coeff 15) (h15 u.a11) (historyOf u.target).x4
    exact (ne_of_flip_at hfl.2).symm
  rcases smallSigma1_neg_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := hsep'.2.1 u.a11 (u.a11 ^^^ msb) y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨10, by decide⟩ ⟨7, by decide⟩ x y).localRes 17)
      u.a11 (u.a11 ^^^ msb) y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (-y + f x)) u.a11 (u.a11 ^^^ msb) y0 y1 := by
    let h10 (y : Word) : History := { streamHistory u.obs 10 with x2 := y }
    have hfun : (fun x y => (setVar2 u ⟨10, by decide⟩ ⟨7, by decide⟩ x y).localRes 17) =
        fun x y =>
          (setVar2 u ⟨10, by decide⟩ ⟨7, by decide⟩ x 0#32).w 17 -
            (smallSigma1 (-y + f x) + impliedWord (u.coeff 10) (h10 y) x +
              smallSigma0 (u.w 2) + u.w 1) := by
      funext x y
      have he : (setVar2 u ⟨10, by decide⟩ ⟨7, by decide⟩ x y).localRes 17 =
          (setVar2 u ⟨10, by decide⟩ ⟨7, by decide⟩ x 0#32).w 17 -
            (smallSigma1 (impliedWord (u.coeff 15) { h15 x with x7 := y } (historyOf u.target).x4) +
              impliedWord (u.coeff 10) (h10 y) x + smallSigma0 (u.w 2) + u.w 1) := rfl
      rw [he, impliedWord_linear_x7 (u.coeff 15) (h15 x) (historyOf u.target).x4 y]
    have hw10sep : mixedDiff2 (fun x y => impliedWord (u.coeff 10) (h10 y) x)
        u.a11 (u.a11 ^^^ msb) y0 y1 = 0#32 :=
      mixedDiff2_eq_zero_of_add_sep
        ⟨fun x => x, fun y => impliedWord (u.coeff 10) (h10 y) 0#32,
          fun x y => impliedWord_linear_nxt (u.coeff 10) (h10 y) x⟩ ..
    rw [hfun]
    exact mixedDiff2_five_only_B (mixedDiff2_left_only ..) hw10sep
      (mixedDiff2_const ..) (mixedDiff2_const ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-- Edge 11: `(a9, a12)` universally coupled in `E18` via `smallSigma1 (W[16])`. -/
theorem coupled_a9_a12 (u : Unfrozen20) : ¬ AddSep4 u ⟨8, by decide⟩ ⟨11, by decide⟩ := by
  intro hsep
  have hsep' := addSep4_symm_of_comm (fun _ _ => rfl) hsep
  let h16 (x : Word) : History := { streamHistory u.obs 16 with x4 := x, x7 := 0#32 }
  let f (x : Word) : Word := impliedWord (u.coeff 16) (h16 x) (historyOf u.target).x3
  have hAB : f u.a12 ≠ f (u.a12 ^^^ msb) := by
    have hfl := impliedWord_msb_d4_flip6 (u.coeff 16) (h16 u.a12) (historyOf u.target).x3
    exact (ne_of_flip_at hfl.2).symm
  rcases smallSigma1_neg_shift_mixedDiff2_ne_zero hAB with ⟨y0, y1, hne⟩
  have h0 := hsep'.2.2.1 u.a12 (u.a12 ^^^ msb) y0 y1
  have hmd : mixedDiff2 (fun x y => (setVar2 u ⟨11, by decide⟩ ⟨8, by decide⟩ x y).localRes 18)
      u.a12 (u.a12 ^^^ msb) y0 y1 =
      -mixedDiff2 (fun x y => smallSigma1 (-y + f x)) u.a12 (u.a12 ^^^ msb) y0 y1 := by
    let h11 (y : Word) : History := { streamHistory u.obs 11 with x2 := y }
    have hfun : (fun x y => (setVar2 u ⟨11, by decide⟩ ⟨8, by decide⟩ x y).localRes 18) =
        fun x y =>
          (setVar2 u ⟨11, by decide⟩ ⟨8, by decide⟩ x 0#32).w 18 -
            (smallSigma1 (-y + f x) + impliedWord (u.coeff 11) (h11 y) x +
              smallSigma0 (u.w 3) + u.w 2) := by
      funext x y
      have he : (setVar2 u ⟨11, by decide⟩ ⟨8, by decide⟩ x y).localRes 18 =
          (setVar2 u ⟨11, by decide⟩ ⟨8, by decide⟩ x 0#32).w 18 -
            (smallSigma1 (impliedWord (u.coeff 16) { h16 x with x7 := y } (historyOf u.target).x3) +
              impliedWord (u.coeff 11) (h11 y) x + smallSigma0 (u.w 3) + u.w 2) := rfl
      rw [he, impliedWord_linear_x7 (u.coeff 16) (h16 x) (historyOf u.target).x3 y]
    have hw11sep : mixedDiff2 (fun x y => impliedWord (u.coeff 11) (h11 y) x)
        u.a12 (u.a12 ^^^ msb) y0 y1 = 0#32 :=
      mixedDiff2_eq_zero_of_add_sep
        ⟨fun x => x, fun y => impliedWord (u.coeff 11) (h11 y) 0#32,
          fun x y => impliedWord_linear_nxt (u.coeff 11) (h11 y) x⟩ ..
    rw [hfun]
    exact mixedDiff2_five_only_B (mixedDiff2_left_only ..) hw11sep
      (mixedDiff2_const ..) (mixedDiff2_const ..)
  rw [hmd] at h0
  exact neg_ne_zero_of_ne_zero hne h0

/-! ### 3D. 12-Vertex Hamiltonian Path & Exact `k - 1` Pin Lower Bound for Wagner Splits -/

/-- Explicit 12-vertex Hamiltonian path covering ALL 12 free words `a1..a12`:
`a1 - a2 - a3 - a4 - a5 - a9 - a12 - a8 - a11 - a7 - a10 - a6`. -/
def hamPathList : List (Fin 12) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩,
   ⟨10, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨5, by decide⟩]

private def AdjProp {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ AdjProp R (b :: rest)

private theorem hamPath_adj_coupled (u : Unfrozen20) :
    AdjProp (fun p q => ¬ AddSep4 u p q) hamPathList := by
  refine ⟨coupled_a1_a2 u, coupled_a2_a3 u, coupled_a3_a4 u, coupled_a4_a5 u,
    coupled_a5_a9 u, coupled_a9_a12 u, ?_, coupled_a8_a11 u, ?_, coupled_a7_a10 u, ?_, trivial⟩
  · intro h; exact coupled_a8_a12 u (addSep4_symm_of_comm (fun _ _ => rfl) h)
  · intro h; exact coupled_a7_a11 u (addSep4_symm_of_comm (fun _ _ => rfl) h)
  · intro h; exact coupled_a6_a10 u (addSep4_symm_of_comm (fun _ _ => rfl) h)

private theorem mem_hamPathList (p : Fin 12) : p ∈ hamPathList := by
  have hall : ∀ q : Fin 12, q ∈ hamPathList := by decide
  exact hall p

private theorem finRange12_eq :
    List.finRange 12 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by
  decide

private theorem hamPathList_countP_eq (P : Fin 12 → Bool) :
    hamPathList.countP P = (List.finRange 12).countP P := by
  rw [finRange12_eq]
  simp only [hamPathList, List.countP_cons, List.countP_nil]
  omega

private theorem adj_eq_all {α β : Type} (f : α → β) :
    ∀ {L : List α} {a : α}, AdjProp (fun x y => f x = f y) (a :: L) →
      ∀ x ∈ a :: L, f x = f a
  | [], a, _, x, hx => by
    cases hx with
    | head => rfl
    | tail _ h => cases h
  | b :: rest, a, ⟨hab, hrest⟩, x, hx => by
    cases hx with
    | head => rfl
    | tail _ hxb => exact (adj_eq_all f hrest x hxb).trans hab.symm

private theorem adjProp_imp {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {L : List α}, AdjProp R L → AdjProp S L
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: _, ⟨hab, hr⟩ => ⟨h a b hab, adjProp_imp h hr⟩

/-- **BREAKTHROUGH (Angle 2 — Universal Non-Separability of All 12 Free Words)**:
For EVERY `u : Unfrozen20` (all `2^256` IVs, all `2^256` targets, zero pins), NO nontrivial
2-way, 3-way, or 4-way additive partition of `{a1..a12}` exists across `{E16, E17, E18, E19}`. -/
theorem r20_no_nontrivial_additive_partition_all12 {α : Type} (u : Unfrozen20)
    (color : Fin 12 → α)
    (hsep : ∀ p q : Fin 12, color p ≠ color q → AddSep4 u p q) :
    ∀ p q : Fin 12, color p = color q := by
  have hadj : AdjProp (fun p q => color p = color q) hamPathList :=
    adjProp_imp (fun a b hnc => Classical.byContradiction fun hne => hnc (hsep a b hne))
      (hamPath_adj_coupled u)
  intro p q
  have hp := adj_eq_all color hadj p (mem_hamPathList p)
  have hq := adj_eq_all color hadj q (mem_hamPathList q)
  exact hp.trans hq.symm

private def runReps {α β : Type} (active : α → Bool) (group : α → β) :
    Option β → List α → List β
  | _, [] => []
  | none, a :: rest =>
    if active a then group a :: runReps active group (some (group a)) rest
    else runReps active group none rest
  | some _, a :: rest =>
    if active a then runReps active group (some (group a)) rest
    else runReps active group none rest

private theorem runReps_length_le {α β : Type} (active : α → Bool) (group : α → β) :
    ∀ (L : List α) (prev : Option β),
      (runReps active group prev L).length ≤
        (match prev with | none => 1 | some _ => 0) + L.countP (fun a => !active a)
  | [], prev => by cases prev <;> simp [runReps]
  | a :: rest, prev => by
    cases ha : active a
    · cases prev <;> simp only [runReps, ha, Bool.false_eq_true, ↓reduceIte,
        List.countP_cons, Bool.not_false]
      · have ih := runReps_length_le active group rest none; simp at ih; omega
      · have ih := runReps_length_le active group rest none; simp at ih; omega
    · cases prev <;> simp only [runReps, ha, ↓reduceIte, List.length_cons,
        List.countP_cons, Bool.not_true]
      · have ih := runReps_length_le active group rest (some (group a)); simp at ih; omega
      · have ih := runReps_length_le active group rest (some (group a)); simp at ih; omega

private theorem mem_runReps_of_active {α β : Type} (active : α → Bool) (group : α → β) :
    ∀ (L : List α) (prev : Option β),
      AdjProp (fun x y => active x = true → active y = true → group x = group y) L →
      (∀ g h rest, prev = some g → L = h :: rest → active h = true → group h = g) →
      ∀ a ∈ L, active a = true →
        (∃ g, prev = some g ∧ group a = g) ∨ group a ∈ runReps active group prev L
  | [], _, _, _, _, ha, _ => by cases ha
  | x :: rest, prev, hadj, hprev, a, ha, hact => by
    cases hx : active x
    · have hrest_adj : AdjProp (fun x y => active x = true → active y = true → group x = group y) rest := by
        cases rest with
        | nil => trivial
        | cons y ys => exact hadj.2
      have hne : a ≠ x := by intro heq; rw [heq, hx] at hact; cases hact
      have ha_rest : a ∈ rest := by
        cases ha with
        | head => exact absurd rfl hne
        | tail _ h => exact h
      have ih := mem_runReps_of_active active group rest none hrest_adj (by intro _ _ _ h; cases h) a ha_rest hact
      rcases ih with ⟨_, hnone, _⟩ | hmem
      · cases hnone
      · right; cases prev <;> simpa only [runReps, hx, Bool.false_eq_true, ↓reduceIte] using hmem
    · cases ha with
      | head =>
        cases prev with
        | none => right; simp only [runReps, hx, ↓reduceIte]; exact List.mem_cons_self ..
        | some g => left; exact ⟨g, rfl, hprev g x rest rfl rfl hx⟩
      | tail _ ha_rest =>
        have hrest_adj : AdjProp (fun x y => active x = true → active y = true → group x = group y) rest := by
          cases rest with
          | nil => trivial
          | cons y ys => exact hadj.2
        have hprev' : ∀ g h r, some (group x) = some g → rest = h :: r → active h = true → group h = g := by
          intro g h r hsg hr hh
          cases hsg; subst hr
          exact (hadj.1 hx hh).symm
        have ih := mem_runReps_of_active active group rest (some (group x)) hrest_adj hprev' a ha_rest hact
        rcases ih with ⟨g, hsg, hga⟩ | hmem
        · cases hsg
          cases prev with
          | none =>
            right; simp only [runReps, hx, ↓reduceIte, hga]; exact List.mem_cons_self ..
          | some g0 =>
            left; exact ⟨g0, rfl, hga.trans (hprev g0 x rest rfl rfl hx)⟩
        · right
          cases prev with
          | none => simp only [runReps, hx, ↓reduceIte]; exact List.mem_cons_of_mem _ hmem
          | some _ => simpa only [runReps, hx, ↓reduceIte] using hmem

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (L R : List α), L.Nodup → (∀ x ∈ L, x ∈ R) → L.length ≤ R.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, R, hnd, hsub => by
    have haR : a ∈ R := hsub a (List.mem_cons_self ..)
    have hnd_cons := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ rest, x ∈ R.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd_cons.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_of_subset rest (R.erase a) hnd_cons.2 hsub'
    have hlen : (R.erase a).length + 1 = R.length := by
      rw [List.length_erase_of_mem haR]
      have hpos : 0 < R.length := List.length_pos_of_mem haR
      omega
    simp only [List.length_cons]
    omega

/-- **BREAKTHROUGH (Angle 2 — Exact `k - 1` Pin Lower Bound for `k`-Way Additive Splits on R=20)**:
On `Unfrozen20` (for EVERY `u`, all `2^256` IVs and targets), if `active : Fin 12 → Bool` marks
unpinned interior words and `group : Fin 12 → Fin k` realizes all `k` active groups with every
cross-group active pair additively separated across `{E16..E19}`, then at least `k - 1` interior
words MUST be pinned (`k ≤ 1 + #pinned`). -/
theorem r20_additive_split_pin_lower_bound (u : Unfrozen20) (k : Nat)
    (active : Fin 12 → Bool) (group : Fin 12 → Fin k)
    (hreal : ∀ g : Fin k, ∃ p : Fin 12, active p = true ∧ group p = g)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q) :
    k ≤ 1 + (List.finRange 12).countP (fun p => !active p) := by
  have hadj : AdjProp (fun p q => active p = true → active q = true → group p = group q) hamPathList :=
    adjProp_imp (fun a b hnc ha hb => Classical.byContradiction fun hne => hnc (hsep a b ha hb hne))
      (hamPath_adj_coupled u)
  let R := runReps active group none hamPathList
  have hsub : ∀ g ∈ List.finRange k, g ∈ R := by
    intro g _
    rcases hreal g with ⟨p, hp, hpg⟩
    have hm := mem_runReps_of_active active group hamPathList none hadj
      (by intro _ _ _ h; cases h) p (mem_hamPathList p) hp
    rcases hm with ⟨_, hnone, _⟩ | hmem
    · cases hnone
    · rwa [hpg] at hmem
  have hlen1 : k ≤ R.length := by
    have h := nodup_length_le_of_subset (List.finRange k) R (List.nodup_finRange k) hsub
    simpa only [List.length_finRange] using h
  have hlen2 : R.length ≤ 1 + hamPathList.countP (fun p => !active p) :=
    runReps_length_le active group hamPathList none
  rw [hamPathList_countP_eq] at hlen2
  omega

/-- Any 2-way additive split of `{E16..E19}` requires pinning at least `1` interior word. -/
theorem r20_wagner_2way_needs_1_pin (u : Unfrozen20)
    (active : Fin 12 → Bool) (group : Fin 12 → Fin 2)
    (hreal : ∀ g : Fin 2, ∃ p : Fin 12, active p = true ∧ group p = g)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q) :
    1 ≤ (List.finRange 12).countP (fun p => !active p) := by
  have h := r20_additive_split_pin_lower_bound u 2 active group hreal hsep
  omega

/-- Any 3-way additive split of `{E16..E19}` requires pinning at least `2` interior words. -/
theorem r20_wagner_3way_needs_2_pins (u : Unfrozen20)
    (active : Fin 12 → Bool) (group : Fin 12 → Fin 3)
    (hreal : ∀ g : Fin 3, ∃ p : Fin 12, active p = true ∧ group p = g)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q) :
    2 ≤ (List.finRange 12).countP (fun p => !active p) := by
  have h := r20_additive_split_pin_lower_bound u 3 active group hreal hsep
  omega

/-- **Wagner 4-List Gate on Fixed-IV Round 20**: any 4-way additive split of `{E16..E19}`
(required by `wagner_4list_r20_sub32`) requires pinning at least `3` interior words across ALL
`2^256` IVs and ALL `2^256` targets. -/
theorem r20_wagner_4way_needs_3_pins (u : Unfrozen20)
    (active : Fin 12 → Bool) (group : Fin 12 → Fin 4)
    (hreal : ∀ g : Fin 4, ∃ p : Fin 12, active p = true ∧ group p = g)
    (hsep : ∀ p q : Fin 12, active p = true → active q = true →
      group p ≠ group q → AddSep4 u p q) :
    3 ≤ (List.finRange 12).countP (fun p => !active p) := by
  have h := r20_additive_split_pin_lower_bound u 4 active group hreal hsep
  omega

end WordRecurrences.StepLeanFirstR20HigherCurves
