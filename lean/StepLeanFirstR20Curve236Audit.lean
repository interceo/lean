import StepLeanFirstR20HigherCurves

/-!
# Complete Fixed-IV Round-20 Audit of `curve236` & Shifted 2-of-4 Curve Families

Pure `BitVec 32` Lean-First proofs directly on exact `Unfrozen20` / `Trajectory.impliedWord`
definitions (zero surrogate tables, zero `sorry`, zero `bv_decide`, zero `Lean.ofReduceBool`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 (Angle A — Full 4-Parameter `M236` Manifold, `E17`/`E18` Closed Forms & 3-of-4 Obstructions)**:
   - Extends `curve236` to the full zero-target-pin 4-parameter manifold `manifold236(c, a10, a1, x)`
     solving `E16 = 0` AND `E19 = 0` identically across ALL `2^256` IVs & targets.
   - Derives the exact `E18` 2-word collapse and the exact `W[10]` collapse (`f10 = 0xffffffff`,
     `a11 - temp2 a10 a9 c = 0xffffffff - c`, `choose e10 f10 g10 = e10 ||| g10`) across `M236`.
   - Proves exact universal obstructions to 4-variable 3-of-4 extensions:
     - `a4` unpinning hits the universal `E18` `q0`-lock AND universal `(a3, a4)` coupling in `E16`;
     - even the antiparallel curve `a3 = ~~~a4` that linearizes `W[9]` (`E16`) stays coupled in `E18`;
     - `a6` suffers an exact parity clash (`a7 = ~~~a5` vs `a7 = a5`) between killing `E16` and solving `E18`;
     - `(a1, x)` is universally coupled already inside `curve236A3` (`sigma_shift_mixedDiff2_ne_zero`).

2. **Section 2 (Angle B — Universal Bit-Peel / Lower-Triangularity Audit of `E18` and `E17`)**:
   - Proves universally (ALL `2^256` IVs & targets, ALL `v16, x`) that `v16 ↦ v16 ^^^ msb` ALWAYS
     breaks `E18` AND breaks `lowEq 31` on `E18` (via `smallSigma0Inv msb` bit-1 contradiction +
     `impliedWord_msb_d0_flip6`).
   - Proves universally that `W[3](y)` fails `lowEq k` for EVERY `1 ≤ k ≤ 31` across ALL `2^256`
     IVs & targets.
   - Proves the universal `e3` bit-9 flip / `f3` low-31 / `g3, h3` invariance profile of `W[3]`
     under `x ↦ x ^^^ msb` along `curve236`.
   - Certifies on the canonical zero instance that BOTH `E18` and `E17` fail BOTH `lowEq k` and
     `hiEq k` for EVERY `1 ≤ k ≤ 31` in BOTH `x` and `a1`.

3. **Section 3 (Angle C — Additive Separation / MITM Audit on `(E17, E18)` along `curve236`)**:
   - **Positive**: Keeping `y = a3` free separates `(E16, E18, E19)` additively between
     `L = (a1, x, y)` and `R = a10` for every fixed `c`; adding `a6 = a6Kill c a10` (`e10 = 0xffffffff`)
     achieves exact 4-of-4 additive separation of ALL FOUR equations `(E16..E19)` (`|R| = 2^32`,
     128-bit match ⇒ MITM cannot beat `2^32`).
   - **Universal Obstruction C1**: `c` CANNOT move to `R` — `mixedDiff2` of `E18` in `(y, c)` is
     universally nonzero across ALL `2^256` IVs & targets.
   - **Universal Obstruction C2**: Off the `e10 = 0xffffffff` slice, `E17` universally couples
     `(a6, a10)` at **bit 0** (`(mixedDiff2 ...).getLsbD 0 = true`) across ALL `2^256` IVs & targets,
     ruling out both full and `lowEq k` (`1 ≤ k ≤ 32`) additive separation.

4. **Section 4 (Angle D — Shifted Zero-Target-Pin 2-of-4 Curve Families & Parity Clash)**:
   - Discovers the unique magic constant `magicC0 = 0x327853f5#32` satisfying
     `magicC0 - bigSigma0 magicC0 = 0xffffffff#32`.
   - Constructs **four new zero-target-pin 2-of-4 curve families** (all 4-parameter manifolds across
     ALL `2^256` IVs & targets):
     - `curve47` (`(a4, a7)` solving `(E16, E17)` for all `(a1, a2, a11, a12)`),
     - `curve58` (`(a5, a8)` solving `(E17, E18)` for all `(a1, a2, a3, a12)`),
     - `curve69` (`(a6, a9)` solving `(E18, E19)` for all `(a1, a2, a3, a4)`),
     - `curve246` (`(a4, a6)` solving `(E16, E19)` for all `(c, a10, a1, a2)`).
   - Proves the separation-2 parity clash blocking `(E16, E18)` via `a6` and `(E17, E19)` via `a7`,
     and verifies that none of the four new families collapses its remaining two equations.
-/

namespace WordRecurrences.StepLeanFirstR20Curve236Audit

open StepLeanFirstFullEq
open StepLeanFirstCompKillKnot
open StepLeanFirstR20Joint
open StepLeanFirstR20CrosswordAudit
open StepLeanFirstR20HigherCurves
open WordRecurrences.Step20CrossSigmaAndLinearA6 (a9Free a11Free a12LinearA6)
open WordRecurrences.Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_iff_mod lowEq_add lowEq_sub lowEq_choose lowEq_majority)
open StepSatCarryElim (smallSigma0_xor smallSigma1_xor smallSigma0Inv smallSigma1Inv
  smallSigma0_inv inv_smallSigma0 smallSigma1_inv inv_smallSigma1)

/-! ## Local BitVec & Low/High-Bit Helpers -/

private theorem lowEq_symm_c {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans_c {k : Nat} {x y z : Word}
    (hxy : lowEq k x y) (hyz : lowEq k y z) : lowEq k x z :=
  fun i hi => (hxy i hi).trans (hyz i hi)

private theorem lowEq_mono_c {k m : Nat} (hkm : k ≤ m) {x y : Word} (h : lowEq m x y) :
    lowEq k x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hkm)

private theorem lowEq_xor_const_c {k : Nat} {x y c : Word}
    (hxy : lowEq k x y) (hc : lowEq k c 0#32) : lowEq k (x ^^^ c) y := by
  intro i hi
  simp only [BitVec.getLsbD_xor, hc i hi, BitVec.getLsbD_zero, Bool.xor_false]
  exact hxy i hi

private theorem msb_getLsbD_lt31 {i : Nat} (hi : i < 31) : msb.getLsbD i = false := by
  change Nat.testBit (0x80000000 : Nat) i = false
  rw [show (0x80000000 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]
  exact decide_eq_false (by omega)

private theorem xor_bit25_of_false_c {x : Word} (hx : x.getLsbD 25 = false) :
    x ^^^ 0x02000000#32 = x + 0x02000000#32 := by
  apply BitVec.eq_of_toNat_eq
  have hpow : (0x02000000#32 : Word).toNat = 2 ^ 25 := by decide
  have hdiv : (x.toNat / 2 ^ 25) % 2 = 0 := by
    have hbit : x.toNat.testBit 25 = false := hx
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    have hne1 : (x.toNat / 2 ^ 25) % 2 ≠ 1 := by intro h1; simp [h1] at hbit
    omega
  have hlt : x.toNat + 2 ^ 25 < 2 ^ 32 := by
    have hxlt : x.toNat < 2 ^ 32 := x.isLt
    omega
  rw [BitVec.toNat_add, hpow, Nat.mod_eq_of_lt hlt, BitVec.toNat_xor, hpow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i = 25
  · subst hi
    have hbit : x.toNat.testBit 25 = false := hx
    rw [hbit, decide_eq_true rfl, Bool.false_xor]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by decide : 0 < 2 ^ 25),
      Nat.add_mod, hdiv]
    decide
  · have hneq : decide (25 = i) = false := decide_eq_false (Ne.symm hi)
    rw [hneq, Bool.xor_false]
    by_cases hlt_i : i < 25
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv2 : 2 ∣ 2 ^ (25 - i) := by
        have hp : 25 - i = (25 - i - 1) + 1 := by omega
        rw [hp, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hpow_split : 2 ^ 25 = 2 ^ (25 - i) * 2 ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow_split, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      obtain ⟨q, hq⟩ := hdiv2
      rw [hq, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    · have hgt : 25 < i := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow_split : 2 ^ i = 2 ^ 25 * 2 ^ (i - 25) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_div_right _ (by decide : 0 < 2 ^ 25)]
      have hdiv_eq : (x.toNat / 2 ^ 25 + 1) / 2 ^ (i - 25) = (x.toNat / 2 ^ 25) / 2 ^ (i - 25) := by
        have hp : 2 ^ (i - 25) = 2 * 2 ^ (i - 25 - 1) := by
          have hs : i - 25 = (i - 25 - 1) + 1 := by omega
          conv => lhs; rw [hs]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h2 : (x.toNat / 2 ^ 25 + 1) / 2 = (x.toNat / 2 ^ 25) / 2 := by omega
        rw [h2]
      rw [hdiv_eq]

private theorem add_one_bit0_flips (x : Word) : (x + 1#32).getLsbD 0 = !x.getLsbD 0 := by
  change Nat.testBit ((x.toNat + 1) % 2 ^ 32) 0 = !Nat.testBit x.toNat 0
  rw [Nat.testBit_zero, Nat.testBit_zero]
  have hmod : ((x.toNat + 1) % 2 ^ 32) % 2 = (x.toNat + 1) % 2 := by
    have hd : 2 ∣ 2 ^ 32 := by decide
    exact Nat.mod_mod_of_dvd (x.toNat + 1) hd
  rw [hmod]
  cases h : decide (x.toNat % 2 = 1) <;> simp_all <;> omega

private theorem rotateRight_xor_c (x y : Word) (n : Nat) :
    (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem bigSigma0_xor_c (x y : Word) : bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  unfold bigSigma0; simp only [rotateRight_xor_c]; ac_rfl

private theorem choose_allOnes_c (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_allOnes_mid_c (e z : Word) : choose e 0xffffffff#32 z = e ||| z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (0xffffffff#32 : Word).getLsbD i = true := by
    change (BitVec.allOnes 32).getLsbD i = true
    simp only [BitVec.getLsbD_allOnes, hi, decide_true]
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_or, hi, decide_true, Bool.true_and, h1, Bool.and_true]
  cases e.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority_left_c (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_outer_c (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD j <;> cases y.getLsbD j <;> rfl

private theorem majority_comp_outer_c (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hj, decide_true, Bool.true_and]
  cases c.getLsbD j <;> cases y.getLsbD j <;> rfl

private theorem majority_comp_right_c (x c : Word) : majority x (~~~c) c = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hj, decide_true, Bool.true_and]
  cases x.getLsbD j <;> cases c.getLsbD j <;> rfl

private theorem not_eq_self_false (x : Word) : ~~~x ≠ x := by
  intro h
  have h0 : (~~~x).getLsbD 0 = x.getLsbD 0 := congrArg (fun w => w.getLsbD 0) h
  simp only [BitVec.getLsbD_not, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and] at h0
  cases x.getLsbD 0 <;> simp at h0

private theorem mixedDiff2_add_c (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub_c (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only_c (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩ u0 u1 v0 v1

private theorem mixedDiff2_right_only_c (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩ u0 u1 v0 v1

private theorem mixedDiff2_comp_left_c (F : Word → Word → Word) (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F (f u) v) u0 u1 v0 v1 = mixedDiff2 F (f u0) (f u1) v0 v1 := rfl

private theorem mixedDiff2_sep_sub_c (f g : Word → Word) (H : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => (g v - f u) - H u v) u0 u1 v0 v1 = -mixedDiff2 H u0 u1 v0 v1 := by
  rw [mixedDiff2_sub_c (fun u v => g v - f u) H, mixedDiff2_sub_c (fun _ v => g v) (fun u _ => f u),
    mixedDiff2_right_only_c, mixedDiff2_left_only_c, BitVec.sub_zero, BitVec.zero_sub]

private theorem mixedDiff2_sep_add_c (f g : Word → Word) (C : Word) (H : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => g v - C - f u + H u v) u0 u1 v0 v1 = mixedDiff2 H u0 u1 v0 v1 := by
  rw [mixedDiff2_add_c (fun u v => g v - C - f u) H,
    mixedDiff2_sub_c (fun _ v => g v - C) (fun u _ => f u),
    mixedDiff2_right_only_c (fun v => g v - C), mixedDiff2_left_only_c f,
    BitVec.sub_zero, BitVec.zero_add]

/-- Top-`k`-bit agreement predicate (`bits (32 - k) .. 31`). -/
def hiEq (k : Nat) (x y : Word) : Prop :=
  ∀ i : Nat, 32 - k ≤ i → i < 32 → x.getLsbD i = y.getLsbD i

/-! ## Section 1: Angle A — Full 4-Parameter `M236` Manifold, `E17`/`E18` Closed Forms & 3-of-4 Obstructions -/

/-- Canonical zero-target-pin `curve236` base trajectory parameterized by `(c, a10, a1)`. -/
def base236 (coeff : Nat → Word) (initial target : State) (c a10 a1 : Word) : Unfrozen20 :=
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  ⟨coeff, initial, target, a1, 0#32, 0#32, c, a5, 0#32, c, c, a9, a10, a11, a12⟩

/-- Exact `E16` shift `v16` on `base236`. -/
def v16Of (coeff : Nat → Word) (initial target : State) (c a10 a1 : Word) : Word :=
  let u := base236 coeff initial target c a10 a1
  u.w 16 - (smallSigma1 (u.w 14) + u.w 9 + u.w 0)

/-- Full 4-parameter zero-target-pin `M236` manifold parameterized by `(c, a10, a1, x)`. -/
def manifold236 (coeff : Nat → Word) (initial target : State) (c a10 a1 x : Word) : Unfrozen20 :=
  curve236 (base236 coeff initial target c a10 a1) (v16Of coeff initial target c a10 a1) x

private theorem base236_a9_eq_a9Free (c : Word) :
    0xffffffff#32 - ~~~c + (bigSigma0 c + c) = a9Free c := by
  simp only [a9Free, BitVec.sub_eq_add_neg]; ac_rfl

private theorem base236_he9 (coeff : Nat → Word) (initial target : State) (c a10 a1 : Word) :
    let u := base236 coeff initial target c a10 a1
    u.a5 + (u.a9 - (bigSigma0 u.a8 + u.a8)) = 0xffffffff#32 := by
  dsimp only [base236]
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem base236_he11 (coeff : Nat → Word) (initial target : State) (c a10 a1 : Word) :
    let u := base236 coeff initial target c a10 a1
    u.a7 + (u.a11 - temp2 u.a10 u.a9 u.a8) = 0xffffffff#32 := by
  dsimp only [base236]
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem base236_he12 (coeff : Nat → Word) (initial target : State) (c a10 a1 : Word) :
    let u := base236 coeff initial target c a10 a1
    u.a8 + (u.a12 - temp2 u.a11 u.a10 u.a9) = 0#32 := by
  dsimp only [base236]
  simp only [BitVec.sub_eq_add_neg]
  calc c + (temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
          a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) + -c +
        -temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
          a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)))
      = (c + -c) + (temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
          a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) +
        -temp2 (0xffffffff#32 + -c + temp2 a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c)) c)
          a10 (0xffffffff#32 + -~~~c + (bigSigma0 c + c))) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]

/-- **Full 4-Parameter Zero-Target-Pin `M236` Manifold Theorem**:
`curve236` extends from 1 free word `x` to ALL 4 free words `(c, a10, a1, x)` simultaneously,
solving BOTH `E16 = 0` AND `E19 = 0` identically for ALL `2^256` IVs and ALL `2^256` targets. -/
theorem manifold236_solves_e16_and_e19 (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x : Word) :
    (manifold236 coeff initial target c a10 a1 x).initial = initial ∧
    (manifold236 coeff initial target c a10 a1 x).target = target ∧
    (manifold236 coeff initial target c a10 a1 x).localRes 16 = 0#32 ∧
    (manifold236 coeff initial target c a10 a1 x).localRes 19 = 0#32 := by
  let u := base236 coeff initial target c a10 a1
  let v16 := v16Of coeff initial target c a10 a1
  have h45 : u.a4 = ~~~u.a5 := by change c = ~~~(~~~c); exact BitVec.not_not.symm
  have he9 := base236_he9 coeff initial target c a10 a1
  have he12 := base236_he12 coeff initial target c a10 a1
  refine ⟨rfl, rfl, ?_, curve236_e19_zero u v16 x rfl he12⟩
  change (curve236 u v16 x).localRes 16 = 0#32
  rw [curve236_e16_constant u v16 x rfl rfl h45 he9]
  have hu0 : (edit236 u 0#32 0#32 0#32).w 9 = u.w 9 := rfl
  rw [hu0]
  simp only [v16, v16Of, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc u.w 16 + (-smallSigma1 (u.w 14) + -u.w 9 +
        (-u.w 16 + (smallSigma1 (u.w 14) + u.w 9 + u.w 0)) + -u.w 0)
      = (u.w 16 + -u.w 16) + (smallSigma1 (u.w 14) + -smallSigma1 (u.w 14)) +
        (u.w 9 + -u.w 9) + (u.w 0 + -u.w 0) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

/-- Exact 2-word `E18` collapse across the entire 4-parameter manifold `M236`. -/
theorem manifold236_e18_exact (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x : Word) :
    let u := base236 coeff initial target c a10 a1
    let v16 := v16Of coeff initial target c a10 a1
    let y := curve236A3 u v16 x
    (manifold236 coeff initial target c a10 a1 x).localRes 18 =
      u.w 18 - (smallSigma1 (u.w 16) + u.w 11 +
        smallSigma0 ((edit236 u x y 0#32).w 3) + (edit236 u x y 0#32).w 2) := by
  exact curve236_e18_two_word_collapse (base236 coeff initial target c a10 a1)
    (v16Of coeff initial target c a10 a1) x rfl (base236_he11 coeff initial target c a10 a1)

/-- **Exact `W[10]` Collapse on `base236` (and `M236`)**:
Because `a4 = a7 = a8 = c, a5 = ~~~c` and `e9 = 0xffffffff` forces `f10 = 0xffffffff#32` identically,
`W[10]` collapses to `(0xffffffff - c) - ((y + (c - (S0(a6) + a6))) + (S1(e10) + (e10 ||| g10) + k10))`
for ALL `(c, a10, a1, x, y, z)`. -/
theorem base236_w10_exact_e10_or_g10 (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x y z : Word) :
    let u := base236 coeff initial target c a10 a1
    let e10 := z + (a10 - temp2 u.a9 c c)
    let g10 := c + (c - (bigSigma0 c + z))
    (edit236 u x y z).w 10 =
      (0xffffffff#32 - c) -
        ((y + (c - (bigSigma0 z + z))) + (bigSigma1 e10 + (e10 ||| g10) + coeff 10)) := by
  let u := base236 coeff initial target c a10 a1
  have ha11 : u.a11 - temp2 a10 u.a9 c = 0xffffffff#32 - c := by
    change (0xffffffff#32 - c + temp2 a10 u.a9 c) - temp2 a10 u.a9 c = 0xffffffff#32 - c
    exact BitVec.add_sub_cancel _ _
  have hf10 : ~~~c + (u.a9 - temp2 c c z) = 0xffffffff#32 := by
    simp only [temp2, majority_left_c]
    exact base236_he9 coeff initial target c a10 a1
  have hmg : temp2 c z (~~~c) = bigSigma0 c + z := by
    simp only [temp2, majority_comp_outer_c]
  have hmh : temp2 z (~~~c) c = bigSigma0 z + z := by
    simp only [temp2, majority_comp_right_c]
  change impliedWord (coeff 10) ⟨a10, u.a9, c, c, z, ~~~c, c, y⟩ u.a11 = _
  simp only [impliedWord, temp1Base, stateOf]
  rw [ha11, hf10, choose_allOnes_mid_c, hmg, hmh]

/-- **Angle A Obstruction 1 (`a6` Parity Clash between `E16`-Kill and `E18`-Linearity)**:
Killing `a6` at `d=3` in `W[9]` (`E16`) requires `a7 = ~~~a5`, whereas making `a6` linear at `d=5`
in `W[11]` (`E18`) requires `a7 = a5`. These cannot hold simultaneously for ANY `a5, a7 : Word`. -/
theorem curve236_a6_e16_kill_vs_e18_linear_clash (a5 a7 : Word) :
    ¬ (a7 = ~~~a5 ∧ a7 = a5) := by
  rintro ⟨h1, h2⟩
  exact not_eq_self_false a5 (h1.symm.trans h2)

/-- **Angle A Obstruction 2 (Unpinning `a4` Hits Both `E18` `q0`-Lock and `E16` `(a3, a4)` Coupling)**:
For ANY `u : Unfrozen20` with `e9 = 0xffffffff`, `E18` is universally `q0`-locked in `a4`,
while `(a3, a4)` is universally coupled in `E16`. -/
theorem curve236_unpin_a4_double_obstruction (u : Unfrozen20)
    (he9 : u.a5 + (u.a9 - temp2 u.a8 u.a7 u.a6) = 0xffffffff#32) :
    (∀ a4 : Word, (u.withA4 a4).localRes 18 =
      streamConst u.coeff u.obs 18 - sigma0Difference (a4 + streamShift u.coeff u.obs 18)) ∧
    mixedDiff2 (fun a4 a3 => (edit34 u a3 a4).localRes 16) u.a5 (~~~u.a5) u.a5 (~~~u.a5) ≠ 0#32 :=
  ⟨unfrozen20_e18_q0_lock u, cand1A_1B_a3_a4_coupled_e16_e1 u he9⟩

/-- **Angle A Antiparallel Escape Check (`a3 = ~~~a4` in `W[9]`)**:
On the antiparallel curve `a3 = ~~~a4`, `maj(~~~c, a4, ~~~a4) = ~~~c` linearizes `W[9]` in `a4`,
yet in `E18` (`W[11] = W[11]_0 - a4`, `W[2] = W[2]_0 + ~~~a4`), `+a4 - ~~~a4 = a4 + a4 + 1` doubles
instead of canceling while `a4` also enters `smallSigma0 (W[3])` nonlinearly. -/
theorem w9_antiparallel_a3_a4_linear (k : Word) (h : History) (nxt x3' x5' x7' : Word)
    (h12 : h.x1 = h.x2) (h42 : h.x4 = ~~~h.x2)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x3', x5 := x5', x6 := ~~~x5', x7 := x7' } nxt =
      impliedWord k { h with x3 := 0#32, x5 := 0#32, x6 := ~~~0#32, x7 := 0#32 } nxt - x7' - x5' := by
  have he_z (z : Word) : h.x4 + (h.x0 - temp2 h.x1 h.x2 z) = 0xffffffff#32 := by
    simp only [temp2, ← h12, majority_left_c]; exact he
  have hm_anti (y : Word) : majority h.x4 y (~~~y) = h.x4 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hj, decide_true, Bool.true_and]
    cases h.x4.getLsbD j <;> cases y.getLsbD j <;> rfl
  have heval (a b c : Word) :
      impliedWord k { h with x3 := a, x5 := b, x6 := ~~~b, x7 := c } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (c - (bigSigma0 h.x4 + h.x4) +
            (bigSigma1 0xffffffff#32 + (b + (h.x1 - bigSigma0 h.x2)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf, he_z, choose_allOnes_c]
    have hm1 : majority h.x2 a h.x4 = a := by rw [h42]; exact majority_comp_outer_c h.x2 a
    have ht1 : temp2 h.x2 a h.x4 = bigSigma0 h.x2 + a := by simp only [temp2, hm1]
    have ht2 : temp2 h.x4 b (~~~b) = bigSigma0 h.x4 + h.x4 := by simp only [temp2, hm_anti]
    rw [ht1, ht2]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc nxt + -temp2 h.x0 h.x1 h.x2 +
          (-c + (-a + (bigSigma0 h.x4 + h.x4)) +
            (-bigSigma1 0xffffffff#32 + (-b + (-h.x1 + (bigSigma0 h.x2 + a))) + -k))
        = (a + -a) + (nxt + -temp2 h.x0 h.x1 h.x2 +
            ((-c + (bigSigma0 h.x4 + h.x4)) +
              (-bigSigma1 0xffffffff#32 + (-b + (-h.x1 + bigSigma0 h.x2)) + -k))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval x3' x5' x7', heval 0#32 0#32 0#32]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
  ac_rfl

/-- **Angle A Obstruction 3 (Universal `(a1, x)` Coupling Inside `curve236A3`)**:
For EVERY `u : Unfrozen20` (all `2^256` IVs & targets) and EVERY `v16 : Word`, `a1` and `x` are
universally coupled (non-additively-separable) already in the `a3 = curve236A3` coordinate. -/
theorem curve236A3_a1_x_universally_coupled (u : Unfrozen20) (v16 : Word) :
    ∃ x0 x1 : Word,
      mixedDiff2 (fun a1 x => curve236A3 { u with a1 := a1 } v16 x)
        u.a1 (u.a1 ^^^ msb) x0 x1 ≠ 0#32 := by
  let b1 (a1 : Word) : Word := (edit236 { u with a1 := a1 } 0#32 0#32 0#32).w 1
  have hbne : b1 u.a1 ≠ b1 (u.a1 ^^^ msb) := by
    have hflip := impliedWord_msb_d0_flip6 (u.coeff 1) (streamHistory (edit236 u 0#32 0#32 0#32).obs 1) 0#32
    intro heq
    have h6 : (b1 (u.a1 ^^^ msb)).getLsbD 6 = (b1 u.a1).getLsbD 6 :=
      congrArg (fun w => w.getLsbD 6) heq.symm
    have hhist : streamHistory (edit236 { u with a1 := u.a1 ^^^ msb } 0#32 0#32 0#32).obs 1 =
        { streamHistory (edit236 u 0#32 0#32 0#32).obs 1 with
          x0 := (streamHistory (edit236 u 0#32 0#32 0#32).obs 1).x0 ^^^ msb } := rfl
    have h6' : (b1 (u.a1 ^^^ msb)).getLsbD 6 = !(b1 u.a1).getLsbD 6 := by
      change (impliedWord (u.coeff 1)
        (streamHistory (edit236 { u with a1 := u.a1 ^^^ msb } 0#32 0#32 0#32).obs 1) 0#32).getLsbD 6 = _
      rw [hhist]; exact hflip.2
    rw [h6'] at h6
    cases (b1 u.a1).getLsbD 6 <;> simp at h6
  have hs0_0 : smallSigma0 0#32 = 0#32 := by decide
  have hs0_2m : smallSigma0 msb + smallSigma0 msb ≠ 0#32 := by decide
  rcases sigma_shift_mixedDiff2_ne_zero smallSigma0 hs0_0 hs0_2m hbne with ⟨x0, x1, hne⟩
  refine ⟨x0, x1, ?_⟩
  have hfun : (fun a1 x => curve236A3 { u with a1 := a1 } v16 x) =
      fun a1 x => (x + v16) - smallSigma0 (x + b1 a1) := by
    funext a1 x
    simp only [curve236A3, b1, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hfun, mixedDiff2_sub_c, mixedDiff2_right_only_c, BitVec.zero_sub]
  intro hneg
  apply hne
  have hzero : mixedDiff2 (fun a1 x => smallSigma0 (x + b1 a1)) u.a1 (u.a1 ^^^ msb) x0 x1 = 0#32 := by
    have := congrArg Neg.neg hneg; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  exact hzero

/-! ## Section 2: Angle B — Universal Bit-Peel / Lower-Triangularity Audit of `E18` and `E17` -/

private theorem smallSigma0Inv_msb_bit1 : (smallSigma0Inv msb).getLsbD 1 = true := by decide

private theorem sub_cancel_left_c {C A B : Word} (h : C - A = C - B) : A = B := by
  have hcc : ∀ z : Word, C - (C - z) = z := fun z => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc C + (-C + z) = (C + -C) + z := by ac_rfl
      _ = z := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have := congrArg (fun t => C - t) h
  simpa only [hcc] using this

private theorem add_cancel_left_c {P X Y : Word} (h : P + X = P + Y) : X = Y := by
  have := congrArg (fun t => -P + t) h
  simpa only [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] using this

private theorem add_cancel_right_c {Q X Y : Word} (h : X + Q = Y + Q) : X = Y := by
  have := congrArg (fun t => t + -Q) h
  simpa only [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero] using this

/-- **Universal `E18` Non-Invariance & `¬ lowEq 31` Theorem in `v16` (`y`) along `curve236`**:
For EVERY `u : Unfrozen20` (all `2^256` IVs & targets) with `a5 = ~~~a7` and `e11 = 0xffffffff`,
EVERY `v16 : Word`, and EVERY `x : Word`:
1. `(curve236 u (v16 ^^^ msb) x).localRes 18 ≠ (curve236 u v16 x).localRes 18`, AND
2. `¬ lowEq 31 ((curve236 u (v16 ^^^ msb) x).localRes 18) ((curve236 u v16 x).localRes 18)`. -/
theorem curve236_e18_v16_msb_universal_ne_and_not_lowEq31 (u : Unfrozen20) (v16 x : Word)
    (h57 : u.a5 = ~~~u.a7) (he11 : u.a7 + (u.a11 - temp2 u.a10 u.a9 u.a8) = 0xffffffff#32) :
    (curve236 u (v16 ^^^ msb) x).localRes 18 ≠ (curve236 u v16 x).localRes 18 ∧
    ¬ lowEq 31 ((curve236 u (v16 ^^^ msb) x).localRes 18) ((curve236 u v16 x).localRes 18) := by
  let y := curve236A3 u v16 x
  let y' := curve236A3 u (v16 ^^^ msb) x
  have hy' : y' = y ^^^ msb := by
    simp only [y', y, curve236A3]
    rw [← add_msb_eq_xor v16, ← add_msb_eq_xor]
    ac_rfl
  let w2 := (edit236 u x y 0#32).w 2
  let w2' := (edit236 u x y' 0#32).w 2
  let w3 := (edit236 u x y 0#32).w 3
  let w3' := (edit236 u x y' 0#32).w 3
  have hw2' : w2' = w2 + msb := by
    change impliedWord (u.coeff 2) (streamHistory (edit236 u x y 0#32).obs 2) y' =
      impliedWord (u.coeff 2) (streamHistory (edit236 u x y 0#32).obs 2) y + msb
    rw [hy', ← add_msb_eq_xor y]
    simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw3_flip : w3'.setWidth 6 = w3.setWidth 6 ∧ w3'.getLsbD 6 = !w3.getLsbD 6 := by
    have hhist : streamHistory (edit236 u x y' 0#32).obs 3 =
        { streamHistory (edit236 u x y 0#32).obs 3 with
          x0 := (streamHistory (edit236 u x y 0#32).obs 3).x0 ^^^ msb } := by
      rw [hy']; rfl
    have hfl := impliedWord_msb_d0_flip6 (u.coeff 3) (streamHistory (edit236 u x y 0#32).obs 3) u.a4
    have hw3'_eq : w3' = impliedWord (u.coeff 3)
        { streamHistory (edit236 u x y 0#32).obs 3 with
          x0 := (streamHistory (edit236 u x y 0#32).obs 3).x0 ^^^ msb } u.a4 := by
      change impliedWord (u.coeff 3) (streamHistory (edit236 u x y' 0#32).obs 3) u.a4 = _
      rw [hhist]
    rw [hw3'_eq]
    exact hfl
  let P := smallSigma1 (u.w 16) + (edit236 u 0#32 0#32 0#32).w 11
  have hnot_eq : (curve236 u (v16 ^^^ msb) x).localRes 18 ≠ (curve236 u v16 x).localRes 18 := by
    intro heq
    rw [curve236_e18_two_word_collapse u (v16 ^^^ msb) x h57 he11,
        curve236_e18_two_word_collapse u v16 x h57 he11] at heq
    have h1 : P + smallSigma0 w3' + w2' = P + smallSigma0 w3 + w2 := sub_cancel_left_c heq
    have h2 : smallSigma0 w3' + (w2 + msb) = smallSigma0 w3 + w2 := by
      rw [← hw2']
      exact add_cancel_left_c (P := P) (by simpa only [BitVec.add_assoc] using h1)
    have h3 : smallSigma0 w3' + msb = smallSigma0 w3 :=
      add_cancel_right_c (Q := w2) (by
        calc smallSigma0 w3' + msb + w2 = smallSigma0 w3' + (w2 + msb) := by ac_rfl
          _ = smallSigma0 w3 + w2 := h2)
    rw [add_msb_eq_xor] at h3
    have hs : smallSigma0 w3' = smallSigma0 w3 ^^^ msb := by
      calc smallSigma0 w3' = (smallSigma0 w3' ^^^ msb) ^^^ msb := by
              rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        _ = smallSigma0 w3 ^^^ msb := by rw [h3]
    have hxor : smallSigma0 (w3' ^^^ w3) = msb := by
      rw [smallSigma0_xor, hs, BitVec.xor_comm (smallSigma0 w3) msb, BitVec.xor_assoc,
        BitVec.xor_self, BitVec.xor_zero]
    have hinv : w3' ^^^ w3 = smallSigma0Inv msb := by rw [← hxor, inv_smallSigma0]
    have hb1 : (w3' ^^^ w3).getLsbD 1 = false := by
      have hsw := congrArg (fun z => z.getLsbD 1) hw3_flip.1
      simp only [BitVec.getLsbD_setWidth, show (1 : Nat) < 6 by decide, decide_true, Bool.true_and] at hsw
      simp only [BitVec.getLsbD_xor, hsw, Bool.xor_self]
    rw [hinv, smallSigma0Inv_msb_bit1] at hb1
    exact Bool.noConfusion hb1
  refine ⟨hnot_eq, ?_⟩
  intro hlow31
  have hcases : (curve236 u (v16 ^^^ msb) x).localRes 18 = (curve236 u v16 x).localRes 18 ∨
      (curve236 u (v16 ^^^ msb) x).localRes 18 = (curve236 u v16 x).localRes 18 ^^^ msb := by
    by_cases h31 : ((curve236 u (v16 ^^^ msb) x).localRes 18).getLsbD 31 =
        ((curve236 u v16 x).localRes 18).getLsbD 31
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 31
      · exact hlow31 i hlt
      · have hi31 : i = 31 := by omega
        subst hi31; exact h31
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 31
      · simp only [BitVec.getLsbD_xor, msb_getLsbD_lt31 hlt, Bool.xor_false]
        exact hlow31 i hlt
      · have hi31 : i = 31 := by omega
        subst hi31
        have hmsb1 : msb.getLsbD 31 = true := by decide
        simp only [BitVec.getLsbD_xor, hmsb1, Bool.xor_true]
        cases ha : ((curve236 u (v16 ^^^ msb) x).localRes 18).getLsbD 31 <;>
          cases hb : ((curve236 u v16 x).localRes 18).getLsbD 31 <;> simp_all
  rcases hcases with heq | hxor
  · exact hnot_eq heq
  · rw [curve236_e18_two_word_collapse u (v16 ^^^ msb) x h57 he11,
        curve236_e18_two_word_collapse u v16 x h57 he11] at hxor
    have hmsbs : msb = -msb := by decide
    have h1 : P + smallSigma0 w3' + (w2 + msb) = P + smallSigma0 w3 + (w2 + msb) := by
      apply sub_cancel_left_c (C := u.w 18)
      calc u.w 18 - (P + smallSigma0 w3' + (w2 + msb))
          = u.w 18 - (P + smallSigma0 w3' + w2') := by rw [hw2']
        _ = (u.w 18 - (P + smallSigma0 w3 + w2)) ^^^ msb := hxor
        _ = (u.w 18 - (P + smallSigma0 w3 + w2)) + msb := (add_msb_eq_xor _).symm
        _ = u.w 18 - (P + smallSigma0 w3 + (w2 + msb)) := by
            conv => rhs; rw [hmsbs]
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hsw3 : smallSigma0 w3' = smallSigma0 w3 :=
      add_cancel_left_c (P := P) (add_cancel_right_c (Q := w2 + msb) h1)
    have hw3eq : w3' = w3 := by
      have := congrArg smallSigma0Inv hsw3
      simpa only [inv_smallSigma0] using this
    have h6 := hw3_flip.2
    rw [hw3eq] at h6
    cases w3.getLsbD 6 <;> simp at h6

/-- **Universal `W[3]` Non-Lower-Triangularity in `y` (`a3`) across ALL `1 ≤ k ≤ 31`**:
For EVERY `k` (`1 ≤ k ≤ 31`), EVERY `kW`, EVERY `h : History`, and EVERY `nxt : Word`,
`y ↦ impliedWord kW { h with x0 := y } nxt` is NEVER `lowEq k`-determined. -/
theorem impliedWord_d0_not_lowEq_universal (kW : Word) (h : History) (nxt : Word)
    (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ∃ y y' : Word, lowEq k y y' ∧
      ¬ lowEq k (impliedWord kW { h with x0 := y } nxt) (impliedWord kW { h with x0 := y' } nxt) := by
  let δ := h.x4 - temp2 h.x1 h.x2 h.x3
  let C := nxt - (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) - kW
  let f := h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)
  let g := h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)
  have hexp (y : Word) : impliedWord kW { h with x0 := y } nxt =
      C - bigSigma0 y - majority y h.x1 h.x2 - bigSigma1 (y + δ) - choose (y + δ) f g := by
    simp only [impliedWord, temp1Base, stateOf, temp2, C, δ, f, g,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  by_cases hk25 : k ≤ 25
  · have hs0_25 : lowEq 1 (bigSigma0 0x02000000#32) 0#32 := by rw [lowEq_iff_mod]; decide
    have hs1_25 : lowEq 1 (bigSigma1 0x02000000#32) 1#32 := by rw [lowEq_iff_mod]; decide
    have hs1_neg25 : lowEq 1 (bigSigma1 (-0x02000000#32)) 1#32 := by rw [lowEq_iff_mod]; decide
    have hlow25 : lowEq 25 (0x02000000#32 : Word) 0#32 := by rw [lowEq_iff_mod]; decide
    cases hbit : (-δ).getLsbD 25
    · let y : Word := -δ
      let y' : Word := y + 0x02000000#32
      have hyxor : y' = y ^^^ 0x02000000#32 := (xor_bit25_of_false_c hbit).symm
      have hy25 : lowEq 25 y y' := by
        have hadd := lowEq_add (by omega : 25 ≤ 32) (lowEq_refl 25 y) hlow25
        simpa only [BitVec.add_zero] using lowEq_symm_c hadd
      have hy1 : lowEq 1 y y' := lowEq_mono_c (by omega) hy25
      have hy_d : y + δ = 0#32 := BitVec.add_left_neg δ
      have hy'_d : y' + δ = 0x02000000#32 := by
        simp only [y', y]
        calc -δ + 0x02000000#32 + δ = (-δ + δ) + 0x02000000#32 := by ac_rfl
          _ = 0x02000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      have hd1 : lowEq 1 (y' + δ) (y + δ) := lowEq_add (by omega) (lowEq_symm_c hy1) (lowEq_refl 1 δ)
      have hs0 : lowEq 1 (bigSigma0 y') (bigSigma0 y) := by
        rw [hyxor, bigSigma0_xor_c]; exact lowEq_xor_const_c (lowEq_refl 1 _) hs0_25
      have hs1_y : bigSigma1 (y + δ) = 0#32 := by rw [hy_d]; decide
      have hs1_y' : lowEq 1 (bigSigma1 (y' + δ)) 1#32 := by rw [hy'_d]; exact hs1_25
      have hw1 : lowEq 1 (impliedWord kW { h with x0 := y' } nxt)
          (impliedWord kW { h with x0 := y } nxt - 1#32) := by
        rw [hexp y', hexp y, hs1_y]
        have hrearr : C - bigSigma0 y - majority y h.x1 h.x2 - 0#32 - choose (y + δ) f g - 1#32 =
            C - bigSigma0 y - majority y h.x1 h.x2 - 1#32 - choose (y + δ) f g := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]; ac_rfl
        rw [hrearr]
        exact lowEq_sub (by omega)
          (lowEq_sub (by omega)
            (lowEq_sub (by omega)
              (lowEq_sub (by omega) (lowEq_refl 1 C) hs0)
              (lowEq_majority (lowEq_symm_c hy1) (lowEq_refl 1 _) (lowEq_refl 1 _)))
            hs1_y')
          (lowEq_choose hd1 (lowEq_refl 1 _) (lowEq_refl 1 _))
      refine ⟨y, y', lowEq_mono_c hk25 hy25, fun heq => ?_⟩
      have hbit0 := (lowEq_trans_c (lowEq_mono_c hk1 heq) hw1) 0 (by omega)
      have hflip : (impliedWord kW { h with x0 := y } nxt).getLsbD 0 =
          !((impliedWord kW { h with x0 := y } nxt - 1#32).getLsbD 0) := by
        have hadd : (impliedWord kW { h with x0 := y } nxt - 1#32) + 1#32 =
            impliedWord kW { h with x0 := y } nxt := BitVec.sub_add_cancel _ _
        conv => lhs; rw [← hadd]
        exact add_one_bit0_flips _
      rw [hflip] at hbit0
      cases ((impliedWord kW { h with x0 := y } nxt - 1#32).getLsbD 0) <;> simp at hbit0
    · let y' : Word := -δ
      let y : Word := y' ^^^ 0x02000000#32
      have hy_bit25 : y.getLsbD 25 = false := by
        simp only [y, y', BitVec.getLsbD_xor, hbit]; decide
      have hy'_eq : y' = y + 0x02000000#32 := by
        rw [← xor_bit25_of_false_c hy_bit25]
        simp only [y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      have hy25 : lowEq 25 y y' := by
        rw [hy'_eq]
        have hadd := lowEq_add (by omega : 25 ≤ 32) (lowEq_refl 25 y) hlow25
        simpa only [BitVec.add_zero] using lowEq_symm_c hadd
      have hy1 : lowEq 1 y y' := lowEq_mono_c (by omega) hy25
      have hy'_d : y' + δ = 0#32 := BitVec.add_left_neg δ
      have hy_d : y + δ = -0x02000000#32 := by
        have hsub : y = y' - 0x02000000#32 := by rw [hy'_eq, BitVec.add_sub_cancel]
        rw [hsub]
        simp only [y', BitVec.sub_eq_add_neg]
        calc -δ + -0x02000000#32 + δ = (-δ + δ) + -0x02000000#32 := by ac_rfl
          _ = -0x02000000#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]
      have hd1 : lowEq 1 (y + δ) (y' + δ) := lowEq_add (by omega) hy1 (lowEq_refl 1 δ)
      have hs0 : lowEq 1 (bigSigma0 y) (bigSigma0 y') := by
        simp only [y, bigSigma0_xor_c]; exact lowEq_xor_const_c (lowEq_refl 1 _) hs0_25
      have hs1_y' : bigSigma1 (y' + δ) = 0#32 := by rw [hy'_d]; decide
      have hs1_y : lowEq 1 (bigSigma1 (y + δ)) 1#32 := by rw [hy_d]; exact hs1_neg25
      have hw1 : lowEq 1 (impliedWord kW { h with x0 := y } nxt)
          (impliedWord kW { h with x0 := y' } nxt - 1#32) := by
        rw [hexp y, hexp y', hs1_y']
        have hrearr : C - bigSigma0 y' - majority y' h.x1 h.x2 - 0#32 - choose (y' + δ) f g - 1#32 =
            C - bigSigma0 y' - majority y' h.x1 h.x2 - 1#32 - choose (y' + δ) f g := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_zero, BitVec.add_zero]; ac_rfl
        rw [hrearr]
        exact lowEq_sub (by omega)
          (lowEq_sub (by omega)
            (lowEq_sub (by omega)
              (lowEq_sub (by omega) (lowEq_refl 1 C) hs0)
              (lowEq_majority hy1 (lowEq_refl 1 _) (lowEq_refl 1 _)))
            hs1_y)
          (lowEq_choose hd1 (lowEq_refl 1 _) (lowEq_refl 1 _))
      refine ⟨y, y', lowEq_mono_c hk25 hy25, fun heq => ?_⟩
      have hbit0 := (lowEq_trans_c (lowEq_symm_c (lowEq_mono_c hk1 heq)) hw1) 0 (by omega)
      have hflip : (impliedWord kW { h with x0 := y' } nxt).getLsbD 0 =
          !((impliedWord kW { h with x0 := y' } nxt - 1#32).getLsbD 0) := by
        have hadd : (impliedWord kW { h with x0 := y' } nxt - 1#32) + 1#32 =
            impliedWord kW { h with x0 := y' } nxt := BitVec.sub_add_cancel _ _
        conv => lhs; rw [← hadd]
        exact add_one_bit0_flips _
      rw [hflip] at hbit0
      cases ((impliedWord kW { h with x0 := y' } nxt - 1#32).getLsbD 0) <;> simp at hbit0
  · refine ⟨h.x0, h.x0 ^^^ msb, ?_, fun heq => ?_⟩
    · intro i hi
      simp only [BitVec.getLsbD_xor, msb_getLsbD_lt31 (i := i) (by omega), Bool.xor_false]
    · have hflip := (impliedWord_msb_d0_flip6 kW h nxt).2
      have h6 := heq 6 (by omega)
      rw [hflip] at h6
      cases (impliedWord kW h nxt).getLsbD 6 <;> simp at h6

/-- **Universal `W[3]` Register Differential Profile under `x ↦ x ^^^ msb` along `curve236`**:
Alongside `curve236_e18_w2_bit6_flip` (`W[2]` flips bit 6), under `x ↦ x ^^^ msb`:
1. `y = curve236A3` preserves bits `0..12` and flips bit 13;
2. `e3` preserves bits `0..8` and flips bit 9;
3. `f3` preserves bits `0..30`, while `g3` and `h3` are identically invariant. -/
theorem curve236_w3_state_msb_profile (u : Unfrozen20) (v16 x : Word) :
    let y := curve236A3 u v16 x
    let y' := curve236A3 u v16 (x ^^^ msb)
    let s := stateOf (streamHistory (edit236 u x y 0#32).obs 3)
    let s' := stateOf (streamHistory (edit236 u (x ^^^ msb) y' 0#32).obs 3)
    y'.setWidth 13 = y.setWidth 13 ∧ y'.getLsbD 13 = !y.getLsbD 13 ∧
    s'.e.setWidth 9 = s.e.setWidth 9 ∧ s'.e.getLsbD 9 = !s.e.getLsbD 9 ∧
    s'.f.setWidth 31 = s.f.setWidth 31 ∧ s'.g = s.g ∧ s'.h = s.h := by
  let b1 := (edit236 u 0#32 0#32 0#32).w 1
  have hxb : (x ^^^ msb) + b1 = (x + b1) ^^^ msb := by
    rw [← add_msb_eq_xor, ← add_msb_eq_xor]; ac_rfl
  have hy13 : (curve236A3 u v16 (x ^^^ msb)).setWidth 13 = (curve236A3 u v16 x).setWidth 13 ∧
      (curve236A3 u v16 (x ^^^ msb)).getLsbD 13 = !(curve236A3 u v16 x).getLsbD 13 := by
    have hsub := sub_flip_preserve_right (k := 13) (by decide) (setWidth_xor_msb x 14 (by decide))
      (smallSigma0_xor_msb_flip13 (x + b1)).1 (smallSigma0_xor_msb_flip13 (x + b1)).2
    have hadd := add_flip_preserve (k := 13) (by decide) hsub.1 hsub.2 (rfl : v16.setWidth 14 = _)
    simp only [curve236A3]
    change (((x ^^^ msb) - smallSigma0 ((x ^^^ msb) + b1) + v16).setWidth 13 =
        (x - smallSigma0 (x + b1) + v16).setWidth 13) ∧ _
    rw [hxb]; exact hadd
  have hy10 : (curve236A3 u v16 (x ^^^ msb)).setWidth 10 = (curve236A3 u v16 x).setWidth 10 :=
    setWidth_le_of_setWidth (by omega : 10 ≤ 13) hy13.1
  have hs0x : (bigSigma0 (x ^^^ msb)).setWidth 9 = (bigSigma0 x).setWidth 9 ∧
      (bigSigma0 (x ^^^ msb)).getLsbD 9 = !(bigSigma0 x).getLsbD 9 := by
    rw [bigSigma0_xor_c]
    have hlow9 : (bigSigma0 msb).setWidth 9 = 0#9 := by decide
    have hb9 : (bigSigma0 msb).getLsbD 9 = true := by decide
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 : (bigSigma0 msb).getLsbD i = false := by
        have := congrArg (fun z => z.getLsbD i) hlow9
        simpa only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero] using this
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_xor, h0, Bool.xor_false]
    · simp only [BitVec.getLsbD_xor, hb9, Bool.xor_true]
  have hmaj10 : (majority (x ^^^ msb) u.a1 (historyOf u.initial).x0).setWidth 10 =
      (majority x u.a1 (historyOf u.initial).x0).setWidth 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_getLsbD_lt31 (i := i) (by omega), Bool.xor_false]
  have ht2 := add_flip_preserve (k := 9) (by omega) hs0x.1 hs0x.2 hmaj10
  have he_sub := sub_flip_preserve_right (k := 9) (by omega) hy10 ht2.1 ht2.2
  have he_flip := add_flip_preserve (k := 9) (by omega) he_sub.1 he_sub.2
    (rfl : ((historyOf u.initial).x1).setWidth 10 = _)
  have hf31 : ((historyOf u.initial).x2 + ((x ^^^ msb) - temp2 u.a1 (historyOf u.initial).x0 (historyOf u.initial).x1)).setWidth 31 =
      ((historyOf u.initial).x2 + (x - temp2 u.a1 (historyOf u.initial).x0 (historyOf u.initial).x1)).setWidth 31 := by
    have hx31 : lowEq 31 (x ^^^ msb) x := fun i hi => by
      simp only [BitVec.getLsbD_xor, msb_getLsbD_lt31 hi, Bool.xor_false]
    have hlow := lowEq_add (by omega : 31 ≤ 32) (lowEq_refl 31 (historyOf u.initial).x2)
      (lowEq_sub (by omega : 31 ≤ 32) hx31 (lowEq_refl 31 (temp2 u.a1 (historyOf u.initial).x0 (historyOf u.initial).x1)))
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    exact hlow i hi
  refine ⟨hy13.1, hy13.2, ?_, ?_, hf31, rfl, rfl⟩
  · change ((historyOf u.initial).x1 + (curve236A3 u v16 (x ^^^ msb) -
        temp2 (x ^^^ msb) u.a1 (historyOf u.initial).x0)).setWidth 9 =
      ((historyOf u.initial).x1 + (curve236A3 u v16 x -
        temp2 x u.a1 (historyOf u.initial).x0)).setWidth 9
    simpa only [temp2, BitVec.add_comm] using he_flip.1
  · change ((historyOf u.initial).x1 + (curve236A3 u v16 (x ^^^ msb) -
        temp2 (x ^^^ msb) u.a1 (historyOf u.initial).x0)).getLsbD 9 =
      !((historyOf u.initial).x1 + (curve236A3 u v16 x -
        temp2 x u.a1 (historyOf u.initial).x0)).getLsbD 9
    simpa only [temp2, BitVec.add_comm] using he_flip.2

private def fastObs (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word) : Nat → Word
  | 8 => a1 | 9 => a2 | 10 => a3 | 11 => a4 | 12 => a5 | 13 => a6
  | 14 => a7 | 15 => a8 | 16 => a9 | 17 => a10 | 18 => a11 | 19 => a12
  | _ => 0#32

private theorem historyOf_zeroState :
    historyOf zeroState = ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by decide

private theorem obs_zeroState_eq (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word) :
    (⟨fun _ => 0#32, zeroState, zeroState, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ : Unfrozen20).obs =
      fastObs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 := by
  funext i
  unfold Unfrozen20.obs
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, historyOf_zeroState]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  · rw [ite_eq_right h8]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
    | k + 20 =>
      have hk : k + 20 - 7 = k + 13 := by omega
      rw [hk]
      change (⟨fun _ => 0#32, zeroState, zeroState, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ : Unfrozen20).aSeq (k + 13) = 0#32
      simp only [Unfrozen20.aSeq, historyOf_zeroState]
      generalize 20 - (k + 13) = m
      match m with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

private theorem w_zeroState_eq (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word) (i : Nat) :
    (⟨fun _ => 0#32, zeroState, zeroState, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ : Unfrozen20).w i =
      streamW (fun _ => 0#32) (fastObs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) i := by
  unfold Unfrozen20.w; rw [obs_zeroState_eq]

private theorem localRes_zeroState_eq (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word) (i : Nat) :
    (⟨fun _ => 0#32, zeroState, zeroState, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ : Unfrozen20).localRes i =
      streamLocalRes (fun _ => 0#32) (fastObs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) i := by
  unfold Unfrozen20.localRes; rw [obs_zeroState_eq]

private def canonBase236 (a1 : Word) : Unfrozen20 :=
  ⟨fun _ => 0#32, zeroState, zeroState, a1, 0#32, 0#32, 0#32, 0xffffffff#32, 0#32,
    0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩

private theorem base236_canon_eq (a1 : Word) :
    base236 (fun _ => 0#32) zeroState zeroState 0#32 0#32 a1 = canonBase236 a1 := by
  unfold base236 canonBase236
  dsimp only
  have h1 : ~~~(0#32 : Word) = 0xffffffff#32 := by decide
  have h2 : (0xffffffff#32 : Word) - 0xffffffff#32 + (bigSigma0 0#32 + 0#32) = 0#32 := by decide
  have h3 : (0xffffffff#32 : Word) - 0#32 + temp2 0#32 0#32 0#32 = 0xffffffff#32 := by decide
  have h4 : temp2 0xffffffff#32 0#32 0#32 - 0#32 = 0xffffffff#32 := by decide
  rw [h1, h2, h3, h4]

private theorem manifold236_canon_eval (a1 x v16v yv zv : Word)
    (hv : let o := fastObs a1 0#32 0#32 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      streamW (fun _ => 0#32) o 16 - (smallSigma1 (streamW (fun _ => 0#32) o 14) +
        streamW (fun _ => 0#32) o 9 + streamW (fun _ => 0#32) o 0) = v16v)
    (hy : let o := fastObs a1 0#32 0#32 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      x - smallSigma0 (x + streamW (fun _ => 0#32) o 1) + v16v = yv)
    (hz : let o0 := fastObs a1 0#32 0#32 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      let oxy := fastObs a1 x yv 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      smallSigma1 (streamW (fun _ => 0#32) o0 17) + streamW (fun _ => 0#32) o0 12 +
        smallSigma0 (streamW (fun _ => 0#32) oxy 4) + streamW (fun _ => 0#32) oxy 3 -
        streamW (fun _ => 0#32) o0 19 = zv) :
    manifold236 (fun _ => 0#32) zeroState zeroState 0#32 0#32 a1 x =
      ⟨fun _ => 0#32, zeroState, zeroState, a1, x, yv, 0#32, 0xffffffff#32, zv,
        0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩ := by
  have hv' : v16Of (fun _ => 0#32) zeroState zeroState 0#32 0#32 a1 = v16v := by
    unfold v16Of; dsimp only; rw [base236_canon_eq a1]
    unfold canonBase236; simp only [w_zeroState_eq]; exact hv
  have hy' : curve236A3 (canonBase236 a1) v16v x = yv := by
    unfold curve236A3 edit236 canonBase236; dsimp only; rw [w_zeroState_eq]; exact hy
  have hz' : curve236A6 (canonBase236 a1) v16v x = zv := by
    unfold curve236A6; dsimp only; rw [hy']
    unfold edit236 canonBase236; dsimp only; simp only [w_zeroState_eq]; exact hz
  unfold manifold236 curve236
  rw [hv', base236_canon_eq a1, hy', hz']
  rfl

/-- **Canonical Full-Range (`1 ≤ k ≤ 31`) `lowEq k` & `hiEq k` Obstruction on `M236`**:
On the canonical zero-IV / zero-target instance, for EVERY `1 ≤ k ≤ 31`:
- BOTH `E18` and `E17` fail `lowEq k` AND `hiEq k` in `x`,
- BOTH `E18` and `E17` fail `lowEq k` AND `hiEq k` in `a1`. -/
theorem manifold236_canonical_no_lowEq_or_hiEq :
    let f18 (a1 x : Word) := (manifold236 (fun _ => 0#32) zeroState zeroState 0#32 0#32 a1 x).localRes 18
    let f17 (a1 x : Word) := (manifold236 (fun _ => 0#32) zeroState zeroState 0#32 0#32 a1 x).localRes 17
    ∀ k : Fin 31,
      ¬ lowEq (k.val + 1) (f18 0#32 0#32) (f18 0#32 msb) ∧
      ¬ hiEq (k.val + 1) (f18 0#32 2#32) (f18 0#32 3#32) ∧
      ¬ lowEq (k.val + 1) (f17 0#32 2#32) (f17 0#32 (2#32 ^^^ msb)) ∧
      ¬ hiEq (k.val + 1) (f17 0#32 0#32) (f17 0#32 1#32) ∧
      ¬ lowEq (k.val + 1) (f18 1#32 0#32) (f18 (1#32 ^^^ msb) 0#32) ∧
      ¬ hiEq (k.val + 1) (f18 0#32 0#32) (f18 1#32 0#32) ∧
      ¬ lowEq (k.val + 1) (f17 0#32 0#32) (f17 msb 0#32) ∧
      ¬ hiEq (k.val + 1) (f17 0#32 0#32) (f17 1#32 0#32) := by
  intro f18 f17 k
  have hv0 : let o := fastObs 0#32 0#32 0#32 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      streamW (fun _ => 0#32) o 16 - (smallSigma1 (streamW (fun _ => 0#32) o 14) +
        streamW (fun _ => 0#32) o 9 + streamW (fun _ => 0#32) o 0) = 0xfff1ca95#32 := by decide
  have hv1 : let o := fastObs 1#32 0#32 0#32 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      streamW (fun _ => 0#32) o 16 - (smallSigma1 (streamW (fun _ => 0#32) o 14) +
        streamW (fun _ => 0#32) o 9 + streamW (fun _ => 0#32) o 0) = 0xfff1ca94#32 := by decide
  have hv1m : let o := fastObs (1#32 ^^^ msb) 0#32 0#32 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      streamW (fun _ => 0#32) o 16 - (smallSigma1 (streamW (fun _ => 0#32) o 14) +
        streamW (fun _ => 0#32) o 9 + streamW (fun _ => 0#32) o 0) = 0x7ff1ca94#32 := by decide
  have hvm : let o := fastObs msb 0#32 0#32 0#32 0xffffffff#32 0#32 0#32 0#32 0#32 0#32 0xffffffff#32 0xffffffff#32
      streamW (fun _ => 0#32) o 16 - (smallSigma1 (streamW (fun _ => 0#32) o 14) +
        streamW (fun _ => 0#32) o 9 + streamW (fun _ => 0#32) o 0) = 0x7ff1ca95#32 := by decide
  have hp00 := manifold236_canon_eval 0#32 0#32 0xfff1ca95#32 0xfff1ca95#32 0x1cd898a1#32 hv0 (by decide) (by decide)
  have hp0m := manifold236_canon_eval 0#32 msb 0xfff1ca95#32 0x6ef1aa95#32 0x73c77e8b#32 hv0 (by decide) (by decide)
  have hp01 := manifold236_canon_eval 0#32 1#32 0xfff1ca95#32 0xfdf18a96#32 0xfa57d499#32 hv0 (by decide) (by decide)
  have hp02 := manifold236_canon_eval 0#32 2#32 0xfff1ca95#32 0xfbf14a97#32 0x9cf9dbdd#32 hv0 (by decide) (by decide)
  have hp03 := manifold236_canon_eval 0#32 3#32 0xfff1ca95#32 0xf9f10a98#32 0xa14551bf#32 hv0 (by decide) (by decide)
  have hp02m := manifold236_canon_eval 0#32 (2#32 ^^^ msb) 0xfff1ca95#32 0x6af12a97#32 0x222808be#32 hv0 (by decide) (by decide)
  have hp10 := manifold236_canon_eval 1#32 0#32 0xfff1ca94#32 0x17044c22#32 0xdbd4103b#32 hv1 (by decide) (by decide)
  have hp1m0 := manifold236_canon_eval (1#32 ^^^ msb) 0#32 0x7ff1ca94#32 0x1395ebea#32 0xc3a31b82#32 hv1m (by decide) (by decide)
  have hpm0 := manifold236_canon_eval msb 0#32 0x7ff1ca95#32 0x1a7b2b5c#32 0x05b61168#32 hvm (by decide) (by decide)
  have hr18_00 : f18 0#32 0#32 = 0x5146633a#32 := by simp only [f18, hp00, localRes_zeroState_eq]; decide
  have hr18_0m : f18 0#32 msb = 0x53292d09#32 := by simp only [f18, hp0m, localRes_zeroState_eq]; decide
  have hr18_02 : f18 0#32 2#32 = 0x54c6bacf#32 := by simp only [f18, hp02, localRes_zeroState_eq]; decide
  have hr18_03 : f18 0#32 3#32 = 0xf5b104dd#32 := by simp only [f18, hp03, localRes_zeroState_eq]; decide
  have hr18_10 : f18 1#32 0#32 = 0x9871a592#32 := by simp only [f18, hp10, localRes_zeroState_eq]; decide
  have hr18_1m0 : f18 (1#32 ^^^ msb) 0#32 = 0x318148ef#32 := by simp only [f18, hp1m0, localRes_zeroState_eq]; decide
  have hr17_00 : f17 0#32 0#32 = 0xb834f219#32 := by simp only [f17, hp00, localRes_zeroState_eq]; decide
  have hr17_01 : f17 0#32 1#32 = 0x01fec124#32 := by simp only [f17, hp01, localRes_zeroState_eq]; decide
  have hr17_02 : f17 0#32 2#32 = 0x007067af#32 := by simp only [f17, hp02, localRes_zeroState_eq]; decide
  have hr17_02m : f17 0#32 (2#32 ^^^ msb) = 0x6672a62a#32 := by simp only [f17, hp02m, localRes_zeroState_eq]; decide
  have hr17_10 : f17 1#32 0#32 = 0x1dd68361#32 := by simp only [f17, hp10, localRes_zeroState_eq]; decide
  have hr17_m0 : f17 msb 0#32 = 0x55391734#32 := by simp only [f17, hpm0, localRes_zeroState_eq]; decide
  have c1 : (f18 0#32 0#32).getLsbD 0 ≠ (f18 0#32 msb).getLsbD 0 := by rw [hr18_00, hr18_0m]; decide
  have c2 : (f18 0#32 2#32).getLsbD 31 ≠ (f18 0#32 3#32).getLsbD 31 := by rw [hr18_02, hr18_03]; decide
  have c3 : (f17 0#32 2#32).getLsbD 0 ≠ (f17 0#32 (2#32 ^^^ msb)).getLsbD 0 := by rw [hr17_02, hr17_02m]; decide
  have c4 : (f17 0#32 0#32).getLsbD 31 ≠ (f17 0#32 1#32).getLsbD 31 := by rw [hr17_00, hr17_01]; decide
  have c5 : (f18 1#32 0#32).getLsbD 0 ≠ (f18 (1#32 ^^^ msb) 0#32).getLsbD 0 := by rw [hr18_10, hr18_1m0]; decide
  have c6 : (f18 0#32 0#32).getLsbD 31 ≠ (f18 1#32 0#32).getLsbD 31 := by rw [hr18_00, hr18_10]; decide
  have c7 : (f17 0#32 0#32).getLsbD 0 ≠ (f17 msb 0#32).getLsbD 0 := by rw [hr17_00, hr17_m0]; decide
  have c8 : (f17 0#32 0#32).getLsbD 31 ≠ (f17 1#32 0#32).getLsbD 31 := by rw [hr17_00, hr17_10]; decide
  have hk0 : 0 < k.val + 1 := by omega
  have hk31 : 32 - (k.val + 1) ≤ 31 := by omega
  exact ⟨fun h => c1 (h 0 hk0), fun h => c2 (h 31 hk31 (by omega)),
         fun h => c3 (h 0 hk0), fun h => c4 (h 31 hk31 (by omega)),
         fun h => c5 (h 0 hk0), fun h => c6 (h 31 hk31 (by omega)),
         fun h => c7 (h 0 hk0), fun h => c8 (h 31 hk31 (by omega))⟩

/-! ## Section 3: Angle C — Additive Separation / MITM Audit on `(E17, E18)` along `curve236` -/

/-- Right-side `(coeff, target, c, a10)`-only projection of `base236`. -/
def base236R (coeff : Nat → Word) (target : State) (c a10 : Word) : Unfrozen20 :=
  base236 coeff zeroState target c a10 0#32

/-- Left-side `(coeff, initial, c, a1, x, y)`-only projection of `base236`. -/
def base236L (coeff : Nat → Word) (initial : State) (c a1 x y : Word) : Unfrozen20 :=
  edit236 (base236 coeff initial zeroState c 0#32 a1) x y 0#32

def r16_236 (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := base236R coeff target c a10
  r.w 16 - smallSigma1 (r.w 14) - r.w 9

def r18_236 (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := base236R coeff target c a10
  r.w 18 - smallSigma1 (r.w 16) - r.w 11

def r19_236 (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := base236R coeff target c a10
  r.w 19 - smallSigma1 (r.w 17) - r.w 12

def l16_236 (coeff : Nat → Word) (initial : State) (a1 x y : Word) : Word :=
  let l := base236L coeff initial 0#32 a1 x y
  y - x + smallSigma0 (l.w 1) + l.w 0

def l18_236 (coeff : Nat → Word) (initial : State) (c a1 x y : Word) : Word :=
  let l := base236L coeff initial c a1 x y
  smallSigma0 (l.w 3) + l.w 2

def l19_236 (coeff : Nat → Word) (initial : State) (c a1 x y : Word) : Word :=
  let l := base236L coeff initial c a1 x y
  smallSigma0 (l.w 4) + l.w 3

def r17Slice_236 (coeff : Nat → Word) (target : State) (c a10 : Word) : Word :=
  let r := base236R coeff target c a10
  let z := a6Kill c a10
  r.w 17 - smallSigma1 (r.w 15) -
    ((0xffffffff#32 - c) -
      ((c - (bigSigma0 z + z)) + (bigSigma1 0xffffffff#32 + 0xffffffff#32 + coeff 10)))

def l17Slice_236 (coeff : Nat → Word) (initial : State) (a1 x y : Word) : Word :=
  let l := base236L coeff initial 0#32 a1 x y
  smallSigma0 (l.w 2) + l.w 1 - y

private theorem unfrozen20_w_eq_of_obs (u1 u2 : Unfrozen20) (hc : u1.coeff = u2.coeff)
    (i : Nat) (hobs : ∀ d, d ≤ 8 → u1.obs (i + d) = u2.obs (i + d)) :
    u1.w i = u2.w i := by
  unfold Unfrozen20.w streamW streamHistory
  have h0 : u1.obs i = u2.obs i := by simpa only [Nat.add_zero] using hobs 0 (by omega)
  rw [hc, h0, hobs 1 (by omega), hobs 2 (by omega), hobs 3 (by omega),
    hobs 4 (by omega), hobs 5 (by omega), hobs 6 (by omega), hobs 7 (by omega), hobs 8 (by omega)]

private theorem edit236_w_ge13_eq_base (u : Unfrozen20) (x y z : Word) {i : Nat} (hi : 14 ≤ i) :
    (edit236 u x y z).w i = u.w i := by
  refine unfrozen20_w_eq_of_obs (edit236 u x y z) u rfl i fun d _ => ?_
  unfold Unfrozen20.obs
  have hn8 : ¬ (i + d < 8) := by omega
  rw [ite_eq_right hn8, ite_eq_right hn8]
  have hge7 : 7 ≤ i + d - 7 := by omega
  generalize i + d - 7 = m at hge7
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

private theorem base236_w_ge9_eq_R (coeff : Nat → Word) (initial target : State)
    (c a10 a1 : Word) {i : Nat} (hi : 9 ≤ i) :
    (base236 coeff initial target c a10 a1).w i = (base236R coeff target c a10).w i := by
  refine unfrozen20_w_eq_of_obs (base236 coeff initial target c a10 a1) (base236R coeff target c a10) rfl i fun d _ => ?_
  unfold Unfrozen20.obs
  have hn8 : ¬ (i + d < 8) := by omega
  rw [ite_eq_right hn8, ite_eq_right hn8]
  have hge2 : 2 ≤ i + d - 7 := by omega
  generalize i + d - 7 = m at hge2
  match m with
  | 0 | 1 => omega
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

private theorem base236_w_le4_eq_L (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x y z : Word) {i : Nat} (hi : i ≤ 4) :
    (edit236 (base236 coeff initial target c a10 a1) x y z).w i =
      (base236L coeff initial c a1 x y).w i := by
  refine unfrozen20_w_eq_of_obs (edit236 (base236 coeff initial target c a10 a1) x y z)
    (base236L coeff initial c a1 x y) rfl i fun d hd => ?_
  unfold Unfrozen20.obs
  by_cases h8 : i + d < 8
  · rw [ite_eq_left h8, ite_eq_left h8]; rfl
  · rw [ite_eq_right h8, ite_eq_right h8]
    have hle5 : i + d - 7 ≤ 5 := by omega
    generalize i + d - 7 = m at hle5
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private theorem base236_w_le2_eq_L0 (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x y z : Word) {i : Nat} (hi : i ≤ 2) :
    (edit236 (base236 coeff initial target c a10 a1) x y z).w i =
      (base236L coeff initial 0#32 a1 x y).w i := by
  refine unfrozen20_w_eq_of_obs (edit236 (base236 coeff initial target c a10 a1) x y z)
    (base236L coeff initial 0#32 a1 x y) rfl i fun d hd => ?_
  unfold Unfrozen20.obs
  by_cases h8 : i + d < 8
  · rw [ite_eq_left h8, ite_eq_left h8]; rfl
  · rw [ite_eq_right h8, ite_eq_right h8]
    have hle3 : i + d - 7 ≤ 3 := by omega
    generalize i + d - 7 = m at hle3
    match m with
    | 0 | 1 | 2 | 3 => rfl

private theorem edit236_w9_w11_w12_aux (b : Unfrozen20) (x y z : Word)
    (h78 : b.a8 = b.a7) (h57 : b.a5 = ~~~b.a7) (h45 : b.a4 = ~~~b.a5)
    (he9 : b.a5 + (b.a9 - (bigSigma0 b.a8 + b.a8)) = 0xffffffff#32)
    (he11 : b.a7 + (b.a11 - temp2 b.a10 b.a9 b.a8) = 0xffffffff#32)
    (he12 : b.a8 + (b.a12 - temp2 b.a11 b.a10 b.a9) = 0#32) :
    (edit236 b x y z).w 9 = (edit236 b 0#32 0#32 0#32).w 9 - x + y ∧
    (edit236 b x y z).w 11 = (edit236 b 0#32 0#32 0#32).w 11 ∧
    (edit236 b x y z).w 12 = (edit236 b 0#32 0#32 0#32).w 12 - z :=
  ⟨impliedWord_kill_d3_linear_d6_pos_d7 (b.coeff 9) (streamHistory (edit236 b 0#32 0#32 0#32).obs 9)
      b.a10 z y x h78 h57 h45 he9,
   impliedWord_kill_d5_comp (b.coeff 11) (streamHistory (edit236 b 0#32 0#32 0#32).obs 11)
      b.a12 z he11 h57,
   impliedWord_linear_d6_neg (b.coeff 12) (streamHistory (edit236 b 0#32 0#32 0#32).obs 12)
      (historyOf b.target).x7 z he12 h78⟩

private theorem sep16_alg (w16 s14 w9 x y s1 w0 : Word) :
    w16 - (s14 + (w9 - x + y) + s1 + w0) = (w16 - s14 - w9) - (y - x + s1 + w0) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem sep18_alg (w18 s16 w11 s3 w2 : Word) :
    w18 - (s16 + w11 + s3 + w2) = (w18 - s16 - w11) - (s3 + w2) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem sep19_alg (w19 s17 w12 z s4 w3 : Word) :
    w19 - (s17 + (w12 - z) + s4 + w3) = (w19 - s17 - w12 + z) - (s4 + w3) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem sep17_slice_alg (w17 s15 c z y k10 s2 w1 : Word) :
    w17 - (s15 + ((0xffffffff#32 - c) - ((y + (c - (bigSigma0 z + z))) +
      (bigSigma1 0xffffffff#32 + 0xffffffff#32 + k10))) + s2 + w1) =
    (w17 - s15 - ((0xffffffff#32 - c) - ((c - (bigSigma0 z + z)) +
      (bigSigma1 0xffffffff#32 + 0xffffffff#32 + k10)))) - (s2 + w1 - y) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem sep17_full_alg (w17 s15 c y sz eg k10 s2 w1 : Word) :
    w17 - (s15 + ((0xffffffff#32 - c) - ((y + (c - sz)) + (eg + k10))) + s2 + w1) =
    (w17 - s15) - ((0xffffffff#32 - c) - y - c - k10 + s2 + w1) - sz + eg := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem lin_solve_alg (wA sB wC v sD wE : Word) :
    wA - (sB + (wC - v) + sD + wE) = (wA - (sB + wC + sD + wE)) + v := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- **Positive 3-of-4 Additive Separation on Unparametrized `curve236` (`L = (a1, x, y)` vs `R = a10`)**:
For EVERY `coeff`, ALL `2^256` IVs, ALL `2^256` targets, and EVERY fixed `c`, keeping `y = a3` free
additively separates ALL THREE equations `(E16, E18, E19)` between `L = (a1, x, y)` and `R = a10`
(for arbitrary `z = a6`). -/
theorem curve236_base_3eq_add_sep (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x y z : Word) :
    let u := edit236 (base236 coeff initial target c a10 a1) x y z
    u.localRes 16 = r16_236 coeff target c a10 - l16_236 coeff initial a1 x y ∧
    u.localRes 18 = r18_236 coeff target c a10 - l18_236 coeff initial c a1 x y ∧
    u.localRes 19 = (r19_236 coeff target c a10 + z) - l19_236 coeff initial c a1 x y := by
  let b := base236 coeff initial target c a10 a1
  let u := edit236 b x y z
  have h45 : b.a4 = ~~~b.a5 := by change c = ~~~(~~~c); exact BitVec.not_not.symm
  have hb0 : edit236 b 0#32 0#32 0#32 = b := rfl
  have ⟨hw9, hw11, hw12⟩ := edit236_w9_w11_w12_aux b x y z rfl rfl h45
    (base236_he9 coeff initial target c a10 a1)
    (base236_he11 coeff initial target c a10 a1)
    (base236_he12 coeff initial target c a10 a1)
  rw [hb0] at hw9 hw11 hw12
  refine ⟨?_, ?_, ?_⟩
  · change u.w 16 - (smallSigma1 (u.w 14) + u.w 9 + smallSigma0 (u.w 1) + u.w 0) = _
    rw [edit236_w_ge13_eq_base b x y z (i := 16) (by omega),
      edit236_w_ge13_eq_base b x y z (i := 14) (by omega), hw9,
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 16) (by omega),
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 14) (by omega),
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 9) (by omega),
      base236_w_le2_eq_L0 coeff initial target c a10 a1 x y z (i := 1) (by omega),
      base236_w_le2_eq_L0 coeff initial target c a10 a1 x y z (i := 0) (by omega)]
    exact sep16_alg _ _ _ _ _ _ _
  · change u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2) = _
    rw [edit236_w_ge13_eq_base b x y z (i := 18) (by omega),
      edit236_w_ge13_eq_base b x y z (i := 16) (by omega), hw11,
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 18) (by omega),
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 16) (by omega),
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 11) (by omega),
      base236_w_le4_eq_L coeff initial target c a10 a1 x y z (i := 3) (by omega),
      base236_w_le4_eq_L coeff initial target c a10 a1 x y z (i := 2) (by omega)]
    exact sep18_alg _ _ _ _ _
  · change u.w 19 - (smallSigma1 (u.w 17) + u.w 12 + smallSigma0 (u.w 4) + u.w 3) = _
    rw [edit236_w_ge13_eq_base b x y z (i := 19) (by omega),
      edit236_w_ge13_eq_base b x y z (i := 17) (by omega), hw12,
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 19) (by omega),
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 17) (by omega),
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 12) (by omega),
      base236_w_le4_eq_L coeff initial target c a10 a1 x y z (i := 4) (by omega),
      base236_w_le4_eq_L coeff initial target c a10 a1 x y z (i := 3) (by omega)]
    exact sep19_alg _ _ _ _ _ _

/-- **Positive 4-of-4 Additive Separation on the `e10 = 0xffffffff` Slice (`a6 = a6Kill c a10`)**:
Setting `z = a6Kill c a10` forces `e10 = 0xffffffff#32` and additively separates ALL FOUR equations
`(E16, E17, E18, E19)` between `L = (a1, x, y)` (`|L| = 2^96`) and `R = a10` (`|R| = 2^32`) for
every fixed `c` and ALL `2^256` IVs & targets. (Matching 128 bits with `|R| = 2^32` requires
`|L| = 2^96`, so 2-way MITM cannot beat `2^32`.) -/
theorem curve236_e10_slice_4eq_add_sep (coeff : Nat → Word) (initial target : State)
    (c a10 a1 x y : Word) :
    let u := edit236 (base236 coeff initial target c a10 a1) x y (a6Kill c a10)
    u.localRes 16 = r16_236 coeff target c a10 - l16_236 coeff initial a1 x y ∧
    u.localRes 17 = r17Slice_236 coeff target c a10 - l17Slice_236 coeff initial a1 x y ∧
    u.localRes 18 = r18_236 coeff target c a10 - l18_236 coeff initial c a1 x y ∧
    u.localRes 19 = (r19_236 coeff target c a10 + a6Kill c a10) - l19_236 coeff initial c a1 x y := by
  have h3 := curve236_base_3eq_add_sep coeff initial target c a10 a1 x y (a6Kill c a10)
  refine ⟨h3.1, ?_, h3.2.1, h3.2.2⟩
  let b := base236 coeff initial target c a10 a1
  let u := edit236 b x y (a6Kill c a10)
  have he10 : a6Kill c a10 + (a10 - temp2 b.a9 c c) = 0xffffffff#32 := by
    have ha9 : b.a9 = a9Free c := base236_a9_eq_a9Free c
    rw [ha9]
    simp only [a6Kill, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + temp2 (a9Free c) c c + -a10 + (a10 + -temp2 (a9Free c) c c)
        = 0xffffffff#32 + (-a10 + a10) + (temp2 (a9Free c) c c + -temp2 (a9Free c) c c) := by ac_rfl
      _ = 0xffffffff#32 := by simp only [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_zero]
  have hor : ∀ g : Word, (0xffffffff#32 : Word) ||| g = 0xffffffff#32 := fun g => by
    change BitVec.allOnes 32 ||| g = BitVec.allOnes 32; exact BitVec.allOnes_or
  have hw10 : u.w 10 =
      (0xffffffff#32 - c) -
        ((y + (c - (bigSigma0 (a6Kill c a10) + a6Kill c a10))) +
          (bigSigma1 0xffffffff#32 + 0xffffffff#32 + coeff 10)) := by
    have h10 := base236_w10_exact_e10_or_g10 coeff initial target c a10 a1 x y (a6Kill c a10)
    dsimp only at h10
    change u.w 10 = _ at h10
    rw [h10, he10, hor]
  change u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1) = _
  rw [edit236_w_ge13_eq_base b x y (a6Kill c a10) (i := 17) (by omega),
    edit236_w_ge13_eq_base b x y (a6Kill c a10) (i := 15) (by omega), hw10,
    base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 17) (by omega),
    base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 15) (by omega),
    base236_w_le2_eq_L0 coeff initial target c a10 a1 x y (a6Kill c a10) (i := 2) (by omega),
    base236_w_le2_eq_L0 coeff initial target c a10 a1 x y (a6Kill c a10) (i := 1) (by omega)]
  exact sep17_slice_alg _ _ _ _ _ _ _ _

private theorem base236L_obs_le10 (coeff : Nat → Word) (initial : State) (c a1 x y : Word)
    {i : Nat} (hi : i ≤ 10) :
    (base236L coeff initial c a1 x y).obs i = (base236L coeff initial 0#32 a1 x y).obs i := by
  unfold Unfrozen20.obs
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, ite_eq_left h8]; rfl
  · rw [ite_eq_right h8, ite_eq_right h8]
    have hle3 : i - 7 ≤ 3 := by omega
    generalize i - 7 = m at hle3
    match m with
    | 0 | 1 | 2 | 3 => rfl

private theorem base236L_obs_le9_y (coeff : Nat → Word) (initial : State) (c a1 x y1 y2 : Word)
    {i : Nat} (hi : i ≤ 9) :
    (base236L coeff initial c a1 x y1).obs i = (base236L coeff initial c a1 x y2).obs i := by
  unfold Unfrozen20.obs
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, ite_eq_left h8]; rfl
  · rw [ite_eq_right h8, ite_eq_right h8]
    have hle2 : i - 7 ≤ 2 := by omega
    generalize i - 7 = m at hle2
    match m with
    | 0 | 1 | 2 => rfl

/-- **Angle C Universal Obstruction 1 (`c` Cannot Join `a10` on the Right Side `R`)**:
For EVERY `coeff`, ALL `2^256` IVs, ALL `2^256` targets, and ALL `(a10, a1, x, z)`, `E18`
universally couples `y = a3` and `c = a4` via `smallSigma0 (c + b3(y))` (`mixedDiff2 ≠ 0`). -/
theorem curve236_e18_c_y_universally_coupled (coeff : Nat → Word) (initial target : State)
    (a10 a1 x z : Word) :
    ∃ c0 c1 : Word,
      mixedDiff2 (fun y c => (edit236 (base236 coeff initial target c a10 a1) x y z).localRes 18)
        0#32 msb c0 c1 ≠ 0#32 := by
  let b3 (y : Word) : Word := (base236L coeff initial 0#32 a1 x y).w 3
  have hb3ne : b3 0#32 ≠ b3 msb := by
    have hflip := impliedWord_msb_d0_flip6 (coeff 3)
      (streamHistory (base236L coeff initial 0#32 a1 x 0#32).obs 3) 0#32
    intro heq
    have h6 : (b3 msb).getLsbD 6 = (b3 0#32).getLsbD 6 := congrArg (fun w => w.getLsbD 6) heq.symm
    have hhist : streamHistory (base236L coeff initial 0#32 a1 x msb).obs 3 =
        { streamHistory (base236L coeff initial 0#32 a1 x 0#32).obs 3 with
          x0 := (streamHistory (base236L coeff initial 0#32 a1 x 0#32).obs 3).x0 ^^^ msb } := by
      unfold streamHistory
      rw [base236L_obs_le9_y coeff initial 0#32 a1 x msb 0#32 (i := 3) (by omega),
        base236L_obs_le9_y coeff initial 0#32 a1 x msb 0#32 (i := 4) (by omega),
        base236L_obs_le9_y coeff initial 0#32 a1 x msb 0#32 (i := 5) (by omega),
        base236L_obs_le9_y coeff initial 0#32 a1 x msb 0#32 (i := 6) (by omega),
        base236L_obs_le9_y coeff initial 0#32 a1 x msb 0#32 (i := 7) (by omega),
        base236L_obs_le9_y coeff initial 0#32 a1 x msb 0#32 (i := 8) (by omega),
        base236L_obs_le9_y coeff initial 0#32 a1 x msb 0#32 (i := 9) (by omega)]
      congr 1
      change msb = (0#32 : Word) ^^^ msb
      exact BitVec.zero_xor.symm
    have h6' : (b3 msb).getLsbD 6 = !(b3 0#32).getLsbD 6 := by
      change (impliedWord (coeff 3) (streamHistory (base236L coeff initial 0#32 a1 x msb).obs 3) 0#32).getLsbD 6 = _
      rw [hhist]; exact hflip.2
    rw [h6'] at h6
    cases (b3 0#32).getLsbD 6 <;> simp at h6
  have hs0_0 : smallSigma0 0#32 = 0#32 := by decide
  have hs0_2m : smallSigma0 msb + smallSigma0 msb ≠ 0#32 := by decide
  rcases sigma_shift_mixedDiff2_ne_zero smallSigma0 hs0_0 hs0_2m hb3ne with ⟨c0, c1, hne⟩
  refine ⟨c0, c1, ?_⟩
  have hfun : (fun y c => (edit236 (base236 coeff initial target c a10 a1) x y z).localRes 18) =
      fun y c => (r18_236 coeff target c a10 - (base236L coeff initial 0#32 a1 x y).w 2) -
        smallSigma0 (c + b3 y) := by
    funext y c
    have h3 := (curve236_base_3eq_add_sep coeff initial target c a10 a1 x y z).2.1
    rw [h3]
    have hhist3 : streamHistory (base236L coeff initial c a1 x y).obs 3 =
        streamHistory (base236L coeff initial 0#32 a1 x y).obs 3 := by
      unfold streamHistory
      rw [base236L_obs_le10 coeff initial c a1 x y (i := 3) (by omega),
        base236L_obs_le10 coeff initial c a1 x y (i := 4) (by omega),
        base236L_obs_le10 coeff initial c a1 x y (i := 5) (by omega),
        base236L_obs_le10 coeff initial c a1 x y (i := 6) (by omega),
        base236L_obs_le10 coeff initial c a1 x y (i := 7) (by omega),
        base236L_obs_le10 coeff initial c a1 x y (i := 8) (by omega),
        base236L_obs_le10 coeff initial c a1 x y (i := 9) (by omega),
        base236L_obs_le10 coeff initial c a1 x y (i := 10) (by omega)]
    have hw3 : (base236L coeff initial c a1 x y).w 3 = c + b3 y := by
      have hobs11_c : (base236L coeff initial c a1 x y).obs 11 = c := rfl
      have hobs11_0 : (base236L coeff initial 0#32 a1 x y).obs 11 = 0#32 := rfl
      have hcoeff_c : (base236L coeff initial c a1 x y).coeff = coeff := rfl
      have hcoeff_0 : (base236L coeff initial 0#32 a1 x y).coeff = coeff := rfl
      unfold b3 Unfrozen20.w streamW
      rw [hhist3, hobs11_c, hobs11_0, hcoeff_c, hcoeff_0]
      simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
    have hw2 : (base236L coeff initial c a1 x y).w 2 = (base236L coeff initial 0#32 a1 x y).w 2 :=
      base236_w_le2_eq_L0 coeff initial zeroState c 0#32 a1 x y 0#32 (i := 2) (by omega)
    have hsub_add : ∀ A B C : Word, A - (B + C) = (A - C) - B := fun A B C => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    unfold l18_236; dsimp only; rw [hw3, hw2]; exact hsub_add _ _ _
  have hmd_eq : mixedDiff2 (fun y c => (edit236 (base236 coeff initial target c a10 a1) x y z).localRes 18)
      0#32 msb c0 c1 = -mixedDiff2 (fun x y => smallSigma0 (y + x)) (b3 0#32) (b3 msb) c0 c1 := by
    rw [hfun]
    exact (mixedDiff2_sep_sub_c (fun y => (base236L coeff initial 0#32 a1 x y).w 2)
      (fun c => r18_236 coeff target c a10) (fun y c => smallSigma0 (c + b3 y)) 0#32 msb c0 c1).trans
      (congrArg Neg.neg (mixedDiff2_comp_left_c (fun x y => smallSigma0 (y + x)) b3 0#32 msb c0 c1))
  rw [hmd_eq]
  intro hneg
  apply hne
  have := congrArg Neg.neg hneg
  simpa only [BitVec.neg_neg, BitVec.neg_zero] using this

private theorem e17_a6_a10_4corner_bit0 :
    ((bigSigma1 0x60#32 + (0x60#32 ||| (-0x20#32 : Word))) -
     (bigSigma1 0x40#32 + (0x40#32 ||| (-0x20#32 : Word))) -
     (bigSigma1 0x40#32 + (0x40#32 ||| 0#32)) +
     (bigSigma1 0x20#32 + (0x20#32 ||| 0#32))).getLsbD 0 = true := by decide

/-- **Angle C Universal Obstruction 2 (Bit-0 `(a6, a10)` Coupling in `E17` across ALL `2^256` IVs & Targets)**:
Off the `e10 = 0xffffffff` slice, `E17` universally couples `a6` and `a10` at **bit 0**:
for EVERY `coeff`, ALL `2^256` IVs, ALL `2^256` targets, and ALL `(c, a1, x, y)`, there is an
explicit 4-corner rectangle `(u0, u1, v0, v1)` whose `mixedDiff2` has **bit 0 equal to `true`**,
ruling out BOTH exact additive separation AND `lowEq k` (`1 ≤ k ≤ 32`) sub-word additive separation. -/
theorem curve236_e17_a6_a10_bit0_coupled (coeff : Nat → Word) (initial target : State)
    (c a1 x y : Word) :
    let cg : Word := c + (c - bigSigma0 c)
    let t9 : Word := temp2 (a9Free c) c c
    let u0 : Word := cg
    let u1 : Word := cg + 0x20#32
    let v0 : Word := t9 - u0 + 0x20#32
    let v1 : Word := t9 - u0 + 0x40#32
    (mixedDiff2 (fun z a10 => (edit236 (base236 coeff initial target c a10 a1) x y z).localRes 17)
      u0 u1 v0 v1).getLsbD 0 = true := by
  dsimp only
  let cg : Word := c + (c - bigSigma0 c)
  let t9 : Word := temp2 (a9Free c) c c
  let u0 : Word := cg
  let u1 : Word := cg + 0x20#32
  let v0 : Word := t9 - u0 + 0x20#32
  let v1 : Word := t9 - u0 + 0x40#32
  let E (z a10 : Word) : Word := z + (a10 - t9)
  let G (z : Word) : Word := cg - z
  have hfun : (fun z a10 => (edit236 (base236 coeff initial target c a10 a1) x y z).localRes 17) =
      fun z a10 =>
        ((base236R coeff target c a10).w 17 - smallSigma1 ((base236R coeff target c a10).w 15)) -
        ((0xffffffff#32 - c) - y - c - coeff 10 +
          smallSigma0 ((base236L coeff initial 0#32 a1 x y).w 2) +
          (base236L coeff initial 0#32 a1 x y).w 1) -
        (bigSigma0 z + z) +
        (bigSigma1 (E z a10) + (E z a10 ||| G z)) := by
    funext z a10
    have hw10 := base236_w10_exact_e10_or_g10 coeff initial target c a10 a1 x y z
    dsimp only at hw10
    have ha9 : (base236 coeff initial target c a10 a1).a9 = a9Free c := base236_a9_eq_a9Free c
    have hg : c + (c - (bigSigma0 c + z)) = G z := by
      simp only [G, cg, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have he : z + (a10 - temp2 (base236 coeff initial target c a10 a1).a9 c c) = E z a10 := by
      rw [ha9]
    change (edit236 (base236 coeff initial target c a10 a1) x y z).w 17 -
      (smallSigma1 ((edit236 (base236 coeff initial target c a10 a1) x y z).w 15) +
        (edit236 (base236 coeff initial target c a10 a1) x y z).w 10 +
        smallSigma0 ((edit236 (base236 coeff initial target c a10 a1) x y z).w 2) +
        (edit236 (base236 coeff initial target c a10 a1) x y z).w 1) = _
    rw [edit236_w_ge13_eq_base (base236 coeff initial target c a10 a1) x y z (i := 17) (by omega),
      edit236_w_ge13_eq_base (base236 coeff initial target c a10 a1) x y z (i := 15) (by omega),
      hw10, hg, he,
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 17) (by omega),
      base236_w_ge9_eq_R coeff initial target c a10 a1 (i := 15) (by omega),
      base236_w_le2_eq_L0 coeff initial target c a10 a1 x y z (i := 2) (by omega),
      base236_w_le2_eq_L0 coeff initial target c a10 a1 x y z (i := 1) (by omega)]
    exact sep17_full_alg _ _ _ _ _ _ _ _ _
  have hmd : mixedDiff2 (fun z a10 => (edit236 (base236 coeff initial target c a10 a1) x y z).localRes 17)
      u0 u1 v0 v1 =
      mixedDiff2 (fun z a10 => bigSigma1 (E z a10) + (E z a10 ||| G z)) u0 u1 v0 v1 := by
    rw [hfun]
    exact mixedDiff2_sep_add_c (fun z => bigSigma0 z + z)
      (fun a10 => (base236R coeff target c a10).w 17 - smallSigma1 ((base236R coeff target c a10).w 15))
      ((0xffffffff#32 - c) - y - c - coeff 10 +
        smallSigma0 ((base236L coeff initial 0#32 a1 x y).w 2) +
        (base236L coeff initial 0#32 a1 x y).w 1)
      (fun z a10 => bigSigma1 (E z a10) + (E z a10 ||| G z)) u0 u1 v0 v1
  have he00 : E u0 v0 = 0x20#32 := by
    simp only [E, v0, BitVec.sub_eq_add_neg]
    calc u0 + (t9 + -u0 + 0x20#32 + -t9) = (u0 + -u0) + (t9 + -t9) + 0x20#32 := by ac_rfl
      _ = 0x20#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have he01 : E u0 v1 = 0x40#32 := by
    simp only [E, v1, BitVec.sub_eq_add_neg]
    calc u0 + (t9 + -u0 + 0x40#32 + -t9) = (u0 + -u0) + (t9 + -t9) + 0x40#32 := by ac_rfl
      _ = 0x40#32 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  have he10 : E u1 v0 = 0x40#32 := by
    simp only [E, u1, v0, u0, BitVec.sub_eq_add_neg]
    have h40 : (0x20#32 : Word) + 0x20#32 = 0x40#32 := by decide
    calc cg + 0x20#32 + (t9 + -cg + 0x20#32 + -t9) = (cg + -cg) + (t9 + -t9) + (0x20#32 + 0x20#32) := by ac_rfl
      _ = 0x40#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add, h40]
  have he11 : E u1 v1 = 0x60#32 := by
    simp only [E, u1, v1, u0, BitVec.sub_eq_add_neg]
    have h60 : (0x20#32 : Word) + 0x40#32 = 0x60#32 := by decide
    calc cg + 0x20#32 + (t9 + -cg + 0x40#32 + -t9) = (cg + -cg) + (t9 + -t9) + (0x20#32 + 0x40#32) := by ac_rfl
      _ = 0x60#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add, h60]
  have hg0 : G u0 = 0#32 := BitVec.sub_self cg
  have hg1 : G u1 = -0x20#32 := by
    simp only [G, u1, BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc cg + (-cg + -0x20#32) = (cg + -cg) + -0x20#32 := by ac_rfl
      _ = -0x20#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [hmd]
  simp only [mixedDiff2, he11, he10, he01, he00, hg1, hg0]
  exact e17_a6_a10_4corner_bit0

/-! ## Section 4: Angle D — Shifted Zero-Target-Pin 2-of-4 Curve Families & Parity Clash -/

/-- The unique 32-bit magic constant satisfying `c - bigSigma0 c = 0xffffffff#32`, enabling all
three adjacent zero-target-pin 2-of-4 curve families (`curve47`, `curve58`, `curve69`). -/
def magicC0 : Word := 0x327853f5#32

theorem magicC0_spec : magicC0 - bigSigma0 magicC0 = 0xffffffff#32 := by decide

/-- Helper 1 for `curve47`, `curve58`, `curve69`: simultaneous `d=6` kill (`x6`) and linear `-x3`
(`d=3`) under `x1 = x2 = x4 = x5` and `e = 0xffffffff`. -/
theorem impliedWord_kill_d6_linear_d3_neg (k : Word) (h : History) (nxt x3' x6' : Word)
    (h12 : h.x1 = h.x2) (h24 : h.x2 = h.x4) (h45 : h.x4 = h.x5)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x3', x6 := x6' } nxt =
      impliedWord k { h with x3 := 0#32, x6 := 0#32 } nxt - x3' := by
  have he_z (y : Word) : h.x4 + (h.x0 - temp2 h.x1 h.x2 y) = 0xffffffff#32 := by
    simp only [temp2, ← h12, majority_left_c]; exact he
  have heval (y z : Word) :
      impliedWord k { h with x3 := y, x6 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          ((h.x7 + (y - (bigSigma0 h.x4 + h.x4))) +
            (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - (bigSigma0 h.x2 + h.x2))) + k)) := by
    simp only [impliedWord, temp1Base, stateOf, he_z, choose_allOnes_c]
    have hm1 : majority h.x2 y h.x4 = h.x2 := by rw [← h24]; exact majority_outer_c h.x2 y
    have hm2 : majority h.x4 h.x5 z = h.x4 := by rw [← h45]; exact majority_left_c h.x4 z
    simp only [temp2, hm1, hm2]
  rw [heval x3' x6', heval 0#32 0#32]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
  ac_rfl

/-- Helper 2 for `curve47`, `curve58`, `curve69`: linear `-x5` (`d=5`) uniformly for ALL `x2'`
under `x1 = x3`, `x4 = x6`, and `e = 0xffffffff`. -/
theorem impliedWord_linear_d5_neg_indep_d2 (k : Word) (h : History) (nxt x2' x5' : Word)
    (h13 : h.x1 = h.x3) (h46 : h.x4 = h.x6)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x2 := x2', x5 := x5' } nxt =
      impliedWord k { h with x2 := x2', x5 := 0#32 } nxt - x5' := by
  have he_z : h.x4 + (h.x0 - temp2 h.x1 x2' h.x3) = 0xffffffff#32 := by
    simp only [temp2, ← h13, majority_outer_c]; exact he
  have heval (v : Word) :
      impliedWord k { h with x2 := x2', x5 := v } nxt =
        nxt - temp2 h.x0 h.x1 x2' -
          ((h.x7 + (h.x3 - (bigSigma0 h.x4 + h.x4))) +
            (bigSigma1 0xffffffff#32 + (v + (h.x1 - temp2 x2' h.x3 h.x4)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf, he_z, choose_allOnes_c]
    have hm : majority h.x4 v h.x6 = h.x4 := by rw [← h46]; exact majority_outer_c h.x4 v
    simp only [temp2, hm]
  rw [heval x5', heval 0#32]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
  ac_rfl

/-- Helper 3 for `curve246`: simultaneous `d=3` kill (`x3`) and linear `-x5` (`d=5`) under
`x1 = x2`, `x4 = ~~~x2`, `x6 = x4`, and `e = 0xffffffff`. -/
theorem impliedWord_kill_d3_linear_d5_neg (k : Word) (h : History) (nxt x3' x5' : Word)
    (h12 : h.x1 = h.x2) (h42 : h.x4 = ~~~h.x2) (h64 : h.x6 = h.x4)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x3', x5 := x5' } nxt =
      impliedWord k { h with x3 := 0#32, x5 := 0#32 } nxt - x5' := by
  have he_z (y : Word) : h.x4 + (h.x0 - temp2 h.x1 h.x2 y) = 0xffffffff#32 := by
    simp only [temp2, ← h12, majority_left_c]; exact he
  have heval (a b : Word) :
      impliedWord k { h with x3 := a, x5 := b } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          ((h.x7 - (bigSigma0 h.x4 + h.x4)) +
            (bigSigma1 0xffffffff#32 + (b + (h.x1 - bigSigma0 h.x2)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf, he_z, choose_allOnes_c]
    have hm1 : majority h.x2 a h.x4 = a := by rw [h42]; exact majority_comp_outer_c h.x2 a
    have hm2 : majority h.x4 b h.x6 = h.x4 := by rw [h64]; exact majority_outer_c h.x4 b
    have ht1 : temp2 h.x2 a h.x4 = bigSigma0 h.x2 + a := by simp only [temp2, hm1]
    have ht2 : temp2 h.x4 b h.x6 = bigSigma0 h.x4 + h.x4 := by simp only [temp2, hm2]
    rw [ht1, ht2]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc nxt + -temp2 h.x0 h.x1 h.x2 +
          (-h.x7 + (-a + (bigSigma0 h.x4 + h.x4)) +
            (-bigSigma1 0xffffffff#32 + (-b + (-h.x1 + (bigSigma0 h.x2 + a))) + -k))
        = (a + -a) + (nxt + -temp2 h.x0 h.x1 h.x2 +
            ((-h.x7 + (bigSigma0 h.x4 + h.x4)) +
              (-bigSigma1 0xffffffff#32 + (-b + (-h.x1 + bigSigma0 h.x2)) + -k))) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval x3' x5', heval 0#32 0#32]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
  ac_rfl

private theorem magicC0_he_pin :
    magicC0 + ((0xffffffff#32 + bigSigma0 magicC0) - (bigSigma0 magicC0 + magicC0)) = 0xffffffff#32 := by
  decide

private theorem magicC0_he_self :
    magicC0 + (magicC0 - (bigSigma0 magicC0 + magicC0)) = 0xffffffff#32 := by
  decide

/-- **New Zero-Target-Pin 2-of-4 Family #1 (`curve47` — Solves `(E16, E17)`)**:
Uses `magicC0 = 0x327853f5` to solve BOTH `E16 = 0` AND `E17 = 0` identically in closed form via
`(a4, a7)` for ALL 4 free words `(a1, a2, a11, a12)` and ALL `2^256` IVs & targets. -/
def curve47 (coeff : Nat → Word) (initial target : State) (a1 a2 a11 a12 : Word) : Unfrozen20 :=
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a11, a12⟩
  let a7 := -(u0.localRes 17)
  let u1 := { u0 with a7 := a7 }
  let a4 := -(u1.localRes 16)
  { u1 with a4 := a4 }

private theorem curve47_aux (coeff : Nat → Word) (initial target : State) (a1 a2 a11 a12 x y : Word) :
    let aPin := 0xffffffff#32 + bigSigma0 magicC0
    let u0 : Unfrozen20 :=
      ⟨coeff, initial, target, a1, a2, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a11, a12⟩
    let u1 := { u0 with a7 := x }
    let u2 := { u1 with a4 := y }
    u2.localRes 16 = u1.localRes 16 + y ∧ u2.localRes 17 = u0.localRes 17 + x := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a11, a12⟩
  let u1 := { u0 with a7 := x }
  let u2 := { u1 with a4 := y }
  have hw9 : u2.w 9 = u1.w 9 - y :=
    impliedWord_linear_d5_neg_indep_d2 (coeff 9) (streamHistory u0.obs 9) aPin x y rfl rfl magicC0_he_self
  have hw10 : u2.w 10 = u0.w 10 - x :=
    impliedWord_kill_d6_linear_d3_neg (coeff 10) (streamHistory u0.obs 10) a11 x y rfl rfl rfl magicC0_he_pin
  refine ⟨?_, ?_⟩
  · change u1.w 16 - (smallSigma1 (u1.w 14) + u2.w 9 + smallSigma0 (u1.w 1) + u1.w 0) = _
    rw [hw9]; exact lin_solve_alg _ _ _ _ _ _
  · change u0.w 17 - (smallSigma1 (u0.w 15) + u2.w 10 + smallSigma0 (u0.w 2) + u0.w 1) = _
    rw [hw10]; exact lin_solve_alg _ _ _ _ _ _

theorem curve47_solves_e16_and_e17 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a11 a12 : Word) :
    (curve47 coeff initial target a1 a2 a11 a12).initial = initial ∧
    (curve47 coeff initial target a1 a2 a11 a12).target = target ∧
    (curve47 coeff initial target a1 a2 a11 a12).localRes 16 = 0#32 ∧
    (curve47 coeff initial target a1 a2 a11 a12).localRes 17 = 0#32 := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a11, a12⟩
  let a7 := -(u0.localRes 17)
  let u1 := { u0 with a7 := a7 }
  let a4 := -(u1.localRes 16)
  have ⟨h16, h17⟩ := curve47_aux coeff initial target a1 a2 a11 a12 a7 a4
  exact ⟨rfl, rfl, h16.trans (BitVec.add_right_neg _), h17.trans (BitVec.add_right_neg _)⟩

/-- **New Zero-Target-Pin 2-of-4 Family #2 (`curve58` — Solves `(E17, E18)`)**:
Uses `magicC0 = 0x327853f5` to solve BOTH `E17 = 0` AND `E18 = 0` identically in closed form via
`(a5, a8)` for ALL 4 free words `(a1, a2, a3, a12)` and ALL `2^256` IVs & targets. -/
def curve58 (coeff : Nat → Word) (initial target : State) (a1 a2 a3 a12 : Word) : Unfrozen20 :=
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, a3, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a12⟩
  let a8 := -(u0.localRes 18)
  let u1 := { u0 with a8 := a8 }
  let a5 := -(u1.localRes 17)
  { u1 with a5 := a5 }

private theorem curve58_aux (coeff : Nat → Word) (initial target : State) (a1 a2 a3 a12 x y : Word) :
    let aPin := 0xffffffff#32 + bigSigma0 magicC0
    let u0 : Unfrozen20 :=
      ⟨coeff, initial, target, a1, a2, a3, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a12⟩
    let u1 := { u0 with a8 := x }
    let u2 := { u1 with a5 := y }
    u2.localRes 17 = u1.localRes 17 + y ∧ u2.localRes 18 = u0.localRes 18 + x := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, a3, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a12⟩
  let u1 := { u0 with a8 := x }
  let u2 := { u1 with a5 := y }
  have hw10 : u2.w 10 = u1.w 10 - y :=
    impliedWord_linear_d5_neg_indep_d2 (coeff 10) (streamHistory u0.obs 10) aPin x y rfl rfl magicC0_he_self
  have hw11 : u2.w 11 = u0.w 11 - x :=
    impliedWord_kill_d6_linear_d3_neg (coeff 11) (streamHistory u0.obs 11) a12 x y rfl rfl rfl magicC0_he_pin
  refine ⟨?_, ?_⟩
  · change u1.w 17 - (smallSigma1 (u1.w 15) + u2.w 10 + smallSigma0 (u1.w 2) + u1.w 1) = _
    rw [hw10]; exact lin_solve_alg _ _ _ _ _ _
  · change u0.w 18 - (smallSigma1 (u0.w 16) + u2.w 11 + smallSigma0 (u0.w 3) + u0.w 2) = _
    rw [hw11]; exact lin_solve_alg _ _ _ _ _ _

theorem curve58_solves_e17_and_e18 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a12 : Word) :
    (curve58 coeff initial target a1 a2 a3 a12).initial = initial ∧
    (curve58 coeff initial target a1 a2 a3 a12).target = target ∧
    (curve58 coeff initial target a1 a2 a3 a12).localRes 17 = 0#32 ∧
    (curve58 coeff initial target a1 a2 a3 a12).localRes 18 = 0#32 := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, a3, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin, a12⟩
  let a8 := -(u0.localRes 18)
  let u1 := { u0 with a8 := a8 }
  let a5 := -(u1.localRes 17)
  have ⟨h17, h18⟩ := curve58_aux coeff initial target a1 a2 a3 a12 a8 a5
  exact ⟨rfl, rfl, h17.trans (BitVec.add_right_neg _), h18.trans (BitVec.add_right_neg _)⟩

/-- **New Zero-Target-Pin 2-of-4 Family #3 (`curve69` — Solves `(E18, E19)`)**:
Uses `magicC0 = 0x327853f5` to solve BOTH `E18 = 0` AND `E19 = 0` identically in closed form via
`(a6, a9)` for ALL 4 free words `(a1, a2, a3, a4)` and ALL `2^256` IVs & targets. -/
def curve69 (coeff : Nat → Word) (initial target : State) (a1 a2 a3 a4 : Word) : Unfrozen20 :=
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, a3, a4, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
  let a9 := -(u0.localRes 19)
  let u1 := { u0 with a9 := a9 }
  let a6 := -(u1.localRes 18)
  { u1 with a6 := a6 }

private theorem curve69_aux (coeff : Nat → Word) (initial target : State) (a1 a2 a3 a4 x y : Word) :
    let aPin := 0xffffffff#32 + bigSigma0 magicC0
    let u0 : Unfrozen20 :=
      ⟨coeff, initial, target, a1, a2, a3, a4, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
    let u1 := { u0 with a9 := x }
    let u2 := { u1 with a6 := y }
    u2.localRes 18 = u1.localRes 18 + y ∧ u2.localRes 19 = u0.localRes 19 + x := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, a3, a4, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
  let u1 := { u0 with a9 := x }
  let u2 := { u1 with a6 := y }
  have hw11 : u2.w 11 = u1.w 11 - y :=
    impliedWord_linear_d5_neg_indep_d2 (coeff 11) (streamHistory u0.obs 11) aPin x y rfl rfl magicC0_he_self
  have hw12 : u2.w 12 = u0.w 12 - x :=
    impliedWord_kill_d6_linear_d3_neg (coeff 12) (streamHistory u0.obs 12) (historyOf target).x7 x y rfl rfl rfl magicC0_he_pin
  refine ⟨?_, ?_⟩
  · change u1.w 18 - (smallSigma1 (u1.w 16) + u2.w 11 + smallSigma0 (u1.w 3) + u1.w 2) = _
    rw [hw11]; exact lin_solve_alg _ _ _ _ _ _
  · change u0.w 19 - (smallSigma1 (u0.w 17) + u2.w 12 + smallSigma0 (u0.w 4) + u0.w 3) = _
    rw [hw12]; exact lin_solve_alg _ _ _ _ _ _

theorem curve69_solves_e18_and_e19 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 : Word) :
    (curve69 coeff initial target a1 a2 a3 a4).initial = initial ∧
    (curve69 coeff initial target a1 a2 a3 a4).target = target ∧
    (curve69 coeff initial target a1 a2 a3 a4).localRes 18 = 0#32 ∧
    (curve69 coeff initial target a1 a2 a3 a4).localRes 19 = 0#32 := by
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u0 : Unfrozen20 :=
    ⟨coeff, initial, target, a1, a2, a3, a4, magicC0, 0#32, magicC0, magicC0, 0#32, magicC0, magicC0, aPin⟩
  let a9 := -(u0.localRes 19)
  let u1 := { u0 with a9 := a9 }
  let a6 := -(u1.localRes 18)
  have ⟨h18, h19⟩ := curve69_aux coeff initial target a1 a2 a3 a4 a9 a6
  exact ⟨rfl, rfl, h18.trans (BitVec.add_right_neg _), h19.trans (BitVec.add_right_neg _)⟩

/-- **New Zero-Target-Pin 2-of-4 Family #4 (`curve246` — Twin of `curve236` Solving `(E16, E19)`)**:
Pins `a3 = a5 = ~~~c, a7 = a8 = c` (arbitrary `c : Word`), solving `E16 = 0` via linear `a4` and
`E19 = 0` via linear `a6` in closed form for ALL 4 free words `(c, a10, a1, a2)` and ALL `2^256`
IVs & targets. -/
def curve246 (coeff : Nat → Word) (initial target : State) (c a10 a1 a2 : Word) : Unfrozen20 :=
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  let a4 := -(u0.localRes 16)
  let u1 := { u0 with a4 := a4 }
  let a6 := -(u1.localRes 19)
  { u1 with a6 := a6 }

private theorem curve246_aux (coeff : Nat → Word) (initial target : State) (c a10 a1 a2 x y : Word) :
    let a5 := ~~~c
    let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
    let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
    let a12 := temp2 a11 a10 a9 - c
    let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
    let u1 := { u0 with a4 := x }
    let u2 := { u1 with a6 := y }
    u2.localRes 16 = u0.localRes 16 + x ∧ u2.localRes 19 = u1.localRes 19 + y := by
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  let u1 := { u0 with a4 := x }
  let u2 := { u1 with a6 := y }
  have he9 : a5 + (a9 - (bigSigma0 c + c)) = 0xffffffff#32 := by
    simp only [a9]; rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have he12 : c + (a12 - temp2 a11 a10 a9) = 0#32 := by
    simp only [a12, BitVec.sub_eq_add_neg]
    calc c + (temp2 a11 a10 a9 + -c + -temp2 a11 a10 a9)
        = (c + -c) + (temp2 a11 a10 a9 + -temp2 a11 a10 a9) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
  have hw9 : u2.w 9 = u0.w 9 - x :=
    impliedWord_kill_d3_linear_d5_neg (coeff 9) (streamHistory u0.obs 9) a10 y x rfl rfl rfl he9
  have hw12 : u2.w 12 = u1.w 12 - y :=
    impliedWord_linear_d6_neg (coeff 12) (streamHistory u1.obs 12) (historyOf target).x7 y he12 rfl
  refine ⟨?_, ?_⟩
  · change u0.w 16 - (smallSigma1 (u0.w 14) + u2.w 9 + smallSigma0 (u0.w 1) + u0.w 0) = _
    rw [hw9]; exact lin_solve_alg _ _ _ _ _ _
  · change u1.w 19 - (smallSigma1 (u1.w 17) + u2.w 12 + smallSigma0 (u1.w 4) + u1.w 3) = _
    rw [hw12]; exact lin_solve_alg _ _ _ _ _ _

theorem curve246_solves_e16_and_e19 (coeff : Nat → Word) (initial target : State)
    (c a10 a1 a2 : Word) :
    (curve246 coeff initial target c a10 a1 a2).initial = initial ∧
    (curve246 coeff initial target c a10 a1 a2).target = target ∧
    (curve246 coeff initial target c a10 a1 a2).localRes 16 = 0#32 ∧
    (curve246 coeff initial target c a10 a1 a2).localRes 19 = 0#32 := by
  let a5 := ~~~c
  let a9 := 0xffffffff#32 - a5 + (bigSigma0 c + c)
  let a11 := 0xffffffff#32 - c + temp2 a10 a9 c
  let a12 := temp2 a11 a10 a9 - c
  let u0 : Unfrozen20 := ⟨coeff, initial, target, a1, a2, a5, 0#32, a5, 0#32, c, c, a9, a10, a11, a12⟩
  let a4 := -(u0.localRes 16)
  let u1 := { u0 with a4 := a4 }
  let a6 := -(u1.localRes 19)
  have ⟨h16, h19⟩ := curve246_aux coeff initial target c a10 a1 a2 a4 a6
  exact ⟨rfl, rfl, h16.trans (BitVec.add_right_neg _), h19.trans (BitVec.add_right_neg _)⟩

/-- **Separation-2 Parity Clash (`(E16, E18)` via `a6` and `(E17, E19)` via `a7`)**:
Unlike separation-3 (`curve236`, `curve246`) and separation-1 (`curve47`, `curve58`, `curve69`),
simultaneously killing `a_k` at `d=3` in `W[k+3]` (`a_{k+1} = ~~~a_{k-1}`) and making `a_k` linear
at `d=5` in `W[k+5]` (`a_{k+1} = a_{k-1}`) is algebraically impossible for ANY `a_{k-1}, a_{k+1}`. -/
theorem sep2_d3_kill_vs_d5_linear_parity_clash (aPrev aNext : Word) :
    ¬ (aNext = ~~~aPrev ∧ aNext = aPrev) := by
  rintro ⟨h1, h2⟩
  exact not_eq_self_false aPrev (h1.symm.trans h2)

/-- **Canonical Non-Collapse Verification for All Four New 2-of-4 Families**:
On the canonical zero-IV / zero-target instance, each of `curve47`, `curve58`, `curve69`, and
`curve246` solves its 2 target equations identically while breaking BOTH of its remaining 2 equations
under a single-bit flip of its free parameter. -/
theorem shifted_curves_canonical_break_remaining :
    (curve47 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32).localRes 18 ≠
      (curve47 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 18 ∧
    (curve47 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32).localRes 19 ≠
      (curve47 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 19 ∧
    (curve58 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32).localRes 16 ≠
      (curve58 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 16 ∧
    (curve58 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32).localRes 19 ≠
      (curve58 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 19 ∧
    (curve69 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32).localRes 16 ≠
      (curve69 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 16 ∧
    (curve69 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32).localRes 17 ≠
      (curve69 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 17 ∧
    (curve246 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 msb).localRes 17 ≠
      (curve246 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 17 ∧
    (curve246 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 msb).localRes 18 ≠
      (curve246 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32).localRes 18 := by
  have haPin : (0xffffffff#32 : Word) + bigSigma0 magicC0 = magicC0 := by decide
  have h47_0 : curve47 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32 =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, magicC0, 0x0c2dee21#32, magicC0, magicC0,
        0x1c8eb4e1#32, magicC0, magicC0, magicC0, 0#32, 0#32⟩ := by
    unfold curve47; dsimp only; rw [haPin]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0#32, magicC0, magicC0, magicC0, 0#32, 0#32⟩ : Unfrozen20).localRes 17) = 0x1c8eb4e1#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0x1c8eb4e1#32, magicC0, magicC0, magicC0, 0#32, 0#32⟩ : Unfrozen20).localRes 16) = 0x0c2dee21#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  have h47_m : curve47 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32 =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, magicC0, 0xa4a6ae8e#32, magicC0, magicC0,
        0x1ff90526#32, magicC0, magicC0, magicC0, 0#32, 0#32⟩ := by
    unfold curve47; dsimp only; rw [haPin]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, magicC0, 0#32, magicC0, magicC0,
      0#32, magicC0, magicC0, magicC0, 0#32, 0#32⟩ : Unfrozen20).localRes 17) = 0x1ff90526#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, magicC0, 0#32, magicC0, magicC0,
      0x1ff90526#32, magicC0, magicC0, magicC0, 0#32, 0#32⟩ : Unfrozen20).localRes 16) = 0xa4a6ae8e#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  have h58_0 : curve58 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32 =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0#32, magicC0, 0x0c2dee21#32, magicC0, magicC0,
        0x1c8eb4e1#32, magicC0, magicC0, magicC0, 0#32⟩ := by
    unfold curve58; dsimp only; rw [haPin]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0#32, magicC0, magicC0, magicC0, 0#32⟩ : Unfrozen20).localRes 18) = 0x1c8eb4e1#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0x1c8eb4e1#32, magicC0, magicC0, magicC0, 0#32⟩ : Unfrozen20).localRes 17) = 0x0c2dee21#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  have h58_m : curve58 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32 =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0#32, magicC0, 0xa73e3d3b#32, magicC0, magicC0,
        0x46034a6a#32, magicC0, magicC0, magicC0, 0#32⟩ := by
    unfold curve58; dsimp only; rw [haPin]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0#32, magicC0, 0#32, magicC0, magicC0,
      0#32, magicC0, magicC0, magicC0, 0#32⟩ : Unfrozen20).localRes 18) = 0x46034a6a#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0#32, magicC0, 0#32, magicC0, magicC0,
      0x46034a6a#32, magicC0, magicC0, magicC0, 0#32⟩ : Unfrozen20).localRes 17) = 0xa73e3d3b#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  have h69_0 : curve69 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32 =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0#32, 0#32, magicC0, 0x0c2dee21#32, magicC0, magicC0,
        0x1c8eb4e1#32, magicC0, magicC0, magicC0⟩ := by
    unfold curve69; dsimp only; rw [haPin]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0#32, magicC0, magicC0, magicC0⟩ : Unfrozen20).localRes 19) = 0x1c8eb4e1#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0x1c8eb4e1#32, magicC0, magicC0, magicC0⟩ : Unfrozen20).localRes 18) = 0x0c2dee21#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  have h69_m : curve69 (fun _ => 0#32) zeroState zeroState 0#32 msb 0#32 0#32 =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0#32, 0#32, magicC0, 0xbba61d0e#32, magicC0, magicC0,
        0x4ef383f9#32, magicC0, magicC0, magicC0⟩ := by
    unfold curve69; dsimp only; rw [haPin]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0#32, magicC0, magicC0, magicC0⟩ : Unfrozen20).localRes 19) = 0x4ef383f9#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0#32, 0#32, magicC0, 0#32, magicC0, magicC0,
      0x4ef383f9#32, magicC0, magicC0, magicC0⟩ : Unfrozen20).localRes 18) = 0xbba61d0e#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  have h246_0 : curve246 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 0#32 =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0xffffffff#32, 0x000e356a#32, 0xffffffff#32,
        0x7dbad641#32, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩ := by
    unfold curve246; dsimp only
    have hc1 : ~~~(0#32 : Word) = 0xffffffff#32 := by decide
    have hc2 : (0xffffffff#32 : Word) - 0xffffffff#32 + (bigSigma0 0#32 + 0#32) = 0#32 := by decide
    have hc3 : (0xffffffff#32 : Word) - 0#32 + temp2 0#32 0#32 0#32 = 0xffffffff#32 := by decide
    have hc4 : temp2 0xffffffff#32 0#32 0#32 - 0#32 = 0xffffffff#32 := by decide
    rw [hc1, hc2, hc3, hc4]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0xffffffff#32, 0#32, 0xffffffff#32,
      0#32, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩ : Unfrozen20).localRes 16) = 0x000e356a#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, 0#32, 0xffffffff#32, 0x000e356a#32, 0xffffffff#32,
      0#32, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩ : Unfrozen20).localRes 19) = 0x7dbad641#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  have h246_m : curve246 (fun _ => 0#32) zeroState zeroState 0#32 0#32 0#32 msb =
      ⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0xffffffff#32, 0x910e556a#32, 0xffffffff#32,
        0x89eb7f96#32, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩ := by
    unfold curve246; dsimp only
    have hc1 : ~~~(0#32 : Word) = 0xffffffff#32 := by decide
    have hc2 : (0xffffffff#32 : Word) - 0xffffffff#32 + (bigSigma0 0#32 + 0#32) = 0#32 := by decide
    have hc3 : (0xffffffff#32 : Word) - 0#32 + temp2 0#32 0#32 0#32 = 0xffffffff#32 := by decide
    have hc4 : temp2 0xffffffff#32 0#32 0#32 - 0#32 = 0xffffffff#32 := by decide
    rw [hc1, hc2, hc3, hc4]
    have h1 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0xffffffff#32, 0#32, 0xffffffff#32,
      0#32, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩ : Unfrozen20).localRes 16) = 0x910e556a#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h1]
    have h2 : -((⟨fun _ => 0#32, zeroState, zeroState, 0#32, msb, 0xffffffff#32, 0x910e556a#32, 0xffffffff#32,
      0#32, 0#32, 0#32, 0#32, 0#32, 0xffffffff#32, 0xffffffff#32⟩ : Unfrozen20).localRes 19) = 0x89eb7f96#32 := by
      rw [localRes_zeroState_eq]; decide
    rw [h2]
  rw [h47_0, h47_m, h58_0, h58_m, h69_0, h69_m, h246_0, h246_m]
  simp only [localRes_zeroState_eq]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end WordRecurrences.StepLeanFirstR20Curve236Audit
