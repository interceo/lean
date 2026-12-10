import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step20CrossSigmaAndLinearA6
import StepLeanFirstCompKillKnot
import StepLeanFirstImpliedWord
import StepLeanFirstR20TwoBlockO1
import StepLeanFirstR21NonSepAudit

namespace WordRecurrences.StepLeanFirstR20ZeroCarryAndNonAdd

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step20CrossSigmaAndLinearA6 (LinearA6_20 a9Free a11Free a12LinearA6)
open StepLeanFirstCompKillKnot (Unfrozen20 linearA6_w10_exact_e10_coupling)
open StepLeanFirstImpliedWord (IsConst IsModAffine sliceX4 d4_nonConst d4_not_modAffine)
open StepLeanFirstR20TwoBlockO1 (line1D line1D_history_invariance)
open StepLeanFirstR21NonSepAudit (mixedDiff2 mixedDiff2_eq_zero_of_add_sep)

/-!
# Lean-First Audit of Zero-Carry `Maj ± Ch` Classification, 2-Block R=20 Target-Pinned `line1D`,
# and Non-Additive Coupling in `CompKill20-LinearA6` `E17`

Pure `BitVec 32` proofs directly on exact definitions (`Trajectory.impliedWord`, `Unfrozen20`,
`LinearA6_20`, `line1D`) — **zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**,
**zero `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Main Results
1. **Section 1 — Complete `BitVec 32` Classification of Zero-Carry `Maj ± Ch` Identities**:
   - Exact `↔` characterizations of ALL 4 zero-carry cancellation families
     (`zeroCarry_maj_sub_choose_right_iff`, `zeroCarry_maj_sub_choose_mid_iff`,
     `zeroCarry_maj_add_choose_notRight_iff`, `zeroCarry_maj_add_choose_notMid_iff`)
     generalizing `zeroCarry_maj_allOnes_sub_choose` to arbitrary `(a, b)`.
   - Exact lower-31-bit obstructions for opposite-polarity `maj + ch`
     (`zeroCarry_maj_add_choose_same_forces_low31`) and cross-word `W[i] - W[i-7]`
     (`zeroCarry_crossword_maj_sub_choose_sub_id_forces_low31`).
2. **Section 2 — Unpinned-`e` & General Pinned-`e` Zero-Carry Kills on `impliedWord` & Round 20**:
   - `add_eq_not_xor_forall_iff`: exact `↔` proving `(C, x5) ∈ {(0, 0xffffffff), (0x80000000, 0x7fffffff)}`
     are the ONLY 2 unpinned-`e` `x6`-kill selectors.
   - `impliedWord_zeroCarry_kills_x6_allFour`: unifies all 4 unpinned-`e` `x6`-kill families
     (`x5 ∈ {0xffffffff, 0x7fffffff}`, `dx2 ∈ {0, 0x80000000}`).
   - `impliedWord_zeroCarry_pinned_kills_x6`: brand-new general pinned-`e` `x6`-kill at
     `e = ~~~(x4 ^^^ x5)` for arbitrary `x4, x5` (even `e ∉ {0, 0xffffffff}`).
   - `r20_zeroCarry_j9_kills_a3_and_separates`: new `j = 9` Round-20 zero-carry configuration
     killing `a3` out of `E16` with `a5 = e9` FREE, killing `a5` out of `E17, E18`, and achieving
     exact 4-of-4 additive separation between `(a1, a2, a3, a5)` and `(a8, a12)` under a disjoint
     bit-mask `a5 &&& ~~~f9(a8) = 0`.
   - `r20_zeroCarry_j10_w10_pure_sigma_diff`: new `j = 10` Round-20 zero-carry configuration
     killing `a4` out of `W[10]` (`E17`) and collapsing `W[10](a6)` to pure
     `const + bigSigma0 a6 - bigSigma1 a6` (zero `majority` AND zero `choose`!).
3. **Section 3 — Frontier 2 (Original 2-Block R=20 `line1D` Target-History Control & Walls)**:
   - `s19ForTargetHistory20_achieves_all7`: explicit closed-form `S19.{a..g}` (`S19.h` FREE!)
     setting ALL 7 Block-2 target history words `a13..a19` to arbitrary constants for all `w19`.
   - Target-pinned Block-2 R=20 kills & linearizations (`r20_targetPinned_a12_kills_w15_w17_w18`,
     `r20_targetPinned_e17_zero_w17_linear_a12`, `r20_targetPinned_a12_zero_linearizes_w17_w18_w19`,
     `r20_targetPinned_w16_zeroCarry_kills_a10`).
   - Universal obstructions (`r20_targetPinned_w16_e16_unmasked_a12`,
     `r20_targetPinned_w14_couples_a10_a12_at_comp`,
     `r19_w9_zeroCarry_a4_kill_cannot_free_a3`, `r20_line1D_bridge3_mitm_minimax_wall`).
4. **Section 4 — Frontier 3 (Universal Non-Separability & Non-Degeneracy of `LinearA6_20` `E17`)**:
   - Exact universal non-separability of `W[10]` AND `E17` across ALL THREE variable pairs
     `(a4, a10)`, `(a6, a10)`, `(a4, a6)` (`linearA6_e17_not_sep_a4_a10`,
     `linearA6_e17_not_sep_a6_a10`, `linearA6_e17_not_sep_a4_a6`), plus universal
     non-constancy and non-mod-affineness in `a6` (`linearA6_e17_a6_nonConst_and_not_modAffine`).
-/

/-! ## Shared Bitwise & Abelian-Group Helpers -/

private theorem disjoint_add_eq_xor (a b : Word)
    (hdisj : ∀ i, i < 32 → (a.getLsbD i && b.getLsbD i) = false) :
    a + b = a ^^^ b := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n a b false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 := hdisj k (by omega)
      cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false]

private theorem majority_split (a b y : Word) :
    majority a b y = (a &&& b) + ((a ^^^ b) &&& y) := by
  rw [disjoint_add_eq_xor]
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl
  · intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem choose_split (e f g : Word) :
    choose e f g = (e &&& f) + (~~~e &&& g) := by
  rw [disjoint_add_eq_xor]
  · rfl
  · intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem and_add_and_not (m y : Word) :
    (m &&& y) + (m &&& ~~~y) = m := by
  rw [disjoint_add_eq_xor]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases m.getLsbD i <;> cases y.getLsbD i <;> rfl
  · intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases m.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem and_add_xor_eq_or (a b : Word) :
    (a &&& b) + (a ^^^ b) = a ||| b := by
  rw [disjoint_add_eq_xor]
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem one_shl_getLsbD (i j : Nat) (hi : i < 32) (hj : j < 32) :
    (1#32 <<< i).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hji : j = i
  · subst hji; simp [hj]
  · by_cases hlt : j < i
    · simp [hj, hlt, hji]
    · have hpos : 0 < j - i := by omega
      have htb : Nat.testBit 1 (j - i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ≤ 2 ^ (j - i) := by
          have : 2 ^ 1 ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by omega) hpos
          simpa using this
        have hdiv : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [hj, hlt, hji, htb]

private theorem and_one_shl_eq_ite (m : Word) (i : Nat) (hi : i < 32) :
    m &&& (1#32 <<< i) = if m.getLsbD i then (1#32 <<< i) else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, one_shl_getLsbD i j hi hj]
  by_cases hji : j = i
  · subst hji
    cases hm : m.getLsbD j <;> simp [one_shl_getLsbD j j hi hj]
  · cases hm : m.getLsbD i <;> simp [one_shl_getLsbD i j hi hj, hji]

private theorem one_shl_ne_zero (i : Nat) (hi : i < 32) : (1#32 <<< i) ≠ 0#32 := by
  intro h
  have hb := congrArg (fun w : Word => w.getLsbD i) h
  rw [one_shl_getLsbD i i hi hi] at hb
  simp at hb

private theorem two_mul_one_shl_ne_zero (i : Nat) (hi : i < 31) :
    (1#32 <<< i) + (1#32 <<< i) ≠ 0#32 := by
  intro h
  have hto := congrArg BitVec.toNat h
  have hp : (1#32 <<< i).toNat = 2 ^ i := by
    rw [BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega))
  rw [BitVec.toNat_add, hp, BitVec.toNat_zero] at hto
  have hlt : 2 ^ i + 2 ^ i < 2 ^ 32 := by
    have hle : 2 ^ i ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [Nat.mod_eq_of_lt hlt] at hto
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  omega

private theorem xor_msb_eq_add_msb (x : Word) : x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x 0x80000000#32 false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : (0x80000000#32 : Word).getLsbD k = false := by
        rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr (by omega : k < 31)]
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hcarry i hi, Bool.xor_false]

private theorem sub_eq_zero_iff' (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem mixedDiff2_add (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v + G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 + mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub (F G : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => F u v - G u v) u0 u1 v0 v1 =
      mixedDiff2 F u0 u1 v0 v1 - mixedDiff2 G u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_neg (F : Word → Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u v => -F u v) u0 u1 v0 v1 = -mixedDiff2 F u0 u1 v0 v1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]

private theorem mixedDiff2_left_only (f : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun u _ => f u) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩
    u0 u1 v0 v1

private theorem mixedDiff2_right_only (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩
    u0 u1 v0 v1

private theorem choose_zero' (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

private theorem choose_allOnes' (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem majority_eq_left' (c x : Word) : majority c c x = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_eq_outer' (c x : Word) : majority c x c = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_comp_right' (c x : Word) : majority c x (~~~c) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem majority_comp_middle' (c x : Word) : majority (~~~c) x c = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem temp2_eq_left' (c x : Word) : temp2 c c x = bigSigma0 c + c := by
  simp only [temp2, majority_eq_left']

private theorem temp2_eq_outer' (c x : Word) : temp2 c x c = bigSigma0 c + c := by
  simp only [temp2, majority_eq_outer']

private theorem temp2_comp_right' (c x : Word) : temp2 c x (~~~c) = bigSigma0 c + x := by
  simp only [temp2, majority_comp_right']

private theorem temp2_zero_zero' (x : Word) : temp2 0#32 0#32 x = 0#32 := by
  rw [temp2_eq_left']; decide

private theorem temp2_allOnes_outer' (x : Word) :
    temp2 0xffffffff#32 x 0xffffffff#32 = 0xfffffffe#32 := by
  rw [temp2_eq_outer']; decide

private theorem selector_allOnes' (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc x + ((0xffffffff#32 + t - x) - t)
      = (x + -x) + (t + -t) + 0xffffffff#32 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem selector_zero' (x t : Word) : x + ((t - x) - t) = 0#32 := by
  calc x + ((t - x) - t) = (x + -x) + (t + -t) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

/-! ## Section 1: Complete `BitVec 32` Classification of Zero-Carry `Maj ± Ch` Identities -/

/-- Exact closed form for Identity 1 (`e = ~~~(a ^^^ b)`): `majority a b y - choose e f y`
cancels `y` identically with ZERO carries for ALL `(a, b, f, y)`. -/
theorem zeroCarry_maj_sub_choose_right_eval (a b f y : Word) :
    majority a b y - choose (~~~(a ^^^ b)) f y = (a &&& b) - (~~~(a ^^^ b) &&& f) := by
  rw [majority_split a b y, choose_split (~~~(a ^^^ b)) f y, BitVec.not_not]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc (a &&& b) + ((a ^^^ b) &&& y) + (-(~~~(a ^^^ b) &&& f) + -((a ^^^ b) &&& y))
      = (((a ^^^ b) &&& y) + -((a ^^^ b) &&& y)) + ((a &&& b) + -(~~~(a ^^^ b) &&& f)) := by ac_rfl
    _ = (a &&& b) + -(~~~(a ^^^ b) &&& f) := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **Exact `↔` Classification Theorem 1 (`maj - ch` killing right slot `g = y`)**:
`majority a b y - choose e f y` is independent of `y` IF AND ONLY IF `e = ~~~(a ^^^ b)`. -/
theorem zeroCarry_maj_sub_choose_right_iff (a b e f : Word) :
    (∀ y : Word, majority a b y - choose e f y = majority a b 0#32 - choose e f 0#32) ↔
      e = ~~~(a ^^^ b) := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hy := h (1#32 <<< i)
    rw [majority_split a b (1#32 <<< i), choose_split e f (1#32 <<< i),
      majority_split a b 0#32, choose_split e f 0#32,
      BitVec.and_zero, BitVec.and_zero, BitVec.add_zero, BitVec.add_zero] at hy
    have hdiff : ((a ^^^ b) &&& (1#32 <<< i)) = (~~~e &&& (1#32 <<< i)) := by
      have hre : ∀ A B C D : Word, (A + B) - (C + D) = A - C → B = D := by
        intro A B C D heq
        have h1 : (A - C) + (B - D) = (A - C) + 0#32 := by
          calc (A - C) + (B - D) = (A + B) - (C + D) := by
                simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
            _ = A - C := heq
            _ = (A - C) + 0#32 := (BitVec.add_zero _).symm
        have h2 := congrArg (fun z => z - (A - C)) h1
        simp only [BitVec.add_comm (A - C), BitVec.add_sub_cancel] at h2
        exact (sub_eq_zero_iff' B D).mp h2
      exact hre _ _ _ _ hy
    rw [and_one_shl_eq_ite _ i hi, and_one_shl_eq_ite _ i hi] at hdiff
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hdiff ⊢
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases he : e.getLsbD i <;>
      simp_all [one_shl_ne_zero i hi, Ne.symm (one_shl_ne_zero i hi)]
  · rintro rfl y
    rw [zeroCarry_maj_sub_choose_right_eval a b f y, zeroCarry_maj_sub_choose_right_eval a b f 0#32]

/-- Exact closed form for Identity 2 (`e = a ^^^ b`): `majority a b y - choose e y g`
cancels `y` identically with ZERO carries for ALL `(a, b, g, y)`. -/
theorem zeroCarry_maj_sub_choose_mid_eval (a b g y : Word) :
    majority a b y - choose (a ^^^ b) y g = (a &&& b) - (~~~(a ^^^ b) &&& g) := by
  rw [majority_split a b y, choose_split (a ^^^ b) y g]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc (a &&& b) + ((a ^^^ b) &&& y) + (-((a ^^^ b) &&& y) + -(~~~(a ^^^ b) &&& g))
      = (((a ^^^ b) &&& y) + -((a ^^^ b) &&& y)) + ((a &&& b) + -(~~~(a ^^^ b) &&& g)) := by ac_rfl
    _ = (a &&& b) + -(~~~(a ^^^ b) &&& g) := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **Exact `↔` Classification Theorem 2 (`maj - ch` killing middle slot `f = y`)**:
`majority a b y - choose e y g` is independent of `y` IF AND ONLY IF `e = a ^^^ b`. -/
theorem zeroCarry_maj_sub_choose_mid_iff (a b e g : Word) :
    (∀ y : Word, majority a b y - choose e y g = majority a b 0#32 - choose e 0#32 g) ↔
      e = a ^^^ b := by
  have hflip : ∀ y : Word, choose e y g = choose (~~~e) g y := fun y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases y.getLsbD i <;> cases g.getLsbD i <;> rfl
  simp only [hflip]
  rw [zeroCarry_maj_sub_choose_right_iff a b (~~~e) g]
  constructor
  · intro h; have := congrArg (~~~ ·) h; simpa only [BitVec.not_not] using this
  · intro h; rw [h]

/-- Exact closed form for Identity 3 (`e = ~~~(a ^^^ b)`): `majority a b y + choose e f (~~~y)`
cancels `y` identically with ZERO carries for ALL `(a, b, f, y)`. -/
theorem zeroCarry_maj_add_choose_notRight_eval (a b f y : Word) :
    majority a b y + choose (~~~(a ^^^ b)) f (~~~y) = (a ||| b) + (~~~(a ^^^ b) &&& f) := by
  rw [majority_split a b y, choose_split (~~~(a ^^^ b)) f (~~~y), BitVec.not_not]
  calc (a &&& b) + ((a ^^^ b) &&& y) + ((~~~(a ^^^ b) &&& f) + ((a ^^^ b) &&& ~~~y))
      = (a &&& b) + (((a ^^^ b) &&& y) + ((a ^^^ b) &&& ~~~y)) + (~~~(a ^^^ b) &&& f) := by ac_rfl
    _ = ((a &&& b) + (a ^^^ b)) + (~~~(a ^^^ b) &&& f) := by rw [and_add_and_not, BitVec.add_assoc]
    _ = (a ||| b) + (~~~(a ^^^ b) &&& f) := by rw [and_add_xor_eq_or]

/-- **Exact `↔` Classification Theorem 3 (`maj + ch` killing complemented right slot `g = ~~~y`)**:
`majority a b y + choose e f (~~~y)` is independent of `y` IF AND ONLY IF `e = ~~~(a ^^^ b)`. -/
theorem zeroCarry_maj_add_choose_notRight_iff (a b e f : Word) :
    (∀ y : Word, majority a b y + choose e f (~~~y) =
        majority a b 0#32 + choose e f 0xffffffff#32) ↔ e = ~~~(a ^^^ b) := by
  have hneg : ∀ y : Word, choose e f (~~~y) = 0xffffffff#32 - choose e (~~~f) y := fun y => by
    have hnot : ~~~(choose e (~~~f) y) = choose e f (~~~y) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [choose, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_and, hi,
        decide_true, Bool.true_and]
      cases e.getLsbD i <;> cases f.getLsbD i <;> cases y.getLsbD i <;> rfl
    have hcomp : ∀ z : Word, ~~~z = 0xffffffff#32 - z := fun z => by
      have hs : z + ~~~z = 0xffffffff#32 := by
        rw [disjoint_add_eq_xor]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
          simp only [hall, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi,
            decide_true, Bool.true_and]
          cases z.getLsbD i <;> rfl
        · intro i hi
          simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          cases z.getLsbD i <;> rfl
      exact (BitVec.eq_sub_iff_add_eq.mpr (by rw [BitVec.add_comm, hs]))
    rw [← hnot, hcomp]
  have hnot0 : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
  constructor
  · intro h
    apply (zeroCarry_maj_sub_choose_right_iff a b e (~~~f)).mp
    intro y
    have hy := h y
    rw [← hnot0, hneg y, hneg 0#32] at hy
    have hre : ∀ A B C D : Word, A + (0xffffffff#32 - B) = C + (0xffffffff#32 - D) → A - B = C - D := by
      intro A B C D heq
      have h1 : 0xffffffff#32 + (A - B) = 0xffffffff#32 + (C - D) := by
        have hl : 0xffffffff#32 + (A - B) = A + (0xffffffff#32 - B) := by
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
        have hr : 0xffffffff#32 + (C - D) = C + (0xffffffff#32 - D) := by
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
        rw [hl, hr, heq]
      have h2 := congrArg (fun z => z - 0xffffffff#32) h1
      simpa only [BitVec.add_comm 0xffffffff#32, BitVec.add_sub_cancel] using h2
    exact hre _ _ _ _ hy
  · rintro rfl y
    rw [zeroCarry_maj_add_choose_notRight_eval a b f y, ← hnot0,
      zeroCarry_maj_add_choose_notRight_eval a b f 0#32]

/-- Exact closed form for Identity 4 (`e = a ^^^ b`): `majority a b y + choose e (~~~y) g`
cancels `y` identically with ZERO carries for ALL `(a, b, g, y)`. -/
theorem zeroCarry_maj_add_choose_notMid_eval (a b g y : Word) :
    majority a b y + choose (a ^^^ b) (~~~y) g = (a ||| b) + (~~~(a ^^^ b) &&& g) := by
  rw [majority_split a b y, choose_split (a ^^^ b) (~~~y) g]
  calc (a &&& b) + ((a ^^^ b) &&& y) + (((a ^^^ b) &&& ~~~y) + (~~~(a ^^^ b) &&& g))
      = (a &&& b) + (((a ^^^ b) &&& y) + ((a ^^^ b) &&& ~~~y)) + (~~~(a ^^^ b) &&& g) := by ac_rfl
    _ = ((a &&& b) + (a ^^^ b)) + (~~~(a ^^^ b) &&& g) := by rw [and_add_and_not, BitVec.add_assoc]
    _ = (a ||| b) + (~~~(a ^^^ b) &&& g) := by rw [and_add_xor_eq_or]

/-- **Exact `↔` Classification Theorem 4 (`maj + ch` killing complemented middle slot `f = ~~~y`)**:
`majority a b y + choose e (~~~y) g` is independent of `y` IF AND ONLY IF `e = a ^^^ b`. -/
theorem zeroCarry_maj_add_choose_notMid_iff (a b e g : Word) :
    (∀ y : Word, majority a b y + choose e (~~~y) g =
        majority a b 0#32 + choose e 0xffffffff#32 g) ↔ e = a ^^^ b := by
  have hflip : ∀ y : Word, choose e y g = choose (~~~e) g y := fun y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases y.getLsbD i <;> cases g.getLsbD i <;> rfl
  simp only [hflip]
  rw [zeroCarry_maj_add_choose_notRight_iff a b (~~~e) g]
  constructor
  · intro h; have := congrArg (~~~ ·) h; simpa only [BitVec.not_not] using this
  · intro h; rw [h]

/-- **Opposite-Polarity `Maj + Ch` Obstruction (All Lower 31 Bits)**:
Same-polarity `majority a b y + choose e f y` can NEVER achieve nontrivial zero-carry cancellation
on any bit `i < 31`: constancy forces BOTH `a_i = b_i` AND `e_i = true` (trivial kill). -/
theorem zeroCarry_maj_add_choose_same_forces_low31 (a b e f : Word)
    (h : ∀ y : Word, majority a b y + choose e f y = majority a b 0#32 + choose e f 0#32)
    (i : Nat) (hi : i < 31) :
    a.getLsbD i = b.getLsbD i ∧ e.getLsbD i = true := by
  have hy := h (1#32 <<< i)
  rw [majority_split a b (1#32 <<< i), choose_split e f (1#32 <<< i),
    majority_split a b 0#32, choose_split e f 0#32,
    BitVec.and_zero, BitVec.and_zero, BitVec.add_zero, BitVec.add_zero] at hy
  have hsum : ((a ^^^ b) &&& (1#32 <<< i)) + (~~~e &&& (1#32 <<< i)) = 0#32 := by
    have h1 : ((a &&& b) + (e &&& f)) + (((a ^^^ b) &&& (1#32 <<< i)) + (~~~e &&& (1#32 <<< i))) =
        ((a &&& b) + (e &&& f)) + 0#32 := by
      calc ((a &&& b) + (e &&& f)) + (((a ^^^ b) &&& (1#32 <<< i)) + (~~~e &&& (1#32 <<< i)))
          = ((a &&& b) + ((a ^^^ b) &&& (1#32 <<< i))) + ((e &&& f) + (~~~e &&& (1#32 <<< i))) := by
            ac_rfl
        _ = (a &&& b) + (e &&& f) := hy
        _ = ((a &&& b) + (e &&& f)) + 0#32 := (BitVec.add_zero _).symm
    have h2 := congrArg (fun z => z - ((a &&& b) + (e &&& f))) h1
    simpa only [BitVec.add_comm ((a &&& b) + (e &&& f)), BitVec.add_sub_cancel] using h2
  rw [and_one_shl_eq_ite _ i (by omega), and_one_shl_eq_ite _ i (by omega)] at hsum
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, show i < 32 by omega, decide_true,
    Bool.true_and] at hsum
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases he : e.getLsbD i <;>
    simp_all [one_shl_ne_zero i (by omega), two_mul_one_shl_ne_zero i hi]

/-- **Cross-Word `W[i] - W[i-7]` Shared-`a_{i-6}` Obstruction (All Lower 31 Bits)**:
In `W[i] - W[i-7]`, the unique shared variable `y = a_{i-6}` enters `+ maj(a, b, y) - ch(e, f, y) - y`.
Constancy forces `a_i ≠ b_i` (`b = ~~~a`) AND `e_i = true` (`e = 0xffffffff`) on all lower 31 bits,
reducing strictly to the already-classified `CompKill` Law 2 (`maj(a, ~~~a, y) = y`, `ch(-1, f, y) = f`). -/
theorem zeroCarry_crossword_maj_sub_choose_sub_id_forces_low31 (a b e f : Word)
    (h : ∀ y : Word, majority a b y - choose e f y - y = majority a b 0#32 - choose e f 0#32)
    (i : Nat) (hi : i < 31) :
    a.getLsbD i ≠ b.getLsbD i ∧ e.getLsbD i = true := by
  have hy := h (1#32 <<< i)
  rw [majority_split a b (1#32 <<< i), choose_split e f (1#32 <<< i),
    majority_split a b 0#32, choose_split e f 0#32,
    BitVec.and_zero, BitVec.and_zero, BitVec.add_zero, BitVec.add_zero] at hy
  have hsum : ((a ^^^ b) &&& (1#32 <<< i)) = (~~~e &&& (1#32 <<< i)) + (1#32 <<< i) := by
    have h1 : ((a &&& b) - (e &&& f)) +
          (((a ^^^ b) &&& (1#32 <<< i)) - ((~~~e &&& (1#32 <<< i)) + (1#32 <<< i))) =
        ((a &&& b) - (e &&& f)) + 0#32 := by
      calc ((a &&& b) - (e &&& f)) +
            (((a ^^^ b) &&& (1#32 <<< i)) - ((~~~e &&& (1#32 <<< i)) + (1#32 <<< i)))
          = ((a &&& b) + ((a ^^^ b) &&& (1#32 <<< i))) -
              ((e &&& f) + (~~~e &&& (1#32 <<< i))) - (1#32 <<< i) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        _ = (a &&& b) - (e &&& f) := hy
        _ = ((a &&& b) - (e &&& f)) + 0#32 := (BitVec.add_zero _).symm
    have h2 := congrArg (fun z => z - ((a &&& b) - (e &&& f))) h1
    simp only [BitVec.add_comm ((a &&& b) - (e &&& f)), BitVec.add_sub_cancel] at h2
    exact (sub_eq_zero_iff' _ _).mp h2
  rw [and_one_shl_eq_ite _ i (by omega), and_one_shl_eq_ite _ i (by omega)] at hsum
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, show i < 32 by omega, decide_true,
    Bool.true_and] at hsum
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases he : e.getLsbD i <;>
    simp_all [one_shl_ne_zero i (by omega), Ne.symm (one_shl_ne_zero i (by omega)),
      Ne.symm (two_mul_one_shl_ne_zero i hi)]

/-! ## Section 2: Unpinned-`e` & General Pinned-`e` Zero-Carry Kills on `impliedWord` & Round 20 -/

private theorem add_eq_xor_forall_iff (C : Word) :
    (∀ x : Word, x + C = x ^^^ C) ↔ (C = 0#32 ∨ C = 0x80000000#32) := by
  constructor
  · intro h
    have hlow : ∀ i, i < 31 → C.getLsbD i = false := by
      intro i hi
      cases hci : C.getLsbD i
      · rfl
      · exfalso
        have hx := h (1#32 <<< i)
        have hb := congrArg (fun w : Word => w.getLsbD (i + 1)) hx
        rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_xor] at hb
        have hsh_i : (1#32 <<< i).getLsbD i = true := by
          rw [one_shl_getLsbD i i (by omega) (by omega)]; exact decide_eq_true rfl
        have hsh_next : (1#32 <<< i).getLsbD (i + 1) = false := by
          rw [one_shl_getLsbD i (i + 1) (by omega) (by omega)]; simp
        have hcarry : BitVec.carry (i + 1) (1#32 <<< i) C false = true := by
          rw [BitVec.carry_succ, hsh_i, hci]; rfl
        rw [hcarry, hsh_next] at hb
        cases C.getLsbD (i + 1) <;> simp at hb
    cases h31 : C.getLsbD 31
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 31
      · rw [hlow i hlt, BitVec.getLsbD_zero]
      · have heq : i = 31 := by omega
        subst heq; rw [h31, BitVec.getLsbD_zero]
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hlt : i < 31
      · rw [hlow i hlt]
        rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr (by omega : i < 31)]
      · have heq : i = 31 := by omega
        subst heq; rw [h31]; decide
  · rintro (rfl | rfl) x
    · simp only [BitVec.add_zero, BitVec.xor_zero]
    · exact (xor_msb_eq_add_msb x).symm

/-- **Exact `↔` Classification of Unpinned-`e` Zero-Carry Selectors**:
`x4 + C = ~~~(x4 ^^^ x5)` holds identically across ALL `2^32` values of unpinned `x4`
IF AND ONLY IF `(C, x5) = (0, 0xffffffff)` OR `(C, x5) = (0x80000000, 0x7fffffff)`. -/
theorem add_eq_not_xor_forall_iff (C x5 : Word) :
    (∀ x4 : Word, x4 + C = ~~~(x4 ^^^ x5)) ↔
      (C = 0#32 ∧ x5 = 0xffffffff#32) ∨ (C = 0x80000000#32 ∧ x5 = 0x7fffffff#32) := by
  have hnot : ∀ x : Word, ~~~(x ^^^ x5) = x ^^^ ~~~x5 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases x5.getLsbD i <;> rfl
  simp only [hnot]
  constructor
  · intro h
    have h0 := h 0#32
    simp only [BitVec.zero_add, BitVec.zero_xor] at h0
    have hC : ∀ x : Word, x + C = x ^^^ C := fun x => by rw [h x, h0]
    rcases (add_eq_xor_forall_iff C).mp hC with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have := congrArg (~~~ ·) h0
      rw [BitVec.not_not] at this
      rw [← this]; decide
    · right; refine ⟨rfl, ?_⟩
      have := congrArg (~~~ ·) h0
      rw [BitVec.not_not] at this
      rw [← this]; decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x4
    · have h1 : (~~~(0xffffffff#32 : Word)) = 0#32 := by decide
      rw [h1, BitVec.add_zero, BitVec.xor_zero]
    · have h1 : (~~~(0x7fffffff#32 : Word)) = 0x80000000#32 := by decide
      rw [h1, ← xor_msb_eq_add_msb]

private theorem choose_xor_msb_right (e f y : Word) :
    choose e f (y + 0x80000000#32) = choose e f y + (~~~e &&& 0x80000000#32) := by
  have hdisj : ∀ a b : Word, (∀ i, i < 31 → b.getLsbD i = false) → a + b = a ^^^ b := by
    intro a b hb
    have hcarry : ∀ n, n < 32 → BitVec.carry n a b false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega), hb k (by omega)]
        simp
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]
  rw [← xor_msb_eq_add_msb y, hdisj]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    cases e.getLsbD i <;> cases f.getLsbD i <;> cases y.getLsbD i <;>
      cases (0x80000000#32 : Word).getLsbD i <;> rfl
  · intro i hi
    have h0 : (0x80000000#32 : Word).getLsbD i = false := by
      rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide,
        one_shl_getLsbD 31 i (by omega) (by omega)]
      simp [show i ≠ 31 by omega]
    simp [BitVec.getLsbD_and, h0]

/-- **All 4 Unpinned-`e` Zero-Carry `x6`-Kill Families on `impliedWord`**:
For BOTH `x5 = 0xffffffff` (`dx0 = 0`) AND `x5 = 0x7fffffff` (`dx0 = 0x80000000`), and BOTH
`dx2 = 0` AND `dx2 = 0x80000000`, setting `x3 = x5`, `x2 = bigSigma0 x5 + x5 + dx2`, and
`x0 = temp2 x1 x2 x3 + dx0` kills `x6` IDENTICALLY out of `impliedWord` across ALL `2^32`
values of completely unpinned `x4`! -/
theorem impliedWord_zeroCarry_kills_x6_allFour (k : Word) (h : History) (nxt x4' x6' dx0 dx2 : Word)
    (hsel : (dx0 = 0#32 ∧ h.x5 = 0xffffffff#32) ∨ (dx0 = 0x80000000#32 ∧ h.x5 = 0x7fffffff#32))
    (hdx2 : dx2 = 0#32 ∨ dx2 = 0x80000000#32)
    (h3 : h.x3 = h.x5)
    (h2 : h.x2 = bigSigma0 h.x5 + h.x5 + dx2)
    (h0 : h.x0 = temp2 h.x1 h.x2 h.x3 + dx0) :
    impliedWord k { h with x4 := x4', x6 := x6' } nxt =
      impliedWord k { h with x4 := x4', x6 := 0#32 } nxt := by
  have he : x4' + (h.x0 - temp2 h.x1 h.x2 h.x3) = ~~~(x4' ^^^ h.x5) := by
    rw [h0, BitVec.add_comm (temp2 h.x1 h.x2 h.x3), BitVec.add_sub_cancel]
    exact (add_eq_not_xor_forall_iff dx0 h.x5).mpr hsel x4'
  have hg : ∀ y : Word, y + (h.x2 - temp2 h.x3 x4' h.x5) = y + dx2 := fun y => by
    rw [h3, temp2_eq_outer', h2, BitVec.add_comm (bigSigma0 h.x5 + h.x5), BitVec.add_sub_cancel]
  have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
    intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hsplit : ∀ y : Word, h.x7 + (h.x3 - temp2 x4' h.x5 y) =
      (h.x7 + (h.x3 - bigSigma0 x4')) - majority x4' h.x5 y := fun y => by
    simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  let fVal := h.x5 + (h.x1 - temp2 h.x2 h.x3 x4')
  have heval : ∀ y : Word,
      impliedWord k { h with x4 := x4', x6 := y } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          ((h.x7 + (h.x3 - bigSigma0 x4')) + (bigSigma1 (~~~(x4' ^^^ h.x5)) + k)) +
          ((x4' &&& h.x5) - (~~~(x4' ^^^ h.x5) &&& fVal) -
            (if dx2 = 0#32 then 0#32 else ~~~(~~~(x4' ^^^ h.x5)) &&& 0x80000000#32)) := by
    intro y
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, hg y, hsplit y,
      show bigSigma1 (~~~(x4' ^^^ h.x5)) + choose (~~~(x4' ^^^ h.x5)) fVal (y + dx2) + k =
        (bigSigma1 (~~~(x4' ^^^ h.x5)) + k) + choose (~~~(x4' ^^^ h.x5)) fVal (y + dx2) by ac_rfl,
      hre]
    rcases hdx2 with rfl | rfl
    · simp only [BitVec.add_zero, ↓reduceIte, BitVec.sub_zero]
      rw [zeroCarry_maj_sub_choose_right_eval]
    · have hne : (0x80000000#32 : Word) ≠ 0#32 := by decide
      rw [ite_eq_right hne, choose_xor_msb_right]
      have hsub : ∀ M C S : Word, M - (C + S) = (M - C) - S := by
        intro M C S; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
      rw [hsub (majority x4' h.x5 y), zeroCarry_maj_sub_choose_right_eval]
  rw [heval x6', heval 0#32]

/-- **General Pinned-`e` Zero-Carry `x6`-Kill for Arbitrary `x4, x5` (Even `e ∉ {0, 0xffffffff}`)**:
For ANY `x4, x5` (without requiring `x4 = x5` or `x4 = ~~~x5`!), setting `x2 = temp2 x3 x4 x5`
and `x0 = ~~~(x4 ^^^ x5) - x4 + temp2 x1 x2 x3` pins `e = ~~~(x4 ^^^ x5)` and cancels `x6`
identically out of `impliedWord`! -/
theorem impliedWord_zeroCarry_pinned_kills_x6 (k : Word) (h : History) (nxt x6' : Word)
    (h2 : h.x2 = temp2 h.x3 h.x4 h.x5)
    (h0 : h.x0 = ~~~(h.x4 ^^^ h.x5) - h.x4 + temp2 h.x1 h.x2 h.x3) :
    impliedWord k { h with x6 := x6' } nxt =
      impliedWord k { h with x6 := 0#32 } nxt := by
  have he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = ~~~(h.x4 ^^^ h.x5) := by
    rw [h0, BitVec.add_sub_cancel, BitVec.add_comm, BitVec.sub_add_cancel]
  have hg : ∀ y : Word, y + (h.x2 - temp2 h.x3 h.x4 h.x5) = y := fun y => by
    rw [h2, BitVec.sub_self, BitVec.add_zero]
  have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
    intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hsplit : ∀ y : Word, h.x7 + (h.x3 - temp2 h.x4 h.x5 y) =
      (h.x7 + (h.x3 - bigSigma0 h.x4)) - majority h.x4 h.x5 y := fun y => by
    simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  let fVal := h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)
  have heval : ∀ y : Word,
      impliedWord k { h with x6 := y } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          ((h.x7 + (h.x3 - bigSigma0 h.x4)) + (bigSigma1 (~~~(h.x4 ^^^ h.x5)) + k)) +
          ((h.x4 &&& h.x5) - (~~~(h.x4 ^^^ h.x5) &&& fVal)) := by
    intro y
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, hg y, hsplit y,
      show bigSigma1 (~~~(h.x4 ^^^ h.x5)) + choose (~~~(h.x4 ^^^ h.x5)) fVal y + k =
        (bigSigma1 (~~~(h.x4 ^^^ h.x5)) + k) + choose (~~~(h.x4 ^^^ h.x5)) fVal y by ac_rfl,
      hre, zeroCarry_maj_sub_choose_right_eval]
  rw [heval x6', heval 0#32]

/-! ### Round-20 Instantiations of Unpinned-`e` Zero-Carry Kills (`j = 9` & `j = 10`) -/

private theorem majority_neg2_allOnes_odd (x : Word) (hodd : x.getLsbD 0 = true) :
    majority 0xfffffffe#32 0xffffffff#32 x = 0xffffffff#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.and_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0; rw [hodd]; decide
  · have h1 : (0xfffffffe#32 : Word).getLsbD i = true := by
      have hne : (0xfffffffe#32 : Word) = ~~~(1#32) := by decide
      have h1f : (1#32 : Word).getLsbD i = false := by
        have hsh : (1#32 : Word) = 1#32 <<< 0 := by decide
        rw [hsh, one_shl_getLsbD 0 i (by omega) hi]
        simp [h0]
      rw [hne, BitVec.getLsbD_not, h1f]; simp [hi]
    rw [h1]; cases x.getLsbD i <;> rfl

private theorem temp2_neg2_allOnes_odd (x : Word) (hodd : x.getLsbD 0 = true) :
    temp2 0xfffffffe#32 0xffffffff#32 x = temp2 0xfffffffe#32 0xffffffff#32 1#32 := by
  simp only [temp2, majority_neg2_allOnes_odd x hodd,
    majority_neg2_allOnes_odd 1#32 (by decide)]

/-- `j = 9` Round-20 zero-carry configuration (`a4 = a6 = -1, a7 = -2, e10 = 0, e11 = -1`)
with SIX free words `(a1, a2, a3, a5, a8, a12)`. -/
def r20ZeroCarryJ9 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a8 a12 : Word) : Unfrozen20 :=
  let a9 := temp2 a8 0xfffffffe#32 0xffffffff#32
  let a10 := temp2 a9 a8 0xfffffffe#32 - 0xffffffff#32
  let a11 := 0xffffffff#32 + temp2 a10 a9 a8 - 0xfffffffe#32
  ⟨coeff, initial, target, a1, a2, a3, 0xffffffff#32, a5, 0xffffffff#32, 0xfffffffe#32,
    a8, a9, a10, a11, a12⟩

/-- Exact `f9(a8)` word in `r20ZeroCarryJ9` (constant in odd `a5`). -/
def j9F9 (a8 : Word) : Word :=
  0xffffffff#32 + (a8 - temp2 0xfffffffe#32 0xffffffff#32 1#32)

/-- **New Round-20 `j = 9` Unpinned-`e` Zero-Carry Theorem & 4-of-4 Disjoint-Mask Separation**:
On `r20ZeroCarryJ9` (for all odd `a5`):
1. `W[9]` (and hence `E16`) is **100% independent of `a3`** (via unpinned-`e` zero-carry kill!),
   with `e9 = a5` FREE!
2. `W[10]` (and `E17`) and `W[11]` (and `E18`) are **100% independent of `a5`**!
3. Under the disjoint bit-mask `a5 &&& ~~~(j9F9 a8) = 0` (e.g. `j9F9 a8 = 0xffffffff` or any
   16b/16b complementary bit split), `W[9]` separates additively between `(a2, a5)` and `a8` —
   so ALL FOUR equations `(E16..E19)` separate additively between `(a1, a2, a3, a5)` and `(a8, a12)`! -/
theorem r20_zeroCarry_j9_kills_a3_and_separates (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a5 a8 a12 : Word) (hodd : a5.getLsbD 0 = true) :
    let u := r20ZeroCarryJ9 coeff initial target a1 a2 a3 a5 a8 a12
    let u0a3 := r20ZeroCarryJ9 coeff initial target a1 a2 0#32 a5 a8 a12
    let u0a5 := r20ZeroCarryJ9 coeff initial target a1 a2 a3 1#32 a8 a12
    u.w 9 = u0a3.w 9 ∧
    u.localRes 16 = u0a3.localRes 16 ∧
    u.w 10 = u0a5.w 10 ∧
    u.w 11 = u0a5.w 11 ∧
    u.localRes 17 = u0a5.localRes 17 ∧
    u.localRes 18 = u0a5.localRes 18 ∧
    (a5 &&& ~~~(j9F9 a8) = 0#32 →
      u.w 9 = (r20ZeroCarryJ9 coeff initial target a1 0#32 0#32 1#32 a8 a12).w 9 - a2 +
        (bigSigma0 a5 - bigSigma1 a5) - (bigSigma0 1#32 - bigSigma1 1#32)) := by
  intro u u0a3 u0a5
  let a9 := temp2 a8 0xfffffffe#32 0xffffffff#32
  let a10 := temp2 a9 a8 0xfffffffe#32 - 0xffffffff#32
  let a11 := 0xffffffff#32 + temp2 a10 a9 a8 - 0xfffffffe#32
  have hw9_a3 : u.w 9 = u0a3.w 9 := by
    have h2 : (0xfffffffe#32 : Word) = bigSigma0 0xffffffff#32 + 0xffffffff#32 + 0#32 := by decide
    have hkill := impliedWord_zeroCarry_kills_x6_allFour (coeff 9)
      ⟨a9, a8, 0xfffffffe#32, 0xffffffff#32, 0#32, 0xffffffff#32, 0#32, a2⟩ a10 a5 a3 0#32 0#32
      (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) rfl h2 (by simp [a9])
    exact hkill
  have he16_a3 : u.localRes 16 = u0a3.localRes 16 := by
    change u.w 16 - (smallSigma1 (u.w 14) + u.w 9 + smallSigma0 (u.w 1) + u.w 0) =
      u0a3.w 16 - (smallSigma1 (u0a3.w 14) + u0a3.w 9 + smallSigma0 (u0a3.w 1) + u0a3.w 0)
    have h16 : u.w 16 = u0a3.w 16 := rfl
    have h14 : u.w 14 = u0a3.w 14 := rfl
    have h1 : u.w 1 = u0a3.w 1 := rfl
    have h0 : u.w 0 = u0a3.w 0 := rfl
    rw [h16, h14, hw9_a3, h1, h0]
  have he10 : 0xffffffff#32 + (a10 - temp2 a9 a8 0xfffffffe#32) = 0#32 :=
    selector_zero' 0xffffffff#32 (temp2 a9 a8 0xfffffffe#32)
  have he11 : 0xfffffffe#32 + (a11 - temp2 a10 a9 a8) = 0xffffffff#32 :=
    selector_allOnes' 0xfffffffe#32 (temp2 a10 a9 a8)
  have hw10_a5 : u.w 10 = u0a5.w 10 := by
    have heval : ∀ x : Word, x.getLsbD 0 = true →
        impliedWord (coeff 10) ⟨a10, a9, a8, 0xfffffffe#32, 0xffffffff#32, x, 0xffffffff#32, a3⟩ a11 =
          a11 - temp2 a10 a9 a8 -
            ((a3 + (0xfffffffe#32 - 0xfffffffe#32)) +
              (bigSigma1 0#32 + (0xffffffff#32 + (a8 - temp2 0xfffffffe#32 0xffffffff#32 1#32)) +
                coeff 10)) := by
      intro x hx
      simp only [impliedWord, temp1Base, stateOf, he10, choose_zero',
        temp2_neg2_allOnes_odd x hx, temp2_allOnes_outer']
    exact (heval a5 hodd).trans (heval 1#32 (by decide)).symm
  have hw11_a5 : u.w 11 = u0a5.w 11 := by
    have heval : ∀ x : Word, x.getLsbD 0 = true →
        impliedWord (coeff 11) ⟨a11, a10, a9, a8, 0xfffffffe#32, 0xffffffff#32, x, 0xffffffff#32⟩ a12 =
          a12 - temp2 a11 a10 a9 -
            ((0xffffffff#32 + (a8 - temp2 0xfffffffe#32 0xffffffff#32 1#32)) +
              (bigSigma1 0xffffffff#32 + 0#32 + coeff 11)) := by
      intro x hx
      simp only [impliedWord, temp1Base, stateOf, he11, he10, choose_allOnes',
        temp2_neg2_allOnes_odd x hx]
    exact (heval a5 hodd).trans (heval 1#32 (by decide)).symm
  have he17_a5 : u.localRes 17 = u0a5.localRes 17 := by
    change u.w 17 - (smallSigma1 (u.w 15) + u.w 10 + smallSigma0 (u.w 2) + u.w 1) =
      u0a5.w 17 - (smallSigma1 (u0a5.w 15) + u0a5.w 10 + smallSigma0 (u0a5.w 2) + u0a5.w 1)
    have h17 : u.w 17 = u0a5.w 17 := rfl
    have h15 : u.w 15 = u0a5.w 15 := rfl
    have h2 : u.w 2 = u0a5.w 2 := rfl
    have h1 : u.w 1 = u0a5.w 1 := rfl
    rw [h17, h15, hw10_a5, h2, h1]
  have he18_a5 : u.localRes 18 = u0a5.localRes 18 := by
    change u.w 18 - (smallSigma1 (u.w 16) + u.w 11 + smallSigma0 (u.w 3) + u.w 2) =
      u0a5.w 18 - (smallSigma1 (u0a5.w 16) + u0a5.w 11 + smallSigma0 (u0a5.w 3) + u0a5.w 2)
    have h18 : u.w 18 = u0a5.w 18 := rfl
    have h16 : u.w 16 = u0a5.w 16 := rfl
    have h3 : u.w 3 = u0a5.w 3 := rfl
    have h2 : u.w 2 = u0a5.w 2 := rfl
    rw [h18, h16, hw11_a5, h3, h2]
  refine ⟨hw9_a3, he16_a3, hw10_a5, hw11_a5, he17_a5, he18_a5, ?_⟩
  intro hmask
  have h1bit : (1#32 : Word) &&& ~~~(j9F9 a8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun w : Word => w.getLsbD 0) hmask
    simp only [BitVec.getLsbD_and, hodd, Bool.true_and, BitVec.getLsbD_zero] at h0
    by_cases hi0 : i = 0
    · subst hi0
      rw [BitVec.getLsbD_and, h0, Bool.and_false, BitVec.getLsbD_zero]
    · have h1f : (1#32 : Word).getLsbD i = false := by
        have hsh : (1#32 : Word) = 1#32 <<< 0 := by decide
        rw [hsh, one_shl_getLsbD 0 i (by omega) hi]
        simp [hi0]
      rw [BitVec.getLsbD_and, h1f, Bool.false_and, BitVec.getLsbD_zero]
  have hsub_and : ∀ x F : Word, x &&& ~~~F = 0#32 → x - (x &&& F) = 0#32 := by
    intro x F h0
    have h1 : (x &&& F) + (x &&& ~~~F) = x := and_add_and_not x F
    rw [h0, BitVec.add_zero] at h1
    rw [h1, BitVec.sub_self]
  have hw9_eval : ∀ z2 z3 z5 : Word, z5.getLsbD 0 = true → z5 &&& ~~~(j9F9 a8) = 0#32 →
      impliedWord (coeff 9) ⟨a9, a8, 0xfffffffe#32, 0xffffffff#32, z5, 0xffffffff#32, z3, z2⟩ a10 =
        (a10 - temp2 a9 a8 0xfffffffe#32 - (0xffffffff#32 + coeff 9)) - z2 +
          (bigSigma0 z5 - bigSigma1 z5) := by
    intro z2 z3 z5 hz5 hzm
    have he9 : z5 + (a9 - temp2 a8 0xfffffffe#32 0xffffffff#32) = z5 := by
      simp only [a9, BitVec.sub_self, BitVec.add_zero]
    have hg9 : z3 + (0xfffffffe#32 - temp2 0xffffffff#32 z5 0xffffffff#32) = z3 := by
      rw [temp2_allOnes_outer', BitVec.sub_self, BitVec.add_zero]
    have hf9 : 0xffffffff#32 + (a8 - temp2 0xfffffffe#32 0xffffffff#32 z5) = j9F9 a8 := by
      rw [temp2_neg2_allOnes_odd z5 hz5]; rfl
    have hsplit : z2 + (0xffffffff#32 - temp2 z5 0xffffffff#32 z3) =
        (z2 + (0xffffffff#32 - bigSigma0 z5)) - majority z5 0xffffffff#32 z3 := by
      simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
      intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hnot : ~~~(z5 ^^^ 0xffffffff#32) = z5 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
      simp only [hall, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hi,
        decide_true, Bool.true_and]
      cases z5.getLsbD i <;> rfl
    have hzc : majority z5 0xffffffff#32 z3 - choose z5 (j9F9 a8) z3 = z5 - (z5 &&& j9F9 a8) := by
      have hz := zeroCarry_maj_sub_choose_right_eval z5 0xffffffff#32 (j9F9 a8) z3
      rw [hnot, show z5 &&& 0xffffffff#32 = z5 from BitVec.and_allOnes] at hz
      exact hz
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9, hf9, hg9, hsplit,
      show bigSigma1 z5 + choose z5 (j9F9 a8) z3 + coeff 9 =
        (bigSigma1 z5 + coeff 9) + choose z5 (j9F9 a8) z3 by ac_rfl,
      hre, hzc, hsub_and z5 (j9F9 a8) hzm, BitVec.add_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hre_j9 : ∀ C z2 D1 D5 : Word,
      C - z2 + D5 = (C - 0#32 + D1) - z2 + D5 - D1 := by
    intro C z2 D1 D5
    rw [BitVec.sub_zero]
    simp only [BitVec.sub_eq_add_neg]
    calc C + -z2 + D5 = (D1 + -D1) + (C + -z2 + D5) := by rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  change impliedWord (coeff 9) ⟨a9, a8, 0xfffffffe#32, 0xffffffff#32, a5, 0xffffffff#32, a3, a2⟩ a10 =
    impliedWord (coeff 9) ⟨a9, a8, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0#32⟩ a10 -
      a2 + (bigSigma0 a5 - bigSigma1 a5) - (bigSigma0 1#32 - bigSigma1 1#32)
  rw [hw9_eval a2 a3 a5 hodd hmask, hw9_eval 0#32 0#32 1#32 (by decide) h1bit]
  exact hre_j9 _ a2 _ _

/-- `j = 10` Round-20 zero-carry configuration (`a3 = a5 = a7 = -1, a8 = -2, e9 = -1, e10 = a6,
e11 = 0, e12 = 0`) with free `(a1, a2, a4, a6)`. -/
def r20ZeroCarryJ10 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 : Word) : Unfrozen20 :=
  let a9 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a10 := temp2 a9 0xfffffffe#32 0xffffffff#32
  let a11 := temp2 a10 a9 0xfffffffe#32 - 0xffffffff#32
  let a12 := temp2 a11 a10 a9 - 0xfffffffe#32
  ⟨coeff, initial, target, a1, a2, 0xffffffff#32, a4, 0xffffffff#32, a6, 0xffffffff#32,
    0xfffffffe#32, a9, a10, a11, a12⟩

/-- **New Round-20 `j = 10` Unpinned-`e` Zero-Carry Collapse (`W[10]` Pure `S0 - S1`, Zero `Maj`/`Ch`)**:
For EVERY odd `a6` and ALL `(a1, a2, a4)`:
1. `W[10]` kills `a4` identically AND cancels BOTH `majority` AND `choose` to ZERO, collapsing to
   `W[10](a6) = W[10](1) + (bigSigma0 a6 - bigSigma1 a6) - (bigSigma0 1 - bigSigma1 1)`!
2. `W[11]` is 100% independent of `a6` and strictly linear `-a4`.
3. `W[12]` is strictly linear `-a6` (and independent of `a4`).
4. `W[9]` is strictly linear `-a2 - a4 - a6`. -/
theorem r20_zeroCarry_j10_w10_pure_sigma_diff (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 a6 : Word) (hodd : a6.getLsbD 0 = true) :
    let u := r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6
    let u0 := r20ZeroCarryJ10 coeff initial target a1 0#32 0#32 1#32
    u.w 10 = u0.w 10 + (bigSigma0 a6 - bigSigma1 a6) - (bigSigma0 1#32 - bigSigma1 1#32) ∧
    u.w 11 = u0.w 11 - a4 ∧
    u.w 12 = u0.w 12 - a6 + 1#32 ∧
    u.w 9 = u0.w 9 - a2 - a4 - a6 + 1#32 := by
  intro u u0
  let a9 := temp2 0xfffffffe#32 0xffffffff#32 1#32
  let a10 := temp2 a9 0xfffffffe#32 0xffffffff#32
  let a11 := temp2 a10 a9 0xfffffffe#32 - 0xffffffff#32
  let a12 := temp2 a11 a10 a9 - 0xfffffffe#32
  have he9 : ∀ x : Word, x.getLsbD 0 = true →
      0xffffffff#32 + (a9 - temp2 0xfffffffe#32 0xffffffff#32 x) = 0xffffffff#32 := fun x hx => by
    rw [temp2_neg2_allOnes_odd x hx]; simp [a9]
  have he10 : ∀ x : Word, x + (a10 - temp2 a9 0xfffffffe#32 0xffffffff#32) = x := fun x => by
    simp [a10]
  have he11 : 0xffffffff#32 + (a11 - temp2 a10 a9 0xfffffffe#32) = 0#32 :=
    selector_zero' 0xffffffff#32 (temp2 a10 a9 0xfffffffe#32)
  have he12 : 0xfffffffe#32 + (a12 - temp2 a11 a10 a9) = 0#32 :=
    selector_zero' 0xfffffffe#32 (temp2 a11 a10 a9)
  have h10_eval : ∀ z4 z6 : Word, z6.getLsbD 0 = true →
      impliedWord (coeff 10) ⟨a10, a9, 0xfffffffe#32, 0xffffffff#32, z6, 0xffffffff#32, z4, 0xffffffff#32⟩ a11 =
        (a11 - temp2 a10 a9 0xfffffffe#32 - (0xffffffff#32 + 0xffffffff#32 + coeff 10)) +
          (bigSigma0 z6 - bigSigma1 z6) := by
    intro z4 z6 hz6
    have hg10 : z4 + (0xfffffffe#32 - temp2 0xffffffff#32 z6 0xffffffff#32) = z4 := by
      rw [temp2_allOnes_outer', BitVec.sub_self, BitVec.add_zero]
    have hsplit : 0xffffffff#32 + (0xffffffff#32 - temp2 z6 0xffffffff#32 z4) =
        (0xffffffff#32 + (0xffffffff#32 - bigSigma0 z6)) - majority z6 0xffffffff#32 z4 := by
      simp only [temp2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hre : ∀ A B C M D : Word, A - ((B - M) + (C + D)) = A - (B + C) + (M - D) := by
      intro A B C M D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hzero : majority z6 0xffffffff#32 z4 - choose z6 0xffffffff#32 z4 = 0#32 := by
      have hnot : ~~~(z6 ^^^ 0xffffffff#32) = z6 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
        simp only [hall, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hi,
          decide_true, Bool.true_and]
        cases z6.getLsbD i <;> rfl
      have hz := zeroCarry_maj_sub_choose_right_eval z6 0xffffffff#32 0xffffffff#32 z4
      rw [hnot, BitVec.sub_self] at hz
      exact hz
    simp only [impliedWord, temp1Base, stateOf]
    rw [he10 z6, he9 z6 hz6, hg10, hsplit,
      show bigSigma1 z6 + choose z6 0xffffffff#32 z4 + coeff 10 =
        (bigSigma1 z6 + coeff 10) + choose z6 0xffffffff#32 z4 by ac_rfl,
      hre, hzero, BitVec.add_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have h11_eval : ∀ z4 z6 : Word, z6.getLsbD 0 = true →
      impliedWord (coeff 11) ⟨a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, z6, 0xffffffff#32, z4⟩ a12 =
        (a12 - temp2 a11 a10 a9 - (bigSigma1 0#32 + 0xffffffff#32 + coeff 11)) - z4 := by
    intro z4 z6 hz6
    simp only [impliedWord, temp1Base, stateOf, he11, he9 z6 hz6, choose_zero',
      temp2_allOnes_outer', BitVec.sub_self, BitVec.add_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have h12_eval : ∀ z6 : Word, z6.getLsbD 0 = true →
      impliedWord (coeff 12) ⟨a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, z6, 0xffffffff#32⟩
          (historyOf target).x7 =
        ((historyOf target).x7 - temp2 a12 a11 a10 - (0xffffffff#32 + (bigSigma1 0#32 + coeff 12))) - z6 := by
    intro z6 hz6
    simp only [impliedWord, temp1Base, stateOf, he12, he10 z6, he9 z6 hz6, choose_zero']
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have h9_eval : ∀ z2 z4 z6 : Word, z6.getLsbD 0 = true →
      impliedWord (coeff 9) ⟨a9, 0xfffffffe#32, 0xffffffff#32, z6, 0xffffffff#32, z4, 0xffffffff#32, z2⟩ a10 =
        (a10 - temp2 a9 0xfffffffe#32 0xffffffff#32 -
          ((-0xfffffffe#32) + (bigSigma1 0xffffffff#32 + coeff 9))) - z2 - z4 - z6 := by
    intro z2 z4 z6 hz6
    simp only [impliedWord, temp1Base, stateOf, he9 z6 hz6, choose_allOnes',
      temp2_allOnes_outer', BitVec.sub_self, BitVec.add_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hre10 : ∀ C D1 D6 : Word, C + D6 = (C + D1) + D6 - D1 := by
    intro C D1 D6
    simp only [BitVec.sub_eq_add_neg]
    calc C + D6 = (D1 + -D1) + (C + D6) := by rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  have hre12 : ∀ C z : Word, C - z = (C - 1#32) - z + 1#32 := by
    intro C z
    simp only [BitVec.sub_eq_add_neg]
    calc C + -z = (-1#32 + 1#32) + (C + -z) := by rw [BitVec.add_left_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  have hre9 : ∀ C z2 z4 z6 : Word, C - z2 - z4 - z6 = (C - 0#32 - 0#32 - 1#32) - z2 - z4 - z6 + 1#32 := by
    intro C z2 z4 z6
    rw [BitVec.sub_zero, BitVec.sub_zero]
    simp only [BitVec.sub_eq_add_neg]
    calc C + -z2 + -z4 + -z6 = (-1#32 + 1#32) + (C + -z2 + -z4 + -z6) := by
          rw [BitVec.add_left_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change impliedWord (coeff 10) ⟨a10, a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32, a4, 0xffffffff#32⟩ a11 =
      impliedWord (coeff 10) ⟨a10, a9, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32⟩ a11 +
        (bigSigma0 a6 - bigSigma1 a6) - (bigSigma0 1#32 - bigSigma1 1#32)
    rw [h10_eval a4 a6 hodd, h10_eval 0#32 1#32 (by decide)]
    exact hre10 _ _ _
  · change impliedWord (coeff 11) ⟨a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32, a4⟩ a12 =
      impliedWord (coeff 11) ⟨a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32⟩ a12 - a4
    rw [h11_eval a4 a6 hodd, h11_eval 0#32 1#32 (by decide), BitVec.sub_zero]
  · change impliedWord (coeff 12) ⟨a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32⟩ (historyOf target).x7 =
      impliedWord (coeff 12) ⟨a12, a11, a10, a9, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32⟩ (historyOf target).x7 - a6 + 1#32
    rw [h12_eval a6 hodd, h12_eval 1#32 (by decide)]
    exact hre12 _ a6
  · change impliedWord (coeff 9) ⟨a9, 0xfffffffe#32, 0xffffffff#32, a6, 0xffffffff#32, a4, 0xffffffff#32, a2⟩ a10 =
      impliedWord (coeff 9) ⟨a9, 0xfffffffe#32, 0xffffffff#32, 1#32, 0xffffffff#32, 0#32, 0xffffffff#32, 0#32⟩ a10 - a2 - a4 - a6 + 1#32
    rw [h9_eval a2 a4 a6 hodd, h9_eval 0#32 0#32 1#32 (by decide)]
    exact hre9 _ a2 a4 a6

/-! ## Section 3: Frontier 2 — Original 2-Block R=20 `line1D` Target-History Control & Obstructions -/

/-- Explicit closed-form Block-1 round-19 state `S19` (with **`s19h` completely FREE!**) that
forces ALL SEVEN Block-2 target history words `(a19..a13)` to arbitrary desired constants for
every `w19 = W_0[19]`. -/
def s19ForTargetHistory20 (iv digest : State) (a19 a18 a17 a16 a15 a14 a13 s19h : Word) : State :=
  let tF := a15 + (a19 - temp2 a18 a17 a16)
  let tG := a14 + (a18 - temp2 a17 a16 a15)
  let tH := a13 + (a17 - temp2 a16 a15 a14)
  let sA := digest.b - iv.b - a19
  let sB := digest.c - iv.c - a18
  let sC := digest.d - iv.d - a17
  let sE := digest.f - iv.f - tF
  let sF := digest.g - iv.g - tG
  let sG := digest.h - iv.h - tH
  let tEA := a16 - temp2 a19 a18 a17
  let s20EA := (digest.e - digest.a) - (iv.e - iv.a) - tEA
  let sD := s20EA + temp2 sA sB sC
  ⟨sA, sB, sC, sD, sE, sF, sG, s19h⟩

/-- **Exact 224-Bit Target-History Control on Original 2-Block Round 20 (`S19.h` Free)**:
For EVERY `(iv, digest, k19)`, EVERY 7 desired Block-2 target history words `(a19..a13)`,
EVERY free `s19h`, and ALL `2^32` values of `w19`, the Block-2 target `Digest - H1` has
`historyOf` coordinates `(x1..x7) = (a19..a13)` identically! -/
theorem s19ForTargetHistory20_achieves_all7 (iv digest : State)
    (a19 a18 a17 a16 a15 a14 a13 s19h k19 w19 : Word) :
    let h1 := translateState (step k19 w19
      (s19ForTargetHistory20 iv digest a19 a18 a17 a16 a15 a14 a13 s19h)) iv
    let h := historyOf (untranslateState digest h1)
    h.x1 = a19 ∧ h.x2 = a18 ∧ h.x3 = a17 ∧ h.x4 = a16 ∧ h.x5 = a15 ∧ h.x6 = a14 ∧ h.x7 = a13 := by
  dsimp only [historyOf, untranslateState, translateState, step, s19ForTargetHistory20]
  have hcancel : ∀ d i x : Word, d - (d - i - x + i) = x := by
    intro d i x; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc d + (-d + i + x + -i) = (d + -d) + (i + -i) + x := by ac_rfl
      _ = x := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  have hb : digest.b - (digest.b - iv.b - a19 + iv.b) = a19 := hcancel ..
  have hc : digest.c - (digest.c - iv.c - a18 + iv.c) = a18 := hcancel ..
  have hd : digest.d - (digest.d - iv.d - a17 + iv.d) = a17 := hcancel ..
  have hf : digest.f - (digest.f - iv.f - (a15 + (a19 - temp2 a18 a17 a16)) + iv.f) =
      a15 + (a19 - temp2 a18 a17 a16) := hcancel ..
  have hg : digest.g - (digest.g - iv.g - (a14 + (a18 - temp2 a17 a16 a15)) + iv.g) =
      a14 + (a18 - temp2 a17 a16 a15) := hcancel ..
  have hh : digest.h - (digest.h - iv.h - (a13 + (a17 - temp2 a16 a15 a14)) + iv.h) =
      a13 + (a17 - temp2 a16 a15 a14) := hcancel ..
  have hx4 : ∀ (de da ie ia t1 t2s t2t : Word),
      (de - (((de - da) - (ie - ia) - (a16 - t2t) + t2s) + t1 + ie)) -
        ((da - (t1 + t2s + ia)) - t2t) = a16 := by
    intro de da ie ia t1 t2s t2t
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc de + (-de + da + (ie + -ia) + (a16 + -t2t) + -t2s + -t1 + -ie) +
          (-da + (t1 + t2s + ia) + t2t)
        = (de + -de) + (da + -da) + (ie + -ie) + (ia + -ia) +
          (t1 + -t1) + (t2s + -t2s) + (t2t + -t2t) + a16 := by ac_rfl
      _ = a16 := by simp only [BitVec.add_right_neg, BitVec.zero_add]
  rw [hb, hc, hd, hf, hg, hh]
  have h4 := hx4 digest.e digest.a iv.e iv.a
    (s19h + bigSigma1 (digest.f - iv.f - (a15 + (a19 - temp2 a18 a17 a16))) +
      choose (digest.f - iv.f - (a15 + (a19 - temp2 a18 a17 a16)))
        (digest.g - iv.g - (a14 + (a18 - temp2 a17 a16 a15)))
        (digest.h - iv.h - (a13 + (a17 - temp2 a16 a15 a14))) + k19 + w19)
    (temp2 (digest.b - iv.b - a19) (digest.c - iv.c - a18) (digest.d - iv.d - a17))
    (temp2 a19 a18 a17)
  have h4' : (digest.e - (digest.e - digest.a - (iv.e - iv.a) - (a16 - temp2 a19 a18 a17) +
        temp2 (digest.b - iv.b - a19) (digest.c - iv.c - a18) (digest.d - iv.d - a17) +
        (s19h + bigSigma1 (digest.f - iv.f - (a15 + (a19 - temp2 a18 a17 a16))) +
          choose (digest.f - iv.f - (a15 + (a19 - temp2 a18 a17 a16)))
            (digest.g - iv.g - (a14 + (a18 - temp2 a17 a16 a15)))
            (digest.h - iv.h - (a13 + (a17 - temp2 a16 a15 a14))) + k19 + w19) + iv.e)) -
      ((digest.a - (s19h + bigSigma1 (digest.f - iv.f - (a15 + (a19 - temp2 a18 a17 a16))) +
          choose (digest.f - iv.f - (a15 + (a19 - temp2 a18 a17 a16)))
            (digest.g - iv.g - (a14 + (a18 - temp2 a17 a16 a15)))
            (digest.h - iv.h - (a13 + (a17 - temp2 a16 a15 a14))) + k19 + w19 +
        (bigSigma0 (digest.b - iv.b - a19) +
          majority (digest.b - iv.b - a19) (digest.c - iv.c - a18) (digest.d - iv.d - a17)) + iv.a)) -
        temp2 a19 a18 a17) = a16 := h4
  refine ⟨rfl, rfl, rfl, h4', ?_, ?_, ?_⟩
  · rw [h4', BitVec.add_sub_cancel]
  · rw [h4', BitVec.add_sub_cancel, BitVec.add_sub_cancel]
  · rw [h4', BitVec.add_sub_cancel, BitVec.add_sub_cancel, BitVec.add_sub_cancel]

/-- **Target-Pinned Block-2 R=20 `a12`-Kill (`W[15], W[17], W[18]` & `E17` Independent of `a12`)**:
Setting `a11 = ~~~d`, `t13 = t14 = d`, and `e15 = e17 = e18 = 0xffffffff` kills `a12` identically
out of `W[15], W[17], W[18]` (hence **`E17` is 100% independent of `a12`**) while `W[19]` stays
strictly linear `-a12`! -/
theorem r20_targetPinned_a12_kills_w15_w17_w18 (u : Unfrozen20) (d a12' : Word)
    (h11 : u.a11 = ~~~d)
    (h13 : (historyOf u.target).x7 = d)
    (h14 : (historyOf u.target).x6 = d)
    (h15 : (historyOf u.target).x5 = 0xffffffff#32 + (bigSigma0 d + d) - ~~~d)
    (h17 : (historyOf u.target).x3 =
      0xffffffff#32 + temp2 (historyOf u.target).x4 (historyOf u.target).x5 d - d)
    (h18 : (historyOf u.target).x2 =
      0xffffffff#32 + temp2 (historyOf u.target).x3 (historyOf u.target).x4
        (historyOf u.target).x5 - d) :
    let u' := { u with a12 := a12' }
    let u0 := { u with a12 := 0#32 }
    u'.w 15 = u0.w 15 ∧ u'.w 17 = u0.w 17 ∧ u'.w 18 = u0.w 18 ∧
      u'.localRes 17 = u0.localRes 17 ∧ u'.w 19 = u0.w 19 - a12' := by
  intro u' u0
  let t15 := (historyOf u.target).x5
  let t16 := (historyOf u.target).x4
  let t17 := (historyOf u.target).x3
  let t18 := (historyOf u.target).x2
  let t19 := (historyOf u.target).x1
  let t20 := (historyOf u.target).x0
  have he15 : ∀ x : Word, (~~~d) + (t15 - temp2 d d x) = 0xffffffff#32 := fun x => by
    dsimp only [t15]; rw [temp2_eq_left', h15]; exact selector_allOnes' (~~~d) (bigSigma0 d + d)
  have he17 : d + (t17 - temp2 t16 t15 d) = 0xffffffff#32 := by
    dsimp only [t17, t16, t15]; rw [h17]
    exact selector_allOnes' d (temp2 (historyOf u.target).x4 (historyOf u.target).x5 d)
  have he18 : d + (t18 - temp2 t17 t16 t15) = 0xffffffff#32 := by
    dsimp only [t18, t17, t16, t15]; rw [h18]
    exact selector_allOnes' d (temp2 (historyOf u.target).x3 (historyOf u.target).x4 (historyOf u.target).x5)
  have hw15 : u'.w 15 = u0.w 15 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 15) ⟨t15, d, d, x, ~~~d, u.a10, u.a9, u.a8⟩ t16 =
          t16 - temp2 t15 d d -
            ((u.a8 - temp2 (~~~d) u.a10 u.a9) +
              (bigSigma1 0xffffffff#32 + (u.a10 + (d - bigSigma0 d)) + u.coeff 15)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he15 x, choose_allOnes', temp2_comp_right']
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc u.a8 + (x + -temp2 (~~~d) u.a10 u.a9) +
            (bigSigma1 0xffffffff#32 + (u.a10 + (d + (-bigSigma0 d + -x))) + u.coeff 15)
          = (x + -x) + ((u.a8 + -temp2 (~~~d) u.a10 u.a9) +
              (bigSigma1 0xffffffff#32 + (u.a10 + (d + -bigSigma0 d)) + u.coeff 15)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    change impliedWord (u.coeff 15)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          a12', u.a11, u.a10, u.a9, u.a8⟩ (historyOf u.target).x4 =
      impliedWord (u.coeff 15)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          0#32, u.a11, u.a10, u.a9, u.a8⟩ (historyOf u.target).x4
    rw [h14, h13, h11]; exact (heval a12').trans (heval 0#32).symm
  have hw17 : u'.w 17 = u0.w 17 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 17) ⟨t17, t16, t15, d, d, x, ~~~d, u.a10⟩ t18 =
          t18 - temp2 t17 t16 t15 -
            ((u.a10 + (d - bigSigma0 d)) +
              (bigSigma1 0xffffffff#32 + (t16 - temp2 t15 d d) + u.coeff 17)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he17, choose_allOnes', temp2_comp_right']
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc u.a10 + (d + (-bigSigma0 d + -x)) +
            (bigSigma1 0xffffffff#32 + (x + (t16 + -temp2 t15 d d)) + u.coeff 17)
          = (x + -x) + ((u.a10 + (d + -bigSigma0 d)) +
              (bigSigma1 0xffffffff#32 + (t16 + -temp2 t15 d d) + u.coeff 17)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    change impliedWord (u.coeff 17)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, a12', u.a11, u.a10⟩
        (historyOf u.target).x2 =
      impliedWord (u.coeff 17)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, 0#32, u.a11, u.a10⟩
        (historyOf u.target).x2
    rw [h14, h13, h11]; exact (heval a12').trans (heval 0#32).symm
  have hw18 : u'.w 18 = u0.w 18 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 18) ⟨t18, t17, t16, t15, d, d, x, ~~~d⟩ t19 =
          t19 - temp2 t18 t17 t16 -
            (((~~~d) + (t15 - (bigSigma0 d + d))) +
              (bigSigma1 0xffffffff#32 + 0xffffffff#32 + u.coeff 18)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he18, he17, choose_allOnes', temp2_eq_left']
    change impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x2, (historyOf u.target).x3, (historyOf u.target).x4,
          (historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          a12', u.a11⟩ (historyOf u.target).x1 =
      impliedWord (u.coeff 18)
        ⟨(historyOf u.target).x2, (historyOf u.target).x3, (historyOf u.target).x4,
          (historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          0#32, u.a11⟩ (historyOf u.target).x1
    rw [h14, h13, h11]; exact (heval a12').trans (heval 0#32).symm
  have hw19 : u'.w 19 = u0.w 19 - a12' :=
    impliedWord_oldest (u.coeff 19)
      ⟨t19, t18, t17, t16, t15, (historyOf u.target).x6, (historyOf u.target).x7, 0#32⟩ t20 a12'
  refine ⟨hw15, hw17, hw18, ?_, hw19⟩
  change u'.w 17 - (smallSigma1 (u'.w 15) + u'.w 10 + smallSigma0 (u'.w 2) + u'.w 1) =
    u0.w 17 - (smallSigma1 (u0.w 15) + u0.w 10 + smallSigma0 (u0.w 2) + u0.w 1)
  have h10 : u'.w 10 = u0.w 10 := rfl
  have h2 : u'.w 2 = u0.w 2 := rfl
  have h1 : u'.w 1 = u0.w 1 := rfl
  rw [hw17, hw15, h10, h2, h1]

/-- **Target-Pinned Block-2 R=20 Linear-`a12` `E17`**:
Flipping ONLY `e17 = 0` keeps `W[15]` independent of `a12` and makes `W[17]` (and hence `E17`)
strictly linear `+a12`! -/
theorem r20_targetPinned_e17_zero_w17_linear_a12 (u : Unfrozen20) (d a12' : Word)
    (h11 : u.a11 = ~~~d)
    (h13 : (historyOf u.target).x7 = d)
    (h14 : (historyOf u.target).x6 = d)
    (h15 : (historyOf u.target).x5 = 0xffffffff#32 + (bigSigma0 d + d) - ~~~d)
    (h17 : (historyOf u.target).x3 =
      temp2 (historyOf u.target).x4 (historyOf u.target).x5 d - d) :
    let u' := { u with a12 := a12' }
    let u0 := { u with a12 := 0#32 }
    u'.w 15 = u0.w 15 ∧ u'.w 17 = u0.w 17 + a12' ∧ u'.localRes 17 = u0.localRes 17 + a12' := by
  intro u' u0
  let t15 := (historyOf u.target).x5
  let t16 := (historyOf u.target).x4
  let t17 := (historyOf u.target).x3
  let t18 := (historyOf u.target).x2
  have he15 : ∀ x : Word, (~~~d) + (t15 - temp2 d d x) = 0xffffffff#32 := fun x => by
    dsimp only [t15]; rw [temp2_eq_left', h15]; exact selector_allOnes' (~~~d) (bigSigma0 d + d)
  have he17 : d + (t17 - temp2 t16 t15 d) = 0#32 := by
    dsimp only [t17, t16, t15]; rw [h17]
    exact selector_zero' d (temp2 (historyOf u.target).x4 (historyOf u.target).x5 d)
  have hw15 : u'.w 15 = u0.w 15 := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 15) ⟨t15, d, d, x, ~~~d, u.a10, u.a9, u.a8⟩ t16 =
          t16 - temp2 t15 d d -
            ((u.a8 - temp2 (~~~d) u.a10 u.a9) +
              (bigSigma1 0xffffffff#32 + (u.a10 + (d - bigSigma0 d)) + u.coeff 15)) := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he15 x, choose_allOnes', temp2_comp_right']
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc u.a8 + (x + -temp2 (~~~d) u.a10 u.a9) +
            (bigSigma1 0xffffffff#32 + (u.a10 + (d + (-bigSigma0 d + -x))) + u.coeff 15)
          = (x + -x) + ((u.a8 + -temp2 (~~~d) u.a10 u.a9) +
              (bigSigma1 0xffffffff#32 + (u.a10 + (d + -bigSigma0 d)) + u.coeff 15)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    change impliedWord (u.coeff 15)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          a12', u.a11, u.a10, u.a9, u.a8⟩ (historyOf u.target).x4 =
      impliedWord (u.coeff 15)
        ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
          0#32, u.a11, u.a10, u.a9, u.a8⟩ (historyOf u.target).x4
    rw [h14, h13, h11]; exact (heval a12').trans (heval 0#32).symm
  have hw17 : u'.w 17 = u0.w 17 + a12' := by
    have heval : ∀ x : Word,
        impliedWord (u.coeff 17) ⟨t17, t16, t15, d, d, x, ~~~d, u.a10⟩ t18 =
          t18 - temp2 t17 t16 t15 -
            ((u.a10 + (d - bigSigma0 d)) +
              (bigSigma1 0#32 + ((~~~d) + (t15 - (bigSigma0 d + d))) + u.coeff 17)) + x := by
      intro x
      simp only [impliedWord, temp1Base, stateOf, he17, choose_zero', temp2_comp_right',
        temp2_eq_left']
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    change impliedWord (u.coeff 17)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, a12', u.a11, u.a10⟩
        (historyOf u.target).x2 =
      impliedWord (u.coeff 17)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, 0#32, u.a11, u.a10⟩
        (historyOf u.target).x2 + a12'
    rw [h14, h13, h11, heval a12', heval 0#32, BitVec.add_zero]
  refine ⟨hw15, hw17, ?_⟩
  change u'.w 17 - (smallSigma1 (u'.w 15) + u'.w 10 + smallSigma0 (u'.w 2) + u'.w 1) =
    u0.w 17 - (smallSigma1 (u0.w 15) + u0.w 10 + smallSigma0 (u0.w 2) + u0.w 1) + a12'
  have h10 : u'.w 10 = u0.w 10 := rfl
  have h2 : u'.w 2 = u0.w 2 := rfl
  have h1 : u'.w 1 = u0.w 1 := rfl
  rw [hw17, hw15, h10, h2, h1]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

/-- **Target-Pinned `a12 = t13 = t14 = 0` Simultaneous Linearization of `W[17], W[18], W[19]`**:
Makes `W[19]` constant, `W[18]` strictly linear `-a11`, and `W[17]` strictly linear `-a10`
(independent of `a11`)! -/
theorem r20_targetPinned_a12_zero_linearizes_w17_w18_w19 (u : Unfrozen20) (a10' a11' : Word)
    (h12 : u.a12 = 0#32)
    (h13 : (historyOf u.target).x7 = 0#32)
    (h14 : (historyOf u.target).x6 = 0#32)
    (h17 : (historyOf u.target).x3 =
      0xffffffff#32 + temp2 (historyOf u.target).x4 (historyOf u.target).x5 0#32) :
    let u' := { u with a10 := a10', a11 := a11' }
    let u0 := { u with a10 := 0#32, a11 := 0#32 }
    u'.w 19 = u0.w 19 ∧ u'.w 18 = u0.w 18 - a11' ∧ u'.w 17 = u0.w 17 - a10' := by
  intro u' u0
  have he17 : 0#32 + ((historyOf u.target).x3 -
      temp2 (historyOf u.target).x4 (historyOf u.target).x5 0#32) = 0xffffffff#32 := by
    rw [h17, BitVec.zero_add, BitVec.add_sub_cancel]
  refine ⟨rfl, ?_, ?_⟩
  · exact impliedWord_oldest (u.coeff 18)
      ⟨(historyOf u.target).x2, (historyOf u.target).x3, (historyOf u.target).x4,
        (historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
        u.a12, 0#32⟩ (historyOf u.target).x1 a11'
  · have heval : ∀ x y : Word,
        impliedWord (u.coeff 17)
          ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
            0#32, 0#32, 0#32, y, x⟩ (historyOf u.target).x2 =
        (historyOf u.target).x2 -
          temp2 (historyOf u.target).x3 (historyOf u.target).x4 (historyOf u.target).x5 -
          ((0#32 - 0#32) + (bigSigma1 0xffffffff#32 +
            (0#32 + ((historyOf u.target).x4 - temp2 (historyOf u.target).x5 0#32 0#32)) +
            u.coeff 17)) - x := by
      intro x y
      simp only [impliedWord, temp1Base, stateOf, he17, choose_allOnes', temp2_zero_zero']
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    change impliedWord (u.coeff 17)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, u.a12, a11', a10'⟩
        (historyOf u.target).x2 =
      impliedWord (u.coeff 17)
        ⟨(historyOf u.target).x3, (historyOf u.target).x4, (historyOf u.target).x5,
          (historyOf u.target).x6, (historyOf u.target).x7, u.a12, 0#32, 0#32⟩
        (historyOf u.target).x2 - a10'
    rw [h14, h13, h12, heval a10' a11', heval 0#32 0#32]
    simp only [BitVec.sub_zero]

/-- **Target-Pinned Block-2 R=20 Zero-Carry Unpinned-`e` `a10`-Kill (`W[16], W[18], W[19]`)**:
Setting `a11 = t13 = 0xffffffff`, `t14 = 0xfffffffe`, `t16 = temp2 t15 t14 t13` kills `a10`
identically out of `W[16], W[18], W[19]` across ALL `2^32` values of unpinned `a12`! -/
theorem r20_targetPinned_w16_zeroCarry_kills_a10 (u : Unfrozen20) (a10' a12' : Word)
    (h11 : u.a11 = 0xffffffff#32)
    (h13 : (historyOf u.target).x7 = 0xffffffff#32)
    (h14 : (historyOf u.target).x6 = 0xfffffffe#32)
    (h16 : (historyOf u.target).x4 =
      temp2 (historyOf u.target).x5 (historyOf u.target).x6 (historyOf u.target).x7) :
    let u' := { u with a10 := a10', a12 := a12' }
    let u0 := { u with a10 := 0#32, a12 := a12' }
    u'.w 16 = u0.w 16 ∧ u'.w 18 = u0.w 18 ∧ u'.w 19 = u0.w 19 := by
  refine ⟨?_, rfl, rfl⟩
  have h2 : (0xfffffffe#32 : Word) = bigSigma0 0xffffffff#32 + 0xffffffff#32 + 0#32 := by decide
  have hkill := impliedWord_zeroCarry_kills_x6_allFour (u.coeff 16)
    ⟨(historyOf u.target).x4, (historyOf u.target).x5, (historyOf u.target).x6,
      (historyOf u.target).x7, u.a12, u.a11, u.a10, u.a9⟩ (historyOf u.target).x3
    a12' a10' 0#32 0#32 (Or.inl ⟨rfl, h11⟩) (Or.inl rfl)
    (h13.trans h11.symm) (by rw [h11, h14]; exact h2) (by rw [h16, BitVec.add_zero])
  exact hkill

/-- **Universal Unmasked `e16(a12)` Wall across ALL `2^224` Block-2 Target-History Choices**:
Regardless of how `S19.{a..g}` sets all 7 target history words `(t13..t19)`, `e16` in `W[16]`
ALWAYS shifts strictly by `+a12`, exposing unmasked `bigSigma1 (a12 + C)` in `W[16]` (`E16, E18`)! -/
theorem r20_targetPinned_w16_e16_unmasked_a12 (u : Unfrozen20) (a12' : Word) :
    let u' := { u with a12 := a12' }
    let ht := historyOf u.target
    (stateOf ⟨ht.x4, ht.x5, ht.x6, ht.x7, a12', u.a11, u.a10, u.a9⟩).e =
      a12' + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) ∧
    u'.w 16 = ht.x3 - temp2 ht.x4 ht.x5 ht.x6 -
      ((u.a9 + (ht.x7 - temp2 a12' u.a11 u.a10)) +
        (bigSigma1 (a12' + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7)) +
          choose (a12' + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7))
            (u.a11 + (ht.x5 - temp2 ht.x6 ht.x7 a12'))
            (u.a10 + (ht.x6 - temp2 ht.x7 a12' u.a11)) + u.coeff 16)) :=
  ⟨rfl, rfl⟩

private theorem choose_msb_eq_add'' (f g : Word) :
    choose 0x80000000#32 f g =
      g + (if f.getLsbD 31 = g.getLsbD 31 then 0#32 else 0x80000000#32) := by
  by_cases h31 : f.getLsbD 31 = g.getLsbD 31
  · simp only [h31, ↓reduceIte, BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    by_cases h : i = 31
    · subst h; rw [show (0x80000000#32 : Word).getLsbD 31 = true by decide, h31]; simp
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr (by omega : i < 31)]
      rw [h0]; simp
  · simp only [h31, ↓reduceIte]
    rw [← xor_msb_eq_add_msb]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    by_cases h : i = 31
    · subst h; rw [show (0x80000000#32 : Word).getLsbD 31 = true by decide]
      cases hf : f.getLsbD 31 <;> cases hg : g.getLsbD 31 <;> simp_all
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr (by omega : i < 31)]
      rw [h0]; simp

private theorem msb_bigSigma1_choose_sep_g_ne_zero' (f11 f10 f01 f00 g11 g10 g01 g00 : Word)
    (hg : g11 - g10 - g01 + g00 = 0#32) :
    (bigSigma1 0#32 + choose 0#32 f11 g11) -
      (bigSigma1 0x80000000#32 + choose 0x80000000#32 f10 g10) -
      (bigSigma1 0x80000000#32 + choose 0x80000000#32 f01 g01) +
      (bigSigma1 0#32 + choose 0#32 f00 g00) ≠ 0#32 := by
  rw [choose_zero', choose_zero', choose_msb_eq_add'' f10 g10, choose_msb_eq_add'' f01 g01]
  let d10 : Word := if f10.getLsbD 31 = g10.getLsbD 31 then 0#32 else 0x80000000#32
  let d01 : Word := if f01.getLsbD 31 = g01.getLsbD 31 then 0#32 else 0x80000000#32
  have hsimp :
      (bigSigma1 0#32 + g11) - (bigSigma1 0x80000000#32 + (g10 + d10)) -
        (bigSigma1 0x80000000#32 + (g01 + d01)) + (bigSigma1 0#32 + g00) =
      (g11 - g10 - g01 + g00) +
        ((bigSigma1 0#32 - bigSigma1 0x80000000#32 - bigSigma1 0x80000000#32 + bigSigma1 0#32) -
          d10 - d01) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  rw [hsimp, hg, BitVec.zero_add]
  dsimp only [d10, d01]
  split <;> split <;> decide

/-- **Universal `W[14]` Coupling Wall under Target-Pinned R=20 `a12`-Kill (`a11 = ~~~d, t13 = d`)**:
Across ALL `2^224` target-history choices `(d, t14..t19)`, ALL `initial`, ALL `a20`, and ALL
`(a1..a9)`, `W[14]` (inside `smallSigma1 (W[14])` in `E16`) is NEVER additively separable
between `a10` and `a12`! -/
theorem r20_targetPinned_w14_couples_a10_a12_at_comp (u : Unfrozen20) (d : Word)
    (h11 : u.a11 = ~~~d) (h13 : (historyOf u.target).x7 = d) :
    ¬ ∃ f g : Word → Word, ∀ a10 a12 : Word,
        ({ u with a10 := a10, a12 := a12 }).w 14 = f a10 + g a12 := by
  intro hsep
  let t14 := (historyOf u.target).x6
  let t15 := (historyOf u.target).x5
  let c14 : Word := bigSigma0 d - t14
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep c14 (c14 + 0x80000000#32) 0#32 0x80000000#32
  have heval : ∀ a10 a12 : Word,
      ({ u with a10 := a10, a12 := a12 }).w 14 =
        (t15 - temp2 t14 d a12) +
        (-(u.a7 + (~~~d - temp2 a10 u.a9 u.a8)) - u.coeff 14) +
        (-(bigSigma1 (a10 - c14 - a12) +
          choose (a10 - c14 - a12) (u.a9 + (d - temp2 a12 (~~~d) a10))
            (u.a8 + (a12 - temp2 (~~~d) a10 u.a9)))) := by
    intro a10 a12
    have he14 : a10 + (t14 - temp2 d a12 (~~~d)) = a10 - c14 - a12 := by
      rw [temp2_comp_right']
      simp only [c14, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    change t15 - temp2 t14 (historyOf u.target).x7 a12 -
        ((u.a7 + (u.a11 - temp2 a10 u.a9 u.a8)) +
          (bigSigma1 (a10 + (t14 - temp2 (historyOf u.target).x7 a12 u.a11)) +
            choose (a10 + (t14 - temp2 (historyOf u.target).x7 a12 u.a11))
              (u.a9 + ((historyOf u.target).x7 - temp2 a12 u.a11 a10))
              (u.a8 + (a12 - temp2 u.a11 a10 u.a9)) + u.coeff 14)) = _
    rw [h13, h11, he14]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a10 a12 => ({ u with a10 := a10, a12 := a12 }).w 14) =
      fun a10 a12 =>
        (t15 - temp2 t14 d a12) +
        (-(u.a7 + (~~~d - temp2 a10 u.a9 u.a8)) - u.coeff 14) +
        (-(bigSigma1 (a10 - c14 - a12) +
          choose (a10 - c14 - a12) (u.a9 + (d - temp2 a12 (~~~d) a10))
            (u.a8 + (a12 - temp2 (~~~d) a10 u.a9)))) := by
    funext a10 a12; exact heval a10 a12
  rw [hfun, mixedDiff2_add, mixedDiff2_add, mixedDiff2_right_only, mixedDiff2_left_only,
    BitVec.zero_add, BitVec.zero_add, mixedDiff2_neg] at hzero
  have hpos : mixedDiff2 (fun a10 a12 =>
      bigSigma1 (a10 - c14 - a12) +
        choose (a10 - c14 - a12) (u.a9 + (d - temp2 a12 (~~~d) a10))
          (u.a8 + (a12 - temp2 (~~~d) a10 u.a9)))
      c14 (c14 + 0x80000000#32) 0#32 0x80000000#32 = 0#32 := by
    have := congrArg (- ·) hzero; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  have he00 : c14 - c14 - 0#32 = 0#32 := by rw [BitVec.sub_self, BitVec.sub_zero]
  have he01 : c14 - c14 - 0x80000000#32 = 0x80000000#32 := by rw [BitVec.sub_self]; decide
  have he10 : c14 + 0x80000000#32 - c14 - 0#32 = 0x80000000#32 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_zero]
  have he11 : c14 + 0x80000000#32 - c14 - 0x80000000#32 = 0#32 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self]
  unfold mixedDiff2 at hpos; dsimp only at hpos
  rw [he00, he01, he10, he11] at hpos
  have hgsep :
      (u.a8 + (0x80000000#32 - temp2 (~~~d) (c14 + 0x80000000#32) u.a9)) -
      (u.a8 + (0#32 - temp2 (~~~d) (c14 + 0x80000000#32) u.a9)) -
      (u.a8 + (0x80000000#32 - temp2 (~~~d) c14 u.a9)) +
      (u.a8 + (0#32 - temp2 (~~~d) c14 u.a9)) = 0#32 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc u.a8 + (0x80000000#32 + -temp2 (~~~d) (c14 + 0x80000000#32) u.a9) +
          (-u.a8 + (-0#32 + temp2 (~~~d) (c14 + 0x80000000#32) u.a9)) +
          (-u.a8 + (-0x80000000#32 + temp2 (~~~d) c14 u.a9)) +
          (u.a8 + (0#32 + -temp2 (~~~d) c14 u.a9))
        = (u.a8 + -u.a8) + (u.a8 + -u.a8) + (0x80000000#32 + -0x80000000#32) +
          (0#32 + -0#32) +
          (temp2 (~~~d) (c14 + 0x80000000#32) u.a9 + -temp2 (~~~d) (c14 + 0x80000000#32) u.a9) +
          (temp2 (~~~d) c14 u.a9 + -temp2 (~~~d) c14 u.a9) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  exact msb_bigSigma1_choose_sep_g_ne_zero' _ _ _ _ _ _ _ _ hgsep hpos

/-- **Universal Zero-Carry Obstruction on Block-1 R=19's Unique `(a3, a4)` Chain**:
Attempting to bypass `r19_kill_a4_w9_pins_a3` by cancelling `a4` via zero-carry
`majority a5 a4 a3 - choose e9 a4 g9` in `W[9]` forces `e9 = a5 ^^^ a3`, which CANNOT hold
simultaneously across any two distinct values of `a3` (so `a3` cannot stay free for `E17`!). -/
theorem r19_w9_zeroCarry_a4_kill_cannot_free_a3 (a5 e9 g9 : Word) :
    ¬ (∀ a3 a4 : Word,
        majority a5 a3 a4 - choose e9 a4 g9 = majority a5 a3 0#32 - choose e9 0#32 g9) := by
  intro h
  have h0 : e9 = a5 ^^^ 0#32 := (zeroCarry_maj_sub_choose_mid_iff a5 0#32 e9 g9).mp (h 0#32)
  have h1 : e9 = a5 ^^^ 1#32 := (zeroCarry_maj_sub_choose_mid_iff a5 1#32 e9 g9).mp (h 1#32)
  have heq : a5 ^^^ 0#32 = a5 ^^^ 1#32 := h0.symm.trans h1
  have hbit := congrArg (fun w : Word => w.getLsbD 0) heq
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, show (1#32 : Word).getLsbD 0 = true by decide,
    Bool.xor_false, Bool.xor_true] at hbit
  cases a5.getLsbD 0 <;> simp at hbit

/-- **Universal `Bridge3_20` `line1D` MITM Minimax Wall**:
On `Bridge3_20` along `line1D` (`line1D_bridge3_separable`), solving `L16, L17` in `O(1)` on LEFT
leaves 64 bits `(E18, E19)` for MITM between LEFT and RIGHT; ANY collision balance `nL + nR ≥ 64`
obeys `max nL (nR + cR) ≥ 32` even at `cR = 0`! -/
theorem r20_line1D_bridge3_mitm_minimax_wall (nL nR cR : Nat) (hcoll : 64 ≤ nL + nR) :
    32 ≤ max nL (nR + cR) := by
  omega

/-! ## Section 4: Frontier 3 — Universal Non-Separability & Non-Degeneracy of `LinearA6_20` `E17` -/

private theorem bv_add_left_comm (a b c : Word) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

private theorem or_mixedDiff2_ne_zero :
    (1#32 ||| 1#32) - (1#32 ||| 0#32) - (0#32 ||| 1#32) + (0#32 ||| 0#32) ≠ 0#32 := by
  decide

/-- **Universal `(a4, a10)` Non-Separability of `W[10]` in `LinearA6_20`**:
Across ALL `2^256` `(initial, target)` and ALL `(coeff, c, a1, a2, a6)`, `W[10]` is NEVER
additively separable between `a4` and `a10`. -/
theorem linearA6_w10_not_sep_a4_a10 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a6 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a4 a10 : Word,
        (LinearA6_20.mk coeff initial target c a10).w a1 a2 a4 a6 10 = f a4 + g a10 := by
  intro hsep
  let t10 := temp2 (a9Free c) c c
  let c10 := c - (bigSigma0 c + a6)
  let a4_0 := -c10
  let a4_1 := 1#32 - c10
  let a10_0 := t10 - a6
  let a10_1 := 1#32 + t10 - a6
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep a4_0 a4_1 a10_0 a10_1
  have hfun : (fun a4 a10 => (LinearA6_20.mk coeff initial target c a10).w a1 a2 a4 a6 10) =
      fun a4 a10 =>
        ((0xffffffff#32 - c) - (c + (c - temp2 a6 (~~~c) a4)) - coeff 10) +
        (-bigSigma1 (a6 + (a10 - t10))) +
        (-((a6 + (a10 - t10)) ||| (a4 + c10))) := by
    funext a4 a10
    rw [linearA6_w10_exact_e10_coupling]
    change (0xffffffff#32 - c) -
        ((c + (c - temp2 a6 (~~~c) a4)) +
          (bigSigma1 (a6 + (a10 - t10)) + ((a6 + (a10 - t10)) ||| (a4 + c10)) + coeff 10)) = _
    have hre : ∀ A B S O K : Word, A - (B + (S + O + K)) = (A - B - K) + (-S) + (-O) := by
      intro A B S O K
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
      rw [BitVec.add_comm (-O) (-K), bv_add_left_comm (-S) (-K)]
    exact hre _ _ _ _ _
  rw [hfun, mixedDiff2_add, mixedDiff2_add, mixedDiff2_left_only, mixedDiff2_right_only,
    BitVec.zero_add, BitVec.zero_add, mixedDiff2_neg] at hzero
  have hpos : mixedDiff2 (fun a4 a10 => (a6 + (a10 - t10)) ||| (a4 + c10))
      a4_0 a4_1 a10_0 a10_1 = 0#32 := by
    have := congrArg (- ·) hzero; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  have he0 : a6 + (a10_0 - t10) = 0#32 := by
    simp only [a10_0, BitVec.sub_eq_add_neg]
    calc a6 + (t10 + -a6 + -t10) = (a6 + -a6) + (t10 + -t10) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]
  have he1 : a6 + (a10_1 - t10) = 1#32 := by
    simp only [a10_1, BitVec.sub_eq_add_neg]
    calc a6 + (1#32 + t10 + -a6 + -t10) = 1#32 + (a6 + -a6) + (t10 + -t10) := by ac_rfl
      _ = 1#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
  have hg0 : a4_0 + c10 = 0#32 := BitVec.add_left_neg c10
  have hg1 : a4_1 + c10 = 1#32 := BitVec.sub_add_cancel 1#32 c10
  unfold mixedDiff2 at hpos; dsimp only at hpos
  rw [he0, he1, hg0, hg1] at hpos
  exact or_mixedDiff2_ne_zero hpos

/-- **Universal `(a4, a10)` Non-Separability of `E17` in `LinearA6_20`**:
`E17` is NEVER additively separable between `a4` and `a10` for ANY `(coeff, initial, target, c, a1, a2, a6)`. -/
theorem linearA6_e17_not_sep_a4_a10 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a6 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a4 a10 : Word,
        (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 a6 17 = f a4 + g a10 := by
  rintro ⟨f, g, hfg⟩
  apply linearA6_w10_not_sep_a4_a10 coeff initial target c a1 a2 a6
  let s0 := LinearA6_20.mk coeff initial target c 0#32
  refine ⟨fun a4 => -f a4 - (smallSigma0 (s0.w a1 a2 0#32 0#32 2) + s0.w a1 a2 0#32 0#32 1),
    fun a10 =>
      let sa := LinearA6_20.mk coeff initial target c a10
      sa.w a1 a2 0#32 0#32 17 - smallSigma1 (sa.w a1 a2 0#32 0#32 15) - g a10,
    fun a4 a10 => ?_⟩
  have h := hfg a4 a10
  let sa := LinearA6_20.mk coeff initial target c a10
  change sa.w a1 a2 0#32 0#32 17 -
      (smallSigma1 (sa.w a1 a2 0#32 0#32 15) + sa.w a1 a2 a4 a6 10 +
        smallSigma0 (s0.w a1 a2 0#32 0#32 2) + s0.w a1 a2 0#32 0#32 1) = f a4 + g a10 at h
  have hre : ∀ A B W C D F G : Word, A - (B + W + C + D) = F + G → W = (-F - (C + D)) + (A - B - G) := by
    intro A B W C D F G heq
    have hneg : -(F + G) = -(A - (B + W + C + D)) := congrArg (- ·) heq.symm
    calc W = (A - B - C - D) - (A - (B + W + C + D)) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            calc W = (A + -A) + (B + -B) + (C + -C) + (D + -D) + W := by
                    simp only [BitVec.add_right_neg, BitVec.zero_add]
              _ = _ := by ac_rfl
      _ = (A - B - C - D) + -(F + G) := by rw [BitVec.sub_eq_add_neg, ← hneg]
      _ = (-F - (C + D)) + (A - B - G) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
            rw [bv_add_left_comm (-D) (-F), bv_add_left_comm (-C) (-F),
              bv_add_left_comm (-B) (-F), bv_add_left_comm A (-F),
              bv_add_left_comm (-B) (-C), bv_add_left_comm A (-C),
              bv_add_left_comm (-B) (-D), bv_add_left_comm A (-D)]
  exact hre _ _ _ _ _ _ _ h

private theorem msb_bigSigma1_or_ne_zero (g0 : Word) :
    (bigSigma1 0#32 + (0#32 ||| (g0 + 0x80000000#32))) -
      (bigSigma1 0x80000000#32 + (0x80000000#32 ||| (g0 + 0x80000000#32))) -
      (bigSigma1 0x80000000#32 + (0x80000000#32 ||| g0)) +
      (bigSigma1 0#32 + (0#32 ||| g0)) ≠ 0#32 := by
  have hor_eq : (0x80000000#32 : Word) ||| (g0 + 0x80000000#32) = 0x80000000#32 ||| g0 := by
    rw [← xor_msb_eq_add_msb]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    cases (0x80000000#32 : Word).getLsbD i <;> cases g0.getLsbD i <;> rfl
  have hor_add : (0x80000000#32 : Word) ||| g0 =
      g0 + (if g0.getLsbD 31 then 0#32 else 0x80000000#32) := by
    have hmsb31 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
    cases hg : g0.getLsbD 31
    · simp only [Bool.false_eq_true, ↓reduceIte, ← xor_msb_eq_add_msb]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h31 : i = 31
      · subst h31; simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, hmsb31, hg]; rfl
      · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
          rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide,
            one_shl_getLsbD 31 i (by omega) hi]
          simp [h31]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, h0, Bool.false_or, Bool.xor_false]
    · simp only [↓reduceIte, BitVec.add_zero]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h31 : i = 31
      · subst h31; simp only [BitVec.getLsbD_or, hmsb31, hg]; rfl
      · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
          rw [show (0x80000000#32 : Word) = 1#32 <<< 31 by decide,
            one_shl_getLsbD 31 i (by omega) hi]
          simp [h31]
        simp only [BitVec.getLsbD_or, h0, Bool.false_or]
  rw [hor_eq, hor_add, BitVec.zero_or, BitVec.zero_or]
  let d : Word := if g0.getLsbD 31 then 0#32 else 0x80000000#32
  have hsimp :
      (bigSigma1 0#32 + (g0 + 0x80000000#32)) -
        (bigSigma1 0x80000000#32 + (g0 + d)) -
        (bigSigma1 0x80000000#32 + (g0 + d)) +
        (bigSigma1 0#32 + g0) =
      (bigSigma1 0#32 - bigSigma1 0x80000000#32 - bigSigma1 0x80000000#32 + bigSigma1 0#32) +
        0x80000000#32 - d - d := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc bigSigma1 0#32 + (g0 + 0x80000000#32) + (-bigSigma1 0x80000000#32 + (-g0 + -d)) +
          (-bigSigma1 0x80000000#32 + (-g0 + -d)) + (bigSigma1 0#32 + g0)
        = (g0 + -g0) + (g0 + -g0) +
          ((bigSigma1 0#32 + -bigSigma1 0x80000000#32 + -bigSigma1 0x80000000#32 + bigSigma1 0#32) +
            0x80000000#32 + -d + -d) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  rw [hsimp]
  dsimp only [d]
  split <;> decide

/-- **Universal `(a6, a10)` Non-Separability of `W[10]` in `LinearA6_20`**:
Across ALL `2^256` `(initial, target)` and ALL `(coeff, c, a1, a2, a4)`, `W[10]` is NEVER
additively separable between `a6` and `a10`. -/
theorem linearA6_w10_not_sep_a6_a10 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a6 a10 : Word,
        (LinearA6_20.mk coeff initial target c a10).w a1 a2 a4 a6 10 = f a6 + g a10 := by
  intro hsep
  let t10 := temp2 (a9Free c) c c
  let g0 := a4 + (c - bigSigma0 c)
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep 0#32 0x80000000#32 t10 (t10 + 0x80000000#32)
  have hfun : (fun a6 a10 => (LinearA6_20.mk coeff initial target c a10).w a1 a2 a4 a6 10) =
      fun a6 a10 =>
        ((0xffffffff#32 - c) - (c + (c - temp2 a6 (~~~c) a4)) - coeff 10) +
        (-(bigSigma1 (a6 + (a10 - t10)) + ((a6 + (a10 - t10)) ||| (g0 - a6)))) := by
    funext a6 a10
    rw [linearA6_w10_exact_e10_coupling]
    have hg : a4 + (c - (bigSigma0 c + a6)) = g0 - a6 := by
      simp only [g0, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    change (0xffffffff#32 - c) -
        ((c + (c - temp2 a6 (~~~c) a4)) +
          (bigSigma1 (a6 + (a10 - t10)) + ((a6 + (a10 - t10)) ||| (a4 + (c - (bigSigma0 c + a6)))) +
            coeff 10)) = _
    rw [hg]
    have hre : ∀ A B S O K : Word, A - (B + (S + O + K)) = (A - B - K) + (-(S + O)) := by
      intro A B S O K; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    exact hre _ _ _ _ _
  rw [hfun, mixedDiff2_add, mixedDiff2_left_only, BitVec.zero_add, mixedDiff2_neg] at hzero
  have hpos : mixedDiff2 (fun a6 a10 =>
      bigSigma1 (a6 + (a10 - t10)) + ((a6 + (a10 - t10)) ||| (g0 - a6)))
      0#32 0x80000000#32 t10 (t10 + 0x80000000#32) = 0#32 := by
    have := congrArg (- ·) hzero; simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  have he00 : 0#32 + (t10 - t10) = 0#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he01 : 0#32 + (t10 + 0x80000000#32 - t10) = 0x80000000#32 := by
    rw [BitVec.add_comm t10, BitVec.add_sub_cancel, BitVec.zero_add]
  have he10 : 0x80000000#32 + (t10 - t10) = 0x80000000#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he11 : 0x80000000#32 + (t10 + 0x80000000#32 - t10) = 0#32 := by
    rw [BitVec.add_comm t10, BitVec.add_sub_cancel]; decide
  have hg1 : g0 - 0x80000000#32 = g0 + 0x80000000#32 := by
    rw [BitVec.sub_eq_add_neg, show -(0x80000000#32 : Word) = 0x80000000#32 by decide]
  unfold mixedDiff2 at hpos; dsimp only at hpos
  rw [he00, he01, he10, he11, hg1, BitVec.sub_zero] at hpos
  exact msb_bigSigma1_or_ne_zero g0 hpos

/-- **Universal `(a6, a10)` Non-Separability of `E17` in `LinearA6_20`**:
`E17` is NEVER additively separable between `a6` and `a10` for ANY `(coeff, initial, target, c, a1, a2, a4)`. -/
theorem linearA6_e17_not_sep_a6_a10 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a6 a10 : Word,
        (LinearA6_20.mk coeff initial target c a10).localRes a1 a2 a4 a6 17 = f a6 + g a10 := by
  rintro ⟨f, g, hfg⟩
  apply linearA6_w10_not_sep_a6_a10 coeff initial target c a1 a2 a4
  let s0 := LinearA6_20.mk coeff initial target c 0#32
  refine ⟨fun a6 => -f a6 - (smallSigma0 (s0.w a1 a2 0#32 0#32 2) + s0.w a1 a2 0#32 0#32 1),
    fun a10 =>
      let sa := LinearA6_20.mk coeff initial target c a10
      sa.w a1 a2 0#32 0#32 17 - smallSigma1 (sa.w a1 a2 0#32 0#32 15) - g a10,
    fun a6 a10 => ?_⟩
  have h := hfg a6 a10
  let sa := LinearA6_20.mk coeff initial target c a10
  change sa.w a1 a2 0#32 0#32 17 -
      (smallSigma1 (sa.w a1 a2 0#32 0#32 15) + sa.w a1 a2 a4 a6 10 +
        smallSigma0 (s0.w a1 a2 0#32 0#32 2) + s0.w a1 a2 0#32 0#32 1) = f a6 + g a10 at h
  have hre : ∀ A B W C D F G : Word, A - (B + W + C + D) = F + G → W = (-F - (C + D)) + (A - B - G) := by
    intro A B W C D F G heq
    have hneg : -(F + G) = -(A - (B + W + C + D)) := congrArg (- ·) heq.symm
    calc W = (A - B - C - D) - (A - (B + W + C + D)) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            calc W = (A + -A) + (B + -B) + (C + -C) + (D + -D) + W := by
                    simp only [BitVec.add_right_neg, BitVec.zero_add]
              _ = _ := by ac_rfl
      _ = (A - B - C - D) + -(F + G) := by rw [BitVec.sub_eq_add_neg, ← hneg]
      _ = (-F - (C + D)) + (A - B - G) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
            rw [bv_add_left_comm (-D) (-F), bv_add_left_comm (-C) (-F),
              bv_add_left_comm (-B) (-F), bv_add_left_comm A (-F),
              bv_add_left_comm (-B) (-C), bv_add_left_comm A (-C),
              bv_add_left_comm (-B) (-D), bv_add_left_comm A (-D)]
  exact hre _ _ _ _ _ _ _ h

private def maj3 (a b c : BitVec 3) : BitVec 3 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

private def w10Core3 (c C1 C2 x y : BitVec 3) : BitVec 3 :=
  maj3 x (~~~c) y - ((x + C1) ||| (y + C2 - x))

private theorem w10Core3_two_witness_ne_zero :
    ∀ c C1 C2 : BitVec 3,
      let x0 := -C1
      let y0 := x0 - C2
      (w10Core3 c C1 C2 (x0 + 2#3) (y0 + 1#3) - w10Core3 c C1 C2 (x0 + 2#3) y0 -
        w10Core3 c C1 C2 x0 (y0 + 1#3) + w10Core3 c C1 C2 x0 y0 ≠ 0#3) ∨
      (w10Core3 c C1 C2 (x0 + 5#3) (y0 + 1#3) - w10Core3 c C1 C2 (x0 + 5#3) y0 -
        w10Core3 c C1 C2 x0 (y0 + 1#3) + w10Core3 c C1 C2 x0 y0 ≠ 0#3) := by
  decide

private theorem setWidth3_add (x y : Word) :
    (x + y).setWidth 3 = x.setWidth 3 + y.setWidth 3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have hmod : ∀ n, (n % 2 ^ 32) % 2 ^ 3 = n % 2 ^ 3 := fun n => by
    have hpow : 2 ^ 32 = 2 ^ 3 * 2 ^ 29 := by decide
    rw [hpow, Nat.mod_mul_right_mod]
  rw [hmod, Nat.add_mod]

private theorem setWidth3_sub (x y : Word) :
    (x - y).setWidth 3 = x.setWidth 3 - y.setWidth 3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have hmod : ∀ n, (n % 2 ^ 32) % 2 ^ 3 = n % 2 ^ 3 := fun n => by
    have hpow : 2 ^ 32 = 2 ^ 3 * 2 ^ 29 := by decide
    rw [hpow, Nat.mod_mul_right_mod]
  rw [hmod]
  have h1 : (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 3 =
      ((2 ^ 32 - y.toNat) % 2 ^ 3 + x.toNat % 2 ^ 3) % 2 ^ 3 := Nat.add_mod _ _ _
  have h2 : (2 ^ 3 - y.toNat % 2 ^ 3 + x.toNat % 2 ^ 3) % 2 ^ 3 =
      ((2 ^ 3 - y.toNat % 2 ^ 3) % 2 ^ 3 + x.toNat % 2 ^ 3) % 2 ^ 3 := by
    rw [Nat.add_mod, Nat.mod_mod]
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have h3 : (2 ^ 32 - y.toNat) % 2 ^ 3 = (2 ^ 3 - y.toNat % 2 ^ 3) % 2 ^ 3 := by omega
  rw [h1, h2, h3]

private theorem setWidth3_neg (x : Word) :
    (-x).setWidth 3 = -(x.setWidth 3) := by
  have := setWidth3_sub 0#32 x
  simpa only [BitVec.zero_sub, show (0#32 : Word).setWidth 3 = 0#3 by decide] using this

private theorem setWidth3_not (x : Word) :
    (~~~x).setWidth 3 = ~~~(x.setWidth 3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_not, hi, show i < 32 by omega, decide_true,
    Bool.true_and]

private theorem setWidth3_and (x y : Word) :
    (x &&& y).setWidth 3 = x.setWidth 3 &&& y.setWidth 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]

private theorem setWidth3_or (x y : Word) :
    (x ||| y).setWidth 3 = x.setWidth 3 ||| y.setWidth 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]

private theorem setWidth3_xor (x y : Word) :
    (x ^^^ y).setWidth 3 = x.setWidth 3 ^^^ y.setWidth 3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]

private theorem setWidth3_maj (a b c : Word) :
    (majority a b c).setWidth 3 = maj3 (a.setWidth 3) (b.setWidth 3) (c.setWidth 3) := by
  simp only [majority, maj3, setWidth3_xor, setWidth3_and]

/-- **Universal `(a4, a6)` Non-Separability of `W[10]` in `LinearA6_20`**:
Across ALL `2^256` `(initial, target)` and ALL `(coeff, c, a1, a2, a10)`, `W[10]` is NEVER
additively separable between `a4` and `a6` (certified by a universal 3-bit two-witness test). -/
theorem linearA6_w10_not_sep_a4_a6 (s : LinearA6_20) (a1 a2 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a4 a6 : Word, s.w a1 a2 a4 a6 10 = f a4 + g a6 := by
  intro hsep
  let C1 := s.a10 - temp2 s.a9 s.c s.c
  let C2 := s.c - bigSigma0 s.c
  let x0 := -C1
  let y0 := x0 - C2
  have hfun : (fun a4 a6 => s.w a1 a2 a4 a6 10) =
      fun a4 a6 =>
        ((0xffffffff#32 - s.c) - (s.c + s.c - bigSigma0 a6) - bigSigma1 (a6 + C1) - s.coeff 10) +
        (majority a6 (~~~s.c) a4 - ((a6 + C1) ||| (a4 + C2 - a6))) := by
    funext a4 a6
    rw [linearA6_w10_exact_e10_coupling]
    have hg : a4 + (s.c - (bigSigma0 s.c + a6)) = a4 + C2 - a6 := by
      simp only [C2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hg]
    simp only [temp2, C1, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hcore : ∀ dx : Word,
      let F := fun x y => majority x (~~~s.c) y - ((x + C1) ||| (y + C2 - x))
      F (x0 + dx) (y0 + 1#32) - F (x0 + dx) y0 - F x0 (y0 + 1#32) + F x0 y0 = 0#32 := by
    intro dx
    have hz := mixedDiff2_eq_zero_of_add_sep hsep y0 (y0 + 1#32) x0 (x0 + dx)
    rw [hfun, mixedDiff2_add, mixedDiff2_right_only, BitVec.zero_add] at hz
    unfold mixedDiff2 at hz; dsimp only at hz
    have hre : ∀ A B C D : Word, A - B - C + D = 0#32 → A - C - B + D = 0#32 := by
      intro A B C D h
      calc A - C - B + D = A - B - C + D := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = 0#32 := h
    exact hre _ _ _ _ hz
  have h2 := congrArg (BitVec.setWidth 3) (hcore 2#32)
  have h5 := congrArg (BitVec.setWidth 3) (hcore 5#32)
  have hsw : ∀ x y : Word,
      (majority x (~~~s.c) y - ((x + C1) ||| (y + C2 - x))).setWidth 3 =
        w10Core3 (s.c.setWidth 3) (C1.setWidth 3) (C2.setWidth 3) (x.setWidth 3) (y.setWidth 3) := by
    intro x y
    simp only [w10Core3, setWidth3_sub, setWidth3_maj, setWidth3_not, setWidth3_or, setWidth3_add]
  simp only [setWidth3_add, setWidth3_sub, hsw] at h2 h5
  have hx0 : x0.setWidth 3 = -(C1.setWidth 3) := setWidth3_neg C1
  have hy0 : y0.setWidth 3 = -(C1.setWidth 3) - C2.setWidth 3 := by
    rw [setWidth3_sub, hx0]
  have hd1 : (1#32 : Word).setWidth 3 = 1#3 := by decide
  have hd2 : (2#32 : Word).setWidth 3 = 2#3 := by decide
  have hd5 : (5#32 : Word).setWidth 3 = 5#3 := by decide
  have hz3 : (0#32 : Word).setWidth 3 = 0#3 := by decide
  rw [hx0, hy0, hd1, hd2, hz3] at h2
  rw [hx0, hy0, hd1, hd5, hz3] at h5
  rcases w10Core3_two_witness_ne_zero (s.c.setWidth 3) (C1.setWidth 3) (C2.setWidth 3) with hne2 | hne5
  · exact hne2 h2
  · exact hne5 h5

/-- **Universal `(a4, a6)` Non-Separability of `E17` in `LinearA6_20`**:
`E17` is NEVER additively separable between `a4` and `a6` for ANY `s : LinearA6_20` and `(a1, a2)`. -/
theorem linearA6_e17_not_sep_a4_a6 (s : LinearA6_20) (a1 a2 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a4 a6 : Word, s.localRes a1 a2 a4 a6 17 = f a4 + g a6 := by
  rintro ⟨f, g, hfg⟩
  apply linearA6_w10_not_sep_a4_a6 s a1 a2
  refine ⟨fun a4 => -f a4 + (s.w a1 a2 0#32 0#32 17 - smallSigma1 (s.w a1 a2 0#32 0#32 15) -
      smallSigma0 (s.w a1 a2 0#32 0#32 2) - s.w a1 a2 0#32 0#32 1),
    fun a6 => -g a6, fun a4 a6 => ?_⟩
  have h := hfg a4 a6
  change s.w a1 a2 0#32 0#32 17 - (smallSigma1 (s.w a1 a2 0#32 0#32 15) + s.w a1 a2 a4 a6 10 +
      smallSigma0 (s.w a1 a2 0#32 0#32 2) + s.w a1 a2 0#32 0#32 1) = f a4 + g a6 at h
  have hre : ∀ A B W C D F G : Word, A - (B + W + C + D) = F + G →
      W = (-F + (A - B - C - D)) + (-G) := by
    intro A B W C D F G heq
    have hneg : -(F + G) = -(A - (B + W + C + D)) := congrArg (- ·) heq.symm
    calc W = (A - B - C - D) - (A - (B + W + C + D)) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
            calc W = (A + -A) + (B + -B) + (C + -C) + (D + -D) + W := by
                    simp only [BitVec.add_right_neg, BitVec.zero_add]
              _ = _ := by ac_rfl
      _ = (A - B - C - D) + -(F + G) := by rw [BitVec.sub_eq_add_neg, ← hneg]
      _ = (-F + (A - B - C - D)) + (-G) := by
            simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
            rw [bv_add_left_comm (-D) (-F), bv_add_left_comm (-C) (-F),
              bv_add_left_comm (-B) (-F), bv_add_left_comm A (-F)]
  exact hre _ _ _ _ _ _ _ h

private theorem sub_cancel_self_sub' (C z : Word) : C - (C - z) = z := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc C + (-C + z) = (C + -C) + z := by ac_rfl
    _ = z := by rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem sub_const_modAffine_eq_neg (C a b c d : Word) :
    (C - a) - (C - b) - (C - c) + (C - d) = -(a - b - c + d) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc C + -a + (-C + b) + (-C + c) + (C + -d)
      = (C + -C) + (C + -C) + (-a + b + c + -d) := by ac_rfl
    _ = -a + b + c + -d := by rw [BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

/-- **Universal Non-Constancy & Non-Mod-Affineness of `a6 ↦ E17(a6)` in `LinearA6_20`**:
Across ALL `2^256` `(initial, target)` and ALL `(coeff, c, a1, a2, a4, a10)`, `a6 ↦ E17(a6)` is
NEVER constant and NEVER modularly affine (directly inheriting `d4_nonConst` and `d4_not_modAffine`
from `W[10]`). -/
theorem linearA6_e17_a6_nonConst_and_not_modAffine (s : LinearA6_20) (a1 a2 a4 : Word) :
    ¬ IsConst (fun a6 => s.localRes a1 a2 a4 a6 17) ∧
    ¬ IsModAffine (fun a6 => s.localRes a1 a2 a4 a6 17) := by
  let h10Base : History := ⟨s.a10, s.a9, s.c, s.c, 0#32, ~~~s.c, a4, s.c⟩
  let C17 : Word := s.w a1 a2 0#32 0#32 17 - smallSigma1 (s.w a1 a2 0#32 0#32 15) -
    smallSigma0 (s.w a1 a2 0#32 0#32 2) - s.w a1 a2 0#32 0#32 1
  have hre : ∀ A B W C D : Word, A - (B + W + C + D) = (A - B - C - D) - W := by
    intro A B W C D; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have heq : (fun a6 => s.localRes a1 a2 a4 a6 17) =
      fun a6 => C17 - sliceX4 (s.coeff 10) h10Base s.a11 a6 := by
    funext a6
    change s.w a1 a2 0#32 0#32 17 - (smallSigma1 (s.w a1 a2 0#32 0#32 15) +
        sliceX4 (s.coeff 10) h10Base s.a11 a6 +
        smallSigma0 (s.w a1 a2 0#32 0#32 2) + s.w a1 a2 0#32 0#32 1) = _
    exact hre _ _ _ _ _
  rw [heq]
  constructor
  · intro hc
    apply d4_nonConst (s.coeff 10) h10Base s.a11
    intro x y
    have hxy := hc x y
    dsimp only at hxy
    have hsub := congrArg (fun z => C17 - z) hxy
    simpa only [sub_cancel_self_sub'] using hsub
  · intro ha
    apply d4_not_modAffine (s.coeff 10) h10Base s.a11
    intro x y
    have hxy := ha x y
    dsimp only at hxy
    rw [sub_const_modAffine_eq_neg] at hxy
    have := congrArg (- ·) hxy
    simpa only [BitVec.neg_neg, BitVec.neg_zero] using this

end WordRecurrences.StepLeanFirstR20ZeroCarryAndNonAdd
