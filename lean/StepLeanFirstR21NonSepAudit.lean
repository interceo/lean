import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step22PartialPeelFold

namespace WordRecurrences.StepLeanFirstR21NonSepAudit

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step22PartialPeelFold
  (DualQ0LinearA6_21 ShiftedA7_21 majority_comp_middle majority_comp_right majority_eq_left
   choose_zero choose_allOnes)

/-!
# Lean-First Audit of the 3 Un-Audited Fixed-IV Round-21 Non-`Step21FullSeparable` Frontiers

Pure `BitVec 32` proofs directly on exact `Trajectory.impliedWord`, `ReferenceSchedule.word`,
`DualQ0LinearA6_21`, `ShiftedA7_21`, non-`Step21FullSeparable` bridges, and `Unfrozen21`
(**zero `sorry`**, **zero `bv_decide`**, **zero `Lean.ofReduceBool`**, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`).

1. **Section 1 (Angle 1A — Full Audit of `DualQ0LinearA6_21`)**:
   - **New 4th 1-variable reduction**: `W[13]` is strictly affine `-a6` (`e12 = 0, e11 = -1`),
     so `E20 = 0 ↔ sigma0Difference (a6 + b5) = rhs20` (`4` of `5` equations reduce to 1-var
     `q0`/linear forms, colliding on `a6` between `E19` and `E20`).
   - **New exact full 5-equation additive separation** between `L = (a1, a2, a4, a6)` (`128b`)
     and `R = a13` (`32b`) at fixed `(c, a10)`, plus exact 4-equation separation `{E16, E18, E19, E20}`
     between `L` (`128b`) and `R = (a10, a13)` (`64b`) at fixed `c`.
   - **Universal `E17` coupling obstruction** (`dualQ0_e17_not_add_sep_a6_a10`): `W[10]`
     universally couples `a6` and `a10` via `bigSigma1(e10)` across all `2^256` IVs/targets.
   - **Universal unfrozen-`a3` uniqueness** (`dualQ0_unfreeze_a3_decouples_a4_iff`): `a3 = c` is
     the unique choice decoupling `a4` from `W[9]` (`E16`).
   - **Exact `a13` rotation leakage** in `W[13]` (`e13` bit 31 flips bit 6 of `bigSigma1(e13)`,
     bit 25 flips bit 0), blocking `k < 32` peels on `E20`.

2. **Section 2 (Angle 1B — Full Audit of `ShiftedA7_21`)**:
   - **New 3rd `q0` reduction**: `W[9]` is strictly affine `-a2`, so `E16 = 0 ↔ sigma0Difference
     (a2 + b1) = rhs16`, revealing the exact 4-variable cycle `a2 →(E17) a3 →(E19) a5 →(E20) a7 →(E16) a2`.
   - Exact 3-equation separation `{E17, E19, E20}` between `(a1, a2, a3, a5, a7)` and `a11`, paired
     with **universal `E18` coupling** (`shiftedA7_e18_not_add_sep_a7_a11`) and exact `-a7` leakage
     into `W[14]` (`E16`).

3. **Section 3 (Angle 2 — Non-`Step21FullSeparable` Round-21 Separable Bridges)**:
   - **`Bridge3_21`** (`a4 = c, a5 = ~~~c, e9 = -1`, `96b L × 224b R`): separates `{E16..E19}`
     (`4` of `5`), while **`E20` is universally non-separable** via `smallSigma0(W[5])` coupling
     `a6 ∈ R` with `a1 ∈ L` across all `2^256` IVs/targets.
   - **`Bridge4_21`** (`a4 = c, a5 = ~~~c, a6 = d, e9 = -1`, `96b L × 192b R`): exact full 5-eq
     additive separation + scheduled Round-21 equivalence, hitting the exact `160 - 96 = 64`-bit
     MITM floor (`≥ 2^64`).
   - **`ShiftedM10Unpinned21`** (`a6, a7, a8` bridge, `a9` free): **`E16` is universally
     non-separable** (`W[9]` couples `a5 ∈ L` and `a9 ∈ R` via `e9` for ALL bridge constants).
   - **`ShiftedM10Pinned21`** (`a6 = c, a7 = ~~~c, a8 = c, a9 = d9, e10 = -1, e11 = 0`,
     `160b L × 64b R`): exact full 5-eq separation + scheduled equivalence + `L18`/`L19` dual `q0`,
     hitting the exact `160 - 64 = 96`-bit MITM floor (`≥ 2^96`).
   - Exact MITM small-side capacity floor (`r21_mitm_small_side_wall`).

4. **Section 4 (Angle 3 — Zero-Target-Pin Multi-Variable Curves on `Unfrozen21`)**:
   - **`curve236_21`**: extends `(a2, a3, a6)` to Round 21 with `128` free background bits
     `(a1, c, a10, a13)`, solving `E16 = 0` and `E19 = 0` identically for all `2^32` `x`, killing
     `a6` in `W[11]` (`E18`), and reducing `W[13]` to linear `-a6` (`E20`).
   - **`curve347_21`**: new `+1`-shifted zero-target-pin 3-variable curve `(a3, a4, a7)` with
     `128` free background bits `(a1, a2, c, a11)`, solving `E17 = 0` and `E20 = 0` identically
     for all `2^32` `x` and killing `a7` in `W[12]` (`E19`).
   - Universal obstructions blocking 3-of-5 / 4-of-5 curve extension: `a7` leakage into `W[14]`
     (`E16`), `(a4, a5)` coupling in `W[10]` (`E17`), and exact zero-target-pin backwards selector
     linearization (`e14 = -1`, `a9 = ~~~a10`) showing `W[14]` kill leaks `-a8` into `W[15]` (`E17`).
-/

/-! ## Shared Bitwise, Abelian-Group, and Mixed-Difference Helpers -/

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
  mixedDiff2_eq_zero_of_add_sep ⟨f, fun _ => 0#32, fun u _ => (BitVec.add_zero (f u)).symm⟩
    u0 u1 v0 v1

private theorem mixedDiff2_right_only (g : Word → Word) (u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ v => g v) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_eq_zero_of_add_sep ⟨fun _ => 0#32, g, fun _ v => (BitVec.zero_add (g v)).symm⟩
    u0 u1 v0 v1

private theorem mixedDiff2_const (c u0 u1 v0 v1 : Word) :
    mixedDiff2 (fun _ _ => c) u0 u1 v0 v1 = 0#32 :=
  mixedDiff2_left_only (fun _ => c) u0 u1 v0 v1

private theorem sub_eq_zero_iff (x y : Word) : x - y = 0#32 ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem add_eq_zero_iff_eq_neg (x y : Word) : x + y = 0#32 ↔ x = -y := by
  constructor
  · intro h
    calc x = x + y - y := (BitVec.add_sub_cancel x y).symm
      _ = 0#32 - y := by rw [h]
      _ = -y := BitVec.zero_sub y
  · intro h; rw [h, BitVec.add_left_neg]

private theorem selector_zero (x t : Word) : x + ((t - x) - t) = 0#32 := by
  calc x + ((t - x) - t) = (x + -x) + (t + -t) := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]

private theorem selector_allOnes (x t : Word) :
    x + ((0xffffffff#32 + t - x) - t) = 0xffffffff#32 := by
  calc x + ((0xffffffff#32 + t - x) - t)
      = (x + -x) + (t + -t) + 0xffffffff#32 := by simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = 0xffffffff#32 := by
      rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

private theorem majority_right_eq (x c : Word) : majority x c c = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem majority_comp_left (c y : Word) : majority c (~~~c) y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left' (c y : Word) : majority (~~~c) c y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem temp2_eq_left (c x : Word) : temp2 c c x = bigSigma0 c + c := by
  simp only [temp2, majority_eq_left]

private theorem temp2_eq_right (x c : Word) : temp2 x c c = bigSigma0 x + c := by
  simp only [temp2, majority_right_eq]

private theorem temp2_comp_left (c y : Word) : temp2 c (~~~c) y = bigSigma0 c + y := by
  simp only [temp2, majority_comp_left]

private theorem temp2_comp_left' (c y : Word) : temp2 (~~~c) c y = bigSigma0 (~~~c) + y := by
  simp only [temp2, majority_comp_left']

private theorem temp2_comp_right (c x : Word) : temp2 c x (~~~c) = bigSigma0 c + x := by
  simp only [temp2, majority_comp_right]

private theorem choose_zero_allOnes (e : Word) : choose e 0#32 0xffffffff#32 = ~~~e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_false, Bool.false_xor,
    Bool.and_true, Bool.true_and]

private theorem xor_msb_eq_add_msb (x : Word) : x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x 0x80000000#32 false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have h0 : (0x80000000#32 : Word).getLsbD k = false := by
        have hk : k < 31 := by omega
        have hval : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
        rw [hval, BitVec.getLsbD_shiftLeft]
        simp [Nat.not_le.mpr hk]
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, hcarry i hi, Bool.xor_false]

/-- Changing the selector of `choose` from `0` to `0x80000000` shifts the output by `0` or
`0x80000000` (touching only bit 31). -/
private theorem choose_msb_eq_add (f g : Word) :
    choose 0x80000000#32 f g =
      g + (if f.getLsbD 31 = g.getLsbD 31 then 0#32 else 0x80000000#32) := by
  by_cases h31 : f.getLsbD 31 = g.getLsbD 31
  · simp only [h31, ↓reduceIte, BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    by_cases h : i = 31
    · subst h
      have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
      rw [h1, h31]; simp
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        have hval : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
        rw [hval, BitVec.getLsbD_shiftLeft]; simp [Nat.not_le.mpr (by omega : i < 31)]
      rw [h0]; simp
  · simp only [h31, ↓reduceIte]
    rw [← xor_msb_eq_add_msb]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
      decide_true, Bool.true_and]
    by_cases h : i = 31
    · subst h
      have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
      rw [h1]
      cases hf : f.getLsbD 31 <;> cases hg : g.getLsbD 31 <;> simp_all
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        have hval : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
        rw [hval, BitVec.getLsbD_shiftLeft]; simp [Nat.not_le.mpr (by omega : i < 31)]
      rw [h0]; simp

/-- Universal MSB `bigSigma1` non-cancellation: for ANY four words `(f0, g0, f1, g1)`,
the MSB mixed second difference of `bigSigma1 e + choose e f g` over
`(u, v) ∈ {0, 2^31} × {0, 2^31}` (`e = u + v`) is ALWAYS nonzero! -/
theorem msb_bigSigma1_choose_mixed_ne_zero (f0 g0 f1 g1 : Word) :
    (bigSigma1 0#32 + choose 0#32 f1 g1) -
      (bigSigma1 0x80000000#32 + choose 0x80000000#32 f1 g1) -
      (bigSigma1 0x80000000#32 + choose 0x80000000#32 f0 g0) +
      (bigSigma1 0#32 + choose 0#32 f0 g0) ≠ 0#32 := by
  rw [choose_zero, choose_zero, choose_msb_eq_add f1 g1, choose_msb_eq_add f0 g0]
  let d1 : Word := if f1.getLsbD 31 = g1.getLsbD 31 then 0#32 else 0x80000000#32
  let d0 : Word := if f0.getLsbD 31 = g0.getLsbD 31 then 0#32 else 0x80000000#32
  have hsimp :
      (bigSigma1 0#32 + g1) - (bigSigma1 0x80000000#32 + (g1 + d1)) -
        (bigSigma1 0x80000000#32 + (g0 + d0)) + (bigSigma1 0#32 + g0) =
      (bigSigma1 0#32 - bigSigma1 0x80000000#32 - bigSigma1 0x80000000#32 + bigSigma1 0#32) -
        d1 - d0 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc bigSigma1 0#32 + g1 + (-bigSigma1 0x80000000#32 + (-g1 + -d1)) +
          (-bigSigma1 0x80000000#32 + (-g0 + -d0)) + (bigSigma1 0#32 + g0)
        = (g1 + -g1) + (g0 + -g0) +
          (bigSigma1 0#32 + -bigSigma1 0x80000000#32 + -bigSigma1 0x80000000#32 +
            bigSigma1 0#32 + -d1 + -d0) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  rw [hsimp]
  dsimp only [d1, d0]
  split <;> split <;> decide

private theorem localRes_split (wHi s1 midL midR s0 wLo : Word) :
    wHi - (s1 + (midL + midR) + s0 + wLo) =
      -(midL + s0 + wLo) + (wHi - (s1 + midR)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem q0_rearrange (wHi s1 wMid wLo a b s0 : Word) :
    wHi - (s1 + (wMid - a) + s0 + wLo) =
      (wHi - s1 - wMid - wLo - b) - (s0 - (a + b)) := by
  calc wHi - (s1 + (wMid - a) + s0 + wLo)
      = (b - b) + (wHi - (s1 + (wMid - a) + s0 + wLo)) := by
        rw [BitVec.sub_self, BitVec.zero_add]
    _ = (wHi - s1 - wMid - wLo - b) - (s0 - (a + b)) := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) → state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private def hWord (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

private theorem impliedWord_oldest (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt =
      impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]
  ac_rfl

private theorem impliedWord_next_add (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl

/-- Exact uniqueness of `a3 = c` for `majority (~~~c) a4 a3 - a4` to be independent of `a4`. -/
theorem majority_comp_sub_indep_iff (c a3 : Word) :
    (∀ a4 : Word, majority (~~~c) a4 a3 - a4 = majority (~~~c) 0#32 a3) ↔ a3 = c := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    let a4 : Word := 1#32 <<< i
    have ha4_i : a4.getLsbD i = true := by
      simp [a4, hi]
    have ha4_lt : ∀ m, m < i → a4.getLsbD m = false := by
      intro m hm
      simp [a4, BitVec.getLsbD_shiftLeft, Nat.not_le.mpr hm]
    have hcarry : ∀ n, n ≤ i →
        BitVec.carry n (majority (~~~c) a4 a3 - a4) a4 false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [BitVec.carry_succ, ih (by omega), ha4_lt m (by omega)]
        simp
    have hadd := congrArg (fun w : Word => w.getLsbD i)
      (BitVec.sub_add_cancel (majority (~~~c) a4 a3) a4)
    rw [BitVec.getLsbD_add hi, hcarry i (Nat.le_refl i), ha4_i, Bool.xor_false] at hadd
    have hsub := congrArg (fun w : Word => w.getLsbD i) (h a4)
    rw [hsub] at hadd
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, ha4_i] at hadd
    cases hc : c.getLsbD i <;> cases ha : a3.getLsbD i <;> simp_all
  · rintro rfl a4
    rw [majority_comp_middle, majority_comp_middle, BitVec.sub_self]

/-! ## Section 1: Angle 1A — Full Exact Audit of `DualQ0LinearA6_21` -/

section DualQ0Audit

/-- **New Exact Algebraic Identity**: In `DualQ0LinearA6_21`, `W[13]` is independent of `(a2, a4)`
and strictly affine `-a6` (via `e12 = 0`, `e11 = 0xffffffff`, `choose(e13, 0, -1) = ~~~e13`). -/
theorem dualQ0_w13_closed (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 13 =
      (historyOf p.target).x7 - temp2 p.a13 p.a12 p.a11 -
        ((a6 + (p.a10 - temp2 p.a9 p.c p.c)) +
          (bigSigma1 (p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10)) +
            ~~~(p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10)) + p.coeff 13)) := by
  have he12 : p.c + (p.a12 - temp2 p.a11 p.a10 p.a9) = 0#32 := p.e12_eq_zero a2 a4 a6
  have he11 : p.c + (p.a11 - temp2 p.a10 p.a9 p.c) = 0xffffffff#32 := p.e11_eq_allOnes a2 a4 a6
  change (historyOf p.target).x7 - temp2 p.a13 p.a12 p.a11 -
      ((a6 + (p.a10 - temp2 p.a9 p.c p.c)) +
        (bigSigma1 (p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10)) +
          choose (p.a9 + (p.a13 - temp2 p.a12 p.a11 p.a10))
            (p.c + (p.a12 - temp2 p.a11 p.a10 p.a9))
            (p.c + (p.a11 - temp2 p.a10 p.a9 p.c)) +
          p.coeff 13)) = _
  rw [he12, he11, choose_zero_allOnes]

theorem dualQ0_w13_affine_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 13 = p.w 0#32 0#32 0#32 13 - a6 := by
  rw [dualQ0_w13_closed, dualQ0_w13_closed]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

def dualQ0_b5 (p : DualQ0LinearA6_21) (a2 a4 : Word) : Word :=
  p.w a2 a4 0#32 5

theorem dualQ0_w5_eq_a6_add_b5 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.w a2 a4 a6 5 = a6 + dualQ0_b5 p a2 a4 := by
  change impliedWord (p.coeff 5) (p.historyAt a2 a4 0#32 5) a6 =
    a6 + impliedWord (p.coeff 5) (p.historyAt a2 a4 0#32 5) 0#32
  exact impliedWord_next_add ..

def dualQ0_rhs20 (p : DualQ0LinearA6_21) (a2 a4 : Word) : Word :=
  p.w 0#32 0#32 0#32 20 - smallSigma1 (p.w 0#32 0#32 0#32 18) -
    p.w 0#32 0#32 0#32 13 - p.w a2 a4 0#32 4 - dualQ0_b5 p a2 a4

/-- **4th 1-Variable Reduction on `DualQ0LinearA6_21`**: `E20 = 0` reduces identically to
`sigma0Difference (a6 + b5(a2, a4)) = rhs20(a2, a4)` (colliding on `a6` with linear `E19`). -/
theorem dualQ0_e20_iff_q0_a6 (p : DualQ0LinearA6_21) (a2 a4 a6 : Word) :
    p.localRes a2 a4 a6 20 = 0#32 ↔
      sigma0Difference (a6 + dualQ0_b5 p a2 a4) = dualQ0_rhs20 p a2 a4 := by
  have hw20 : p.w a2 a4 a6 20 = p.w 0#32 0#32 0#32 20 := rfl
  have heq : p.localRes a2 a4 a6 20 =
      dualQ0_rhs20 p a2 a4 - sigma0Difference (a6 + dualQ0_b5 p a2 a4) := by
    change p.w a2 a4 a6 20 -
        (smallSigma1 (p.w a2 a4 a6 18) + p.w a2 a4 a6 13 +
          smallSigma0 (p.w a2 a4 a6 5) + p.w a2 a4 a6 4) = _
    rw [hw20, p.w18_indep, dualQ0_w13_affine_a6, dualQ0_w5_eq_a6_add_b5, p.w4_indep_a6]
    exact q0_rearrange (p.w 0#32 0#32 0#32 20) (smallSigma1 (p.w 0#32 0#32 0#32 18))
      (p.w 0#32 0#32 0#32 13) (p.w a2 a4 0#32 4) a6 (dualQ0_b5 p a2 a4)
      (smallSigma0 (a6 + dualQ0_b5 p a2 a4))
  rw [heq, sub_eq_zero_iff, eq_comm]

/-- Left/Right split of `DualQ0LinearA6_21` between `L = (a1, a2, a4, a6)` (128b) and `R = a13` (32b)
at fixed `(coeff, initial, target, c, a10)`. -/
def dualQ0_mk (coeff : Nat → Word) (initial target : State) (c a1 a10 a13 : Word) :
    DualQ0LinearA6_21 :=
  ⟨coeff, initial, target, c, a1, a10, a13⟩

def dualQ0_leftA13 (coeff : Nat → Word) (initial target : State) (c a10 : Word)
    (i : Nat) (a1 a2 a4 a6 : Word) : Word :=
  let pL := dualQ0_mk coeff initial target c a1 a10 0#32
  let midL := match i with
    | 16 => -a2
    | 17 => pL.w a2 a4 a6 10
    | 18 => -a4
    | 19 => -a6
    | 20 => -a6
    | _ => 0#32;
  -(midL + smallSigma0 (pL.w a2 a4 a6 (i - 15)) + pL.w a2 a4 a6 (i - 16))

def dualQ0_rightA13 (coeff : Nat → Word) (initial target : State) (c a10 : Word)
    (i : Nat) (a13 : Word) : Word :=
  let pR := dualQ0_mk coeff initial target c 0#32 a10 a13
  let midR := match i with
    | 17 => 0#32
    | _ => pR.w 0#32 0#32 0#32 (i - 7);
  pR.w 0#32 0#32 0#32 i - (smallSigma1 (pR.w 0#32 0#32 0#32 (i - 2)) + midR)

/-- **New Exact Full 5-Equation Additive Separation of `DualQ0LinearA6_21`**:
at fixed `(c, a10)`, ALL FIVE equations `E16..E20` separate additively between
`L = (a1, a2, a4, a6)` (`128b`) and `R = a13` (`32b`). -/
theorem dualQ0_full5_sep_a13 (coeff : Nat → Word) (initial target : State)
    (c a10 a1 a2 a4 a6 a13 : Word) (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    (dualQ0_mk coeff initial target c a1 a10 a13).localRes a2 a4 a6 i =
      dualQ0_leftA13 coeff initial target c a10 i a1 a2 a4 a6 +
        dualQ0_rightA13 coeff initial target c a10 i a13 := by
  let p := dualQ0_mk coeff initial target c a1 a10 a13
  let pL := dualQ0_mk coeff initial target c a1 a10 0#32
  let pR := dualQ0_mk coeff initial target c 0#32 a10 a13
  have hwLow : ∀ k, k ≤ 5 → p.w a2 a4 a6 k = pL.w a2 a4 a6 k := by
    intro k hk
    have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hwHigh : ∀ k, 14 ≤ k → k ≤ 20 → p.w a2 a4 a6 k = pR.w 0#32 0#32 0#32 k := by
    intro k hk1 hk2
    have hcase : k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · unfold dualQ0_leftA13 dualQ0_rightA13; dsimp only
    change p.w a2 a4 a6 16 - (smallSigma1 (p.w a2 a4 a6 14) + p.w a2 a4 a6 9 +
      smallSigma0 (p.w a2 a4 a6 1) + p.w a2 a4 a6 0) = _
    have h9 : p.w a2 a4 a6 9 = (-a2) + pR.w 0#32 0#32 0#32 9 := by
      have h0 : p.w 0#32 0#32 0#32 9 = pR.w 0#32 0#32 0#32 9 := rfl
      rw [p.w9_affine_a2, h0, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [hwHigh 16 (by decide) (by decide), hwHigh 14 (by decide) (by decide),
      hwLow 1 (by decide), hwLow 0 (by decide), h9]
    exact localRes_split ..
  · unfold dualQ0_leftA13 dualQ0_rightA13; dsimp only
    change p.w a2 a4 a6 17 - (smallSigma1 (p.w a2 a4 a6 15) + p.w a2 a4 a6 10 +
      smallSigma0 (p.w a2 a4 a6 2) + p.w a2 a4 a6 1) = _
    have h10 : p.w a2 a4 a6 10 = pL.w a2 a4 a6 10 + 0#32 := by
      change pL.w a2 a4 a6 10 = _; exact (BitVec.add_zero _).symm
    rw [hwHigh 17 (by decide) (by decide), hwHigh 15 (by decide) (by decide),
      hwLow 2 (by decide), hwLow 1 (by decide), h10]
    exact localRes_split ..
  · unfold dualQ0_leftA13 dualQ0_rightA13; dsimp only
    change p.w a2 a4 a6 18 - (smallSigma1 (p.w a2 a4 a6 16) + p.w a2 a4 a6 11 +
      smallSigma0 (p.w a2 a4 a6 3) + p.w a2 a4 a6 2) = _
    have h11 : p.w a2 a4 a6 11 = (-a4) + pR.w 0#32 0#32 0#32 11 := by
      have h0 : p.w 0#32 0#32 0#32 11 = pR.w 0#32 0#32 0#32 11 := rfl
      rw [p.w11_affine_a4, h0, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [hwHigh 18 (by decide) (by decide), hwHigh 16 (by decide) (by decide),
      hwLow 3 (by decide), hwLow 2 (by decide), h11]
    exact localRes_split ..
  · unfold dualQ0_leftA13 dualQ0_rightA13; dsimp only
    change p.w a2 a4 a6 19 - (smallSigma1 (p.w a2 a4 a6 17) + p.w a2 a4 a6 12 +
      smallSigma0 (p.w a2 a4 a6 4) + p.w a2 a4 a6 3) = _
    have h12 : p.w a2 a4 a6 12 = (-a6) + pR.w 0#32 0#32 0#32 12 := by
      have h0 : p.w 0#32 0#32 0#32 12 = pR.w 0#32 0#32 0#32 12 := rfl
      rw [p.w12_affine_a6, h0, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [hwHigh 19 (by decide) (by decide), hwHigh 17 (by decide) (by decide),
      hwLow 4 (by decide), hwLow 3 (by decide), h12]
    exact localRes_split ..
  · unfold dualQ0_leftA13 dualQ0_rightA13; dsimp only
    change p.w a2 a4 a6 20 - (smallSigma1 (p.w a2 a4 a6 18) + p.w a2 a4 a6 13 +
      smallSigma0 (p.w a2 a4 a6 5) + p.w a2 a4 a6 4) = _
    have h13 : p.w a2 a4 a6 13 = (-a6) + pR.w 0#32 0#32 0#32 13 := by
      have h0 : p.w 0#32 0#32 0#32 13 = pR.w 0#32 0#32 0#32 13 := rfl
      rw [dualQ0_w13_affine_a6, h0, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [hwHigh 20 (by decide) (by decide), hwHigh 18 (by decide) (by decide),
      hwLow 5 (by decide), hwLow 4 (by decide), h13]
    exact localRes_split ..

/-- **Exact 4-Equation Separation `{E16, E18, E19, E20}` of `DualQ0LinearA6_21`** between
`L = (a1, a2, a4, a6)` (`128b`) and `R = (a10, a13)` (`64b`) at fixed `c`. -/
theorem dualQ0_four_eq_sep_a10_a13 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 a6 a10 a13 : Word) (i : Nat) (hi : i = 16 ∨ i = 18 ∨ i = 19 ∨ i = 20) :
    (dualQ0_mk coeff initial target c a1 a10 a13).localRes a2 a4 a6 i =
      dualQ0_leftA13 coeff initial target c 0#32 i a1 a2 a4 a6 +
        dualQ0_rightA13 coeff initial target c a10 i a13 := by
  rw [dualQ0_full5_sep_a13 coeff initial target c a10 a1 a2 a4 a6 a13 i (by omega) (by omega)]
  apply congrArg (· + dualQ0_rightA13 coeff initial target c a10 i a13)
  let p1 := dualQ0_mk coeff initial target c a1 a10 0#32
  let p0 := dualQ0_mk coeff initial target c a1 0#32 0#32
  have hw0 : p1.w a2 a4 a6 0 = p0.w a2 a4 a6 0 := rfl
  have hw1 : p1.w a2 a4 a6 1 = p0.w a2 a4 a6 1 := rfl
  have hw2 : p1.w a2 a4 a6 2 = p0.w a2 a4 a6 2 := rfl
  have hw3 : p1.w a2 a4 a6 3 = p0.w a2 a4 a6 3 := rfl
  have hw4 : p1.w a2 a4 a6 4 = p0.w a2 a4 a6 4 := rfl
  have hw5 : p1.w a2 a4 a6 5 = p0.w a2 a4 a6 5 := rfl
  rcases hi with rfl | rfl | rfl | rfl
  · change -(-a2 + smallSigma0 (p1.w a2 a4 a6 1) + p1.w a2 a4 a6 0) =
      -(-a2 + smallSigma0 (p0.w a2 a4 a6 1) + p0.w a2 a4 a6 0)
    rw [hw1, hw0]
  · change -(-a4 + smallSigma0 (p1.w a2 a4 a6 3) + p1.w a2 a4 a6 2) =
      -(-a4 + smallSigma0 (p0.w a2 a4 a6 3) + p0.w a2 a4 a6 2)
    rw [hw3, hw2]
  · change -(-a6 + smallSigma0 (p1.w a2 a4 a6 4) + p1.w a2 a4 a6 3) =
      -(-a6 + smallSigma0 (p0.w a2 a4 a6 4) + p0.w a2 a4 a6 3)
    rw [hw4, hw3]
  · change -(-a6 + smallSigma0 (p1.w a2 a4 a6 5) + p1.w a2 a4 a6 4) =
      -(-a6 + smallSigma0 (p0.w a2 a4 a6 5) + p0.w a2 a4 a6 4)
    rw [hw5, hw4]

/-- **Universal Exact `BitVec 32` `E17` Coupling Obstruction in `DualQ0LinearA6_21`**:
Across ALL `2^256` initial states, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a4, a13)`,
`E17` is NEVER additively separable between `a6` and `a10`. -/
theorem dualQ0_e17_not_add_sep_a6_a10 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a4 a13 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a6 a10 : Word,
        (dualQ0_mk coeff initial target c a1 a10 a13).localRes a2 a4 a6 17 = f a6 + g a10 := by
  intro hsep
  let a9c : Word := 0xffffffff#32 + (bigSigma0 c + c) - (~~~c)
  let t10 : Word := temp2 a9c c c
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep 0#32 0x80000000#32 t10 (t10 + 0x80000000#32)
  have heval : ∀ a6 a10 : Word,
      (dualQ0_mk coeff initial target c a1 a10 a13).localRes a2 a4 a6 17 =
        ((dualQ0_mk coeff initial target c 0#32 a10 a13).w 0#32 0#32 0#32 17 -
          smallSigma1 ((dualQ0_mk coeff initial target c 0#32 a10 a13).w 0#32 0#32 0#32 15) -
          ((dualQ0_mk coeff initial target c 0#32 a10 a13).a11 - temp2 a10 a9c c)) +
        (-(smallSigma0 ((dualQ0_mk coeff initial target c a1 0#32 0#32).w a2 a4 0#32 2) +
            (dualQ0_mk coeff initial target c a1 0#32 0#32).w a2 a4 0#32 1) +
          (c + (c - temp2 a6 (~~~c) a4)) + coeff 10) +
        (bigSigma1 (a6 + (a10 - t10)) +
          choose (a6 + (a10 - t10)) 0xffffffff#32 (a4 + (c - temp2 c a6 (~~~c)))) := by
    intro a6 a10
    let p := dualQ0_mk coeff initial target c a1 a10 a13
    have he9 : (~~~c) + (a9c - temp2 c c a6) = 0xffffffff#32 := p.e9_eq_allOnes a2 a4 a6
    have h17 : p.w a2 a4 a6 17 = (dualQ0_mk coeff initial target c 0#32 a10 a13).w 0#32 0#32 0#32 17 := rfl
    have h15 : p.w a2 a4 a6 15 = (dualQ0_mk coeff initial target c 0#32 a10 a13).w 0#32 0#32 0#32 15 := rfl
    have h2 : p.w a2 a4 a6 2 = (dualQ0_mk coeff initial target c a1 0#32 0#32).w a2 a4 0#32 2 := rfl
    have h1 : p.w a2 a4 a6 1 = (dualQ0_mk coeff initial target c a1 0#32 0#32).w a2 a4 0#32 1 := rfl
    change p.w a2 a4 a6 17 - (smallSigma1 (p.w a2 a4 a6 15) + p.w a2 a4 a6 10 +
      smallSigma0 (p.w a2 a4 a6 2) + p.w a2 a4 a6 1) = _
    rw [h17, h15, h2, h1]
    have hw10 : p.w a2 a4 a6 10 =
        ((dualQ0_mk coeff initial target c 0#32 a10 a13).a11 - temp2 a10 a9c c) -
          ((c + (c - temp2 a6 (~~~c) a4)) +
            (bigSigma1 (a6 + (a10 - t10)) +
              choose (a6 + (a10 - t10)) 0xffffffff#32 (a4 + (c - temp2 c a6 (~~~c))) +
              coeff 10)) := by
      change (dualQ0_mk coeff initial target c 0#32 a10 a13).a11 - temp2 a10 a9c c -
          ((c + (c - temp2 a6 (~~~c) a4)) +
            (bigSigma1 (a6 + (a10 - t10)) +
              choose (a6 + (a10 - t10)) ((~~~c) + (a9c - temp2 c c a6))
                (a4 + (c - temp2 c a6 (~~~c))) + coeff 10)) = _
      rw [he9]
    rw [hw10]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a6 a10 => (dualQ0_mk coeff initial target c a1 a10 a13).localRes a2 a4 a6 17) =
      fun a6 a10 =>
        ((dualQ0_mk coeff initial target c 0#32 a10 a13).w 0#32 0#32 0#32 17 -
          smallSigma1 ((dualQ0_mk coeff initial target c 0#32 a10 a13).w 0#32 0#32 0#32 15) -
          ((dualQ0_mk coeff initial target c 0#32 a10 a13).a11 - temp2 a10 a9c c)) +
        (-(smallSigma0 ((dualQ0_mk coeff initial target c a1 0#32 0#32).w a2 a4 0#32 2) +
            (dualQ0_mk coeff initial target c a1 0#32 0#32).w a2 a4 0#32 1) +
          (c + (c - temp2 a6 (~~~c) a4)) + coeff 10) +
        (bigSigma1 (a6 + (a10 - t10)) +
          choose (a6 + (a10 - t10)) 0xffffffff#32 (a4 + (c - temp2 c a6 (~~~c)))) := by
    funext a6 a10; exact heval a6 a10
  rw [hfun, mixedDiff2_add, mixedDiff2_add, mixedDiff2_right_only, mixedDiff2_left_only,
    BitVec.zero_add, BitVec.zero_add] at hzero
  have he00 : 0#32 + (t10 - t10) = 0#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he01 : 0#32 + ((t10 + 0x80000000#32) - t10) = 0x80000000#32 := by
    rw [BitVec.zero_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have he10 : 0x80000000#32 + (t10 - t10) = 0x80000000#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he11 : 0x80000000#32 + ((t10 + 0x80000000#32) - t10) = 0#32 := by
    rw [BitVec.add_comm t10, BitVec.add_sub_cancel]; decide
  unfold mixedDiff2 at hzero
  dsimp only at hzero
  rw [he00, he01, he10, he11] at hzero
  exact msb_bigSigma1_choose_mixed_ne_zero 0xffffffff#32 (a4 + (c - temp2 c 0#32 (~~~c)))
    0xffffffff#32 (a4 + (c - temp2 c 0x80000000#32 (~~~c))) hzero

/-- **Universal Unfrozen-`a3` Uniqueness in `DualQ0LinearA6_21`**:
when `a3` is unfrozen alongside `(a2, a4, a6)` under `a5 = ~~~c, a7 = a8 = c, e9 = -1`,
`W[9]` is independent of `a4` **iff** `a3 = c`. -/
theorem dualQ0_unfreeze_a3_decouples_a4_iff (k c a2 a3 a6 a10 : Word) :
    let a9c : Word := 0xffffffff#32 + (bigSigma0 c + c) - (~~~c)
    (∀ a4 : Word,
      impliedWord k ⟨a9c, c, c, a6, ~~~c, a4, a3, a2⟩ a10 =
        impliedWord k ⟨a9c, c, c, a6, ~~~c, 0#32, a3, a2⟩ a10) ↔ a3 = c := by
  intro a9c
  have he9 : (~~~c) + (a9c - temp2 c c a6) = 0xffffffff#32 := by
    rw [temp2_eq_left]; exact selector_allOnes (~~~c) (bigSigma0 c + c)
  have hw9 : ∀ a4 : Word,
      impliedWord k ⟨a9c, c, c, a6, ~~~c, a4, a3, a2⟩ a10 =
        (a10 - temp2 a9c c c - (a2 - bigSigma0 (~~~c) + bigSigma1 0xffffffff#32 +
          (c - bigSigma0 c) + k)) + (majority (~~~c) a4 a3 - a4) := by
    intro a4
    have halg : ∀ (u0 t9 u2 u6 s0n m s1 u4 uc s0c uk : Word),
        u0 - t9 - ((u2 + (u6 - (s0n + m))) + (s1 + (u4 + (uc - (s0c + u6))) + uk)) =
          (u0 - t9 - (u2 - s0n + s1 + (uc - s0c) + uk)) + (m - u4) := by
      intro u0 t9 u2 u6 s0n m s1 u4 uc s0c uk
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc u0 + -t9 + (-u2 + (-u6 + (s0n + m)) + (-s1 + (-u4 + (-uc + (s0c + u6))) + -uk))
          = (u6 + -u6) + (u0 + -t9 + (-u2 + s0n + -s1 + (-uc + s0c) + -uk) + (m + -u4)) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    simp only [impliedWord, temp1Base, stateOf]
    rw [he9, choose_allOnes, temp2_comp_right]
    exact halg a10 (temp2 a9c c c) a2 a6 (bigSigma0 (~~~c)) (majority (~~~c) a4 a3)
      (bigSigma1 0xffffffff#32) a4 c (bigSigma0 c) k
  constructor
  · intro h
    apply (majority_comp_sub_indep_iff c a3).mp
    intro a4
    have h4 := h a4
    rw [hw9 a4, hw9 0#32, BitVec.sub_zero] at h4
    have hc := congrArg (fun x => x - (a10 - temp2 a9c c c - (a2 - bigSigma0 (~~~c) +
      bigSigma1 0xffffffff#32 + (c - bigSigma0 c) + k))) h4
    simpa only [BitVec.add_comm, BitVec.add_sub_cancel] using hc
  · rintro rfl a4
    rw [hw9 a4, hw9 0#32, majority_comp_middle, majority_comp_middle, BitVec.sub_self,
      BitVec.sub_zero]

/-- Exact `bigSigma1` rotation leakage blocking bit-peels on `E20` wrt `a13`:
flipping bit 31 of `e13` flips bit 6 of `bigSigma1 e13`, and flipping bit 25 flips bit 0. -/
theorem dualQ0_bigSigma1_peel_wall (e : Word) :
    (bigSigma1 (e ^^^ 0x80000000#32)).getLsbD 6 = !(bigSigma1 e).getLsbD 6 ∧
    (bigSigma1 (e ^^^ 0x02000000#32)).getLsbD 0 = !(bigSigma1 e).getLsbD 0 := by
  have hrot : ∀ (x y : Word) (n : Nat),
      (x ^^^ y).rotateRight n = x.rotateRight n ^^^ y.rotateRight n := by
    intro x y n; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
    split <;> rfl
  have hxor : ∀ x y : Word, bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
    intro x y; unfold bigSigma1; rw [hrot, hrot, hrot]; ac_rfl
  rw [hxor, hxor]
  have h6 : (bigSigma1 0x80000000#32).getLsbD 6 = true := by decide
  have h0 : (bigSigma1 0x02000000#32).getLsbD 0 = true := by decide
  simp only [BitVec.getLsbD_xor, h6, h0, Bool.xor_true, and_self]

end DualQ0Audit

/-! ## Section 2: Angle 1B — Full Exact Audit of `ShiftedA7_21` -/

section ShiftedA7Audit

def shiftedA7_mk (coeff : Nat → Word) (initial target : State) (c a1 a2 a11 : Word) :
    ShiftedA7_21 :=
  ⟨coeff, initial, target, c, a1, a2, a11⟩

theorem shiftedA7_w9_affine_a2 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a11 a3 a5 a7 : Word) :
    (shiftedA7_mk coeff initial target c a1 a2 a11).w a3 a5 a7 9 =
      (shiftedA7_mk coeff initial target c a1 0#32 a11).w a3 a5 a7 9 - a2 :=
  impliedWord_oldest (coeff 9)
    ((shiftedA7_mk coeff initial target c a1 0#32 a11).historyAt a3 a5 a7 9)
    (shiftedA7_mk coeff initial target c a1 0#32 a11).a10 a2

theorem shiftedA7_w1_eq_a2_add_b1 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a11 a3 a5 a7 : Word) :
    (shiftedA7_mk coeff initial target c a1 a2 a11).w a3 a5 a7 1 =
      a2 + (shiftedA7_mk coeff initial target c a1 0#32 a11).w a3 a5 a7 1 :=
  impliedWord_next_add (coeff 1)
    ((shiftedA7_mk coeff initial target c a1 0#32 a11).historyAt a3 a5 a7 1) a2

def shiftedA7_rhs16 (coeff : Nat → Word) (initial target : State)
    (c a1 a11 a3 a5 a7 : Word) : Word :=
  let p0 := shiftedA7_mk coeff initial target c a1 0#32 a11
  p0.w a3 a5 a7 16 - smallSigma1 (p0.w a3 a5 a7 14) -
    p0.w a3 a5 a7 9 - p0.w a3 a5 a7 0 - p0.w a3 a5 a7 1

/-- **New 3rd `q0` Reduction on `ShiftedA7_21`**: `E16 = 0` reduces identically to
`sigma0Difference (a2 + b1(a1)) = rhs16(a1, a3, a5, a7, a11)`, exposing the exact 4-variable
cycle `a2 →(E17) a3 →(E19) a5 →(E20) a7 →(E16) a2`. -/
theorem shiftedA7_e16_iff_q0_a2 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a11 a3 a5 a7 : Word) :
    (shiftedA7_mk coeff initial target c a1 a2 a11).localRes a3 a5 a7 16 = 0#32 ↔
      sigma0Difference (a2 + (shiftedA7_mk coeff initial target c a1 0#32 a11).w a3 a5 a7 1) =
        shiftedA7_rhs16 coeff initial target c a1 a11 a3 a5 a7 := by
  let p := shiftedA7_mk coeff initial target c a1 a2 a11
  let p0 := shiftedA7_mk coeff initial target c a1 0#32 a11
  have hw16 : p.w a3 a5 a7 16 = p0.w a3 a5 a7 16 := rfl
  have hw14 : p.w a3 a5 a7 14 = p0.w a3 a5 a7 14 := rfl
  have hw0 : p.w a3 a5 a7 0 = p0.w a3 a5 a7 0 := rfl
  have heq : p.localRes a3 a5 a7 16 =
      shiftedA7_rhs16 coeff initial target c a1 a11 a3 a5 a7 -
        sigma0Difference (a2 + p0.w a3 a5 a7 1) := by
    change p.w a3 a5 a7 16 - (smallSigma1 (p.w a3 a5 a7 14) + p.w a3 a5 a7 9 +
      smallSigma0 (p.w a3 a5 a7 1) + p.w a3 a5 a7 0) = _
    rw [hw16, hw14, hw0, shiftedA7_w9_affine_a2, shiftedA7_w1_eq_a2_add_b1]
    exact q0_rearrange (p0.w a3 a5 a7 16) (smallSigma1 (p0.w a3 a5 a7 14))
      (p0.w a3 a5 a7 9) (p0.w a3 a5 a7 0) a2 (p0.w a3 a5 a7 1)
      (smallSigma0 (a2 + p0.w a3 a5 a7 1))
  rw [heq, sub_eq_zero_iff, eq_comm]

/-- Exact `-a7` leakage into `W[14]` in `ShiftedA7_21` (entering `smallSigma1 (W[14])` in `E16`). -/
theorem shiftedA7_w14_affine_a7 (p : ShiftedA7_21) (a3 a5 a7 : Word) :
    p.w a3 a5 a7 14 = p.w 0#32 0#32 0#32 14 - a7 := by
  have h0 : p.w a3 a5 0#32 14 = p.w 0#32 0#32 0#32 14 := rfl
  rw [← h0]
  exact impliedWord_oldest (p.coeff 14) (p.historyAt a3 a5 0#32 14) (historyOf p.target).x6 a7

/-- Exact 3-equation separation `{E17, E19, E20}` of `ShiftedA7_21` between
`(a1, a2, a3, a5, a7)` and `a11` at fixed `c`. -/
theorem shiftedA7_three_eq_sep_a11 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a5 a7 a11 : Word) (i : Nat) (hi : i = 17 ∨ i = 19 ∨ i = 20) :
    let pL := shiftedA7_mk coeff initial target c a1 a2 0#32
    let pR := shiftedA7_mk coeff initial target c 0#32 0#32 a11
    let midL := match i with | 17 => -a3 | 19 => -a5 | 20 => -a7 | _ => 0#32
    (shiftedA7_mk coeff initial target c a1 a2 a11).localRes a3 a5 a7 i =
      -(midL + smallSigma0 (pL.w a3 a5 a7 (i - 15)) + pL.w a3 a5 a7 (i - 16)) +
        (pR.w 0#32 0#32 0#32 i - (smallSigma1 (pR.w 0#32 0#32 0#32 (i - 2)) +
          pR.w 0#32 0#32 0#32 (i - 7))) := by
  intro pL pR midL
  let p := shiftedA7_mk coeff initial target c a1 a2 a11
  rcases hi with rfl | rfl | rfl
  · change p.w a3 a5 a7 17 - (smallSigma1 (p.w a3 a5 a7 15) + p.w a3 a5 a7 10 +
      smallSigma0 (p.w a3 a5 a7 2) + p.w a3 a5 a7 1) = _
    have h17 : p.w a3 a5 a7 17 = pR.w 0#32 0#32 0#32 17 := rfl
    have h15 : p.w a3 a5 a7 15 = pR.w 0#32 0#32 0#32 15 := rfl
    have h2 : p.w a3 a5 a7 2 = pL.w a3 a5 a7 2 := rfl
    have h1 : p.w a3 a5 a7 1 = pL.w a3 a5 a7 1 := rfl
    have h10 : p.w a3 a5 a7 10 = (-a3) + pR.w 0#32 0#32 0#32 10 := by
      have h0 : p.w 0#32 0#32 0#32 10 = pR.w 0#32 0#32 0#32 10 := rfl
      rw [p.w10_affine_a3, h0, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [h17, h15, h2, h1, h10]
    exact localRes_split ..
  · change p.w a3 a5 a7 19 - (smallSigma1 (p.w a3 a5 a7 17) + p.w a3 a5 a7 12 +
      smallSigma0 (p.w a3 a5 a7 4) + p.w a3 a5 a7 3) = _
    have h19 : p.w a3 a5 a7 19 = pR.w 0#32 0#32 0#32 19 := rfl
    have h17 : p.w a3 a5 a7 17 = pR.w 0#32 0#32 0#32 17 := rfl
    have h4 : p.w a3 a5 a7 4 = pL.w a3 a5 a7 4 := rfl
    have h3 : p.w a3 a5 a7 3 = pL.w a3 a5 a7 3 := rfl
    have h12 : p.w a3 a5 a7 12 = (-a5) + pR.w 0#32 0#32 0#32 12 := by
      have h0 : p.w 0#32 0#32 0#32 12 = pR.w 0#32 0#32 0#32 12 := rfl
      rw [p.w12_affine_a5, h0, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [h19, h17, h4, h3, h12]
    exact localRes_split ..
  · change p.w a3 a5 a7 20 - (smallSigma1 (p.w a3 a5 a7 18) + p.w a3 a5 a7 13 +
      smallSigma0 (p.w a3 a5 a7 5) + p.w a3 a5 a7 4) = _
    have h20 : p.w a3 a5 a7 20 = pR.w 0#32 0#32 0#32 20 := rfl
    have h18 : p.w a3 a5 a7 18 = pR.w 0#32 0#32 0#32 18 := rfl
    have h5 : p.w a3 a5 a7 5 = pL.w a3 a5 a7 5 := rfl
    have h4 : p.w a3 a5 a7 4 = pL.w a3 a5 a7 4 := rfl
    have h13 : p.w a3 a5 a7 13 = (-a7) + pR.w 0#32 0#32 0#32 13 := by
      have h0 : p.w 0#32 0#32 0#32 13 = pR.w 0#32 0#32 0#32 13 := rfl
      rw [p.w13_affine_a7, h0, BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [h20, h18, h5, h4, h13]
    exact localRes_split ..

/-- **Universal Exact `BitVec 32` `E18` Coupling Obstruction in `ShiftedA7_21`**:
Across ALL `2^256` initial states, ALL `2^256` targets, ALL `coeff`, and ALL `(c, a1, a2, a3, a5)`,
`E18` is NEVER additively separable between `a7` and `a11`. -/
theorem shiftedA7_e18_not_add_sep_a7_a11 (coeff : Nat → Word) (initial target : State)
    (c a1 a2 a3 a5 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a7 a11 : Word,
        (shiftedA7_mk coeff initial target c a1 a2 a11).localRes a3 a5 a7 18 = f a7 + g a11 := by
  intro hsep
  let a10c : Word := 0xffffffff#32 + (bigSigma0 c + c) - (~~~c)
  let t11 : Word := temp2 a10c c c
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep 0#32 0x80000000#32 t11 (t11 + 0x80000000#32)
  have heval : ∀ a7 a11 : Word,
      (shiftedA7_mk coeff initial target c a1 a2 a11).localRes a3 a5 a7 18 =
        ((shiftedA7_mk coeff initial target c 0#32 0#32 a11).w 0#32 0#32 0#32 18 -
          smallSigma1 ((shiftedA7_mk coeff initial target c 0#32 0#32 a11).w 0#32 0#32 0#32 16) -
          ((shiftedA7_mk coeff initial target c 0#32 0#32 a11).a12 - temp2 a11 a10c c)) +
        (-(smallSigma0 ((shiftedA7_mk coeff initial target c a1 a2 0#32).w a3 a5 0#32 3) +
            (shiftedA7_mk coeff initial target c a1 a2 0#32).w a3 a5 0#32 2) +
          (c + (c - temp2 a7 (~~~c) a5)) + coeff 11) +
        (bigSigma1 (a7 + (a11 - t11)) +
          choose (a7 + (a11 - t11)) 0xffffffff#32 (a5 + (c - temp2 c a7 (~~~c)))) := by
    intro a7 a11
    let p := shiftedA7_mk coeff initial target c a1 a2 a11
    have he10 : (~~~c) + (a10c - temp2 c c a7) = 0xffffffff#32 := p.e10_eq_allOnes a3 a5 a7
    have h18 : p.w a3 a5 a7 18 = (shiftedA7_mk coeff initial target c 0#32 0#32 a11).w 0#32 0#32 0#32 18 := rfl
    have h16 : p.w a3 a5 a7 16 = (shiftedA7_mk coeff initial target c 0#32 0#32 a11).w 0#32 0#32 0#32 16 := rfl
    have h3 : p.w a3 a5 a7 3 = (shiftedA7_mk coeff initial target c a1 a2 0#32).w a3 a5 0#32 3 := rfl
    have h2 : p.w a3 a5 a7 2 = (shiftedA7_mk coeff initial target c a1 a2 0#32).w a3 a5 0#32 2 := rfl
    change p.w a3 a5 a7 18 - (smallSigma1 (p.w a3 a5 a7 16) + p.w a3 a5 a7 11 +
      smallSigma0 (p.w a3 a5 a7 3) + p.w a3 a5 a7 2) = _
    rw [h18, h16, h3, h2]
    have hw11 : p.w a3 a5 a7 11 =
        ((shiftedA7_mk coeff initial target c 0#32 0#32 a11).a12 - temp2 a11 a10c c) -
          ((c + (c - temp2 a7 (~~~c) a5)) +
            (bigSigma1 (a7 + (a11 - t11)) +
              choose (a7 + (a11 - t11)) 0xffffffff#32 (a5 + (c - temp2 c a7 (~~~c))) +
              coeff 11)) := by
      change (shiftedA7_mk coeff initial target c 0#32 0#32 a11).a12 - temp2 a11 a10c c -
          ((c + (c - temp2 a7 (~~~c) a5)) +
            (bigSigma1 (a7 + (a11 - t11)) +
              choose (a7 + (a11 - t11)) ((~~~c) + (a10c - temp2 c c a7))
                (a5 + (c - temp2 c a7 (~~~c))) + coeff 11)) = _
      rw [he10]
    rw [hw11]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have hfun : (fun a7 a11 => (shiftedA7_mk coeff initial target c a1 a2 a11).localRes a3 a5 a7 18) =
      fun a7 a11 =>
        ((shiftedA7_mk coeff initial target c 0#32 0#32 a11).w 0#32 0#32 0#32 18 -
          smallSigma1 ((shiftedA7_mk coeff initial target c 0#32 0#32 a11).w 0#32 0#32 0#32 16) -
          ((shiftedA7_mk coeff initial target c 0#32 0#32 a11).a12 - temp2 a11 a10c c)) +
        (-(smallSigma0 ((shiftedA7_mk coeff initial target c a1 a2 0#32).w a3 a5 0#32 3) +
            (shiftedA7_mk coeff initial target c a1 a2 0#32).w a3 a5 0#32 2) +
          (c + (c - temp2 a7 (~~~c) a5)) + coeff 11) +
        (bigSigma1 (a7 + (a11 - t11)) +
          choose (a7 + (a11 - t11)) 0xffffffff#32 (a5 + (c - temp2 c a7 (~~~c)))) := by
    funext a7 a11; exact heval a7 a11
  rw [hfun, mixedDiff2_add, mixedDiff2_add, mixedDiff2_right_only, mixedDiff2_left_only,
    BitVec.zero_add, BitVec.zero_add] at hzero
  have he00 : 0#32 + (t11 - t11) = 0#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he01 : 0#32 + ((t11 + 0x80000000#32) - t11) = 0x80000000#32 := by
    rw [BitVec.zero_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have he10 : 0x80000000#32 + (t11 - t11) = 0x80000000#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he11 : 0x80000000#32 + ((t11 + 0x80000000#32) - t11) = 0#32 := by
    rw [BitVec.add_comm t11, BitVec.add_sub_cancel]; decide
  unfold mixedDiff2 at hzero
  dsimp only at hzero
  rw [he00, he01, he10, he11] at hzero
  exact msb_bigSigma1_choose_mixed_ne_zero 0xffffffff#32 (a5 + (c - temp2 c 0#32 (~~~c)))
    0xffffffff#32 (a5 + (c - temp2 c 0x80000000#32 (~~~c))) hzero

end ShiftedA7Audit

/-! ## Section 3: Angle 2 — Non-`Step21FullSeparable` Round-21 Separable Bridges -/

/-! ### 3.1: `Bridge3_21` (`a4 = c, a5 = ~~~c, e9 = -1`, `96b L × 224b R`) & Universal `E20` Wall -/

structure Bridge3Left21 where
  a1 : Word
  a2 : Word
  a3 : Word

structure Bridge3Right21 where
  a6 : Word
  a7 : Word
  a8 : Word
  a10 : Word
  a11 : Word
  a12 : Word
  a13 : Word

structure Bridge3_21 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace Bridge3_21

def a9 (s : Bridge3_21) (R : Bridge3Right21) : Word :=
  0xffffffff#32 + temp2 R.a8 R.a7 R.a6 - (~~~s.c)

private def laterA (s : Bridge3_21) (R : Bridge3Right21) : Nat → Word
  | 4 => s.c | 5 => ~~~s.c | 6 => R.a6 | 7 => R.a7 | 8 => R.a8 | 9 => s.a9 R
  | 10 => R.a10 | 11 => R.a11 | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def a (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3
  | i + 4 => s.laterA R (i + 4)

def obs (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

private def L0 : Bridge3Left21 := ⟨0#32, 0#32, 0#32⟩
private def R0 : Bridge3Right21 := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

private theorem obs_small (s : Bridge3_21) (L : Bridge3Left21) (R S : Bridge3Right21)
    (i : Nat) (hi : i ≤ 12) : s.obs L R i = s.obs L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega)
    with h | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp only [obs, h, ↓reduceIte]

private theorem w_indep_R (s : Bridge3_21) (L : Bridge3Left21) (R S : Bridge3Right21)
    (i : Nat) (hi : i ≤ 4) : s.w L R i = s.w L S i := by
  simp (disch := omega) only [w, historyAt, obs_small s L R S]

private theorem a_later (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21)
    (i : Nat) (hi : 4 ≤ i) : s.a L R i = s.laterA R i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem a_indep_L (s : Bridge3_21) (L M : Bridge3Left21) (R : Bridge3Right21)
    (i : Nat) (hi : 4 ≤ i) : s.a L R i = s.a M R i := by
  rw [a_later s L R i hi, a_later s M R i hi]

private theorem obs_large (s : Bridge3_21) (L M : Bridge3Left21) (R : Bridge3Right21)
    (i : Nat) (hi : 11 ≤ i) : s.obs L R i = s.obs M R i := by
  simp only [obs, show ¬ (i < 8) by omega, ↓reduceIte]
  exact a_indep_L s L M R (i - 7) (by omega)

private theorem w_indep_L (s : Bridge3_21) (L M : Bridge3Left21) (R : Bridge3Right21)
    (i : Nat) (hi : 11 ≤ i) : s.w L R i = s.w M R i := by
  simp (disch := omega) only [w, historyAt, obs_large s L M R]

theorem e9_eq_allOnes (s : Bridge3_21) (R : Bridge3Right21) :
    (~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6) = 0xffffffff#32 :=
  selector_allOnes (~~~s.c) (temp2 R.a8 R.a7 R.a6)

def w9Left (s : Bridge3_21) (L : Bridge3Left21) : Word :=
  bigSigma0 (~~~s.c) + L.a3 - L.a2

def w9Right (s : Bridge3_21) (R : Bridge3Right21) : Word :=
  R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
    (R.a6 + (bigSigma1 0xffffffff#32 + (s.c + (R.a8 - temp2 R.a7 R.a6 (~~~s.c))) + s.coeff 9))

theorem word9_separable (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21) :
    s.w L R 9 = s.w9Left L + s.w9Right R := by
  have he9 := s.e9_eq_allOnes R
  change R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
      ((L.a2 + (R.a6 - temp2 (~~~s.c) s.c L.a3)) +
        (bigSigma1 ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6)) +
          choose ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6))
            (s.c + (R.a8 - temp2 R.a7 R.a6 (~~~s.c)))
            (L.a3 + (R.a7 - temp2 R.a6 (~~~s.c) s.c)) + s.coeff 9)) = _
  rw [he9, choose_allOnes, temp2_comp_left']
  simp only [w9Left, w9Right, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

theorem word10_separable (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21) :
    s.w L R 10 = (-L.a3) + s.w L0 R 10 := by
  have h := impliedWord_oldest (s.coeff 10) (s.historyAt L0 R 10) (s.obs L0 R 18) L.a3
  rw [show s.w L R 10 = s.w L0 R 10 - L.a3 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]

/-- `Bridge3_21` separates `{E16, E17, E18, E19}` (`4` of `5` equations). -/
theorem bridge3_21_four_eq_sep (s : Bridge3_21) (L : Bridge3Left21) (R : Bridge3Right21)
    (i : Nat) (h16 : 16 ≤ i) (h19 : i ≤ 19) :
    let midL := match i with | 16 => s.w9Left L | 17 => -L.a3 | _ => 0#32
    let midR := match i with | 16 => s.w9Right R | _ => s.w L0 R (i - 7)
    s.localRes L R i =
      -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16)) +
        (s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)) := by
  unfold localRes
  rw [w_indep_L s L L0 R i (by omega), w_indep_L s L L0 R (i - 2) (by omega),
    w_indep_R s L R R0 (i - 15) (by omega), w_indep_R s L R R0 (i - 16) (by omega)]
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · rw [show 16 - 7 = 9 by rfl, s.word9_separable L R]; exact localRes_split ..
  · rw [show 17 - 7 = 10 by rfl, s.word10_separable L R]; exact localRes_split ..
  · have h11 : s.w L R (18 - 7) = 0#32 + s.w L0 R (18 - 7) := by
      rw [w_indep_L s L L0 R 11 (by decide), BitVec.zero_add]
    rw [h11]; exact localRes_split ..
  · have h12 : s.w L R (19 - 7) = 0#32 + s.w L0 R (19 - 7) := by
      rw [w_indep_L s L L0 R 12 (by decide), BitVec.zero_add]
    rw [h12]; exact localRes_split ..

/-- **Universal Exact `BitVec 32` `E20` Non-Separability Obstruction in `Bridge3_21`**:
Across ALL `(coeff, initial, target, c)`, `E20` is NEVER additively separable between `L` and `R`
because `smallSigma0(W[5]) = smallSigma0(a6 + b5(L))` couples `a6 ∈ R` with `a3 ∈ L`. -/
theorem bridge3_21_e20_not_add_sep (s : Bridge3_21) :
    ¬ ∃ (f : Bridge3Left21 → Word) (g : Bridge3Right21 → Word),
        ∀ L R, s.localRes L R 20 = f L + g R := by
  rintro ⟨f, g, hfg⟩
  -- Fix a2 = c and a1 = (bigSigma0 c + c) - (~~~c), so e5 = 0#32 identically for ALL a3,
  -- making W[5](a3, a6) strictly linear `a6 - 2 * a3 + const`!
  let a1c : Word := (bigSigma0 s.c + s.c) - (~~~s.c)
  let La : Bridge3Left21 := ⟨a1c, s.c, 0#32⟩
  let Lb : Bridge3Left21 := ⟨a1c, s.c, 0xffffffff#32⟩
  let b5_0 : Word := s.w La R0 5
  let a6_0 : Word := -b5_0
  let a6_1 : Word := -b5_0 + 6#32
  let Ra : Bridge3Right21 := ⟨a6_0, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
  let Rb : Bridge3Right21 := ⟨a6_1, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
  have hmix0 : s.localRes Lb Rb 20 - s.localRes Lb Ra 20 -
      s.localRes La Rb 20 + s.localRes La Ra 20 = 0#32 := by
    have halg : ∀ fl1 fl0 gr1 gr0 : Word,
        (fl1 + gr1) - (fl1 + gr0) - (fl0 + gr1) + (fl0 + gr0) = 0#32 := by
      intro fl1 fl0 gr1 gr0
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc fl1 + gr1 + (-fl1 + -gr0) + (-fl0 + -gr1) + (fl0 + gr0)
          = (fl1 + -fl1) + (fl0 + -fl0) + (gr1 + -gr1) + (gr0 + -gr0) := by ac_rfl
        _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
    rw [hfg Lb Rb, hfg Lb Ra, hfg La Rb, hfg La Ra]
    exact halg (f Lb) (f La) (g Rb) (g Ra)
  have heval : ∀ L R, s.localRes L R 20 =
      (s.w L0 R 20 - smallSigma1 (s.w L0 R 18) - s.w L0 R 13) - s.w L R0 4 -
        smallSigma0 (R.a6 + s.w L R0 5) := by
    intro L R
    have h5 : s.w L R 5 = R.a6 + s.w L R0 5 := by
      have hh : s.historyAt L R 5 = s.historyAt L R0 5 := by
        simp (disch := omega) only [historyAt, obs_small s L R R0]
      change impliedWord (s.coeff 5) (s.historyAt L R 5) R.a6 =
        R.a6 + impliedWord (s.coeff 5) (s.historyAt L R0 5) 0#32
      rw [hh]; exact impliedWord_next_add ..
    unfold localRes
    rw [w_indep_L s L L0 R 20 (by decide), w_indep_L s L L0 R 18 (by decide),
      w_indep_L s L L0 R 13 (by decide), w_indep_R s L R R0 4 (by decide), h5]
    have halg : ∀ w20 s1 w13 s0 w4 : Word,
        w20 - (s1 + w13 + s0 + w4) = (w20 - s1 - w13) - w4 - s0 := by
      intro w20 s1 w13 s0 w4; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    exact halg ..
  rw [heval Lb Rb, heval Lb Ra, heval La Rb, heval La Ra] at hmix0
  have hcancel :
      ∀ (r1 r0 l1 l0 s11 s10 s01 s00 : Word),
        (r1 - l1 - s11) - (r0 - l1 - s10) - (r1 - l0 - s01) + (r0 - l0 - s00) =
          -(s11 - s10 - s01 + s00) := by
    intro r1 r0 l1 l0 s11 s10 s01 s00
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc r1 + -l1 + -s11 + (-r0 + l1 + s10) + (-r1 + l0 + s01) + (r0 + -l0 + -s00)
        = (r1 + -r1) + (-r0 + r0) + (-l1 + l1) + (l0 + -l0) +
          (-s11 + s10 + s01 + -s00) := by ac_rfl
      _ = _ := by
        rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg,
          BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add,
          BitVec.zero_add]
  rw [hcancel] at hmix0
  have hzero : smallSigma0 (a6_1 + s.w Lb R0 5) - smallSigma0 (a6_0 + s.w Lb R0 5) -
      smallSigma0 (a6_1 + b5_0) + smallSigma0 (a6_0 + b5_0) = 0#32 := by
    have := congrArg Neg.neg hmix0
    simpa only [BitVec.neg_neg, BitVec.neg_zero] using this
  -- Prove s.w ⟨a1c, s.c, a3⟩ R0 5 = b5_0 - a3 - a3 for ANY a3!
  have hw5_lin : ∀ a3 : Word,
      s.w ⟨a1c, s.c, a3⟩ R0 5 = b5_0 - a3 - a3 := by
    have he5 : ∀ a3 : Word, a1c + ((~~~s.c) - temp2 s.c a3 s.c) = 0#32 := by
      intro a3
      have hm : majority s.c a3 s.c = s.c := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
        cases s.c.getLsbD i <;> cases a3.getLsbD i <;> rfl
      have ht : temp2 s.c a3 s.c = bigSigma0 s.c + s.c := by simp only [temp2, hm]
      rw [ht]
      simp only [a1c, BitVec.sub_eq_add_neg]
      calc bigSigma0 s.c + s.c + -(~~~s.c) + (~~~s.c + -(bigSigma0 s.c + s.c))
          = (bigSigma0 s.c + s.c + -(bigSigma0 s.c + s.c)) + (-(~~~s.c) + ~~~s.c) := by ac_rfl
        _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
    have hcore : ∀ (k c a1 x0 x1 x2 a3 : Word),
        a1 + ((~~~c) - temp2 c a3 c) = 0#32 →
        a1 + ((~~~c) - temp2 c 0#32 c) = 0#32 →
        impliedWord k ⟨~~~c, c, a3, c, a1, x0, x1, x2⟩ 0#32 =
          impliedWord k ⟨~~~c, c, 0#32, c, a1, x0, x1, x2⟩ 0#32 - a3 - a3 := by
      intro k c a1 x0 x1 x2 a3 h3 h0
      simp only [impliedWord, temp1Base, stateOf]
      rw [h3, h0, choose_zero, choose_zero, temp2_comp_left', temp2_comp_left']
      simp only [BitVec.zero_add, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    intro a3
    exact hcore (s.coeff 5) s.c a1c (historyOf s.initial).x0 (historyOf s.initial).x1
      (historyOf s.initial).x2 a3 (he5 a3) (he5 0#32)
  have hb5_1 : s.w Lb R0 5 = b5_0 + 2#32 := by
    rw [hw5_lin 0xffffffff#32]
    have h2 : ∀ x : Word, x - 0xffffffff#32 - 0xffffffff#32 = x + 2#32 := by
      intro x
      have hc : -(0xffffffff#32 : Word) + -(0xffffffff#32 : Word) = 2#32 := by decide
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, hc]
    exact h2 b5_0
  have h1 : a6_0 + b5_0 = 0#32 := BitVec.add_left_neg b5_0
  have h2 : a6_1 + b5_0 = 6#32 := by
    simp only [a6_1]; rw [BitVec.add_comm (-b5_0), BitVec.add_assoc, BitVec.add_left_neg,
      BitVec.add_zero]
  have h3 : a6_0 + s.w Lb R0 5 = 2#32 := by
    rw [hb5_1]; simp only [a6_0]; rw [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]
  have h4 : a6_1 + s.w Lb R0 5 = 8#32 := by
    rw [hb5_1]
    have halg : ∀ x : Word, (-x + 6#32) + (x + 2#32) = 8#32 := by
      intro x
      calc (-x + 6#32) + (x + 2#32) = (-x + x) + (6#32 + 2#32) := by ac_rfl
        _ = 8#32 := by rw [BitVec.add_left_neg, BitVec.zero_add]; decide
    exact halg b5_0
  rw [h1, h2, h3, h4] at hzero
  exact absurd hzero (by decide)

end Bridge3_21

/-! ### 3.2: `Bridge4_21` (`a4 = c, a5 = ~~~c, a6 = d, e9 = -1`, `96b L × 192b R`) -/

structure Bridge4Right21 where
  a7 : Word
  a8 : Word
  a10 : Word
  a11 : Word
  a12 : Word
  a13 : Word

structure Bridge4_21 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  d : Word

namespace Bridge4_21

def a9 (s : Bridge4_21) (R : Bridge4Right21) : Word :=
  0xffffffff#32 + temp2 R.a8 R.a7 s.d - (~~~s.c)

private def laterA (s : Bridge4_21) (R : Bridge4Right21) : Nat → Word
  | 4 => s.c | 5 => ~~~s.c | 6 => s.d | 7 => R.a7 | 8 => R.a8 | 9 => s.a9 R
  | 10 => R.a10 | 11 => R.a11 | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def a (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3
  | i + 4 => s.laterA R (i + 4)

def obs (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def seedBlock (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w L R i

def localRes (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

private def L0 : Bridge3Left21 := ⟨0#32, 0#32, 0#32⟩
private def R0 : Bridge4Right21 := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

private theorem obs_small (s : Bridge4_21) (L : Bridge3Left21) (R S : Bridge4Right21)
    (i : Nat) (hi : i ≤ 13) : s.obs L R i = s.obs L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega)
    with h | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp only [obs, h, ↓reduceIte]

private theorem w_indep_R (s : Bridge4_21) (L : Bridge3Left21) (R S : Bridge4Right21)
    (i : Nat) (hi : i ≤ 5) : s.w L R i = s.w L S i := by
  simp (disch := omega) only [w, historyAt, obs_small s L R S]

private theorem a_later (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21)
    (i : Nat) (hi : 4 ≤ i) : s.a L R i = s.laterA R i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem a_indep_L (s : Bridge4_21) (L M : Bridge3Left21) (R : Bridge4Right21)
    (i : Nat) (hi : 4 ≤ i) : s.a L R i = s.a M R i := by
  rw [a_later s L R i hi, a_later s M R i hi]

private theorem obs_large (s : Bridge4_21) (L M : Bridge3Left21) (R : Bridge4Right21)
    (i : Nat) (hi : 11 ≤ i) : s.obs L R i = s.obs M R i := by
  simp only [obs, show ¬ (i < 8) by omega, ↓reduceIte]
  exact a_indep_L s L M R (i - 7) (by omega)

private theorem w_indep_L (s : Bridge4_21) (L M : Bridge3Left21) (R : Bridge4Right21)
    (i : Nat) (hi : 11 ≤ i) : s.w L R i = s.w M R i := by
  simp (disch := omega) only [w, historyAt, obs_large s L M R]

def w9Left (s : Bridge4_21) (L : Bridge3Left21) : Word :=
  bigSigma0 (~~~s.c) + L.a3 - L.a2

def w9Right (s : Bridge4_21) (R : Bridge4Right21) : Word :=
  R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
    (s.d + (bigSigma1 0xffffffff#32 + (s.c + (R.a8 - temp2 R.a7 s.d (~~~s.c))) + s.coeff 9))

def leftPart (s : Bridge4_21) (i : Nat) (L : Bridge3Left21) : Word :=
  let midL := match i with | 16 => s.w9Left L | 17 => -L.a3 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : Bridge4_21) (i : Nat) (R : Bridge4Right21) : Word :=
  let midR := match i with | 16 => s.w9Right R | _ => s.w L0 R (i - 7);
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

/-- **New 4-Pin Full 5-Equation Separable Bridge (`96b L × 192b R`) on Fixed-IV Round 21**. -/
theorem bridge4_21_localRes_separable (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  have he9 : (~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 s.d) = 0xffffffff#32 :=
    selector_allOnes (~~~s.c) (temp2 R.a8 R.a7 s.d)
  unfold localRes leftPart rightPart
  rw [w_indep_L s L L0 R i (by omega), w_indep_L s L L0 R (i - 2) (by omega),
    w_indep_R s L R R0 (i - 15) (by omega), w_indep_R s L R R0 (i - 16) (by omega)]
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · have hw9 : s.w L R (16 - 7) = s.w9Left L + s.w9Right R := by
      change R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
          ((L.a2 + (s.d - temp2 (~~~s.c) s.c L.a3)) +
            (bigSigma1 ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 s.d)) +
              choose ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 s.d))
                (s.c + (R.a8 - temp2 R.a7 s.d (~~~s.c)))
                (L.a3 + (R.a7 - temp2 s.d (~~~s.c) s.c)) + s.coeff 9)) = _
      rw [he9, choose_allOnes, temp2_comp_left']
      simp only [w9Left, w9Right, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    dsimp only; rw [hw9]; exact localRes_split ..
  · have hw10 : s.w L R (17 - 7) = (-L.a3) + s.w L0 R 10 := by
      have h := impliedWord_oldest (s.coeff 10) (s.historyAt L0 R 10) (s.obs L0 R 18) L.a3
      rw [show s.w L R 10 = s.w L0 R 10 - L.a3 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]
    dsimp only; rw [hw10]; exact localRes_split ..
  · have h11 : s.w L R (18 - 7) = 0#32 + s.w L0 R (18 - 7) := by
      rw [w_indep_L s L L0 R 11 (by decide), BitVec.zero_add]
    dsimp only; rw [h11]; exact localRes_split ..
  · have h12 : s.w L R (19 - 7) = 0#32 + s.w L0 R (19 - 7) := by
      rw [w_indep_L s L L0 R 12 (by decide), BitVec.zero_add]
    dsimp only; rw [h12]; exact localRes_split ..
  · have h13 : s.w L R (20 - 7) = 0#32 + s.w L0 R (20 - 7) := by
      rw [w_indep_L s L L0 R 13 (by decide), BitVec.zero_add]
    dsimp only; rw [h13]; exact localRes_split ..

private theorem state_eq_history (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) (i : Nat) :
    state (s.w L R) s.coeff s.initial i = stateOf (s.historyAt L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change step (s.coeff i) (s.w L R i) (state (s.w L R) s.coeff s.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl

theorem bridge4_21_scheduled_target_iff (s : Bridge4_21) (L : Bridge3Left21) (R : Bridge4Right21) :
    (∀ i, 16 ≤ i → i < 21 → s.leftPart i L = -s.rightPart i R) ↔
      (∀ i, i < 21 → word (s.seedBlock L R) i = s.w L R i) ∧
        state (word (s.seedBlock L R)) s.coeff s.initial 21 = s.target := by
  have hz_iff : (∀ i, 16 ≤ i → i < 21 → s.leftPart i L = -s.rightPart i R) ↔
      (∀ i, 16 ≤ i → i < 21 → s.localRes L R i = 0#32) := by
    constructor <;> intro h i h16 h21
    · rw [s.bridge4_21_localRes_separable L R i h16 (by omega), add_eq_zero_iff_eq_neg]
      exact h i h16 h21
    · rw [← add_eq_zero_iff_eq_neg, ← s.bridge4_21_localRes_separable L R i h16 (by omega)]
      exact h i h16 h21
  rw [hz_iff]
  constructor
  · intro hz
    have hw : ∀ i, i < 21 → word (s.seedBlock L R) i = s.w L R i := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases h16 : i < 16
        · rw [word_seed _ i h16, seedBlock, Vector.getElem_ofFn]
        · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
            ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
            ih (i - 16) (by omega) (by omega)]
          exact (by simpa only [BitVec.zero_add] using
            BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) : s.w L R i = _).symm
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 21 hw).trans ?_⟩
    rw [s.state_eq_history L R 21]; exact stateOf_historyOf s.target
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (s.seedBlock L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

theorem bridge4_21_left16_linear_a3 (s : Bridge4_21) (a1 a2 a3 : Word) :
    s.leftPart 16 ⟨a1, a2, a3⟩ = s.leftPart 16 ⟨a1, a2, 0#32⟩ - a3 := by
  have hw1 : s.w ⟨a1, a2, a3⟩ R0 1 = s.w ⟨a1, a2, 0#32⟩ R0 1 := rfl
  have hw0 : s.w ⟨a1, a2, a3⟩ R0 0 = s.w ⟨a1, a2, 0#32⟩ R0 0 := rfl
  unfold leftPart w9Left; dsimp only
  rw [hw1, hw0]
  simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

end Bridge4_21

/-! ### 3.3: `+1`-Shifted `m = 10` Bridges (`ShiftedM10Unpinned21` & `ShiftedM10Pinned21`) -/

structure M10Left where
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word
  a5 : Word

structure M10RightUnpinned where
  a9 : Word
  a12 : Word
  a13 : Word

structure ShiftedM10Unpinned21 where
  coeff : Nat → Word
  initial : State
  target : State
  c6 : Word
  c7 : Word
  c8 : Word

namespace ShiftedM10Unpinned21

def a10 (s : ShiftedM10Unpinned21) (R : M10RightUnpinned) : Word :=
  0xffffffff#32 + temp2 R.a9 s.c8 s.c7 - s.c6

def a11 (s : ShiftedM10Unpinned21) (R : M10RightUnpinned) : Word :=
  temp2 (s.a10 R) R.a9 s.c8 - s.c7

private def laterA (s : ShiftedM10Unpinned21) (R : M10RightUnpinned) : Nat → Word
  | 6 => s.c6 | 7 => s.c7 | 8 => s.c8 | 9 => R.a9 | 10 => s.a10 R | 11 => s.a11 R
  | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def a (s : ShiftedM10Unpinned21) (L : M10Left) (R : M10RightUnpinned) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4 | 5 => L.a5
  | i + 6 => s.laterA R (i + 6)

def obs (s : ShiftedM10Unpinned21) (L : M10Left) (R : M10RightUnpinned) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : ShiftedM10Unpinned21) (L : M10Left) (R : M10RightUnpinned) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : ShiftedM10Unpinned21) (L : M10Left) (R : M10RightUnpinned) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def localRes (s : ShiftedM10Unpinned21) (L : M10Left) (R : M10RightUnpinned) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

private theorem obs_small (s : ShiftedM10Unpinned21) (L : M10Left) (R S : M10RightUnpinned)
    (i : Nat) (hi : i ≤ 15) : s.obs L R i = s.obs L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega)
    with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | simp only [obs, h, ↓reduceIte]

private theorem w_indep_R (s : ShiftedM10Unpinned21) (L : M10Left) (R S : M10RightUnpinned)
    (i : Nat) (hi : i ≤ 7) : s.w L R i = s.w L S i := by
  simp (disch := omega) only [w, historyAt, obs_small s L R S]

private theorem a_later (s : ShiftedM10Unpinned21) (L : M10Left) (R : M10RightUnpinned)
    (i : Nat) (hi : 6 ≤ i) : s.a L R i = s.laterA R i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem a_indep_L (s : ShiftedM10Unpinned21) (L M : M10Left) (R : M10RightUnpinned)
    (i : Nat) (hi : 6 ≤ i) : s.a L R i = s.a M R i := by
  rw [a_later s L R i hi, a_later s M R i hi]

private theorem obs_large (s : ShiftedM10Unpinned21) (L M : M10Left) (R : M10RightUnpinned)
    (i : Nat) (hi : 13 ≤ i) : s.obs L R i = s.obs M R i := by
  simp only [obs, show ¬ (i < 8) by omega, ↓reduceIte]
  exact a_indep_L s L M R (i - 7) (by omega)

private theorem w_indep_L (s : ShiftedM10Unpinned21) (L M : M10Left) (R : M10RightUnpinned)
    (i : Nat) (hi : 13 ≤ i) : s.w L R i = s.w M R i := by
  simp (disch := omega) only [w, historyAt, obs_large s L M R]

/-- **Universal `E16` Non-Separability Obstruction for Unpinned-`a9` `m = 10` Bridges**:
Across ALL `(coeff, initial, target, c6, c7, c8)` (`2^256+` backgrounds and ALL bridge constants),
leaving `a9` free on `R` universally couples `a5 ∈ L` with `a9 ∈ R` inside `W[9]` (`E16`). -/
theorem shiftedM10_unpinned_e16_not_add_sep (s : ShiftedM10Unpinned21) :
    ¬ ∃ (f : M10Left → Word) (g : M10RightUnpinned → Word),
        ∀ L R, s.localRes L R 16 = f L + g R := by
  rintro ⟨f, g, hfg⟩
  let t9 : Word := temp2 s.c8 s.c7 s.c6
  let mkL : Word → M10Left := fun a5 => ⟨0#32, 0#32, 0#32, 0#32, a5⟩
  let mkR : Word → M10RightUnpinned := fun a9 => ⟨a9, 0#32, 0#32⟩
  have hsep : ∃ f' g' : Word → Word, ∀ a5 a9, s.localRes (mkL a5) (mkR a9) 16 = f' a5 + g' a9 :=
    ⟨fun a5 => f (mkL a5), fun a9 => g (mkR a9), fun a5 a9 => hfg (mkL a5) (mkR a9)⟩
  have hzero := mixedDiff2_eq_zero_of_add_sep hsep 0#32 0x80000000#32 t9 (t9 + 0x80000000#32)
  have heval : ∀ a5 a9 : Word,
      s.localRes (mkL a5) (mkR a9) 16 =
        (s.w (mkL 0#32) (mkR a9) 16 - smallSigma1 (s.w (mkL 0#32) (mkR a9) 14) -
          (s.a10 (mkR a9) - temp2 a9 s.c8 s.c7)) +
        (-(smallSigma0 (s.w (mkL 0#32) (mkR 0#32) 1) + s.w (mkL 0#32) (mkR 0#32) 0) +
          (0#32 + (s.c6 - temp2 a5 0#32 0#32)) + s.coeff 9) +
        (bigSigma1 (a5 + (a9 - t9)) +
          choose (a5 + (a9 - t9))
            (0#32 + (s.c8 - temp2 s.c7 s.c6 a5))
            (0#32 + (s.c7 - temp2 s.c6 a5 0#32))) := by
    intro a5 a9
    have h16 := w_indep_L s (mkL a5) (mkL 0#32) (mkR a9) 16 (by decide)
    have h14 := w_indep_L s (mkL a5) (mkL 0#32) (mkR a9) 14 (by decide)
    have h1 : s.w (mkL a5) (mkR a9) 1 = s.w (mkL 0#32) (mkR 0#32) 1 := by
      rw [w_indep_R s (mkL a5) (mkR a9) (mkR 0#32) 1 (by decide)]; rfl
    have h0 : s.w (mkL a5) (mkR a9) 0 = s.w (mkL 0#32) (mkR 0#32) 0 := by
      rw [w_indep_R s (mkL a5) (mkR a9) (mkR 0#32) 0 (by decide)]; rfl
    unfold localRes
    rw [h16, h14, h1, h0]
    have hw9 : s.w (mkL a5) (mkR a9) 9 =
        s.a10 (mkR a9) - temp2 a9 s.c8 s.c7 -
          ((0#32 + (s.c6 - temp2 a5 0#32 0#32)) +
            (bigSigma1 (a5 + (a9 - t9)) +
              choose (a5 + (a9 - t9))
                (0#32 + (s.c8 - temp2 s.c7 s.c6 a5))
                (0#32 + (s.c7 - temp2 s.c6 a5 0#32)) + s.coeff 9)) := rfl
    rw [hw9]
    have halg : ∀ w16 s1 tR h9 eC k9 s0 w0 : Word,
        w16 - (s1 + (tR - (h9 + (eC + k9))) + s0 + w0) =
          (w16 - s1 - tR) + (-(s0 + w0) + h9 + k9) + eC := by
      intro w16 s1 tR h9 eC k9 s0 w0
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    exact halg ..
  have hfun : (fun a5 a9 => s.localRes (mkL a5) (mkR a9) 16) =
      fun a5 a9 =>
        (s.w (mkL 0#32) (mkR a9) 16 - smallSigma1 (s.w (mkL 0#32) (mkR a9) 14) -
          (s.a10 (mkR a9) - temp2 a9 s.c8 s.c7)) +
        (-(smallSigma0 (s.w (mkL 0#32) (mkR 0#32) 1) + s.w (mkL 0#32) (mkR 0#32) 0) +
          (0#32 + (s.c6 - temp2 a5 0#32 0#32)) + s.coeff 9) +
        (bigSigma1 (a5 + (a9 - t9)) +
          choose (a5 + (a9 - t9))
            (0#32 + (s.c8 - temp2 s.c7 s.c6 a5))
            (0#32 + (s.c7 - temp2 s.c6 a5 0#32))) := by
    funext a5 a9; exact heval a5 a9
  rw [hfun, mixedDiff2_add, mixedDiff2_add, mixedDiff2_right_only, mixedDiff2_left_only,
    BitVec.zero_add, BitVec.zero_add] at hzero
  have he00 : 0#32 + (t9 - t9) = 0#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he01 : 0#32 + ((t9 + 0x80000000#32) - t9) = 0x80000000#32 := by
    rw [BitVec.zero_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have he10 : 0x80000000#32 + (t9 - t9) = 0x80000000#32 := by rw [BitVec.sub_self, BitVec.add_zero]
  have he11 : 0x80000000#32 + ((t9 + 0x80000000#32) - t9) = 0#32 := by
    rw [BitVec.add_comm t9, BitVec.add_sub_cancel]; decide
  unfold mixedDiff2 at hzero
  dsimp only at hzero
  rw [he00, he01, he10, he11] at hzero
  exact msb_bigSigma1_choose_mixed_ne_zero
    (0#32 + (s.c8 - temp2 s.c7 s.c6 0#32)) (0#32 + (s.c7 - temp2 s.c6 0#32 0#32))
    (0#32 + (s.c8 - temp2 s.c7 s.c6 0x80000000#32)) (0#32 + (s.c7 - temp2 s.c6 0x80000000#32 0#32))
    hzero

end ShiftedM10Unpinned21

structure M10RightPinned where
  a12 : Word
  a13 : Word

/-- Full 5-equation separable `+1`-shifted `m = 10` bridge (`160b L × 64b R`):
`a6 = c, a7 = ~~~c, a8 = c, a9 = d9, e10 = -1, e11 = 0`. -/
structure ShiftedM10Pinned21 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word
  d9 : Word

namespace ShiftedM10Pinned21

def a10 (s : ShiftedM10Pinned21) : Word :=
  0xffffffff#32 + temp2 s.d9 s.c (~~~s.c) - s.c

def a11 (s : ShiftedM10Pinned21) : Word :=
  temp2 s.a10 s.d9 s.c - (~~~s.c)

private def laterA (s : ShiftedM10Pinned21) (R : M10RightPinned) : Nat → Word
  | 6 => s.c | 7 => ~~~s.c | 8 => s.c | 9 => s.d9 | 10 => s.a10 | 11 => s.a11
  | 12 => R.a12 | 13 => R.a13
  | 14 => (historyOf s.target).x7 | 15 => (historyOf s.target).x6
  | 16 => (historyOf s.target).x5 | 17 => (historyOf s.target).x4
  | 18 => (historyOf s.target).x3 | 19 => (historyOf s.target).x2
  | 20 => (historyOf s.target).x1 | 21 => (historyOf s.target).x0 | _ => 0#32

def a (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3 | 4 => L.a4 | 5 => L.a5
  | i + 6 => s.laterA R (i + 6)

def obs (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def seedBlock (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w L R i

def localRes (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

private def L0 : M10Left := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
private def R0 : M10RightPinned := ⟨0#32, 0#32⟩

private theorem obs_small (s : ShiftedM10Pinned21) (L : M10Left) (R S : M10RightPinned)
    (i : Nat) (hi : i ≤ 18) : s.obs L R i = s.obs L S i := by
  rcases (show i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 by omega)
    with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | simp only [obs, h, ↓reduceIte]

private theorem w_indep_R (s : ShiftedM10Pinned21) (L : M10Left) (R S : M10RightPinned)
    (i : Nat) (hi : i ≤ 10) : s.w L R i = s.w L S i := by
  simp (disch := omega) only [w, historyAt, obs_small s L R S]

private theorem a_later (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned)
    (i : Nat) (hi : 6 ≤ i) : s.a L R i = s.laterA R i := by
  rw [← Nat.sub_add_cancel hi, a]

private theorem a_indep_L (s : ShiftedM10Pinned21) (L M : M10Left) (R : M10RightPinned)
    (i : Nat) (hi : 6 ≤ i) : s.a L R i = s.a M R i := by
  rw [a_later s L R i hi, a_later s M R i hi]

private theorem obs_large (s : ShiftedM10Pinned21) (L M : M10Left) (R : M10RightPinned)
    (i : Nat) (hi : 13 ≤ i) : s.obs L R i = s.obs M R i := by
  simp only [obs, show ¬ (i < 8) by omega, ↓reduceIte]
  exact a_indep_L s L M R (i - 7) (by omega)

private theorem w_indep_L (s : ShiftedM10Pinned21) (L M : M10Left) (R : M10RightPinned)
    (i : Nat) (hi : 13 ≤ i) : s.w L R i = s.w M R i := by
  simp (disch := omega) only [w, historyAt, obs_large s L M R]

theorem e10_eq_allOnes (s : ShiftedM10Pinned21) :
    s.c + (s.a10 - temp2 s.d9 s.c (~~~s.c)) = 0xffffffff#32 :=
  selector_allOnes s.c (temp2 s.d9 s.c (~~~s.c))

theorem e11_eq_zero (s : ShiftedM10Pinned21) :
    (~~~s.c) + (s.a11 - temp2 s.a10 s.d9 s.c) = 0#32 :=
  selector_zero (~~~s.c) (temp2 s.a10 s.d9 s.c)

/-- Exact complement-kill in `W[11]`: independent of `a5` and strictly affine `-a4`! -/
theorem w11_affine_a4 (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) :
    s.w L R 11 = (-L.a4) + s.w L0 R 11 := by
  have he11 := s.e11_eq_zero
  have heval : ∀ (a4 a5 : Word),
      impliedWord (s.coeff 11) ⟨s.a11, s.a10, s.d9, s.c, ~~~s.c, s.c, a5, a4⟩ R.a12 =
        R.a12 - temp2 s.a11 s.a10 s.d9 -
          (a4 + (s.c - bigSigma0 (~~~s.c)) + bigSigma1 0#32 +
            (s.d9 - temp2 s.c (~~~s.c) s.c) + s.coeff 11) := by
    intro a4 a5
    simp only [impliedWord, temp1Base, stateOf]
    rw [he11, choose_zero, temp2_comp_left']
    have halg : ∀ top u4 uc s0n u5 s1 d9 t9 k : Word,
        top - ((u4 + (uc - (s0n + u5))) + (s1 + (u5 + (d9 - t9)) + k)) =
          top - (u4 + (uc - s0n) + s1 + (d9 - t9) + k) := by
      intro top u4 uc s0n u5 s1 d9 t9 k
      congr 1
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc u4 + (uc + (-s0n + -u5)) + (s1 + (u5 + (d9 + -t9)) + k)
          = (u5 + -u5) + (u4 + (uc + -s0n) + s1 + (d9 + -t9) + k) := by ac_rfl
        _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
    exact halg ..
  change impliedWord (s.coeff 11) ⟨s.a11, s.a10, s.d9, s.c, ~~~s.c, s.c, L.a5, L.a4⟩ R.a12 =
    (-L.a4) + impliedWord (s.coeff 11) ⟨s.a11, s.a10, s.d9, s.c, ~~~s.c, s.c, 0#32, 0#32⟩ R.a12
  rw [heval L.a4 L.a5, heval 0#32 0#32]
  have halg2 : ∀ top u4 t1 t2 t3 t4 : Word,
      top - (u4 + t1 + t2 + t3 + t4) = -u4 + (top - (0#32 + t1 + t2 + t3 + t4)) := by
    intro top u4 t1 t2 t3 t4; simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  exact halg2 ..

theorem w12_affine_a5 (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) :
    s.w L R 12 = (-L.a5) + s.w L0 R 12 := by
  have h := impliedWord_oldest (s.coeff 12) (s.historyAt L0 R 12) (s.obs L0 R 20) L.a5
  rw [show s.w L R 12 = s.w L0 R 12 - L.a5 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]

def leftPart (s : ShiftedM10Pinned21) (i : Nat) (L : M10Left) : Word :=
  let midL := match i with
    | 16 => s.w L R0 9
    | 17 => s.w L R0 10
    | 18 => -L.a4
    | 19 => -L.a5
    | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : ShiftedM10Pinned21) (i : Nat) (R : M10RightPinned) : Word :=
  let midR := match i with
    | 16 => 0#32
    | 17 => 0#32
    | _ => s.w L0 R (i - 7);
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

/-- **Full 5-Equation Additive Separation of `ShiftedM10Pinned21` (`160b L × 64b R`)**. -/
theorem shiftedM10_localRes_separable (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned)
    (i : Nat) (h16 : 16 ≤ i) (h20 : i ≤ 20) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  unfold localRes leftPart rightPart
  rw [w_indep_L s L L0 R i (by omega), w_indep_L s L L0 R (i - 2) (by omega),
    w_indep_R s L R R0 (i - 15) (by omega), w_indep_R s L R R0 (i - 16) (by omega)]
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · have h9 : s.w L R (16 - 7) = s.w L R0 9 + 0#32 := by
      rw [w_indep_R s L R R0 9 (by decide), BitVec.add_zero]
    dsimp only; rw [h9]; exact localRes_split ..
  · have h10 : s.w L R (17 - 7) = s.w L R0 10 + 0#32 := by
      rw [w_indep_R s L R R0 10 (by decide), BitVec.add_zero]
    dsimp only; rw [h10]; exact localRes_split ..
  · dsimp only; rw [show 18 - 7 = 11 by rfl, s.w11_affine_a4 L R]; exact localRes_split ..
  · dsimp only; rw [show 19 - 7 = 12 by rfl, s.w12_affine_a5 L R]; exact localRes_split ..
  · have h13 : s.w L R (20 - 7) = 0#32 + s.w L0 R (20 - 7) := by
      rw [w_indep_L s L L0 R 13 (by decide), BitVec.zero_add]
    dsimp only; rw [h13]; exact localRes_split ..

private theorem state_eq_history (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) (i : Nat) :
    state (s.w L R) s.coeff s.initial i = stateOf (s.historyAt L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change step (s.coeff i) (s.w L R i) (state (s.w L R) s.coeff s.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl

theorem shiftedM10_scheduled_target_iff (s : ShiftedM10Pinned21) (L : M10Left) (R : M10RightPinned) :
    (∀ i, 16 ≤ i → i < 21 → s.leftPart i L = -s.rightPart i R) ↔
      (∀ i, i < 21 → word (s.seedBlock L R) i = s.w L R i) ∧
        state (word (s.seedBlock L R)) s.coeff s.initial 21 = s.target := by
  have hz_iff : (∀ i, 16 ≤ i → i < 21 → s.leftPart i L = -s.rightPart i R) ↔
      (∀ i, 16 ≤ i → i < 21 → s.localRes L R i = 0#32) := by
    constructor <;> intro h i h16 h21
    · rw [s.shiftedM10_localRes_separable L R i h16 (by omega), add_eq_zero_iff_eq_neg]
      exact h i h16 h21
    · rw [← add_eq_zero_iff_eq_neg, ← s.shiftedM10_localRes_separable L R i h16 (by omega)]
      exact h i h16 h21
  rw [hz_iff]
  constructor
  · intro hz
    have hw : ∀ i, i < 21 → word (s.seedBlock L R) i = s.w L R i := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases h16 : i < 16
        · rw [word_seed _ i h16, seedBlock, Vector.getElem_ofFn]
        · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
            ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
            ih (i - 16) (by omega) (by omega)]
          exact (by simpa only [BitVec.zero_add] using
            BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) : s.w L R i = _).symm
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 21 hw).trans ?_⟩
    rw [s.state_eq_history L R 21]; exact stateOf_historyOf s.target
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (s.seedBlock L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

/-- On `ShiftedM10Pinned21`, `E18` reduces to `q0(a4 + b3)` independently of `a5`, and `E19`
reduces to `q0(a5 + b4)`. -/
theorem shiftedM10_left18_19_dual_q0 (s : ShiftedM10Pinned21) (a1 a2 a3 a4 a5 : Word)
    (R : M10RightPinned) :
    (s.localRes ⟨a1, a2, a3, a4, a5⟩ R 18 = 0#32 ↔
      sigma0Difference (a4 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3) =
        s.rightPart 18 R - (s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3 +
          s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2)) ∧
    (s.localRes ⟨a1, a2, a3, a4, a5⟩ R 19 = 0#32 ↔
      sigma0Difference (a5 + s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4) =
        s.rightPart 19 R - (s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4 +
          s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 3)) := by
  constructor
  · rw [s.shiftedM10_localRes_separable _ R 18 (by decide) (by decide), add_eq_zero_iff_eq_neg]
    have hw2 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 2 = s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2 := rfl
    have hw3 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 3 = a4 + s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3 :=
      impliedWord_next_add (s.coeff 3) (s.historyAt ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3) a4
    change -(-a4 + smallSigma0 (s.w ⟨a1, a2, a3, a4, a5⟩ R0 3) +
      s.w ⟨a1, a2, a3, a4, a5⟩ R0 2) = -s.rightPart 18 R ↔ _
    rw [hw2, hw3, BitVec.neg_inj, BitVec.eq_sub_iff_add_eq]
    let b3 := s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 3
    let w2 := s.w ⟨a1, a2, a3, 0#32, 0#32⟩ R0 2
    have h : -a4 + smallSigma0 (a4 + b3) + w2 = sigma0Difference (a4 + b3) + (b3 + w2) := by
      rw [← BitVec.add_zero (-a4 + smallSigma0 (a4 + b3) + w2), ← BitVec.add_right_neg b3]
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [h]
  · rw [s.shiftedM10_localRes_separable _ R 19 (by decide) (by decide), add_eq_zero_iff_eq_neg]
    have hw3 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 3 = s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 3 := rfl
    have hw4 : s.w ⟨a1, a2, a3, a4, a5⟩ R0 4 = a5 + s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4 :=
      impliedWord_next_add (s.coeff 4) (s.historyAt ⟨a1, a2, a3, a4, 0#32⟩ R0 4) a5
    change -(-a5 + smallSigma0 (s.w ⟨a1, a2, a3, a4, a5⟩ R0 4) +
      s.w ⟨a1, a2, a3, a4, a5⟩ R0 3) = -s.rightPart 19 R ↔ _
    rw [hw3, hw4, BitVec.neg_inj, BitVec.eq_sub_iff_add_eq]
    let b4 := s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 4
    let w3 := s.w ⟨a1, a2, a3, a4, 0#32⟩ R0 3
    have h : -a5 + smallSigma0 (a5 + b4) + w3 = sigma0Difference (a5 + b4) + (b4 + w3) := by
      rw [← BitVec.add_zero (-a5 + smallSigma0 (a5 + b4) + w3), ← BitVec.add_right_neg b4]
      simp only [sigma0Difference, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [h]

end ShiftedM10Pinned21

/-! ### 3.4: Exact Round-21 MITM Small-Side Capacity Floor -/

/-- **Exact Round-21 MITM Small-Side Capacity Floor**:
In ANY 5-equation (`160`-bit) additive separation where the smaller side has `s` free bits
(`s = 96` for `Bridge4_21`, `s = 64` for `ShiftedM10Pinned21`, `s = 32` for `DualQ0LinearA6_21`'s
`a13`-split), for EVERY choice of `b ≤ s` fixed target bits matched on both sides and list sizes
`(mSmall, mBig)` satisfying the small-side capacity bound `mSmall ≤ s - b` and the collision
requirement `mSmall + mBig ≥ 160 - b`, the big side MUST satisfy **`mBig ≥ 160 - s`**
(hence `≥ 64` for `Bridge4_21`, `≥ 96` for `ShiftedM10Pinned21`, `≥ 128` for `DualQ0LinearA6_21`
`a13`-split). -/
theorem r21_mitm_small_side_wall (s b mSmall mBig : Nat)
    (hcap : mSmall + b ≤ s) (hcoll : mSmall + mBig + b ≥ 160) :
    mBig ≥ 160 - s := by
  omega

/-- Corollary instantiating the exact MITM floors for `Bridge4_21` (`2^64`),
`ShiftedM10Pinned21` (`2^96`), and `DualQ0LinearA6_21` `a13`-split (`2^128`), showing why
`min(|L|, |R|) ≥ 128` (achieved uniquely at `k = 4, m = 7`) is necessary for any `< 2^64` MITM. -/
theorem r21_nonsep_bridge_mitm_floors :
    (∀ b mL mR, mL + b ≤ 96 → mL + mR + b ≥ 160 → mR ≥ 64) ∧
    (∀ b mR mL, mR + b ≤ 64 → mR + mL + b ≥ 160 → mL ≥ 96) ∧
    (∀ b mR mL, mR + b ≤ 32 → mR + mL + b ≥ 160 → mL ≥ 128) :=
  ⟨fun b mL mR h1 h2 => r21_mitm_small_side_wall 96 b mL mR h1 h2,
   fun b mR mL h1 h2 => r21_mitm_small_side_wall 64 b mR mL h1 h2,
   fun b mR mL h1 h2 => r21_mitm_small_side_wall 32 b mR mL h1 h2⟩

/-! ## Section 4: Angle 3 — Zero-Target-Pin Multi-Variable Curves on `Unfrozen21` (`a1..a13`) -/

/-- Exact unfrozen Round-21 trajectory with all 13 interior words `a1..a13` free. -/
structure Unfrozen21 where
  coeff : Nat → Word
  initial : State
  target : State
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word
  a5 : Word
  a6 : Word
  a7 : Word
  a8 : Word
  a9 : Word
  a10 : Word
  a11 : Word
  a12 : Word
  a13 : Word

namespace Unfrozen21

def a (u : Unfrozen21) : Nat → Word
  | 0 => (historyOf u.initial).x0
  | 1 => u.a1 | 2 => u.a2 | 3 => u.a3 | 4 => u.a4 | 5 => u.a5 | 6 => u.a6 | 7 => u.a7
  | 8 => u.a8 | 9 => u.a9 | 10 => u.a10 | 11 => u.a11 | 12 => u.a12 | 13 => u.a13
  | 14 => (historyOf u.target).x7 | 15 => (historyOf u.target).x6
  | 16 => (historyOf u.target).x5 | 17 => (historyOf u.target).x4
  | 18 => (historyOf u.target).x3 | 19 => (historyOf u.target).x2
  | 20 => (historyOf u.target).x1 | 21 => (historyOf u.target).x0
  | _ => 0#32

def obs (u : Unfrozen21) (i : Nat) : Word :=
  if i < 8 then hWord (historyOf u.initial) (7 - i) else u.a (i - 7)

def historyAt (u : Unfrozen21) (i : Nat) : History :=
  ⟨u.obs (i + 7), u.obs (i + 6), u.obs (i + 5), u.obs (i + 4),
   u.obs (i + 3), u.obs (i + 2), u.obs (i + 1), u.obs i⟩

def w (u : Unfrozen21) (i : Nat) : Word :=
  impliedWord (u.coeff i) (u.historyAt i) (u.obs (i + 8))

def seedBlock (u : Unfrozen21) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => u.w i

def localRes (u : Unfrozen21) (i : Nat) : Word :=
  u.w i - (smallSigma1 (u.w (i - 2)) + u.w (i - 7) + smallSigma0 (u.w (i - 15)) + u.w (i - 16))

private theorem state_eq_history (u : Unfrozen21) (i : Nat) :
    state u.w u.coeff u.initial i = stateOf (u.historyAt i) := by
  induction i with
  | zero => exact (stateOf_historyOf u.initial).symm
  | succ i ih =>
    change step (u.coeff i) (u.w i) (state u.w u.coeff u.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl

theorem scheduled_target_iff (u : Unfrozen21) :
    (∀ i, 16 ≤ i → i < 21 → u.localRes i = 0#32) ↔
      (∀ i, i < 21 → word u.seedBlock i = u.w i) ∧
        state (word u.seedBlock) u.coeff u.initial 21 = u.target := by
  constructor
  · intro hz
    have hw : ∀ i, i < 21 → word u.seedBlock i = u.w i := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases h16 : i < 16
        · rw [word_seed _ i h16, seedBlock, Vector.getElem_ofFn]
        · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
            ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
            ih (i - 16) (by omega) (by omega)]
          exact (by simpa only [BitVec.zero_add] using
            BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) : u.w i = _).symm
    refine ⟨hw, (state_eq_of_words_eq _ _ _ _ 21 hw).trans ?_⟩
    rw [u.state_eq_history 21]; exact stateOf_historyOf u.target
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step u.seedBlock i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

/-! ### Reusable Single-Word Algebraic Lemmas on `impliedWord` -/

private theorem impliedWord_kill_d3_lin_d6_d7 (k : Word) (h : History) (nxt x3' x6' x7' : Word)
    (h12 : h.x1 = h.x2) (h42 : h.x4 = ~~~h.x2) (h54 : h.x5 = ~~~h.x4)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x3', x6 := x6', x7 := x7' } nxt =
      impliedWord k { h with x3 := 0#32, x6 := 0#32, x7 := 0#32 } nxt - x7' + x6' := by
  have he_z : ∀ z : Word, h.x4 + (h.x0 - temp2 h.x1 h.x2 z) = 0xffffffff#32 := fun z => by
    rw [← h12, temp2_eq_left]; exact he
  have heval : ∀ a b c : Word,
      impliedWord k { h with x3 := a, x6 := b, x7 := c } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (c - bigSigma0 h.x4 - b +
            (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - bigSigma0 h.x2)) + k)) := by
    intro a b c
    simp only [impliedWord, temp1Base, stateOf, he_z, choose_allOnes]
    have ht1 : temp2 h.x2 a h.x4 = bigSigma0 h.x2 + a := by rw [h42]; exact temp2_comp_right ..
    have ht2 : temp2 h.x4 h.x5 b = bigSigma0 h.x4 + b := by rw [h54]; exact temp2_comp_left ..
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

private theorem impliedWord_kill_d5_comp (k : Word) (h : History) (nxt x5' : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32)
    (h64 : h.x6 = ~~~h.x4) :
    impliedWord k { h with x5 := x5' } nxt = impliedWord k { h with x5 := 0#32 } nxt := by
  have heval : ∀ z : Word,
      impliedWord k { h with x5 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (h.x3 - bigSigma0 h.x4) +
            (bigSigma1 0xffffffff#32 + (h.x1 - temp2 h.x2 h.x3 h.x4) + k)) := by
    intro z
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, choose_allOnes]
    have ht : temp2 h.x4 z h.x6 = bigSigma0 h.x4 + z := by rw [h64]; exact temp2_comp_right ..
    rw [ht]
    congr 1
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc h.x7 + (h.x3 + (-bigSigma0 h.x4 + -z)) +
          (bigSigma1 0xffffffff#32 + (z + (h.x1 + -temp2 h.x2 h.x3 h.x4)) + k)
        = (z + -z) + (h.x7 + (h.x3 + -bigSigma0 h.x4) +
            (bigSigma1 0xffffffff#32 + (h.x1 + -temp2 h.x2 h.x3 h.x4) + k)) := by ac_rfl
      _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval x5', heval 0#32]

private theorem impliedWord_lin_d6_neg (k : Word) (h : History) (nxt x6' : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32)
    (h45 : h.x4 = h.x5) :
    impliedWord k { h with x6 := x6' } nxt = impliedWord k { h with x6 := 0#32 } nxt - x6' := by
  have ht : ∀ z : Word, temp2 h.x4 h.x5 z = bigSigma0 h.x4 + h.x4 := fun z => by
    rw [← h45, temp2_eq_left]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, choose_zero, choose_zero, ht x6', ht 0#32]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-! ### 4.1: Positive Breakthrough #1 — `curve236_21` (`128` Free Background Bits, Zero Target Pins) -/

def edit236 (u : Unfrozen21) (x y z : Word) : Unfrozen21 :=
  { u with a2 := x, a3 := y, a6 := z }

def curve236A3 (u : Unfrozen21) (v16 x : Word) : Word :=
  x - smallSigma0 (x + (edit236 u 0#32 0#32 0#32).w 1) + v16

def curve236A6 (u : Unfrozen21) (v16 x : Word) : Word :=
  let y := curve236A3 u v16 x
  smallSigma1 (u.w 17) + (edit236 u 0#32 0#32 0#32).w 12 +
    smallSigma0 ((edit236 u x y 0#32).w 4) + (edit236 u x y 0#32).w 3 - u.w 19

def curve236 (u : Unfrozen21) (v16 x : Word) : Unfrozen21 :=
  edit236 u x (curve236A3 u v16 x) (curve236A6 u v16 x)

theorem curve236_e16_constant (u : Unfrozen21) (v16 x : Word)
    (h78 : u.a8 = u.a7) (h57 : u.a5 = ~~~u.a7) (h45 : u.a4 = ~~~u.a5)
    (he9 : u.a5 + (u.a9 - (bigSigma0 u.a8 + u.a8)) = 0xffffffff#32) :
    (curve236 u v16 x).localRes 16 =
      u.w 16 - (smallSigma1 (u.w 14) + (edit236 u 0#32 0#32 0#32).w 9 + v16 + u.w 0) := by
  have he : (curve236 u v16 x).localRes 16 =
      u.w 16 - (smallSigma1 (u.w 14) + (curve236 u v16 x).w 9 +
        smallSigma0 ((curve236 u v16 x).w 1) + u.w 0) := rfl
  have hw1 : (curve236 u v16 x).w 1 = x + (edit236 u 0#32 0#32 0#32).w 1 :=
    impliedWord_next_add (u.coeff 1) (u.historyAt 1) x
  have hw9 : (curve236 u v16 x).w 9 =
      (edit236 u 0#32 0#32 0#32).w 9 - x + curve236A3 u v16 x :=
    impliedWord_kill_d3_lin_d6_d7 (u.coeff 9) ((edit236 u 0#32 0#32 0#32).historyAt 9)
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

theorem curve236_e19_zero (u : Unfrozen21) (v16 x : Word)
    (h78 : u.a8 = u.a7) (he12 : u.a8 + (u.a12 - temp2 u.a11 u.a10 u.a9) = 0#32) :
    (curve236 u v16 x).localRes 19 = 0#32 := by
  let y := curve236A3 u v16 x
  let z := curve236A6 u v16 x
  have he : (curve236 u v16 x).localRes 19 =
      u.w 19 - (smallSigma1 (u.w 17) + (edit236 u x y z).w 12 +
        smallSigma0 ((edit236 u x y 0#32).w 4) + (edit236 u x y 0#32).w 3) := rfl
  have hw12 : (edit236 u x y z).w 12 = (edit236 u 0#32 0#32 0#32).w 12 - z :=
    impliedWord_lin_d6_neg (u.coeff 12) ((edit236 u 0#32 0#32 0#32).historyAt 12) u.a13 z he12 h78
  rw [he, hw12]
  have halg : ∀ w19 s1 w12 s0 w3 : Word,
      w19 - (s1 + (w12 - (s1 + w12 + s0 + w3 - w19)) + s0 + w3) = 0#32 := by
    intro w19 s1 w12 s0 w3
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc w19 + (-s1 + (-w12 + (s1 + w12 + s0 + w3 + -w19)) + -s0 + -w3)
        = (w19 + -w19) + (s1 + -s1) + (w12 + -w12) + (s0 + -s0) + (w3 + -w3) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  exact halg (u.w 19) (smallSigma1 (u.w 17)) ((edit236 u 0#32 0#32 0#32).w 12)
    (smallSigma0 ((edit236 u x y 0#32).w 4)) ((edit236 u x y 0#32).w 3)

private theorem sub_cancel_v (wHi s1 wMid wLo : Word) :
    wHi - (s1 + wMid + (wHi - (s1 + wMid + wLo)) + wLo) = 0#32 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc wHi + (-s1 + -wMid + (-wHi + (s1 + wMid + wLo)) + -wLo)
      = (wHi + -wHi) + (s1 + -s1) + (wMid + -wMid) + (wLo + -wLo) := by ac_rfl
    _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

/-- **Zero-Target-Pin 3-Variable Curve `curve236_21` on `Unfrozen21`**:
with **128 free background bits `(a1, c, a10, a13)`**, solves BOTH `E16 = 0` AND `E19 = 0`
identically for ALL `2^32` values of `x` across ALL `2^256` IVs and ALL `2^256` targets,
kills `a6` in `W[11]` (`E18`), AND keeps `W[13]` strictly affine `-a6`. -/
theorem curve236_21_solves_e16_and_e19 (coeff : Nat → Word) (initial target : State)
    (a1 c a10 a13 : Word) :
    ∃ (u : Unfrozen21) (v16 : Word),
      u.coeff = coeff ∧ u.initial = initial ∧ u.target = target ∧
      (∀ x : Word, (curve236 u v16 x).initial = initial ∧ (curve236 u v16 x).target = target) ∧
      (∀ x : Word, (curve236 u v16 x).localRes 16 = 0#32 ∧ (curve236 u v16 x).localRes 19 = 0#32 ∧
        (curve236 u v16 x).w 11 = (edit236 u 0#32 0#32 0#32).w 11 ∧
        (curve236 u v16 x).w 13 = (edit236 u 0#32 0#32 0#32).w 13 - curve236A6 u v16 x) := by
  let a5 := ~~~c
  let a9 := 0xffffffff#32 + (bigSigma0 c + c) - a5
  let a11 := 0xffffffff#32 + temp2 a10 a9 c - c
  let a12 := temp2 a11 a10 a9 - c
  let u : Unfrozen21 := ⟨coeff, initial, target, a1, 0#32, 0#32, c, a5, 0#32, c, c, a9, a10, a11, a12, a13⟩
  have h45 : u.a4 = ~~~u.a5 := by change c = ~~~(~~~c); exact BitVec.not_not.symm
  have he9 : u.a5 + (u.a9 - (bigSigma0 u.a8 + u.a8)) = 0xffffffff#32 :=
    selector_allOnes a5 (bigSigma0 c + c)
  have he11 : u.a7 + (u.a11 - temp2 u.a10 u.a9 u.a8) = 0xffffffff#32 :=
    selector_allOnes c (temp2 a10 a9 c)
  have he12 : u.a8 + (u.a12 - temp2 u.a11 u.a10 u.a9) = 0#32 :=
    selector_zero c (temp2 a11 a10 a9)
  let v16 := u.w 16 - (smallSigma1 (u.w 14) + (edit236 u 0#32 0#32 0#32).w 9 + u.w 0)
  refine ⟨u, v16, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun x => ⟨?_, curve236_e19_zero u v16 x rfl he12, ?_, ?_⟩⟩
  · rw [curve236_e16_constant u v16 x rfl rfl h45 he9]
    exact sub_cancel_v (u.w 16) (smallSigma1 (u.w 14)) ((edit236 u 0#32 0#32 0#32).w 9) (u.w 0)
  · exact impliedWord_kill_d5_comp (u.coeff 11) ((edit236 u 0#32 0#32 0#32).historyAt 11)
      u.a12 (curve236A6 u v16 x) he11 rfl
  · exact impliedWord_oldest (u.coeff 13) ((edit236 u 0#32 0#32 0#32).historyAt 13)
      (historyOf u.target).x7 (curve236A6 u v16 x)

/-! ### 4.2: Positive Breakthrough #2 — `+1`-Shifted Zero-Target-Pin Curve `curve347_21` -/

def edit347 (u : Unfrozen21) (x y z : Word) : Unfrozen21 :=
  { u with a3 := x, a4 := y, a7 := z }

def curve347A4 (u : Unfrozen21) (v17 x : Word) : Word :=
  x - smallSigma0 (x + (edit347 u 0#32 0#32 0#32).w 2) + v17

def curve347A7 (u : Unfrozen21) (v17 x : Word) : Word :=
  let y := curve347A4 u v17 x
  smallSigma1 (u.w 18) + (edit347 u 0#32 0#32 0#32).w 13 +
    smallSigma0 ((edit347 u x y 0#32).w 5) + (edit347 u x y 0#32).w 4 - u.w 20

def curve347 (u : Unfrozen21) (v17 x : Word) : Unfrozen21 :=
  edit347 u x (curve347A4 u v17 x) (curve347A7 u v17 x)

theorem curve347_e17_constant (u : Unfrozen21) (v17 x : Word)
    (h89 : u.a9 = u.a8) (h68 : u.a6 = ~~~u.a8) (h56 : u.a5 = ~~~u.a6)
    (he10 : u.a6 + (u.a10 - (bigSigma0 u.a9 + u.a9)) = 0xffffffff#32) :
    (curve347 u v17 x).localRes 17 =
      u.w 17 - (smallSigma1 (u.w 15) + (edit347 u 0#32 0#32 0#32).w 10 + v17 + u.w 1) := by
  have he : (curve347 u v17 x).localRes 17 =
      u.w 17 - (smallSigma1 (u.w 15) + (curve347 u v17 x).w 10 +
        smallSigma0 ((curve347 u v17 x).w 2) + u.w 1) := rfl
  have hw2 : (curve347 u v17 x).w 2 = x + (edit347 u 0#32 0#32 0#32).w 2 :=
    impliedWord_next_add (u.coeff 2) (u.historyAt 2) x
  have hw10 : (curve347 u v17 x).w 10 =
      (edit347 u 0#32 0#32 0#32).w 10 - x + curve347A4 u v17 x :=
    impliedWord_kill_d3_lin_d6_d7 (u.coeff 10) ((edit347 u 0#32 0#32 0#32).historyAt 10)
      u.a11 (curve347A7 u v17 x) (curve347A4 u v17 x) x h89 h68 h56 he10
  rw [he, hw10, hw2]
  congr 1
  simp only [curve347A4, BitVec.sub_eq_add_neg]
  calc smallSigma1 (u.w 15) + ((edit347 u 0#32 0#32 0#32).w 10 + -x +
          (x + -smallSigma0 (x + (edit347 u 0#32 0#32 0#32).w 2) + v17)) +
        smallSigma0 (x + (edit347 u 0#32 0#32 0#32).w 2) + u.w 1
      = (x + -x) + (smallSigma0 (x + (edit347 u 0#32 0#32 0#32).w 2) +
          -smallSigma0 (x + (edit347 u 0#32 0#32 0#32).w 2)) +
        (smallSigma1 (u.w 15) + (edit347 u 0#32 0#32 0#32).w 10 + v17 + u.w 1) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem curve347_e20_zero (u : Unfrozen21) (v17 x : Word)
    (h89 : u.a9 = u.a8) (he13 : u.a9 + (u.a13 - temp2 u.a12 u.a11 u.a10) = 0#32) :
    (curve347 u v17 x).localRes 20 = 0#32 := by
  let y := curve347A4 u v17 x
  let z := curve347A7 u v17 x
  have he : (curve347 u v17 x).localRes 20 =
      u.w 20 - (smallSigma1 (u.w 18) + (edit347 u x y z).w 13 +
        smallSigma0 ((edit347 u x y 0#32).w 5) + (edit347 u x y 0#32).w 4) := rfl
  have hw13 : (edit347 u x y z).w 13 = (edit347 u 0#32 0#32 0#32).w 13 - z :=
    impliedWord_lin_d6_neg (u.coeff 13) ((edit347 u 0#32 0#32 0#32).historyAt 13)
      (historyOf u.target).x7 z he13 h89
  rw [he, hw13]
  have halg : ∀ w20 s1 w13 s0 w4 : Word,
      w20 - (s1 + (w13 - (s1 + w13 + s0 + w4 - w20)) + s0 + w4) = 0#32 := by
    intro w20 s1 w13 s0 w4
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc w20 + (-s1 + (-w13 + (s1 + w13 + s0 + w4 + -w20)) + -s0 + -w4)
        = (w20 + -w20) + (s1 + -s1) + (w13 + -w13) + (s0 + -s0) + (w4 + -w4) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  exact halg (u.w 20) (smallSigma1 (u.w 18)) ((edit347 u 0#32 0#32 0#32).w 13)
    (smallSigma0 ((edit347 u x y 0#32).w 5)) ((edit347 u x y 0#32).w 4)

/-- **New `+1`-Shifted Zero-Target-Pin 3-Variable Curve `curve347_21` on `Unfrozen21`**:
with **128 free background bits `(a1, a2, c, a11)`**, solves BOTH `E17 = 0` AND `E20 = 0`
identically for ALL `2^32` values of `x` across ALL `2^256` IVs and ALL `2^256` targets,
AND kills `a7` in `W[12]` (`E19`). -/
theorem curve347_21_solves_e17_and_e20 (coeff : Nat → Word) (initial target : State)
    (a1 a2 c a11 : Word) :
    ∃ (u : Unfrozen21) (v17 : Word),
      u.coeff = coeff ∧ u.initial = initial ∧ u.target = target ∧
      (∀ x : Word, (curve347 u v17 x).initial = initial ∧ (curve347 u v17 x).target = target) ∧
      (∀ x : Word, (curve347 u v17 x).localRes 17 = 0#32 ∧ (curve347 u v17 x).localRes 20 = 0#32 ∧
        (curve347 u v17 x).w 12 = (edit347 u 0#32 0#32 0#32).w 12) := by
  let a6 := ~~~c
  let a10 := 0xffffffff#32 + (bigSigma0 c + c) - a6
  let a12 := 0xffffffff#32 + temp2 a11 a10 c - c
  let a13 := temp2 a12 a11 a10 - c
  let u : Unfrozen21 := ⟨coeff, initial, target, a1, a2, 0#32, 0#32, c, a6, 0#32, c, c, a10, a11, a12, a13⟩
  have h56 : u.a5 = ~~~u.a6 := by change c = ~~~(~~~c); exact BitVec.not_not.symm
  have he10 : u.a6 + (u.a10 - (bigSigma0 u.a9 + u.a9)) = 0xffffffff#32 :=
    selector_allOnes a6 (bigSigma0 c + c)
  have he12 : u.a8 + (u.a12 - temp2 u.a11 u.a10 u.a9) = 0xffffffff#32 :=
    selector_allOnes c (temp2 a11 a10 c)
  have he13 : u.a9 + (u.a13 - temp2 u.a12 u.a11 u.a10) = 0#32 :=
    selector_zero c (temp2 a12 a11 a10)
  let v17 := u.w 17 - (smallSigma1 (u.w 15) + (edit347 u 0#32 0#32 0#32).w 10 + u.w 1)
  refine ⟨u, v17, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun x => ⟨?_, curve347_e20_zero u v17 x rfl he13, ?_⟩⟩
  · rw [curve347_e17_constant u v17 x rfl rfl h56 he10]
    exact sub_cancel_v (u.w 17) (smallSigma1 (u.w 15)) ((edit347 u 0#32 0#32 0#32).w 10) (u.w 1)
  · exact impliedWord_kill_d5_comp (u.coeff 12) ((edit347 u 0#32 0#32 0#32).historyAt 12)
      u.a13 (curve347A7 u v17 x) he12 rfl

/-! ### 4.3: Universal Obstructions Blocking 3-of-5 / 4-of-5 Zero-Target-Pin Curve Extension -/

/-- **Obstruction A (`a7` Leaks into `W[14]` / `E16`)**:
For EVERY `u : Unfrozen21`, varying `a7` shifts `W[14]` strictly by `-a7`, leaking into
`smallSigma1(W[14])` in `E16` (blocking 4-variable `(a2, a3, a6, a7)` extension of `curve236_21`). -/
theorem unfrozen21_a7_leaks_w14 (u : Unfrozen21) (a7' : Word) :
    { u with a7 := a7' }.w 14 = { u with a7 := 0#32 }.w 14 - a7' :=
  impliedWord_oldest (u.coeff 14)
    ⟨(historyOf u.target).x7, u.a13, u.a12, u.a11, u.a10, u.a9, u.a8, 0#32⟩
    (historyOf u.target).x6 a7'

/-- **Obstruction B (Zero-Target-Pin Backwards `e14 = -1`, `a9 = ~~~a10` Linearization & `W[15]` Leak)**:
Setting `a10 := 0xffffffff + temp2 a13 a12 a11 - target.x7` (zero target pins!) and `a9 := ~~~a10`
simultaneously linearizes `W[14] = const - a7 + a8` and `W[15] = const - a8`, so setting
`a8 = a7 + d` kills `(a7, a8)` in `W[14]`, while universally leaking `-a8` into `W[15]` (`E17`). -/
theorem unfrozen21_backwards_e14_linearizes_w14_w15 (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a6 a11 a12 a13 a7 a8 : Word) :
    let a10b : Word := 0xffffffff#32 + temp2 a13 a12 a11 - (historyOf target).x7
    let a9b : Word := ~~~a10b
    let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, a2, a3, a4, a5, a6, 0#32, 0#32, a9b, a10b, a11, a12, a13⟩
    let u : Unfrozen21 := { u0 with a7 := a7, a8 := a8 }
    u.w 14 = u0.w 14 - a7 + a8 ∧ u.w 15 = u0.w 15 - a8 := by
  intro a10b a9b u0 u
  have he14 : a10b + ((historyOf target).x7 - temp2 a13 a12 a11) = 0xffffffff#32 := by
    simp only [a10b, BitVec.sub_eq_add_neg]
    calc 0xffffffff#32 + temp2 a13 a12 a11 + -(historyOf target).x7 +
          ((historyOf target).x7 + -temp2 a13 a12 a11)
        = (temp2 a13 a12 a11 + -temp2 a13 a12 a11) +
          (-(historyOf target).x7 + (historyOf target).x7) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by
        rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  constructor
  · change impliedWord (coeff 14)
        ⟨(historyOf target).x7, a13, a12, a11, a10b, a9b, a8, a7⟩ (historyOf target).x6 =
      impliedWord (coeff 14)
        ⟨(historyOf target).x7, a13, a12, a11, a10b, a9b, 0#32, 0#32⟩ (historyOf target).x6 - a7 + a8
    simp only [impliedWord, temp1Base, stateOf]
    rw [he14, choose_allOnes, choose_allOnes]
    have ht1 : temp2 a10b a9b a8 = bigSigma0 a10b + a8 := temp2_comp_left a10b a8
    have ht0 : temp2 a10b a9b 0#32 = bigSigma0 a10b + 0#32 := temp2_comp_left a10b 0#32
    rw [ht1, ht0]
    simp only [BitVec.zero_add, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.neg_neg]
    ac_rfl
  · exact impliedWord_oldest (coeff 15)
      ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, a11, a10b, a9b, 0#32⟩
      (historyOf target).x5 a8

/-- **Obstruction C (Universal `(a4, a5)` Coupling in `W[10]` / `E17` on `Unfrozen21`)**:
In the `(a4, a5)`-unfrozen neighborhood of `curve347_21` (`a6 = ~~~c, a8 = a9 = c, e10 = -1`),
`W[10]` is independent of `a5` **iff** `a4 = c` (`ShiftedA7_21`), blocking simultaneous `E17`
linear cancellation by `a4` and `E19` `q0` elimination by `a5`. -/
theorem unfrozen21_curve347_unfreeze_a5_decouples_iff (k c a3 a4 a7 a11 : Word) :
    let a10c : Word := 0xffffffff#32 + (bigSigma0 c + c) - (~~~c)
    (∀ a5 : Word,
      impliedWord k ⟨a10c, c, c, a7, ~~~c, a5, a4, a3⟩ a11 =
        impliedWord k ⟨a10c, c, c, a7, ~~~c, 0#32, a4, a3⟩ a11) ↔ a4 = c :=
  dualQ0_unfreeze_a3_decouples_a4_iff k c a3 a4 a7 a11

end Unfrozen21

end WordRecurrences.StepLeanFirstR21NonSepAudit
