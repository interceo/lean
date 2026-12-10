import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import Step21FullSeparable
import Step25ZeroPinFold
import StepLeanFirstFreeWordsClaw

namespace WordRecurrences.StepLeanFirstR21RightBreak

open ReferenceRoundState (state step)
open ReferenceSchedule (word word_seed word_step)
open Step21FullSeparable (Config LeftVars RightVars a9 a10 w localRes leftPart rightPart seedBlock)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstFreeWordsClaw (sigma1Sum b2FS b3FS rhs17FS rhs18FS free_a3_elim17_18_iff R21GenC6)

/-!
# Lean-First Track 1: RIGHT-Side Analysis of Fixed-IV Round 21 (`2^64` Barrier vs Sub-`2^64` Claws)

Pure `BitVec 32` algebra (**zero `sorry`**, **zero `bv_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **Section 1 — Exact Frobenius Algebra of `bigSigma0` & `smallSigma1`**:
   - `bigSigma0Inv`, `bigSigma0_bigSigma0Inv`, `bigSigma0Inv_bigSigma0` (`O(1)` 2-sided inverse).
   - `bigSigma0_fixed_iff`: `bigSigma0 d = d ↔ d = 0#32 ∨ d = 0xffffffff#32`.
   - `bigSigma0_comp_iff`: `bigSigma0 x = ~~~x ↔ x = 0x55555555#32 ∨ x = 0xaaaaaaaa#32`.
   - `r21GenC6_w10Left_indep_a4_iff`: LEFT cancels `a4` in `R21GenC6` **iff** `c6 ∈ {0, 0xffffffff}`.
   - `smallSigma1_xor`, `smallSigma1_xor_msb_ne`, `smallSigma1_add_one_ne`, `bigSigma0_add_one_hi16_ne`.
2. **Section 2 — Angle 1: Partial-Bit Unfreezing of `a8` (`lowEq k a8 c6` & `hiEq`)**:
   - Positive propagation: `a9_lowEq_indep_a7`, `bigSigma0_lowEq_shift22`, `a10_lowEq_indep_a7`.
   - Universal rotation barriers: `lowEq22_bigSigma0_a9_flips_bit0`, `hiEq31_bigSigma0_a9_breaks_hi16`,
     `smallSigma1_add_bit18_breaks_lowEq2`.
3. **Section 3 — Angle 3: Alternating `c6 = 0x55555555#32` Dual-Elimination Family `AltC6_21` & `(a11, a12, a13)` Audit**:
   - `altC6_a9_eq`, `altC6_a10_eq`, `altC6_left_elim17_18_iff` (`64b` LEFT `O(1)` on `(E17, E18)`),
     `altC6_right17_bigSigma0_a7`, `altC6_right17_solveA7_iff` (`96b` RIGHT `O(1)` on `R17` via `bigSigma0Inv`),
     `altC6_right16_sigma1Sum_a7`, `altC6_e12_zero_right19_indep_a7`.
   - Exact `a11` lower-triangularity vs `W[15]` rotation wall: `w16_lower_triangular_a11`,
     `w17_lower_triangular_a11`, `w15_e15_breaks_lowEq_a11`.
4. **Section 4 — Angle 2: Universal 4-Edge Spanning-Tree Non-Separability Obstruction on `{a7, a8, a11, a12, a13}`**:
   - `r20_couples_a7_a13`, `r20_couples_a8_a13`, `r18_couples_a11_a12`, `r19_couples_a12_a13`,
     `r18_couples_a7_a11_altC6`, and master theorem `r21_no_nontrivial_right_bipartition`.
-/

/-! ## Section 1: Exact Frobenius Algebra of `bigSigma0` & `smallSigma1` -/

private theorem add_sub_cancel_left' (a b : Word) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem choose_zero (y z : Word) : choose 0#32 y z = z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false,
    Bool.true_and]

private theorem choose_allOnes (y z : Word) : choose 0xffffffff#32 y z = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.xor_false]

private theorem majority_same_left (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_outer (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left (x y : Word) : majority x (~~~x) y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem temp2_same_left (x y : Word) : temp2 x x y = bigSigma0 x + x := by
  rw [temp2, majority_same_left]

private theorem temp2_same_outer (x y : Word) : temp2 x y x = bigSigma0 x + x := by
  rw [temp2, majority_same_outer]

private theorem temp2_comp_left (x y : Word) : temp2 x (~~~x) y = bigSigma0 x + y := by
  rw [temp2, majority_comp_left]

private theorem temp2_zero_zero (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  rw [temp2_same_left]; decide

private theorem rotateRight_xor (u v : Word) (r : Nat) :
    BitVec.rotateRight (u ^^^ v) r = (BitVec.rotateRight u r ^^^ BitVec.rotateRight v r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32 <;> simp [h]

private theorem ushiftRight_xor (u v : Word) (r : Nat) :
    (u ^^^ v) >>> r = ((u >>> r) ^^^ (v >>> r)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

/-- Generic `F_2`-linearity lifting lemma: two `XOR`-linear maps agreeing on the 32 standard basis
vectors `1#32 <<< k` agree everywhere on `Word` (zero `bv_decide`). -/
private theorem f2_linear_eq_of_basis (f g : Word → Word)
    (hf0 : f 0#32 = 0#32) (hg0 : g 0#32 = 0#32)
    (hfx : ∀ u v, f (u ^^^ v) = (f u ^^^ f v))
    (hgx : ∀ u v, g (u ^^^ v) = (g u ^^^ g v))
    (hbasis : ∀ k : Fin 32, f (1#32 <<< k.val) = g (1#32 <<< k.val)) :
    ∀ x : Word, f x = g x := by
  have hrec : ∀ n, n ≤ 32 → ∀ y : Word, (∀ j, n ≤ j → y.getLsbD j = false) → f y = g y := by
    intro n
    induction n with
    | zero =>
      intro _ y hy
      have hy0 : y = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        rw [hy i (Nat.zero_le _), BitVec.getLsbD_zero]
      rw [hy0, hf0, hg0]
    | succ m ih =>
      intro hm y hy
      let bit : Word := 1#32 <<< m
      cases hbm : y.getLsbD m
      · exact ih (by omega) y (fun j hj => by
          by_cases hjm : j = m
          · subst hjm; exact hbm
          · exact hy j (by omega))
      · let y' : Word := y ^^^ bit
        have hy' : ∀ j, m ≤ j → y'.getLsbD j = false := by
          intro j hj
          by_cases hjm : j = m
          · subst hjm
            have hbitm : bit.getLsbD j = true := by
              simp only [bit, BitVec.getLsbD_shiftLeft, show j < 32 by omega, decide_true,
                Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self,
                BitVec.getLsbD_one, Bool.and_true]; decide
            simp only [y', BitVec.getLsbD_xor, hbm, hbitm, Bool.xor_self]
          · have hbz : bit.getLsbD j = false := by
              by_cases hj32 : j < 32
              · simp only [bit, BitVec.getLsbD_shiftLeft, hj32, decide_true, Bool.true_and,
                  show ¬ (j < m) by omega, decide_false, Bool.not_false, BitVec.getLsbD_one]
                exact decide_eq_false (by omega)
              · exact BitVec.getLsbD_of_ge bit j (by omega)
            simp only [y', BitVec.getLsbD_xor, hy j (by omega), hbz, Bool.false_xor]
        have hy_eq : y = (y' ^^^ bit) := by
          simp only [y', BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        rw [hy_eq, hfx, hgx, ih (by omega) y' hy', hbasis ⟨m, by omega⟩]
  intro x
  exact hrec 32 (Nat.le_refl 32) x (fun j hj => BitVec.getLsbD_of_ge x j hj)

/-- `bigSigma0` is strictly `F_2`-linear. -/
theorem bigSigma0_xor (u v : Word) : bigSigma0 (u ^^^ v) = (bigSigma0 u ^^^ bigSigma0 v) := by
  unfold bigSigma0
  rw [rotateRight_xor, rotateRight_xor, rotateRight_xor]; ac_rfl

/-- `smallSigma1` is strictly `F_2`-linear. -/
theorem smallSigma1_xor (u v : Word) :
    smallSigma1 (u ^^^ v) = (smallSigma1 u ^^^ smallSigma1 v) := by
  unfold smallSigma1
  rw [rotateRight_xor, rotateRight_xor, ushiftRight_xor]; ac_rfl

private def bigSigma0Sq (x : Word) : Word :=
  BitVec.rotateRight x 4 ^^^ BitVec.rotateRight x 26 ^^^ BitVec.rotateRight x 12

private def bigSigma0Quad (x : Word) : Word :=
  BitVec.rotateRight x 8 ^^^ BitVec.rotateRight x 20 ^^^ BitVec.rotateRight x 24

/-- Explicit `O(1)` 2-sided inverse of `bigSigma0` via Frobenius (`bigSigma0^[8] x = rotr x 8`). -/
def bigSigma0Inv (x : Word) : Word :=
  BitVec.rotateRight (bigSigma0Quad (bigSigma0Sq (bigSigma0 x))) 24

private theorem bigSigma0Inv_xor (u v : Word) :
    bigSigma0Inv (u ^^^ v) = (bigSigma0Inv u ^^^ bigSigma0Inv v) := by
  have hsq : ∀ a b, bigSigma0Sq (a ^^^ b) = (bigSigma0Sq a ^^^ bigSigma0Sq b) := by
    intro a b; unfold bigSigma0Sq; simp only [rotateRight_xor]; ac_rfl
  have hqd : ∀ a b, bigSigma0Quad (a ^^^ b) = (bigSigma0Quad a ^^^ bigSigma0Quad b) := by
    intro a b; unfold bigSigma0Quad; simp only [rotateRight_xor]; ac_rfl
  unfold bigSigma0Inv
  rw [bigSigma0_xor, hsq, hqd, rotateRight_xor]

theorem bigSigma0_bigSigma0Inv (x : Word) : bigSigma0 (bigSigma0Inv x) = x :=
  f2_linear_eq_of_basis (fun u => bigSigma0 (bigSigma0Inv u)) id
    (by decide) rfl
    (fun u v => by rw [bigSigma0Inv_xor, bigSigma0_xor])
    (fun _ _ => rfl)
    (by decide) x

theorem bigSigma0Inv_bigSigma0 (x : Word) : bigSigma0Inv (bigSigma0 x) = x :=
  f2_linear_eq_of_basis (fun u => bigSigma0Inv (bigSigma0 u)) id
    (by decide) rfl
    (fun u v => by rw [bigSigma0_xor, bigSigma0Inv_xor])
    (fun _ _ => rfl)
    (by decide) x

private def qPoly (x : Word) : Word :=
  x ^^^ BitVec.rotateRight x 1 ^^^ BitVec.rotateRight x 13 ^^^ BitVec.rotateRight x 14 ^^^
    BitVec.rotateRight x 15 ^^^ BitVec.rotateRight x 16 ^^^ BitVec.rotateRight x 17 ^^^
    BitVec.rotateRight x 18 ^^^ BitVec.rotateRight x 19 ^^^ BitVec.rotateRight x 20 ^^^
    BitVec.rotateRight x 21

private def qPoly2 (x : Word) : Word :=
  BitVec.rotateRight x 4 ^^^ BitVec.rotateRight x 6 ^^^ BitVec.rotateRight x 8 ^^^
    BitVec.rotateRight x 10 ^^^ BitVec.rotateRight x 26 ^^^ BitVec.rotateRight x 28 ^^^
    BitVec.rotateRight x 30

private def qPoly4 (x : Word) : Word :=
  BitVec.rotateRight x 8 ^^^ BitVec.rotateRight x 12 ^^^ BitVec.rotateRight x 16 ^^^
    BitVec.rotateRight x 24 ^^^ BitVec.rotateRight x 28

private theorem qPoly_xor (u v : Word) : qPoly (u ^^^ v) = (qPoly u ^^^ qPoly v) := by
  unfold qPoly; simp only [rotateRight_xor]; ac_rfl

private theorem qPoly2_xor (u v : Word) : qPoly2 (u ^^^ v) = (qPoly2 u ^^^ qPoly2 v) := by
  unfold qPoly2; simp only [rotateRight_xor]; ac_rfl

private theorem qPoly4_xor (u v : Word) : qPoly4 (u ^^^ v) = (qPoly4 u ^^^ qPoly4 v) := by
  unfold qPoly4; simp only [rotateRight_xor]; ac_rfl

private theorem qPoly_mul_1_add_R (d : Word) :
    qPoly (d ^^^ BitVec.rotateRight d 1) = (d ^^^ bigSigma0 d) :=
  f2_linear_eq_of_basis (fun u => qPoly (u ^^^ BitVec.rotateRight u 1)) (fun u => u ^^^ bigSigma0 u)
    (by decide) (by decide)
    (fun u v => by
      have h1 : (u ^^^ v) ^^^ BitVec.rotateRight (u ^^^ v) 1 =
          ((u ^^^ BitVec.rotateRight u 1) ^^^ (v ^^^ BitVec.rotateRight v 1)) := by
        rw [rotateRight_xor]; ac_rfl
      rw [h1, qPoly_xor])
    (fun u v => by rw [bigSigma0_xor]; ac_rfl)
    (by decide) d

private theorem qPoly_twice (x : Word) : qPoly (qPoly x) = qPoly2 x :=
  f2_linear_eq_of_basis (fun u => qPoly (qPoly u)) qPoly2
    (by decide) (by decide)
    (fun u v => by rw [qPoly_xor, qPoly_xor]) qPoly2_xor (by decide) x

private theorem qPoly2_twice (x : Word) : qPoly2 (qPoly2 x) = qPoly4 x :=
  f2_linear_eq_of_basis (fun u => qPoly2 (qPoly2 u)) qPoly4
    (by decide) (by decide)
    (fun u v => by rw [qPoly2_xor, qPoly2_xor]) qPoly4_xor (by decide) x

private theorem qPoly4_twice (x : Word) : qPoly4 (qPoly4 x) = x :=
  f2_linear_eq_of_basis (fun u => qPoly4 (qPoly4 u)) id
    (by decide) rfl
    (fun u v => by rw [qPoly4_xor, qPoly4_xor]) (fun _ _ => rfl) (by decide) x

/-- **Exact Frobenius Fixed-Point Characterization of `bigSigma0`**:
`bigSigma0 d = d ↔ d = 0#32 ∨ d = 0xffffffff#32`. -/
theorem bigSigma0_fixed_iff (d : Word) :
    bigSigma0 d = d ↔ d = 0#32 ∨ d = 0xffffffff#32 := by
  constructor
  · intro hfix
    have hq0 : qPoly (d ^^^ BitVec.rotateRight d 1) = 0#32 := by
      rw [qPoly_mul_1_add_R, hfix, BitVec.xor_self]
    have hq8 : ∀ u : Word, qPoly u = 0#32 → u = 0#32 := by
      intro u hu
      have h2 : qPoly2 u = 0#32 := by rw [← qPoly_twice, hu]; decide
      have h4 : qPoly4 u = 0#32 := by rw [← qPoly2_twice, h2]; decide
      rw [← qPoly4_twice u, h4]; decide
    have hrot0 : (d ^^^ BitVec.rotateRight d 1) = 0#32 := hq8 _ hq0
    have hstep : ∀ i, i < 31 → d.getLsbD i = d.getLsbD (i + 1) := by
      intro i hi
      have hb := congrArg (fun w : Word => w.getLsbD i) hrot0
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_zero, rotateRight_getLsbD_mod d 1 i (by omega),
        Nat.mod_eq_of_lt (by omega)] at hb
      cases h0 : d.getLsbD i <;> cases h1 : d.getLsbD (i + 1) <;>
        rw [h0, h1] at hb <;> first | rfl | cases hb
    have hall : ∀ i, i < 32 → d.getLsbD i = d.getLsbD 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (hstep k (by omega)).symm.trans (ih (by omega))
    cases h0 : d.getLsbD 0
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [hall i hi, h0, BitVec.getLsbD_zero]
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hff : (0xffffffff#32 : Word).getLsbD i = true := by
        change (BitVec.allOnes 32).getLsbD i = true
        rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
      rw [hall i hi, h0, hff]
  · rintro (rfl | rfl) <;> decide

/-- **Exact Frobenius Anti-Fixed-Point Characterization of `bigSigma0`**:
`bigSigma0 x = ~~~x ↔ x = 0x55555555#32 ∨ x = 0xaaaaaaaa#32`. -/
theorem bigSigma0_comp_iff (x : Word) :
    bigSigma0 x = ~~~x ↔ x = 0x55555555#32 ∨ x = 0xaaaaaaaa#32 := by
  have h55 : bigSigma0 0x55555555#32 = ~~~0x55555555#32 := by decide
  have hnot_xor : ∀ u : Word, ~~~u = (u ^^^ 0xffffffff#32) := by
    intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hff : (0xffffffff#32 : Word).getLsbD i = true := by
      change (BitVec.allOnes 32).getLsbD i = true
      rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, hff,
      Bool.xor_true]
  have hshift : bigSigma0 x = ~~~x ↔ bigSigma0 (x ^^^ 0x55555555#32) = (x ^^^ 0x55555555#32) := by
    rw [bigSigma0_xor, h55, hnot_xor x, hnot_xor 0x55555555#32]
    constructor
    · intro h; rw [h]; ac_rfl
    · intro h
      have h1 := congrArg (fun w => w ^^^ (0x55555555#32 ^^^ 0xffffffff#32)) h
      have hl : (bigSigma0 x ^^^ (0x55555555#32 ^^^ 0xffffffff#32)) ^^^
          (0x55555555#32 ^^^ 0xffffffff#32) = bigSigma0 x := by
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      have hr : (x ^^^ 0x55555555#32) ^^^ (0x55555555#32 ^^^ 0xffffffff#32) =
          (x ^^^ 0xffffffff#32) := by
        rw [BitVec.xor_assoc, ← BitVec.xor_assoc 0x55555555#32, BitVec.xor_self, BitVec.zero_xor]
      rw [hl, hr] at h1; exact h1
  rw [hshift, bigSigma0_fixed_iff]
  constructor
  · rintro (h | h)
    · left
      have h1 := congrArg (fun w => w ^^^ 0x55555555#32) h
      simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using h1
    · right
      have h1 := congrArg (fun w => w ^^^ 0x55555555#32) h
      have hc : (0xffffffff#32 : Word) ^^^ 0x55555555#32 = 0xaaaaaaaa#32 := by decide
      simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, hc] using h1
  · rintro (rfl | rfl)
    · left; decide
    · right; decide

private theorem majority_indep_right_iff' (x y : Word) :
    (∀ z : Word, majority x y z = majority x y 0#32) ↔ x = y := by
  constructor
  · intro h
    have h1 := h 0xffffffff#32
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) h1
    have hff : (0xffffffff#32 : Word).getLsbD i = true := by
      change (BitVec.allOnes 32).getLsbD i = true
      rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hff] at hb
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  · rintro rfl z
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases x.getLsbD i <;> cases z.getLsbD i <;> rfl

/-- **Exact LEFT Compatibility of `R21GenC6`**:
In `R21GenC6` (`c5 = bigSigma0 c6, e9 = 0, e10 = 0xffffffff`), `w10Left` is independent of `a4`
(enabling 64-bit LEFT `O(1)` elimination of `(E17, E18)`) **iff** `c6 = 0#32 ∨ c6 = 0xffffffff#32`. -/
theorem r21GenC6_w10Left_indep_a4_iff (s : R21GenC6) (a1 a2 a3 : Word) :
    (∀ a4 : Word, s.w10Left ⟨a1, a2, a3, a4⟩ = s.w10Left ⟨a1, a2, a3, 0#32⟩) ↔
      s.c6 = 0#32 ∨ s.c6 = 0xffffffff#32 := by
  rw [← bigSigma0_fixed_iff s.c6, eq_comm, ← majority_indep_right_iff' s.c6 (bigSigma0 s.c6)]
  constructor
  · intro h a4
    have h4 := congrArg (fun u => u + a3 - bigSigma0 s.c6) (h a4)
    unfold R21GenC6.w10Left temp2 at h4
    rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel,
      add_sub_cancel_left', add_sub_cancel_left'] at h4
    exact h4
  · intro h a4
    unfold R21GenC6.w10Left temp2; rw [h a4]

/-- Flipping MSB bit `31` of `u` always changes `smallSigma1 u`. -/
theorem smallSigma1_xor_msb_ne (u : Word) :
    smallSigma1 (u ^^^ 0x80000000#32) ≠ smallSigma1 u := by
  intro h
  have h1 : smallSigma1 0x80000000#32 = 0#32 := by
    have h0 := congrArg (fun w => w ^^^ smallSigma1 u) h
    rw [smallSigma1_xor, BitVec.xor_comm (smallSigma1 u), BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero] at h0
    exact h0
  have hne : smallSigma1 0x80000000#32 ≠ 0#32 := by decide
  exact hne h1

private theorem carry_add_one_eq (v : Word) :
    ∀ j, 1 ≤ j → (BitVec.carry j v 1#32 false = true ↔ ∀ i, i < j → v.getLsbD i = true) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    rw [BitVec.carry_succ]
    cases m with
    | zero =>
      have h10 : (1#32 : Word).getLsbD 0 = true := by decide
      rw [BitVec.carry_zero, h10]
      cases hv0 : v.getLsbD 0
      · constructor
        · intro h; cases h
        · intro h; have := h 0 (by decide); rw [hv0] at this; cases this
      · constructor
        · intro _ i hi; rw [show i = 0 by omega]; exact hv0
        · intro _; rfl
    | succ k =>
      have h1 : (1#32 : Word).getLsbD (k + 1) = false := by
        rw [BitVec.getLsbD_one]; exact decide_eq_false (by omega)
      rw [h1]
      have hat : ∀ b c : Bool, Bool.atLeastTwo b false c = (b && c) := by
        intro b c; cases b <;> cases c <;> rfl
      rw [hat, Bool.and_eq_true, ih (by omega)]
      constructor
      · rintro ⟨hv, hprev⟩ i hi
        by_cases heq : i = k + 1
        · subst heq; exact hv
        · exact hprev i (by omega)
      · intro h
        exact ⟨h (k + 1) (by omega), fun i hi => h i (by omega)⟩

private theorem add_one_xor_eq_mask (v : Word) :
    ∃ t : Fin 32, (v + 1#32) ^^^ v = (0xffffffff#32 : Word) >>> t.val := by
  have hbuild : ∀ m, m < 32 → (∀ i, i < m → v.getLsbD i = true) →
      (m = 31 ∨ v.getLsbD m = false) →
      (v + 1#32) ^^^ v = (0xffffffff#32 : Word) >>> (31 - m) := by
    intro m hm hpre hstop
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hj, BitVec.getLsbD_ushiftRight]
    have hlhs : ((v.getLsbD j ^^ ((1#32 : Word).getLsbD j ^^ BitVec.carry j v 1#32 false)) ^^
        v.getLsbD j) = ((1#32 : Word).getLsbD j ^^ BitVec.carry j v 1#32 false) := by
      cases v.getLsbD j <;> cases (1#32 : Word).getLsbD j <;>
        cases BitVec.carry j v 1#32 false <;> rfl
    rw [hlhs]
    have hrhs : (0xffffffff#32 : Word).getLsbD (31 - m + j) = decide (j ≤ m) := by
      change (BitVec.allOnes 32).getLsbD (31 - m + j) = decide (j ≤ m)
      rw [BitVec.getLsbD_allOnes]
      by_cases hjm : j ≤ m
      · simp only [decide_eq_true hjm, show 31 - m + j < 32 by omega, decide_true]
      · simp only [decide_eq_false hjm, show ¬ (31 - m + j < 32) by omega, decide_false]
    rw [hrhs]
    cases j with
    | zero =>
      simp only [BitVec.getLsbD_one, decide_true, Bool.and_true, BitVec.carry_zero,
        Bool.xor_false, Nat.zero_le]; decide
    | succ k =>
      have h1 : (1#32 : Word).getLsbD (k + 1) = false := by
        rw [BitVec.getLsbD_one]; exact decide_eq_false (by omega)
      rw [h1, Bool.false_xor]
      by_cases hkm : k + 1 ≤ m
      · rw [decide_eq_true hkm,
          (carry_add_one_eq v (k + 1) (by omega)).mpr (fun i hi => hpre i (by omega))]
      · rw [decide_eq_false hkm]
        cases hc : BitVec.carry (k + 1) v 1#32 false
        · rfl
        · have hall := (carry_add_one_eq v (k + 1) (by omega)).mp hc
          rcases hstop with rfl | hfalse
          · omega
          · have ht := hall m (by omega); rw [hfalse] at ht; cases ht
  have hex : ∀ r, 1 ≤ r → r ≤ 32 → (∀ i, i < 32 - r → v.getLsbD i = true) →
      ∃ m, m < 32 ∧ (∀ i, i < m → v.getLsbD i = true) ∧ (m = 31 ∨ v.getLsbD m = false) := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r' ih =>
      intro _ hr hpre
      by_cases hr0 : r' = 0
      · subst hr0; exact ⟨31, by decide, hpre, Or.inl rfl⟩
      · cases hm : v.getLsbD (32 - (r' + 1))
        · exact ⟨32 - (r' + 1), by omega, hpre, Or.inr hm⟩
        · exact ih (by omega) (by omega) (fun i hi => by
            by_cases heq : i = 32 - (r' + 1)
            · subst heq; exact hm
            · exact hpre i (by omega))
  obtain ⟨m, hm, hpre, hstop⟩ := hex 32 (by decide) (Nat.le_refl 32) (fun _ h => by omega)
  exact ⟨⟨31 - m, by omega⟩, hbuild m hm hpre hstop⟩

/-- Adding `1` always changes `smallSigma1 v` (for every `v : Word`). -/
theorem smallSigma1_add_one_ne (v : Word) : smallSigma1 (v + 1#32) ≠ smallSigma1 v := by
  have hall : ∀ t : Fin 32, smallSigma1 ((0xffffffff#32 : Word) >>> t.val) ≠ 0#32 := by decide
  intro h
  obtain ⟨t, ht⟩ := add_one_xor_eq_mask v
  have h0 : smallSigma1 ((v + 1#32) ^^^ v) = 0#32 := by
    rw [smallSigma1_xor, h, BitVec.xor_self]
  rw [ht] at h0; exact hall t h0

/-- Adding `1#32 <<< m` (`m < 4`) always changes `smallSigma1 v` (for every `v : Word`). -/
theorem smallSigma1_add_pow2_ne (v : Word) (m : Nat) (hm : m < 4) :
    smallSigma1 (v + (1#32 <<< m)) ≠ smallSigma1 v := by
  have hall : ∀ m' : Fin 4, ∀ t : Fin 32,
      smallSigma1 (((0xffffffff#32 : Word) >>> t.val) <<< m'.val) ≠ 0#32 := by decide
  have hshift : (v + (1#32 <<< m)) ^^^ v = (((v >>> m) + 1#32) ^^^ (v >>> m)) <<< m := by
    have hcar : ∀ j, j ≤ 32 →
        BitVec.carry j v (1#32 <<< m) false =
          if j < m then false else BitVec.carry (j - m) (v >>> m) 1#32 false := by
      intro j
      induction j with
      | zero =>
        intro _
        by_cases h0 : 0 < m
        · simp [h0, BitVec.carry_zero]
        · simp [h0, BitVec.carry_zero]
      | succ k ih =>
        intro hk
        rw [BitVec.carry_succ, ih (by omega)]
        by_cases hkm : k < m
        · have hb : (1#32 <<< m : Word).getLsbD k = false := by
            simp only [BitVec.getLsbD_shiftLeft, show k < 32 by omega, decide_true, Bool.true_and,
              hkm, Bool.not_true, Bool.false_and]
          rw [ite_eq_left hkm, hb]
          by_cases hkm1 : k + 1 < m
          · rw [ite_eq_left hkm1]; cases v.getLsbD k <;> rfl
          · rw [ite_eq_right hkm1, show k + 1 - m = 0 by omega, BitVec.carry_zero]
            cases v.getLsbD k <;> rfl
        · rw [ite_eq_right hkm, ite_eq_right (by omega),
            show k + 1 - m = (k - m) + 1 by omega, BitVec.carry_succ, BitVec.getLsbD_ushiftRight,
            show m + (k - m) = k by omega]
          have hb : (1#32 <<< m : Word).getLsbD k = (1#32 : Word).getLsbD (k - m) := by
            simp only [BitVec.getLsbD_shiftLeft, show k < 32 by omega, decide_true, Bool.true_and,
              hkm, decide_false, Bool.not_false]
          rw [hb]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hj]
    have hcancel : ∀ a b c : Bool, ((a ^^ (b ^^ c)) ^^ a) = (b ^^ c) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    rw [hcancel, hcar j (by omega)]
    by_cases hjm : j < m
    · rw [ite_eq_left hjm, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      simp [hj, hjm]
    · rw [ite_eq_right hjm, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      simp only [hj, decide_true, Bool.true_and, hjm, decide_false, Bool.not_false,
        BitVec.getLsbD_xor, BitVec.getLsbD_add (show j - m < 32 by omega)]
      rw [hcancel]
  intro h
  obtain ⟨t, ht⟩ := add_one_xor_eq_mask (v >>> m)
  have h0 : smallSigma1 ((v + (1#32 <<< m)) ^^^ v) = 0#32 := by
    rw [smallSigma1_xor, h, BitVec.xor_self]
  rw [hshift, ht] at h0
  exact hall ⟨m, hm⟩ t h0

/-- Adding `1` always changes `bigSigma0 v` on the top 16 bits. -/
theorem bigSigma0_add_one_hi16_ne (v : Word) :
    (bigSigma0 (v + 1#32)) >>> 16 ≠ (bigSigma0 v) >>> 16 := by
  have hall : ∀ t : Fin 32, (bigSigma0 ((0xffffffff#32 : Word) >>> t.val)) >>> 16 ≠ 0#32 := by
    decide
  intro h
  obtain ⟨t, ht⟩ := add_one_xor_eq_mask v
  have h0 : (bigSigma0 ((v + 1#32) ^^^ v)) >>> 16 = 0#32 := by
    rw [bigSigma0_xor, ushiftRight_xor, h, BitVec.xor_self]
  rw [ht] at h0; exact hall t h0

/-! ## Section 2: Angle 1 — Partial-Bit Unfreezing of `a8` (`lowEq k a8 c6` & `hiEq`) -/

private theorem lowEq_mono {k m : Nat} {x y : Word} (hkm : m ≤ k) (h : lowEq k x y) :
    lowEq m x y := fun i hi => h i (by omega)

private theorem lowEq_symm {k : Nat} {x y : Word} (h : lowEq k x y) : lowEq k y x :=
  fun i hi => (h i hi).symm

private theorem lowEq_trans {k : Nat} {x y z : Word} (h1 : lowEq k x y) (h2 : lowEq k y z) :
    lowEq k x z := fun i hi => (h1 i hi).trans (h2 i hi)

private theorem lowEq_add' {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a + c) (b + d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_add hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem lowEq_sub' {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a - c) (b - d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_sub hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem majority_lowEq_mid_eq_const {k : Nat} {x y z : Word} (h : lowEq k x z) :
    lowEq k (majority x y z) z := by
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h i hi]
  cases z.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- **Positive Partial-Bit Propagation (`a9`)**:
Pinning only the low `k` bits of `a8` to `c.c6` keeps the low `k` bits of `a9` 100% independent
of `a7` with ZERO carry leak! -/
theorem a9_lowEq_indep_a7 (c : Config) (k : Nat) (a7 a8 a11 a12 a13 : Word)
    (h8 : lowEq k a8 c.c6) :
    lowEq k (a9 c ⟨a7, a8, a11, a12, a13⟩) (a9 c ⟨0#32, a8, a11, a12, a13⟩) := by
  unfold a9 temp2
  have hm1 : lowEq k (majority a8 a7 c.c6) c.c6 := majority_lowEq_mid_eq_const h8
  have hm0 : lowEq k (majority a8 0#32 c.c6) c.c6 := majority_lowEq_mid_eq_const h8
  exact lowEq_sub' (lowEq_add' (lowEq_refl k _) (lowEq_trans hm1 (lowEq_symm hm0))) (lowEq_refl k _)

/-- `bigSigma0` shrinks a `lowEq k` band by at most `22` bits (`22 ≤ k ≤ 32`). -/
theorem bigSigma0_lowEq_shift22 {k : Nat} {x y : Word} (hlo : 22 ≤ k) (hhi : k ≤ 32)
    (h : lowEq k x y) : lowEq (k - 22) (bigSigma0 x) (bigSigma0 y) := by
  intro i hi
  have hi32 : i < 32 := by omega
  simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ i hi32,
    Nat.mod_eq_of_lt (show i + 2 < 32 by omega),
    Nat.mod_eq_of_lt (show i + 13 < 32 by omega),
    Nat.mod_eq_of_lt (show i + 22 < 32 by omega)]
  rw [h (i + 2) (by omega), h (i + 13) (by omega), h (i + 22) (by omega)]

/-- **Positive Partial-Bit Propagation (`a10`)**:
For `22 ≤ k ≤ 32`, if `lowEq k a8 c.c6` and `lowEq (k - 22) c.c5 (bigSigma0 c.c6)`, then `a10`
preserves `k - 22` low bits completely independent of `a7`! -/
theorem a10_lowEq_indep_a7 (c : Config) (k : Nat) (hklo : 22 ≤ k) (hkhi : k ≤ 32)
    (a7 a8 a11 a12 a13 : Word)
    (h8 : lowEq k a8 c.c6) (h5 : lowEq (k - 22) c.c5 (bigSigma0 c.c6)) :
    lowEq (k - 22) (a10 c ⟨a7, a8, a11, a12, a13⟩) (a10 c ⟨0#32, a8, a11, a12, a13⟩) := by
  have ha9_c6 : ∀ u : Word, lowEq (k - 22) (a9 c ⟨u, a8, a11, a12, a13⟩) c.c6 := by
    intro u
    unfold a9 temp2
    have hs0 : lowEq (k - 22) (bigSigma0 a8) c.c5 :=
      lowEq_trans (bigSigma0_lowEq_shift22 hklo hkhi h8) (lowEq_symm h5)
    have hmaj : lowEq (k - 22) (majority a8 u c.c6) c.c6 :=
      lowEq_mono (by omega) (majority_lowEq_mid_eq_const h8)
    have hsub := lowEq_sub' (lowEq_add' hs0 hmaj) (lowEq_refl (k - 22) c.c5)
    rwa [add_sub_cancel_left'] at hsub
  have hs0_a9 : lowEq (k - 22) (bigSigma0 (a9 c ⟨a7, a8, a11, a12, a13⟩))
      (bigSigma0 (a9 c ⟨0#32, a8, a11, a12, a13⟩)) :=
    bigSigma0_lowEq_shift22 hklo hkhi (a9_lowEq_indep_a7 c k a7 a8 a11 a12 a13 h8)
  have hm_a10 : ∀ u : Word, lowEq (k - 22) (majority (a9 c ⟨u, a8, a11, a12, a13⟩) a8 u) c.c6 := by
    intro u i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      ha9_c6 u i hi, h8 i (by omega)]
    cases c.c6.getLsbD i <;> cases u.getLsbD i <;> rfl
  unfold a10 temp2
  exact lowEq_sub' (lowEq_add' hs0_a9 (lowEq_trans (hm_a10 a7) (lowEq_symm (hm_a10 0#32))))
    (lowEq_refl (k - 22) c.c6)

private theorem majority_flip_single_bit (c6 : Word) (m : Nat) (hm : m < 32) :
    majority (c6 ^^^ (1#32 <<< m)) (1#32 <<< m) c6 =
      majority (c6 ^^^ (1#32 <<< m)) 0#32 c6 + (1#32 <<< m) := by
  let bit : Word := 1#32 <<< m
  have hbit_self : bit.getLsbD m = true := by
    simp only [bit, BitVec.getLsbD_shiftLeft, hm, decide_true, Bool.true_and,
      Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self, BitVec.getLsbD_one,
      Bool.and_true]; decide
  have hbit_ne : ∀ j, j < 32 → j ≠ m → bit.getLsbD j = false := by
    intro j hj hne
    simp only [bit, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, BitVec.getLsbD_one]
    by_cases hlt : j < m
    · simp [hlt]
    · simp [hlt, show j - m ≠ 0 by omega]
  have hdisj : (majority (c6 ^^^ bit) 0#32 c6 &&& bit) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    by_cases hjm : j = m
    · subst hjm; rw [hbit_self]; cases c6.getLsbD j <;> rfl
    · rw [hbit_ne j hj hjm]; simp
  have hor : majority (c6 ^^^ bit) bit c6 = (majority (c6 ^^^ bit) 0#32 c6 ||| bit) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [majority, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_zero]
    by_cases hjm : j = m
    · subst hjm; rw [hbit_self]; cases c6.getLsbD j <;> rfl
    · rw [hbit_ne j hj hjm]; cases c6.getLsbD j <;> rfl
  rw [hor, ← BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]

private theorem add_bit_carry_zero (x : Word) (m : Nat) (hm : m < 32) :
    ∀ j, j ≤ m → BitVec.carry j x (1#32 <<< m) false = false := by
  intro j
  induction j with
  | zero => intro _; exact BitVec.carry_zero
  | succ k ih =>
    intro hk
    rw [BitVec.carry_succ, ih (by omega)]
    have hbz : (1#32 <<< m : Word).getLsbD k = false := by
      simp only [BitVec.getLsbD_shiftLeft, show k < 32 by omega, decide_true, Bool.true_and,
        show k < m by omega, decide_true, Bool.not_true, Bool.false_and]
    rw [hbz]; simp

/-- **Angle 1 Obstruction (`k = 22`)**:
For EVERY `c : Config`, freeing bit `22` of `a8` (`lowEq 22 a8 c.c6`) flips bit `0` of
`bigSigma0 (a9)` when `a7` flips bit `22` — zero clean low bits survive `bigSigma0`! -/
theorem lowEq22_bigSigma0_a9_flips_bit0 (c : Config) (a11 a12 a13 : Word) :
    let a8 : Word := c.c6 ^^^ (1#32 <<< 22)
    lowEq 22 a8 c.c6 ∧
      (bigSigma0 (a9 c ⟨1#32 <<< 22, a8, a11, a12, a13⟩)).getLsbD 0 ≠
        (bigSigma0 (a9 c ⟨0#32, a8, a11, a12, a13⟩)).getLsbD 0 := by
  dsimp only
  let bit22 : Word := 1#32 <<< 22
  let a8 : Word := c.c6 ^^^ bit22
  refine ⟨?_, ?_⟩
  · intro i hi
    have hbz : (1#32 <<< 22 : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
        hi, Bool.not_true, Bool.false_and]
    rw [BitVec.getLsbD_xor, hbz, Bool.xor_false]
  · have ha9 : a9 c ⟨bit22, a8, a11, a12, a13⟩ = a9 c ⟨0#32, a8, a11, a12, a13⟩ + bit22 := by
      unfold a9 temp2
      rw [majority_flip_single_bit c.c6 22 (by decide)]
      have halg : ∀ u v w d : Word, u + (v + d) - w = (u + v - w) + d := by
        intro u v w d; simp only [BitVec.sub_eq_add_neg]; ac_rfl
      exact halg _ _ _ _
    let x := a9 c ⟨0#32, a8, a11, a12, a13⟩
    rw [ha9]
    change (bigSigma0 (x + bit22)).getLsbD 0 ≠ (bigSigma0 x).getLsbD 0
    have hlow : lowEq 22 (x + bit22) x := by
      have h0 : lowEq 22 bit22 0#32 := by
        intro i hi
        simp only [bit22, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true,
          Bool.true_and, hi, Bool.not_true, Bool.false_and, BitVec.getLsbD_zero]
      have hadd := lowEq_add' (lowEq_refl 22 x) h0
      rwa [BitVec.add_zero] at hadd
    have hb22 : (x + bit22).getLsbD 22 = !(x.getLsbD 22) := by
      rw [BitVec.getLsbD_add (by decide), add_bit_carry_zero x 22 (by decide) 22 (Nat.le_refl 22)]
      have h1 : bit22.getLsbD 22 = true := by decide
      rw [h1, Bool.xor_false, Bool.xor_true]
    simp only [bigSigma0, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ 0 (by decide),
      hlow 2 (by decide), hlow 13 (by decide), hb22]
    cases x.getLsbD 2 <;> cases x.getLsbD 13 <;> cases x.getLsbD 22 <;> decide

/-- **Angle 1 High-Bit Obstruction (`hiEq 31`)**:
Even pinning ALL 31 high bits `1..31` of `a8` (`a8 = c.c6 ^^^ 1#32`) breaks high-16-bit
invariance of `bigSigma0 (a9)` for EVERY `c : Config`! -/
theorem hiEq31_bigSigma0_a9_breaks_hi16 (c : Config) (a11 a12 a13 : Word) :
    let a8 : Word := c.c6 ^^^ 1#32
    a8 >>> 1 = c.c6 >>> 1 ∧
      (bigSigma0 (a9 c ⟨1#32, a8, a11, a12, a13⟩)) >>> 16 ≠
        (bigSigma0 (a9 c ⟨0#32, a8, a11, a12, a13⟩)) >>> 16 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    have h1 : (1#32 : Word).getLsbD (1 + i) = false := by
      rw [BitVec.getLsbD_one]; exact decide_eq_false (by omega)
    rw [h1, Bool.xor_false]
  · have ha9 : a9 c ⟨1#32, c.c6 ^^^ 1#32, a11, a12, a13⟩ =
        a9 c ⟨0#32, c.c6 ^^^ 1#32, a11, a12, a13⟩ + 1#32 := by
      unfold a9 temp2
      have hm := majority_flip_single_bit c.c6 0 (by decide)
      simp only [show (1#32 : Word) <<< 0 = 1#32 by decide] at hm
      rw [hm]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [ha9]
    exact bigSigma0_add_one_hi16_ne _

/-- **Angle 1 `smallSigma1` Barrier (`k = 31`)**:
Even at `k = 31` (only 1 free bit in `a8`, clean `a10` band `0..8`), bit `31` of `a9` rotates via
`bigSigma0` to bit `18`, and adding `1#32 <<< 18` ALWAYS breaks `lowEq 2` after `smallSigma1`
for EVERY `x : Word`! -/
theorem smallSigma1_add_bit18_breaks_lowEq2 (x : Word) :
    ¬ lowEq 2 (smallSigma1 (x + (1#32 <<< 18))) (smallSigma1 x) := by
  intro hlow
  let b18 : Word := 1#32 <<< 18
  have hlow18 : lowEq 18 (x + b18) x := by
    have h0 : lowEq 18 b18 0#32 := by
      intro i hi
      simp only [b18, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
        hi, Bool.not_true, Bool.false_and, BitVec.getLsbD_zero]
    have hadd := lowEq_add' (lowEq_refl 18 x) h0
    rwa [BitVec.add_zero] at hadd
  have hc18 : BitVec.carry 18 x b18 false = false :=
    add_bit_carry_zero x 18 (by decide) 18 (Nat.le_refl 18)
  have hb18_t : b18.getLsbD 18 = true := by decide
  have hb19_f : b18.getLsbD 19 = false := by decide
  have hb20_f : b18.getLsbD 20 = false := by decide
  have hc19 : BitVec.carry 19 x b18 false = x.getLsbD 18 := by
    rw [BitVec.carry_succ, hc18, hb18_t]; cases x.getLsbD 18 <;> rfl
  cases hx18 : x.getLsbD 18
  · -- `x[18] = false`: carry 19 = false, carry 20 = false, so bit 18 flips while bits 11, 20 stay equal -> bit 1 of smallSigma1 flips!
    have h1 := hlow 1 (by decide)
    have hc20 : BitVec.carry 20 x b18 false = false := by
      rw [BitVec.carry_succ, hc19, hx18, hb19_f]; cases x.getLsbD 19 <;> rfl
    have hbit18 : (x + b18).getLsbD 18 = true := by
      rw [BitVec.getLsbD_add (by decide), hc18, hx18, hb18_t]; rfl
    have hbit20 : (x + b18).getLsbD 20 = x.getLsbD 20 := by
      rw [BitVec.getLsbD_add (by decide), hc20, hb20_f]; simp
    have hbit11 : (x + b18).getLsbD 11 = x.getLsbD 11 := hlow18 11 (by decide)
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ 1 (by decide), Nat.reduceAdd, Nat.reduceMod] at h1
    rw [hbit18, hbit20, hbit11, hx18] at h1
    cases h20 : x.getLsbD 20 <;> cases h11 : x.getLsbD 11 <;> rw [h20, h11] at h1 <;> cases h1
  · -- `x[18] = true`: carry 19 = true, so bit 19 flips while bits 10, 17 stay equal -> bit 0 of smallSigma1 flips!
    have h0 := hlow 0 (by decide)
    have hbit19 : (x + b18).getLsbD 19 = !(x.getLsbD 19) := by
      rw [BitVec.getLsbD_add (by decide), hc19, hx18, hb19_f]; simp
    have hbit17 : (x + b18).getLsbD 17 = x.getLsbD 17 := hlow18 17 (by decide)
    have hbit10 : (x + b18).getLsbD 10 = x.getLsbD 10 := hlow18 10 (by decide)
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ 0 (by decide), Nat.reduceAdd, Nat.reduceMod] at h0
    rw [hbit19, hbit17, hbit10] at h0
    cases h17 : x.getLsbD 17 <;> cases h19 : x.getLsbD 19 <;> cases h10 : x.getLsbD 10 <;>
      rw [h17, h19, h10] at h0 <;> cases h0

/-! ### Exact `rfl` Word-Evaluation Helpers for Round 21 -/

private theorem w11_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 11 = impliedWord (c.coeff 11)
      ⟨R.a11, a10 c R, a9 c R, R.a8, R.a7, c.c6, c.c5, L.a4⟩ R.a12 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w12_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 12 = impliedWord (c.coeff 12)
      ⟨R.a12, R.a11, a10 c R, a9 c R, R.a8, R.a7, c.c6, c.c5⟩ R.a13 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w13_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 13 = impliedWord (c.coeff 13)
      ⟨R.a13, R.a12, R.a11, a10 c R, a9 c R, R.a8, R.a7, c.c6⟩ (historyOf c.target).x7 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w14_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 14 = impliedWord (c.coeff 14)
      ⟨(historyOf c.target).x7, R.a13, R.a12, R.a11, a10 c R, a9 c R, R.a8, R.a7⟩
      (historyOf c.target).x6 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w15_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 15 = impliedWord (c.coeff 15)
      ⟨(historyOf c.target).x6, (historyOf c.target).x7, R.a13, R.a12, R.a11, a10 c R, a9 c R, R.a8⟩
      (historyOf c.target).x5 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w16_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 16 = impliedWord (c.coeff 16)
      ⟨(historyOf c.target).x5, (historyOf c.target).x6, (historyOf c.target).x7,
        R.a13, R.a12, R.a11, a10 c R, a9 c R⟩ (historyOf c.target).x4 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w17_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 17 = impliedWord (c.coeff 17)
      ⟨(historyOf c.target).x4, (historyOf c.target).x5, (historyOf c.target).x6,
        (historyOf c.target).x7, R.a13, R.a12, R.a11, a10 c R⟩ (historyOf c.target).x3 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w18_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 18 = impliedWord (c.coeff 18)
      ⟨(historyOf c.target).x3, (historyOf c.target).x4, (historyOf c.target).x5,
        (historyOf c.target).x6, (historyOf c.target).x7, R.a13, R.a12, R.a11⟩
      (historyOf c.target).x2 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w19_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 19 = impliedWord (c.coeff 19)
      ⟨(historyOf c.target).x2, (historyOf c.target).x3, (historyOf c.target).x4,
        (historyOf c.target).x5, (historyOf c.target).x6, (historyOf c.target).x7, R.a13, R.a12⟩
      (historyOf c.target).x1 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

private theorem w20_r21 (c : Config) (h21 : c.rounds = 21) (L : LeftVars) (R : RightVars) :
    w c L R 20 = impliedWord (c.coeff 20)
      ⟨(historyOf c.target).x1, (historyOf c.target).x2, (historyOf c.target).x3,
        (historyOf c.target).x4, (historyOf c.target).x5, (historyOf c.target).x6,
        (historyOf c.target).x7, R.a13⟩ (historyOf c.target).x0 := by
  rcases c with ⟨rounds, coeff, initial, target, c5, c6⟩; subst h21; rfl

/-! ## Section 3: Angle 3 — Alternating `c6 = 0x55555555#32` Dual-Elimination Family `AltC6_21` -/

/-- Round-21 `Step21FullSeparable` configuration at the unique alternating complement point
`c6 = 0x55555555#32`, `c5 = 0xaaaaaaaa#32 = ~~~c6 = bigSigma0 c6`. -/
def altC6Config (coeff : Nat → Word) (initial target : State) : Config :=
  ⟨21, coeff, initial, target, 0xaaaaaaaa#32, 0x55555555#32⟩

/-- `128`-bit RIGHT slice `a8 = 0x55555555#32` with `(a7, a11, a12, a13)` completely free. -/
def mkAltR (a7 a11 a12 a13 : Word) : RightVars :=
  ⟨a7, 0x55555555#32, a11, a12, a13⟩

theorem altC6_a9_eq (coeff : Nat → Word) (initial target : State) (a7 a11 a12 a13 : Word) :
    a9 (altC6Config coeff initial target) (mkAltR a7 a11 a12 a13) = 0x55555555#32 := by
  unfold a9 altC6Config mkAltR; dsimp only
  rw [temp2_same_outer]; decide

theorem altC6_a10_eq (coeff : Nat → Word) (initial target : State) (a7 a11 a12 a13 : Word) :
    a10 (altC6Config coeff initial target) (mkAltR a7 a11 a12 a13) = 0xaaaaaaaa#32 := by
  unfold a10
  rw [altC6_a9_eq]
  unfold altC6Config mkAltR; dsimp only
  rw [temp2_same_left]; decide

private theorem altC6_w15_indep_a7 (coeff : Nat → Word) (initial target : State)
    (L : LeftVars) (a7 b7 a11 a12 a13 : Word) :
    w (altC6Config coeff initial target) L (mkAltR a7 a11 a12 a13) 15 =
      w (altC6Config coeff initial target) L (mkAltR b7 a11 a12 a13) 15 := by
  rw [w15_r21 _ rfl, w15_r21 _ rfl, altC6_a9_eq, altC6_a9_eq, altC6_a10_eq, altC6_a10_eq]; rfl

private theorem altC6_w16_indep_a7 (coeff : Nat → Word) (initial target : State)
    (L : LeftVars) (a7 b7 a11 a12 a13 : Word) :
    w (altC6Config coeff initial target) L (mkAltR a7 a11 a12 a13) 16 =
      w (altC6Config coeff initial target) L (mkAltR b7 a11 a12 a13) 16 := by
  rw [w16_r21 _ rfl, w16_r21 _ rfl, altC6_a9_eq, altC6_a9_eq, altC6_a10_eq, altC6_a10_eq]; rfl

private theorem altC6_w17_indep_a7 (coeff : Nat → Word) (initial target : State)
    (L : LeftVars) (a7 b7 a11 a12 a13 : Word) :
    w (altC6Config coeff initial target) L (mkAltR a7 a11 a12 a13) 17 =
      w (altC6Config coeff initial target) L (mkAltR b7 a11 a12 a13) 17 := by
  rw [w17_r21 _ rfl, w17_r21 _ rfl, altC6_a10_eq, altC6_a10_eq]; rfl

private theorem altC6_w19_indep_a7 (coeff : Nat → Word) (initial target : State)
    (L : LeftVars) (a7 b7 a11 a12 a13 : Word) :
    w (altC6Config coeff initial target) L (mkAltR a7 a11 a12 a13) 19 =
      w (altC6Config coeff initial target) L (mkAltR b7 a11 a12 a13) 19 := by
  rw [w19_r21 _ rfl, w19_r21 _ rfl]; rfl

/-- **LEFT `O(1)` 2-Eq Elimination on `AltC6_21` (`64` Free LEFT Bits `(a1, a2)`)**:
Because `0xaaaaaaaa#32 = ~~~0x55555555#32`, `AltC6_21` inherits `free_a3_elim17_18_iff` directly! -/
theorem altC6_left_elim17_18_iff (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a7 a11 a12 a13 : Word)
    (h17 : sigma0Difference (a3 + b2FS (altC6Config coeff initial target) a1 a2) =
      rhs17FS (altC6Config coeff initial target) a1 a2 (mkAltR a7 a11 a12 a13))
    (h18 : sigma0Difference (a4 + b3FS (altC6Config coeff initial target) a1 a2 a3) =
      rhs18FS (altC6Config coeff initial target) a1 a2 a3 (mkAltR a7 a11 a12 a13)) :
    let c := altC6Config coeff initial target
    let R := mkAltR a7 a11 a12 a13
    ((∀ i, i < 21 → word (seedBlock c ⟨a1, a2, a3, a4⟩ R) i = w c ⟨a1, a2, a3, a4⟩ R i) ∧
      state (word (seedBlock c ⟨a1, a2, a3, a4⟩ R)) coeff initial 21 = target) ↔
      (leftPart c 16 ⟨a1, a2, a3, a4⟩ = -rightPart c 16 R ∧
        ∀ i, 19 ≤ i → i < 21 → leftPart c i ⟨a1, a2, a3, a4⟩ = -rightPart c i R) :=
  free_a3_elim17_18_iff (altC6Config coeff initial target) a1 a2 a3 a4
    (mkAltR a7 a11 a12 a13) (by unfold altC6Config; dsimp only; decide)
    (by unfold altC6Config; dsimp only; decide) (by unfold altC6Config; dsimp only; decide) h17 h18

/-- **RIGHT `O(1)` `bigSigma0`-Elimination on `R17` in `AltC6_21` (`96` Free RIGHT Bits `(a11, a12, a13)`)**:
In `w10Right`, `-a7` cancels `+a7` from `temp2 a7 0x55555555 0xaaaaaaaa = bigSigma0 a7 + a7`,
so `R17` depends on `a7` strictly as `-bigSigma0 a7`! -/
theorem altC6_right17_bigSigma0_a7 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    let c := altC6Config coeff initial target
    rightPart c 17 (mkAltR a7 a11 a12 a13) =
      rightPart c 17 (mkAltR 0#32 a11 a12 a13) - bigSigma0 a7 := by
  let c := altC6Config coeff initial target
  have hw10 : Step21FullSeparable.w10Right c (mkAltR a7 a11 a12 a13) =
      Step21FullSeparable.w10Right c (mkAltR 0#32 a11 a12 a13) + bigSigma0 a7 := by
    unfold Step21FullSeparable.w10Right
    rw [altC6_a10_eq, altC6_a9_eq, altC6_a10_eq, altC6_a9_eq]
    have hcomp : (0xaaaaaaaa#32 : Word) = ~~~0x55555555#32 := by decide
    have hmaj : ∀ u : Word, temp2 u 0x55555555#32 0xaaaaaaaa#32 = bigSigma0 u + u := by
      intro u; rw [temp2, hcomp]
      have hm : majority u 0x55555555#32 (~~~0x55555555#32) = u := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          hi, decide_true, Bool.true_and]
        cases u.getLsbD i <;> cases (0x55555555#32 : Word).getLsbD i <;> rfl
      rw [hm]
    have hs0_0 : bigSigma0 0#32 = 0#32 := by decide
    change a11 - temp2 0xaaaaaaaa#32 0x55555555#32 0x55555555#32 - a7 -
        (0x55555555#32 - temp2 a7 0x55555555#32 0xaaaaaaaa#32) - coeff 10 =
      a11 - temp2 0xaaaaaaaa#32 0x55555555#32 0x55555555#32 - 0#32 -
        (0x55555555#32 - temp2 0#32 0x55555555#32 0xaaaaaaaa#32) - coeff 10 + bigSigma0 a7
    rw [hmaj a7, hmaj 0#32, hs0_0, BitVec.add_zero, BitVec.sub_zero, BitVec.sub_zero]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc a11 + -temp2 0xaaaaaaaa#32 0x55555555#32 0x55555555#32 + -a7 +
          (-0x55555555#32 + (bigSigma0 a7 + a7)) + -coeff 10
        = (-a7 + a7) + (a11 + -temp2 0xaaaaaaaa#32 0x55555555#32 0x55555555#32 +
            -0x55555555#32 + -coeff 10 + bigSigma0 a7) := by ac_rfl
      _ = _ := by rw [BitVec.add_left_neg, BitVec.zero_add]
  unfold rightPart; dsimp only
  rw [altC6_w17_indep_a7 coeff initial target _ a7 0#32 a11 a12 a13,
    altC6_w15_indep_a7 coeff initial target _ a7 0#32 a11 a12 a13, hw10]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- **Exact `O(1)` Solution for `a7` on `R17` in `AltC6_21`** via `bigSigma0Inv`. -/
theorem altC6_right17_solveA7_iff (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 T17 : Word) :
    let c := altC6Config coeff initial target
    rightPart c 17 (mkAltR a7 a11 a12 a13) = T17 ↔
      a7 = bigSigma0Inv (rightPart c 17 (mkAltR 0#32 a11 a12 a13) - T17) := by
  dsimp only
  rw [altC6_right17_bigSigma0_a7]
  constructor
  · intro h
    have h1 : rightPart (altC6Config coeff initial target) 17 (mkAltR 0#32 a11 a12 a13) - T17 =
        bigSigma0 a7 := by
      have h2 := BitVec.sub_eq_iff_eq_add.mp h
      rw [h2, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [h1, bigSigma0Inv_bigSigma0]
  · intro h
    rw [h, bigSigma0_bigSigma0Inv]
    let B := rightPart (altC6Config coeff initial target) 17 (mkAltR 0#32 a11 a12 a13)
    change B - (B - T17) = T17
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc B + (-B + T17) = (B + -B) + T17 := by ac_rfl
      _ = T17 := by rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **`R16` Isolates `a7` via `sigma1Sum` in `AltC6_21`** (with `96` free bits `(a11, a12, a13)`). -/
theorem altC6_right16_sigma1Sum_a7 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a12 a13 : Word) :
    let c := altC6Config coeff initial target
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let w14 := w c L0 (mkAltR 0#32 a11 a12 a13) 14
    rightPart c 16 (mkAltR a7 a11 a12 a13) =
      (w c L0 (mkAltR 0#32 a11 a12 a13) 16 + w14 -
        Step21FullSeparable.w9Right c (mkAltR 0#32 a11 a12 a13)) - sigma1Sum (w14 - a7) := by
  let c := altC6Config coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  have hw14 : w c L0 (mkAltR a7 a11 a12 a13) 14 = w c L0 (mkAltR 0#32 a11 a12 a13) 14 - a7 := by
    rw [w14_r21 _ rfl, w14_r21 _ rfl, altC6_a9_eq, altC6_a9_eq, altC6_a10_eq, altC6_a10_eq]
    exact impliedWord_oldest (coeff 14)
      ⟨(historyOf target).x7, a13, a12, a11, 0xaaaaaaaa#32, 0x55555555#32, 0x55555555#32, 0#32⟩
      (historyOf target).x6 a7
  have hw9 : Step21FullSeparable.w9Right c (mkAltR a7 a11 a12 a13) =
      Step21FullSeparable.w9Right c (mkAltR 0#32 a11 a12 a13) - a7 := by
    unfold Step21FullSeparable.w9Right mkAltR; rw [BitVec.sub_zero]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  change w c L0 (mkAltR a7 a11 a12 a13) 16 -
      (smallSigma1 (w c L0 (mkAltR a7 a11 a12 a13) 14) +
        Step21FullSeparable.w9Right c (mkAltR a7 a11 a12 a13)) = _
  rw [altC6_w16_indep_a7 coeff initial target _ a7 0#32 a11 a12 a13, hw14, hw9]
  have halg : ∀ u v y z : Word, u - (smallSigma1 (v - a7) + (y - a7)) =
      (u + v - y) - sigma1Sum (v - a7) := by
    intro u v y _
    simp only [sigma1Sum, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc u + (-smallSigma1 (v + -a7) + (-y + a7))
        = (v + -v) + (u + (-smallSigma1 (v + -a7) + (-y + a7))) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl
  exact halg _ _ _ 0#32

/-- Pin `a12` forcing `e12 = 0` inside `AltC6_21`. -/
def a12PinAlt (a11 : Word) : Word :=
  temp2 a11 0xaaaaaaaa#32 0x55555555#32 - 0x55555555#32

/-- Pinning `e12 = 0` inside `AltC6_21` makes `R19` completely independent of `a7`! -/
theorem altC6_e12_zero_right19_indep_a7 (coeff : Nat → Word) (initial target : State)
    (a7 a11 a13 : Word) :
    let c := altC6Config coeff initial target
    rightPart c 19 (mkAltR a7 a11 (a12PinAlt a11) a13) =
      rightPart c 19 (mkAltR 0#32 a11 (a12PinAlt a11) a13) := by
  let c := altC6Config coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let a12p := a12PinAlt a11
  have he12 : 0x55555555#32 + (a12p - temp2 a11 0xaaaaaaaa#32 0x55555555#32) = 0#32 := by
    let t := temp2 a11 0xaaaaaaaa#32 0x55555555#32
    change 0x55555555#32 + ((t - 0x55555555#32) - t) = 0#32
    simp only [BitVec.sub_eq_add_neg]
    calc 0x55555555#32 + (t + -0x55555555#32 + -t)
        = (0x55555555#32 + -0x55555555#32) + (t + -t) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]
  have hw12 : w c L0 (mkAltR a7 a11 a12p a13) 12 = w c L0 (mkAltR 0#32 a11 a12p a13) 12 := by
    rw [w12_r21 _ rfl, w12_r21 _ rfl, altC6_a9_eq, altC6_a9_eq, altC6_a10_eq, altC6_a10_eq]
    simp only [impliedWord, temp1Base, stateOf, c, altC6Config, mkAltR]
    have he9 : ∀ x, 0xaaaaaaaa#32 + (0x55555555#32 - temp2 0x55555555#32 x 0x55555555#32) = 0#32 := by
      intro x; rw [temp2_same_outer]; decide
    have he10 : ∀ x, 0x55555555#32 + (0xaaaaaaaa#32 - temp2 0x55555555#32 0x55555555#32 x) = 0#32 := by
      intro x; rw [temp2_same_left]; decide
    rw [he12, he9 a7, he9 0#32, he10 a7, he10 0#32, choose_zero, choose_zero]
  change w c L0 (mkAltR a7 a11 a12p a13) 19 -
      (smallSigma1 (w c L0 (mkAltR a7 a11 a12p a13) 17) + w c L0 (mkAltR a7 a11 a12p a13) 12) =
    w c L0 (mkAltR 0#32 a11 a12p a13) 19 -
      (smallSigma1 (w c L0 (mkAltR 0#32 a11 a12p a13) 17) + w c L0 (mkAltR 0#32 a11 a12p a13) 12)
  rw [altC6_w19_indep_a7 coeff initial target _ a7 0#32 a11 a12p a13,
    altC6_w17_indep_a7 coeff initial target _ a7 0#32 a11 a12p a13, hw12]

/-! ### Exact `a11` Lower-Triangularity in `W[16], W[17]` vs `W[15]` Rotation Obstruction -/

/-- `W[16]` is 100% lower-triangular (`lowEq k`, zero rotations!) in `a11` for ALL `c` (`rounds = 21`). -/
theorem w16_lower_triangular_a11 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 a11 a11' a12 a13 : Word) (k : Nat) (h11 : lowEq k a11 a11') :
    lowEq k (w c L ⟨a7, a8, a11, a12, a13⟩ 16) (w c L ⟨a7, a8, a11', a12, a13⟩ 16) := by
  let ht := historyOf c.target
  let a9v := a9 c ⟨a7, a8, a11, a12, a13⟩
  let a10v := a10 c ⟨a7, a8, a11, a12, a13⟩
  rw [w16_r21 c h21, w16_r21 c h21]
  change lowEq k
    (impliedWord (c.coeff 16) ⟨ht.x5, ht.x6, ht.x7, a13, a12, a11, a10v, a9v⟩ ht.x4)
    (impliedWord (c.coeff 16) ⟨ht.x5, ht.x6, ht.x7, a13, a12, a11', a10v, a9v⟩ ht.x4)
  simp only [impliedWord, temp1Base, stateOf, temp2]
  have hf : lowEq k (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13 a12)))
      (a11' + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13 a12))) :=
    lowEq_add' h11 (lowEq_refl k _)
  have hg : lowEq k (a10v + (ht.x7 - (bigSigma0 a13 + majority a13 a12 a11)))
      (a10v + (ht.x7 - (bigSigma0 a13 + majority a13 a12 a11'))) :=
    lowEq_add' (lowEq_refl k _) (lowEq_sub' (lowEq_refl k _)
      (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) h11)))
  have hh : lowEq k (a9v + (a13 - (bigSigma0 a12 + majority a12 a11 a10v)))
      (a9v + (a13 - (bigSigma0 a12 + majority a12 a11' a10v))) :=
    lowEq_add' (lowEq_refl k _) (lowEq_sub' (lowEq_refl k _)
      (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) h11 (lowEq_refl k _))))
  exact lowEq_sub' (lowEq_refl k _)
    (lowEq_add' hh (lowEq_add' (lowEq_add' (lowEq_refl k _) (lowEq_choose (lowEq_refl k _) hf hg))
      (lowEq_refl k _)))

/-- `W[17]` is 100% lower-triangular (`lowEq k`, zero rotations!) in `a11` for ALL `c` (`rounds = 21`). -/
theorem w17_lower_triangular_a11 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 a11 a11' a12 a13 : Word) (k : Nat) (h11 : lowEq k a11 a11') :
    lowEq k (w c L ⟨a7, a8, a11, a12, a13⟩ 17) (w c L ⟨a7, a8, a11', a12, a13⟩ 17) := by
  let ht := historyOf c.target
  let a10v := a10 c ⟨a7, a8, a11, a12, a13⟩
  rw [w17_r21 c h21, w17_r21 c h21]
  change lowEq k
    (impliedWord (c.coeff 17) ⟨ht.x4, ht.x5, ht.x6, ht.x7, a13, a12, a11, a10v⟩ ht.x3)
    (impliedWord (c.coeff 17) ⟨ht.x4, ht.x5, ht.x6, ht.x7, a13, a12, a11', a10v⟩ ht.x3)
  simp only [impliedWord, temp1Base, stateOf, temp2]
  have hg : lowEq k (a11 + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13 a12)))
      (a11' + (ht.x6 - (bigSigma0 ht.x7 + majority ht.x7 a13 a12))) :=
    lowEq_add' h11 (lowEq_refl k _)
  have hh : lowEq k (a10v + (ht.x7 - (bigSigma0 a13 + majority a13 a12 a11)))
      (a10v + (ht.x7 - (bigSigma0 a13 + majority a13 a12 a11'))) :=
    lowEq_add' (lowEq_refl k _) (lowEq_sub' (lowEq_refl k _)
      (lowEq_add' (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) h11)))
  exact lowEq_sub' (lowEq_refl k _)
    (lowEq_add' hh (lowEq_add' (lowEq_add' (lowEq_refl k _)
      (lowEq_choose (lowEq_refl k _) (lowEq_refl k _) hg)) (lowEq_refl k _)))

/-- **Angle 3 `W[15]` Rotation Obstruction (`e15` in `a11`)**:
In `W[15]`, `e15 = a11 + (a15 - temp2 a14 a13 a12)` enters `bigSigma1(e15)`; changing `a11` ONLY
at bit `25` (`lowEq 25 a11 a11'`) ALWAYS flips bit `0` of `bigSigma1(e15)` (`rotr 25` lands on bit 0
while bits `6` and `11` are unchanged). -/
theorem w15_e15_breaks_lowEq_a11 (a11 a12 a13 a14 a15 : Word) :
    let e15 (u : Word) : Word := u + (a15 - temp2 a14 a13 a12)
    lowEq 25 (a11 + (1#32 <<< 25)) a11 ∧
      (bigSigma1 (e15 (a11 + (1#32 <<< 25)))).getLsbD 0 ≠ (bigSigma1 (e15 a11)).getLsbD 0 := by
  let b25 : Word := 1#32 <<< 25
  have hb0 : lowEq 25 b25 0#32 := by
    intro i hi
    simp only [b25, BitVec.getLsbD_shiftLeft, show i < 32 by omega, decide_true, Bool.true_and,
      hi, Bool.not_true, Bool.false_and, BitVec.getLsbD_zero]
  refine ⟨?_, ?_⟩
  · have hadd := lowEq_add' (lowEq_refl 25 a11) hb0
    rwa [BitVec.add_zero] at hadd
  · let x : Word := a11 + (a15 - temp2 a14 a13 a12)
    have hshift : (a11 + b25) + (a15 - temp2 a14 a13 a12) = x + b25 := by
      simp only [x]; ac_rfl
    dsimp only; rw [hshift]
    have hlow : lowEq 25 (x + b25) x := by
      have hadd := lowEq_add' (lowEq_refl 25 x) hb0
      rwa [BitVec.add_zero] at hadd
    have hbit25 : (x + b25).getLsbD 25 = !(x.getLsbD 25) := by
      rw [BitVec.getLsbD_add (by decide), add_bit_carry_zero x 25 (by decide) 25 (Nat.le_refl 25)]
      have h1 : b25.getLsbD 25 = true := by decide
      rw [h1, Bool.xor_false, Bool.xor_true]
    simp only [bigSigma1, BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ 0 (by decide),
      hlow 6 (by decide), hlow 11 (by decide), hbit25]
    cases x.getLsbD 6 <;> cases x.getLsbD 11 <;> cases x.getLsbD 25 <;> decide

/-! ## Section 4: Angle 2 — Universal 4-Edge Spanning-Tree Non-Separability on `{a7, a8, a11, a12, a13}` -/

/-- Exact 4-corner mixed difference `(F R11 - F R10) - (F R01 - F R00)`. -/
def mixDiff (F : RightVars → Word) (R11 R10 R01 R00 : RightVars) : Word :=
  F R11 - F R10 - (F R01 - F R00)

private theorem mixDiff_neg_cancel (C w11 w10 w01 w00 : Word) :
    (C - w11) - (C - w10) - ((C - w01) - (C - w00)) = -(w11 - w10 - (w01 - w00)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc C + -w11 + (-C + w10) + (-C + w01 + (C + -w00))
      = (C + -C) + (-C + C) + (-w11 + w10 + (w01 + -w00)) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]

private theorem mixDiff_add_split (f11 f10 f01 f00 g11 g10 g01 g00 : Word) :
    (f11 - g11) - (f10 - g10) - ((f01 - g01) - (f00 - g00)) =
      (f11 - f10 - (f01 - f00)) - (g11 - g10 - (g01 - g00)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixDiff_const_pair (x1 x0 : Word) : (x1 - x0) - (x1 - x0) = 0#32 :=
  BitVec.sub_self _

private theorem mixDiff_zero_of_add_sep {F : RightVars → Word} {α β : Type}
    (p1 : RightVars → α) (p2 : RightVars → β) (f : α → Word) (g : β → Word)
    (hsep : ∀ R, F R = f (p1 R) + g (p2 R))
    (R11 R10 R01 R00 : RightVars)
    (hp1_1 : p1 R11 = p1 R10) (hp1_0 : p1 R01 = p1 R00)
    (hp2_1 : p2 R11 = p2 R01) (hp2_0 : p2 R10 = p2 R00) :
    mixDiff F R11 R10 R01 R00 = 0#32 := by
  unfold mixDiff
  rw [hsep R11, hsep R10, hsep R01, hsep R00, hp1_1, hp1_0, hp2_1, hp2_0]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc f (p1 R10) + g (p2 R01) + (-f (p1 R10) + -g (p2 R00)) +
        (-f (p1 R00) + -g (p2 R01) + (f (p1 R00) + g (p2 R00)))
      = (f (p1 R10) + -f (p1 R10)) + (-f (p1 R00) + f (p1 R00)) +
          (g (p2 R01) + -g (p2 R01)) + (-g (p2 R00) + g (p2 R00)) := by ac_rfl
    _ = 0#32 := by
      rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg,
        BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]

private theorem w18_r21_indep_a78 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 b7 b8 a11 a12 a13 : Word) :
    w c L ⟨a7, a8, a11, a12, a13⟩ 18 = w c L ⟨b7, b8, a11, a12, a13⟩ 18 := by
  rw [w18_r21 c h21, w18_r21 c h21]

private theorem w20_r21_indep_a78 (c : Config) (h21 : c.rounds = 21) (L : LeftVars)
    (a7 a8 b7 b8 a11 a12 a13 : Word) :
    w c L ⟨a7, a8, a11, a12, a13⟩ 20 = w c L ⟨b7, b8, a11, a12, a13⟩ 20 := by
  rw [w20_r21 c h21, w20_r21 c h21]

private theorem r20_mixDiff_a78_a13 (c : Config) (h21 : c.rounds = 21)
    (a7a a7b a8a a8b a11 a12 a13a a13b : Word) :
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let R11 : RightVars := ⟨a7b, a8b, a11, a12, a13b⟩
    let R10 : RightVars := ⟨a7b, a8b, a11, a12, a13a⟩
    let R01 : RightVars := ⟨a7a, a8a, a11, a12, a13b⟩
    let R00 : RightVars := ⟨a7a, a8a, a11, a12, a13a⟩
    mixDiff (rightPart c 20) R11 R10 R01 R00 =
      -(w c L0 R11 13 - w c L0 R10 13 - (w c L0 R01 13 - w c L0 R00 13)) := by
  dsimp only
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let R11 : RightVars := ⟨a7b, a8b, a11, a12, a13b⟩
  let R10 : RightVars := ⟨a7b, a8b, a11, a12, a13a⟩
  let R01 : RightVars := ⟨a7a, a8a, a11, a12, a13b⟩
  let R00 : RightVars := ⟨a7a, a8a, a11, a12, a13a⟩
  have h20b : w c L0 R11 20 = w c L0 R01 20 := w20_r21_indep_a78 c h21 L0 a7b a8b a7a a8a a11 a12 a13b
  have h20a : w c L0 R10 20 = w c L0 R00 20 := w20_r21_indep_a78 c h21 L0 a7b a8b a7a a8a a11 a12 a13a
  have h18b : w c L0 R11 18 = w c L0 R01 18 := w18_r21_indep_a78 c h21 L0 a7b a8b a7a a8a a11 a12 a13b
  have h18a : w c L0 R10 18 = w c L0 R00 18 := w18_r21_indep_a78 c h21 L0 a7b a8b a7a a8a a11 a12 a13a
  have hsplit : ∀ R : RightVars, rightPart c 20 R = (w c L0 R 20 - smallSigma1 (w c L0 R 18)) - w c L0 R 13 := by
    intro R
    change w c L0 R 20 - (smallSigma1 (w c L0 R 18) + w c L0 R 13) = _
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  unfold mixDiff
  rw [hsplit R11, hsplit R10, hsplit R01, hsplit R00, h20b, h20a, h18b, h18a,
    mixDiff_add_split, mixDiff_const_pair, BitVec.zero_sub]

private theorem w13_eval_a11_a12_zero (c : Config) (h21 : c.rounds = 21) (a7 a8 a13 : Word) :
    let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
    let R : RightVars := ⟨a7, a8, 0#32, 0#32, a13⟩
    let a9v := a9 c R
    let a10v := a10 c R
    w c L0 R 13 =
      ((historyOf c.target).x7 - temp2 a13 0#32 0#32 - bigSigma1 (a9v + a13) - c.coeff 13) -
        choose (a9v + a13) (a8 - temp2 0#32 a10v a9v) (a7 - temp2 a10v a9v a8) := by
  dsimp only
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let R : RightVars := ⟨a7, a8, 0#32, 0#32, a13⟩
  have he10 : c.c6 + (a10 c R - temp2 (a9 c R) a8 a7) = 0#32 :=
    Step21FullSeparable.e10_eq_zero c L0 R
  rw [w13_r21 c h21]
  simp only [impliedWord, temp1Base, stateOf]
  rw [he10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]; ac_rfl

/-- **Edge 1 (`(a7, a13)` in `R20`)**: universal across ALL `(coeff, initial, target, c5, c6)`! -/
theorem r20_couples_a7_a13 (c : Config) (h21 : c.rounds = 21) :
    ∃ a7a a7b a8 a11 a12 a13a a13b : Word,
      mixDiff (rightPart c 20)
        ⟨a7b, a8, a11, a12, a13b⟩ ⟨a7b, a8, a11, a12, a13a⟩
        ⟨a7a, a8, a11, a12, a13b⟩ ⟨a7a, a8, a11, a12, a13a⟩ ≠ 0#32 := by
  let a9c : Word := bigSigma0 c.c6 + c.c6 - c.c5
  have ha9 : ∀ u : Word, a9 c ⟨u, c.c6, 0#32, 0#32, 0#32⟩ = a9c := by
    intro u; unfold a9; rw [temp2_same_outer]
  have ha9' : ∀ u v : Word, a9 c ⟨u, c.c6, 0#32, 0#32, v⟩ = a9c := by
    intro u v; unfold a9; rw [temp2_same_outer]
  let a13a : Word := -a9c
  let a13b : Word := 0xffffffff#32 - a9c
  have he0 : a9c + a13a = 0#32 := BitVec.add_right_neg a9c
  have he1 : a9c + a13b = 0xffffffff#32 := by
    simp only [a13b, BitVec.sub_eq_add_neg]
    calc a9c + (0xffffffff#32 + -a9c) = (a9c + -a9c) + 0xffffffff#32 := by ac_rfl
      _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]
  have hdiff_eval : ∀ a7a a7b : Word,
      mixDiff (rightPart c 20)
        ⟨a7b, c.c6, 0#32, 0#32, a13b⟩ ⟨a7b, c.c6, 0#32, 0#32, a13a⟩
        ⟨a7a, c.c6, 0#32, 0#32, a13b⟩ ⟨a7a, c.c6, 0#32, 0#32, a13a⟩ =
      ((c.c6 - temp2 0#32 (a10 c ⟨a7b, c.c6, 0#32, 0#32, a13b⟩) a9c) -
        (a7b - temp2 (a10 c ⟨a7b, c.c6, 0#32, 0#32, a13a⟩) a9c c.c6)) -
      ((c.c6 - temp2 0#32 (a10 c ⟨a7a, c.c6, 0#32, 0#32, a13b⟩) a9c) -
        (a7a - temp2 (a10 c ⟨a7a, c.c6, 0#32, 0#32, a13a⟩) a9c c.c6)) := by
    intro a7a a7b
    rw [r20_mixDiff_a78_a13 c h21 a7a a7b c.c6 c.c6 0#32 0#32 a13a a13b]
    rw [w13_eval_a11_a12_zero c h21 a7b c.c6 a13b, w13_eval_a11_a12_zero c h21 a7b c.c6 a13a,
      w13_eval_a11_a12_zero c h21 a7a c.c6 a13b, w13_eval_a11_a12_zero c h21 a7a c.c6 a13a]
    rw [ha9' a7b a13b, ha9' a7b a13a, ha9' a7a a13b, ha9' a7a a13a, he0, he1,
      choose_zero, choose_zero, choose_allOnes, choose_allOnes]
    rw [mixDiff_add_split, mixDiff_const_pair, BitVec.zero_sub, BitVec.neg_neg]
  by_cases hcomp : a9c = ~~~c.c6
  · -- `a9c = ~~~c.c6`: `a10(u) = bigSigma0 a9c + u - c.c6`, pick `a7a, a7b` making `a10 = 0, 1`
    let base : Word := c.c6 - bigSigma0 a9c
    refine ⟨base, base + 1#32, c.c6, 0#32, 0#32, a13a, a13b, ?_⟩
    rw [hdiff_eval base (base + 1#32)]
    have ha10_form : ∀ u v : Word, a10 c ⟨u, c.c6, 0#32, 0#32, v⟩ = bigSigma0 a9c + u - c.c6 := by
      intro u v; unfold a10; rw [ha9' u v, hcomp, temp2]
      have hm : majority (~~~c.c6) c.c6 u = u := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          hi, decide_true, Bool.true_and]
        cases c.c6.getLsbD i <;> cases u.getLsbD i <;> rfl
      rw [hm]
    have ha10_0 : ∀ v, a10 c ⟨base, c.c6, 0#32, 0#32, v⟩ = 0#32 := by
      intro v; rw [ha10_form]
      simp only [base, BitVec.sub_eq_add_neg]
      calc bigSigma0 a9c + (c.c6 + -bigSigma0 a9c) + -c.c6
          = (bigSigma0 a9c + -bigSigma0 a9c) + (c.c6 + -c.c6) := by ac_rfl
        _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]
    have ha10_1 : ∀ v, a10 c ⟨base + 1#32, c.c6, 0#32, 0#32, v⟩ = 1#32 := by
      intro v; rw [ha10_form]
      simp only [base, BitVec.sub_eq_add_neg]
      calc bigSigma0 a9c + (c.c6 + -bigSigma0 a9c + 1#32) + -c.c6
          = (bigSigma0 a9c + -bigSigma0 a9c) + (c.c6 + -c.c6) + 1#32 := by ac_rfl
        _ = 1#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    have hm1 : temp2 1#32 a9c c.c6 = bigSigma0 1#32 + 1#32 := by
      rw [temp2, hcomp]
      have hm : majority 1#32 (~~~c.c6) c.c6 = 1#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          hi, decide_true, Bool.true_and]
        cases (1#32 : Word).getLsbD i <;> cases c.c6.getLsbD i <;> rfl
      rw [hm]
    have hm0 : temp2 0#32 a9c c.c6 = 0#32 := by
      rw [temp2, hcomp]
      have hm : majority 0#32 (~~~c.c6) c.c6 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
        cases c.c6.getLsbD i <;> rfl
      rw [hm]; decide
    have ht0 : temp2 0#32 0#32 a9c = 0#32 := temp2_zero_zero a9c
    have ht1 : temp2 0#32 1#32 a9c = (1#32 &&& a9c) := by
      rw [temp2, show bigSigma0 0#32 = 0#32 by decide, BitVec.zero_add]
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        Bool.false_and, Bool.false_xor]
    rw [ha10_1, ha10_1, ha10_0, ha10_0, hm1, hm0, ht0, ht1]
    have hsimp : ((c.c6 - (1#32 &&& a9c)) - ((base + 1#32) - (bigSigma0 1#32 + 1#32))) -
        ((c.c6 - 0#32) - (base - 0#32)) = bigSigma0 1#32 - (1#32 &&& a9c) := by
      rw [BitVec.sub_zero, BitVec.sub_zero]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc c.c6 + -(1#32 &&& a9c) + (-base + -1#32 + (bigSigma0 1#32 + 1#32)) + (-c.c6 + base)
          = (c.c6 + -c.c6) + (-base + base) + (-1#32 + 1#32) + (bigSigma0 1#32 + -(1#32 &&& a9c)) := by
            ac_rfl
        _ = _ := by
            rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    rw [hsimp]
    have hcases : (1#32 &&& a9c) = 0#32 ∨ (1#32 &&& a9c) = 1#32 := by
      cases h0 : a9c.getLsbD 0
      · left; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_one]
        by_cases hi0 : i = 0
        · subst hi0; rw [h0, Bool.and_false]
        · simp [hi0]
      · right; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_one]
        by_cases hi0 : i = 0
        · subst hi0; rw [h0, Bool.and_true]
        · simp [hi0]
    rcases hcases with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  · -- `a9c ≠ ~~~c.c6`: there exists a bit `j < 32` where `a9c[j] = c.c6[j]`, leaving `a10` invariant!
    have hex : ∃ j, j < 32 ∧ a9c.getLsbD j = c.c6.getLsbD j := by
      apply Classical.byContradiction; intro hno
      apply hcomp
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
      have hne : a9c.getLsbD i ≠ c.c6.getLsbD i := fun heq => hno ⟨i, hi, heq⟩
      cases ha : a9c.getLsbD i <;> cases hc : c.c6.getLsbD i
      · exact absurd (ha.trans hc.symm) hne
      · rfl
      · rfl
      · exact absurd (ha.trans hc.symm) hne
    obtain ⟨j, hj, hbit⟩ := hex
    let bj : Word := 1#32 <<< j
    refine ⟨0#32, bj, c.c6, 0#32, 0#32, a13a, a13b, ?_⟩
    rw [hdiff_eval 0#32 bj]
    have ha10_same : ∀ v1 v2 : Word, a10 c ⟨bj, c.c6, 0#32, 0#32, v1⟩ =
        a10 c ⟨0#32, c.c6, 0#32, 0#32, v2⟩ := by
      intro v1 v2; unfold a10; rw [ha9' bj v1, ha9' 0#32 v2]
      unfold temp2
      apply congrArg (fun m => bigSigma0 a9c + m - c.c6)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hij : i = j
      · subst hij; rw [hbit]; cases c.c6.getLsbD i <;> cases bj.getLsbD i <;> rfl
      · have hbz : bj.getLsbD i = false := by
          simp only [bj, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
            BitVec.getLsbD_one]
          by_cases hlt : i < j
          · simp [hlt]
          · simp [hlt, show i - j ≠ 0 by omega]
        rw [hbz]
    rw [ha10_same a13b a13b, ha10_same a13a a13b]
    have ha10_0eq : a10 c ⟨0#32, c.c6, 0#32, 0#32, a13a⟩ = a10 c ⟨0#32, c.c6, 0#32, 0#32, a13b⟩ := by
      unfold a10 a9; rfl
    rw [ha10_0eq]
    let u := c.c6 - temp2 0#32 (a10 c ⟨0#32, c.c6, 0#32, 0#32, a13b⟩) a9c
    let v := temp2 (a10 c ⟨0#32, c.c6, 0#32, 0#32, a13b⟩) a9c c.c6
    have hsimp : (u - (bj - v)) - (u - (0#32 - v)) = -bj := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
      calc u + (-bj + v) + (-u + -v) = (u + -u) + (v + -v) + -bj := by ac_rfl
        _ = -bj := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hsimp]
    intro hneg0
    have hbj0 : bj = 0#32 := by
      have h1 := congrArg (fun x : Word => -x) hneg0
      simpa only [BitVec.neg_neg, BitVec.neg_zero] using h1
    have ht1 : bj.getLsbD j = true := by
      simp only [bj, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and,
        Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self, BitVec.getLsbD_one,
        Bool.and_true]; decide
    have ht0 : bj.getLsbD j = false := by rw [hbj0, BitVec.getLsbD_zero]
    exact Bool.noConfusion (ht1.symm.trans ht0)

/-- **Edge 2 (`(a8, a13)` in `R20`)**: universal across ALL `(coeff, initial, target, c5, c6)`
via `bigSigma0Inv` + MSB-31 bit-7 invariant! -/
theorem r20_couples_a8_a13 (c : Config) (h21 : c.rounds = 21) :
    ∃ a7 a8a a8b a11 a12 a13a a13b : Word,
      mixDiff (rightPart c 20)
        ⟨a7, a8b, a11, a12, a13b⟩ ⟨a7, a8b, a11, a12, a13a⟩
        ⟨a7, a8a, a11, a12, a13b⟩ ⟨a7, a8a, a11, a12, a13a⟩ ≠ 0#32 := by
  let a8a : Word := bigSigma0Inv (c.c5 - c.c6)
  let a8b : Word := bigSigma0Inv (0x80000000#32 + c.c5 - c.c6)
  have ha9_form : ∀ u v : Word, a9 c ⟨c.c6, u, 0#32, 0#32, v⟩ = bigSigma0 u + c.c6 - c.c5 := by
    intro u v; unfold a9 temp2
    have hm : majority u c.c6 c.c6 = c.c6 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases u.getLsbD i <;> cases c.c6.getLsbD i <;> rfl
    rw [hm]
  have ha9_a : ∀ v, a9 c ⟨c.c6, a8a, 0#32, 0#32, v⟩ = 0#32 := by
    intro v; rw [ha9_form, bigSigma0_bigSigma0Inv]
    simp only [BitVec.sub_eq_add_neg]
    calc c.c5 + -c.c6 + c.c6 + -c.c5 = (c.c5 + -c.c5) + (-c.c6 + c.c6) := by ac_rfl
      _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add]
  have ha9_b : ∀ v, a9 c ⟨c.c6, a8b, 0#32, 0#32, v⟩ = 0x80000000#32 := by
    intro v; rw [ha9_form, bigSigma0_bigSigma0Inv]
    simp only [BitVec.sub_eq_add_neg]
    calc 0x80000000#32 + c.c5 + -c.c6 + c.c6 + -c.c5
        = 0x80000000#32 + (c.c5 + -c.c5) + (-c.c6 + c.c6) := by ac_rfl
      _ = 0x80000000#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero, BitVec.add_zero]
  refine ⟨c.c6, a8a, a8b, 0#32, 0#32, 0#32, 0x80000000#32, ?_⟩
  rw [r20_mixDiff_a78_a13 c h21 c.c6 c.c6 a8a a8b 0#32 0#32 0#32 0x80000000#32]
  rw [w13_eval_a11_a12_zero c h21 c.c6 a8b 0x80000000#32,
    w13_eval_a11_a12_zero c h21 c.c6 a8b 0#32,
    w13_eval_a11_a12_zero c h21 c.c6 a8a 0x80000000#32,
    w13_eval_a11_a12_zero c h21 c.c6 a8a 0#32]
  rw [ha9_b, ha9_b, ha9_a, ha9_a]
  have hsum : (0x80000000#32 : Word) + 0x80000000#32 = 0#32 := by decide
  rw [hsum, BitVec.add_zero, BitVec.zero_add, BitVec.zero_add, choose_zero, choose_zero]
  have hch_msb : ∀ f g : Word, lowEq 31 (choose 0x80000000#32 f g) g := by
    intro f g i hi
    have h0 : (0x80000000#32 : Word).getLsbD i = false := by
      have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
      rw [this, BitVec.getLsbD_shiftLeft]
      simp only [show i < 32 by omega, decide_true, Bool.true_and, hi, Bool.not_true, Bool.false_and]
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show i < 32 by omega, decide_true, Bool.true_and, h0, Bool.false_and, Bool.false_xor,
      Bool.not_false, Bool.true_and]
  have ha10_b : a10 c ⟨c.c6, a8b, 0#32, 0#32, 0x80000000#32⟩ =
      a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩ := rfl
  have ha10_a : a10 c ⟨c.c6, a8a, 0#32, 0#32, 0x80000000#32⟩ =
      a10 c ⟨c.c6, a8a, 0#32, 0#32, 0#32⟩ := rfl
  rw [ha10_b, ha10_a]
  let gb := c.c6 - temp2 (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) 0x80000000#32 a8b
  let ga := c.c6 - temp2 (a10 c ⟨c.c6, a8a, 0#32, 0#32, 0#32⟩) 0#32 a8a
  let fb := a8b - temp2 0#32 (a10 c ⟨c.c6, a8b, 0#32, 0#32, 0#32⟩) 0x80000000#32
  let fa := a8a - temp2 0#32 (a10 c ⟨c.c6, a8a, 0#32, 0#32, 0#32⟩) 0#32
  have hlow_ch : lowEq 31
      ((gb - choose 0x80000000#32 fb gb) - (choose 0x80000000#32 fa ga - ga)) 0#32 := by
    have h1 : lowEq 31 (gb - choose 0x80000000#32 fb gb) 0#32 := by
      have hs := lowEq_sub' (lowEq_refl 31 gb) (hch_msb fb gb)
      rwa [BitVec.sub_self] at hs
    have h2 : lowEq 31 (choose 0x80000000#32 fa ga - ga) 0#32 := by
      have hs := lowEq_sub' (hch_msb fa ga) (lowEq_refl 31 ga)
      rwa [BitVec.sub_self] at hs
    have hs := lowEq_sub' h1 h2
    rwa [BitVec.sub_self] at hs
  -- Compare bit 7: `bigSigma1` part gives bit 7 = `true`, `choose` part gives `0` on low 31 bits!
  have halg : ∀ K T1 T0 S1 S0 ch1 ch2 : Word,
      -(((K - T1 - S0) - gb) - ((K - T0 - S1) - ch1) -
        (((K - T1 - S1) - ch2) - ((K - T0 - S0) - ga))) =
      ((S0 - S1) - (S1 - S0)) + ((gb - ch1) - (ch2 - ga)) := by
    intro K T1 T0 S1 S0 ch1 ch2
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc -K + T1 + S0 + gb + (K + -T0 + -S1 + -ch1) +
          (K + -T1 + -S1 + -ch2 + (-K + T0 + S0 + ga))
        = (-K + K) + (K + -K) + (T1 + -T1) + (-T0 + T0) +
            ((S0 + -S1 + (-S1 + S0)) + (gb + -ch1 + (-ch2 + ga))) := by ac_rfl
      _ = _ := by
        rw [BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_left_neg,
          BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  have hrew : ∀ (x y z : Word), x - y - z - c.coeff 13 = (x - c.coeff 13) - y - z := by
    intro x y z; simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hrew, hrew, hrew, hrew,
    halg ((historyOf c.target).x7 - c.coeff 13) (temp2 0x80000000#32 0#32 0#32)
      (temp2 0#32 0#32 0#32) (bigSigma1 0x80000000#32) (bigSigma1 0#32)
      (choose 0x80000000#32 fb gb) (choose 0x80000000#32 fa ga)]
  intro h0
  have hlow_res := lowEq_add' (lowEq_refl 31 ((bigSigma1 0#32 - bigSigma1 0x80000000#32) -
    (bigSigma1 0x80000000#32 - bigSigma1 0#32))) hlow_ch
  rw [h0, BitVec.add_zero] at hlow_res
  have hb7 := hlow_res 7 (by decide)
  have htrue : (((bigSigma1 0#32 - bigSigma1 0x80000000#32) -
      (bigSigma1 0x80000000#32 - bigSigma1 0#32))).getLsbD 7 = true := by decide
  rw [htrue] at hb7
  exact Bool.noConfusion hb7

/-! ### Universal MSB-31 Coupling Lemma for `W[16]` (in `R18`) and `W[17]` (in `R19`) -/

private theorem add_msb_eq_xor_msb (x : Word) : x + 0x80000000#32 = (x ^^^ 0x80000000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : BitVec.carry i x 0x80000000#32 false = false := by
    have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
    rw [this]; exact add_bit_carry_zero x 31 (by decide) i (by omega)
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hc, Bool.xor_false]

private theorem sub_msb_eq_xor_msb (x : Word) : x - 0x80000000#32 = (x ^^^ 0x80000000#32) := by
  have hneg : -(0x80000000#32 : Word) = 0x80000000#32 := by decide
  rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor_msb]

private theorem majority_flip_msb (x z : Word) :
    majority x 0x80000000#32 z =
      if x.getLsbD 31 = z.getLsbD 31 then majority x 0#32 z
      else (majority x 0#32 z ^^^ 0x80000000#32) := by
  split
  · rename_i heq
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h31 : i = 31
    · subst h31; rw [heq]; cases z.getLsbD 31 <;> rfl
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]
        simp only [hi, decide_true, Bool.true_and, show i < 31 by omega, Bool.not_true, Bool.false_and]
      rw [h0]
  · rename_i hne
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h31 : i = 31
    · subst h31
      have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
      rw [h1]
      cases hx : x.getLsbD 31 <;> cases hz : z.getLsbD 31 <;> simp_all
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]
        simp only [hi, decide_true, Bool.true_and, show i < 31 by omega, Bool.not_true, Bool.false_and]
      rw [h0]; simp

private theorem majority_flip_msb_right (x y : Word) :
    majority x y 0x80000000#32 =
      if x.getLsbD 31 = y.getLsbD 31 then majority x y 0#32
      else (majority x y 0#32 ^^^ 0x80000000#32) := by
  have hcomm : ∀ a b c : Word, majority a b c = majority a c b := by
    intro a b c; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  rw [hcomm x y 0x80000000#32, hcomm x y 0#32]
  exact majority_flip_msb x y

/-- Exact MSB-31 flip formula for `impliedWord` with respect to its `d = 5` coordinate `x5`:
comparing `x5 = 0x80000000#32` vs `x5 = 0#32` toggles bit 31 of `impliedWord` iff
`flipBit = (x4[31] ^^ x6[31]) ^^ (if e[31] then true else (x3[31] ^^ x4[31]))`. -/
private theorem impliedWord_x5_msb_flip (k x0 x1 x2 x3 x4 x6 x7 next : Word) :
    let e := x4 + (x0 - temp2 x1 x2 x3)
    let b : Bool := (x4.getLsbD 31 != x6.getLsbD 31) ^^
      (if e.getLsbD 31 then true else (x3.getLsbD 31 != x4.getLsbD 31))
    impliedWord k ⟨x0, x1, x2, x3, x4, 0x80000000#32, x6, x7⟩ next =
      if b then impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ next ^^^ 0x80000000#32
      else impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ next := by
  let e := x4 + (x0 - temp2 x1 x2 x3)
  let b1 : Bool := x4.getLsbD 31 != x6.getLsbD 31
  let b2 : Bool := if e.getLsbD 31 then true else (x3.getLsbD 31 != x4.getLsbD 31)
  have hch : choose e (0x80000000#32 + (x1 - temp2 x2 x3 x4))
        (x6 + (x2 - temp2 x3 x4 0x80000000#32)) =
      if b2 then choose e (0#32 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 0#32)) ^^^ 0x80000000#32
      else choose e (0#32 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 0#32)) := by
    have hf : 0x80000000#32 + (x1 - temp2 x2 x3 x4) =
        (0#32 + (x1 - temp2 x2 x3 x4)) ^^^ 0x80000000#32 := by
      rw [BitVec.zero_add, BitVec.add_comm, add_msb_eq_xor_msb]
    have hg : x6 + (x2 - temp2 x3 x4 0x80000000#32) =
        if (x3.getLsbD 31 != x4.getLsbD 31) then
          (x6 + (x2 - temp2 x3 x4 0#32)) ^^^ 0x80000000#32
        else x6 + (x2 - temp2 x3 x4 0#32) := by
      unfold temp2; rw [majority_flip_msb_right x3 x4]
      by_cases h34 : x3.getLsbD 31 = x4.getLsbD 31
      · rw [ite_eq_left h34, show (x3.getLsbD 31 != x4.getLsbD 31) = false by rw [h34]; simp]
        rfl
      · rw [ite_eq_right h34, show (x3.getLsbD 31 != x4.getLsbD 31) = true by
          cases h3 : x3.getLsbD 31 <;> cases h4 : x4.getLsbD 31 <;>
            rw [h3, h4] at h34 <;> first | exact absurd rfl h34 | rfl]
        simp only [↓reduceIte]
        rw [← add_msb_eq_xor_msb, ← BitVec.add_assoc, ← sub_msb_eq_xor_msb]
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hf, hg]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i = 31
    · subst h31
      have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
      cases he : e.getLsbD 31 <;> cases h34 : (x3.getLsbD 31 != x4.getLsbD 31)
      all_goals
        simp only [b2, he, h34, ↓reduceIte, Bool.false_eq_true, choose, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_not, show (31 : Nat) < 32 by decide, decide_true,
          Bool.true_and, h1]
        cases (0#32 + (x1 - temp2 x2 x3 x4)).getLsbD 31 <;>
          cases (x6 + (x2 - temp2 x3 x4 0#32)).getLsbD 31 <;> rfl
    · have h0 : (0x80000000#32 : Word).getLsbD i = false := by
        have : (0x80000000#32 : Word) = 1#32 <<< 31 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]
        simp only [hi, decide_true, Bool.true_and, show i < 31 by omega, Bool.not_true, Bool.false_and]
      cases he : e.getLsbD 31 <;> cases h34 : (x3.getLsbD 31 != x4.getLsbD 31)
      all_goals
        simp only [b2, he, h34, ↓reduceIte, Bool.false_eq_true, choose, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, h0, Bool.xor_false]
  have hh : x7 + (x3 - temp2 x4 0x80000000#32 x6) =
      if b1 then (x7 + (x3 - temp2 x4 0#32 x6)) ^^^ 0x80000000#32
      else x7 + (x3 - temp2 x4 0#32 x6) := by
    unfold temp2; rw [majority_flip_msb x4 x6]
    by_cases h46 : x4.getLsbD 31 = x6.getLsbD 31
    · rw [ite_eq_left h46, show b1 = false by simp only [b1, h46, bne_self_eq_false]]
      rfl
    · rw [ite_eq_right h46, show b1 = true by
        simp only [b1]; cases h4 : x4.getLsbD 31 <;> cases h6 : x6.getLsbD 31 <;>
          rw [h4, h6] at h46 <;> first | exact absurd rfl h46 | rfl]
      simp only [↓reduceIte]
      rw [← add_msb_eq_xor_msb, ← BitVec.add_assoc, ← sub_msb_eq_xor_msb]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  change next - temp2 x0 x1 x2 - ((x7 + (x3 - temp2 x4 0x80000000#32 x6)) +
        (bigSigma1 e + choose e (0x80000000#32 + (x1 - temp2 x2 x3 x4))
          (x6 + (x2 - temp2 x3 x4 0x80000000#32)) + k)) =
      if b1 ^^ b2 then
        (next - temp2 x0 x1 x2 -
          ((x7 + (x3 - temp2 x4 0#32 x6)) +
            (bigSigma1 e + choose e (0#32 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 0#32)) + k))) ^^^
          0x80000000#32
      else next - temp2 x0 x1 x2 -
          ((x7 + (x3 - temp2 x4 0#32 x6)) +
            (bigSigma1 e + choose e (0#32 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 0#32)) + k))
  rw [hh, hch]
  generalize temp2 x0 x1 x2 = T
  generalize bigSigma1 e = S
  generalize x7 + (x3 - temp2 x4 0#32 x6) = H0
  generalize choose e (0#32 + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 0#32)) = C0
  have hneg : -(0x80000000#32 : Word) = 0x80000000#32 := by decide
  have hsum : (0x80000000#32 : Word) + 0x80000000#32 = 0#32 := by decide
  cases hb1 : b1 <;> cases hb2 : b2
  · rfl
  · simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true]
    rw [← add_msb_eq_xor_msb, ← sub_msb_eq_xor_msb]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
  · simp only [Bool.xor_false, ↓reduceIte, Bool.false_eq_true]
    rw [← add_msb_eq_xor_msb, ← sub_msb_eq_xor_msb]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]; ac_rfl
  · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    rw [← add_msb_eq_xor_msb, ← add_msb_eq_xor_msb]
    have h4 : ∀ a b c d e f : Word,
        a - b - ((c + 0x80000000#32) + (d + (e + 0x80000000#32) + f)) =
        a - b - (c + (d + e + f)) := by
      intro a b c d e f
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, hneg]
      calc a + -b + (-c + 0x80000000#32 + (-d + (-e + 0x80000000#32) + -f))
          = a + -b + (-c + (-d + -e + -f)) + (0x80000000#32 + 0x80000000#32) := by ac_rfl
        _ = _ := by rw [hsum, BitVec.add_zero]
    exact h4 next T H0 S C0 k

/-! ### Bit-`k` Exact `impliedWord` Helpers for the Degenerate `z ∈ {0, 0x80000000}` Corner -/

private theorem sub_one_msb_eq (z : Word) (hz0 : z ≠ 0#32) (hz8 : z ≠ 0x80000000#32) :
    (z + 0xffffffff#32).getLsbD 31 = z.getLsbD 31 := by
  let u := z + 0xffffffff#32
  have huz : u + 1#32 = z := by
    change z + 0xffffffff#32 + 1#32 = z
    rw [BitVec.add_assoc, show (0xffffffff#32 : Word) + 1#32 = 0#32 by decide, BitVec.add_zero]
  have hc : BitVec.carry 31 u 1#32 false = false := by
    cases hcar : BitVec.carry 31 u 1#32 false
    · rfl
    · have hall := (carry_add_one_eq u 31 (by decide)).mp hcar
      cases hu31 : u.getLsbD 31
      · have hu7 : u = 0x7fffffff#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases h31 : i = 31
          · subst h31; rw [hu31]; decide
          · rw [hall i (by omega)]
            have : (0x7fffffff#32 : Word).getLsbD i = decide (i < 31) := by
              have hmask : (0x7fffffff#32 : Word) = (0xffffffff#32 : Word) >>> 1 := by decide
              rw [hmask, BitVec.getLsbD_ushiftRight]
              change (BitVec.allOnes 32).getLsbD (1 + i) = decide (i < 31)
              rw [BitVec.getLsbD_allOnes]
              by_cases hlt : i < 31
              · simp only [decide_eq_true hlt, show 1 + i < 32 by omega, decide_true]
              · simp only [decide_eq_false hlt, show ¬ (1 + i < 32) by omega, decide_false]
            rw [this, decide_eq_true (by omega)]
        have : z = 0x80000000#32 := by rw [← huz, hu7]; decide
        exact absurd this hz8
      · have huf : u = 0xffffffff#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hff : (0xffffffff#32 : Word).getLsbD i = true := by
            change (BitVec.allOnes 32).getLsbD i = true
            rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
          rw [hff]
          by_cases h31 : i = 31
          · subst h31; exact hu31
          · exact hall i (by omega)
        have : z = 0#32 := by rw [← huz, huf]; decide
        exact absurd this hz0
  have h1 : (1#32 : Word).getLsbD 31 = false := by decide
  have hbit := congrArg (fun w : Word => w.getLsbD 31) huz
  rw [BitVec.getLsbD_add (by decide), h1, hc, Bool.xor_false, Bool.xor_false] at hbit
  exact hbit

private theorem exists_a7_a8_a10_bit0_false (c : Config) :
    ∃ a7 a8 : Word, (a10 c ⟨a7, a8, 0#32, 0#32, 0#32⟩).getLsbD 0 = false := by
  have ha9_form : ∀ u : Word,
      a9 c ⟨c.c6, bigSigma0Inv (u + c.c5 - c.c6), 0#32, 0#32, 0#32⟩ = u := by
    intro u; unfold a9 temp2
    have hm : majority (bigSigma0Inv (u + c.c5 - c.c6)) c.c6 c.c6 = c.c6 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      cases (bigSigma0Inv (u + c.c5 - c.c6)).getLsbD i <;> cases c.c6.getLsbD i <;> rfl
    rw [hm, bigSigma0_bigSigma0Inv]
    simp only [BitVec.sub_eq_add_neg]
    calc u + c.c5 + -c.c6 + c.c6 + -c.c5 = u + (c.c5 + -c.c5) + (-c.c6 + c.c6) := by ac_rfl
      _ = u := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero, BitVec.add_zero]
  have hsub0 : ∀ x y : Word, (x - y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
    intro x y
    have hadd : (x - y + y).getLsbD 0 = ((x - y).getLsbD 0 ^^ y.getLsbD 0) := by
      rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
    rw [BitVec.sub_add_cancel] at hadd
    rw [hadd]
    cases (x - y).getLsbD 0 <;> cases y.getLsbD 0 <;> rfl
  cases hc6 : c.c6.getLsbD 0
  · refine ⟨c.c6, bigSigma0Inv (0#32 + c.c5 - c.c6), ?_⟩
    unfold a10 temp2; rw [ha9_form 0#32, hsub0, BitVec.getLsbD_add (by decide), BitVec.carry_zero]
    have hs0 : (bigSigma0 0#32).getLsbD 0 = false := by decide
    have hm0 : (majority 0#32 (bigSigma0Inv (0#32 + c.c5 - c.c6)) c.c6).getLsbD 0 = false := by
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hc6]
      cases (bigSigma0Inv (0#32 + c.c5 - c.c6)).getLsbD 0 <;> rfl
    rw [hs0, hm0, hc6]; rfl
  · refine ⟨c.c6, bigSigma0Inv (1#32 + c.c5 - c.c6), ?_⟩
    unfold a10 temp2; rw [ha9_form 1#32, hsub0, BitVec.getLsbD_add (by decide), BitVec.carry_zero]
    have hs1 : (bigSigma0 1#32).getLsbD 0 = false := by decide
    have hm1 : (majority 1#32 (bigSigma0Inv (1#32 + c.c5 - c.c6)) c.c6).getLsbD 0 = true := by
      have h10 : (1#32 : Word).getLsbD 0 = true := by decide
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h10, hc6]
      cases (bigSigma0Inv (1#32 + c.c5 - c.c6)).getLsbD 0 <;> rfl
    rw [hs1, hm1, hc6]; rfl

private theorem majority_flip_bit_mid (x z : Word) (m : Nat) (hm : m < 32) :
    majority x (1#32 <<< m) z =
      if x.getLsbD m = z.getLsbD m then majority x 0#32 z
      else majority x 0#32 z + (1#32 <<< m) := by
  let bit : Word := 1#32 <<< m
  have hbself : bit.getLsbD m = true := by
    simp only [bit, BitVec.getLsbD_shiftLeft, hm, decide_true, Bool.true_and,
      Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self, BitVec.getLsbD_one,
      Bool.and_true]; decide
  have hbne : ∀ j, j < 32 → j ≠ m → bit.getLsbD j = false := by
    intro j hj hne
    simp only [bit, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, BitVec.getLsbD_one]
    by_cases hlt : j < m
    · simp [hlt]
    · simp [hlt, show j - m ≠ 0 by omega]
  by_cases hxz : x.getLsbD m = z.getLsbD m
  · rw [ite_eq_left hxz]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hjm : j = m
    · subst hjm; rw [hxz]; cases z.getLsbD j <;> cases bit.getLsbD j <;> rfl
    · rw [hbne j hj hjm]
  · rw [ite_eq_right hxz]
    have hdisj : (majority x 0#32 z &&& bit) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [majority, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      by_cases hjm : j = m
      · subst hjm
        cases hx : x.getLsbD j <;> cases hz : z.getLsbD j <;>
          rw [hx, hz] at hxz <;> first | exact absurd rfl hxz | rfl
      · rw [hbne j hj hjm]; simp
    have hor : majority x bit z = (majority x 0#32 z ||| bit) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [majority, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
        BitVec.getLsbD_zero]
      by_cases hjm : j = m
      · subst hjm; rw [hbself]
        cases hx : x.getLsbD j <;> cases hz : z.getLsbD j <;>
          rw [hx, hz] at hxz <;> first | exact absurd rfl hxz | rfl
      · rw [hbne j hj hjm]; simp
    rw [hor, ← BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]

private theorem majority_flip_bit_right (x y : Word) (m : Nat) (hm : m < 32) :
    majority x y (1#32 <<< m) =
      if x.getLsbD m = y.getLsbD m then majority x y 0#32
      else majority x y 0#32 + (1#32 <<< m) := by
  have hcomm : ∀ a b c : Word, majority a b c = majority a c b := by
    intro a b c; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  rw [hcomm x y (1#32 <<< m), hcomm x y 0#32]
  exact majority_flip_bit_mid x y m hm

private theorem impliedWord_x5_bit_e0 (k x0 x1 x2 x3 x4 x6 x7 next : Word)
    (m : Nat) (hm : m < 32) (he0 : x4 + (x0 - temp2 x1 x2 x3) = 0#32) :
    impliedWord k ⟨x0, x1, x2, x3, x4, 1#32 <<< m, x6, x7⟩ next =
      impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ next +
        (if x4.getLsbD m = x6.getLsbD m then 0#32 else 1#32 <<< m) +
        (if x3.getLsbD m = x4.getLsbD m then 0#32 else 1#32 <<< m) := by
  simp only [impliedWord, temp1Base, stateOf]
  rw [he0, choose_zero, choose_zero]
  unfold temp2
  rw [majority_flip_bit_mid x4 x6 m hm, majority_flip_bit_right x3 x4 m hm]
  let T := bigSigma0 x0 + majority x0 x1 x2
  let S := bigSigma1 0#32
  let Mh := majority x4 0#32 x6
  let Mg := majority x3 x4 0#32
  let dh := if x4.getLsbD m = x6.getLsbD m then 0#32 else 1#32 <<< m
  let dg := if x3.getLsbD m = x4.getLsbD m then 0#32 else 1#32 <<< m
  have h1 : (if x4.getLsbD m = x6.getLsbD m then Mh else Mh + (1#32 <<< m)) = Mh + dh := by
    by_cases h : x4.getLsbD m = x6.getLsbD m <;> simp [dh, h]
  have h2 : (if x3.getLsbD m = x4.getLsbD m then Mg else Mg + (1#32 <<< m)) = Mg + dg := by
    by_cases h : x3.getLsbD m = x4.getLsbD m <;> simp [dg, h]
  change next - T - ((x7 + (x3 - (bigSigma0 x4 + (if x4.getLsbD m = x6.getLsbD m then Mh else Mh + (1#32 <<< m))))) +
      (S + (x6 + (x2 - (bigSigma0 x3 + (if x3.getLsbD m = x4.getLsbD m then Mg else Mg + (1#32 <<< m))))) + k)) =
    next - T - ((x7 + (x3 - (bigSigma0 x4 + Mh))) + (S + (x6 + (x2 - (bigSigma0 x3 + Mg))) + k)) + dh + dg
  rw [h1, h2]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem impliedWord_x5_bit_eAllOnes (k x0 x1 x2 x3 x4 x6 x7 next : Word)
    (m : Nat) (hm : m < 32) (he1 : x4 + (x0 - temp2 x1 x2 x3) = 0xffffffff#32) :
    impliedWord k ⟨x0, x1, x2, x3, x4, 1#32 <<< m, x6, x7⟩ next =
      impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ next +
        (if x4.getLsbD m = x6.getLsbD m then 0#32 else 1#32 <<< m) - (1#32 <<< m) := by
  simp only [impliedWord, temp1Base, stateOf]
  rw [he1, choose_allOnes, choose_allOnes]
  unfold temp2
  rw [majority_flip_bit_mid x4 x6 m hm]
  let T := bigSigma0 x0 + majority x0 x1 x2
  let S := bigSigma1 0xffffffff#32
  let Mh := majority x4 0#32 x6
  let F0 := x1 - (bigSigma0 x2 + majority x2 x3 x4)
  let dh := if x4.getLsbD m = x6.getLsbD m then 0#32 else 1#32 <<< m
  have h1 : (if x4.getLsbD m = x6.getLsbD m then Mh else Mh + (1#32 <<< m)) = Mh + dh := by
    by_cases h : x4.getLsbD m = x6.getLsbD m <;> simp [dh, h]
  change next - T - ((x7 + (x3 - (bigSigma0 x4 + (if x4.getLsbD m = x6.getLsbD m then Mh else Mh + (1#32 <<< m))))) +
      (S + ((1#32 <<< m) + F0) + k)) =
    next - T - ((x7 + (x3 - (bigSigma0 x4 + Mh))) + (S + (0#32 + F0) + k)) + dh - (1#32 <<< m)
  rw [h1, BitVec.zero_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem choose_pow2_sub_step (p f g : Word) (m : Nat) (hm : m < 2)
    (hp : p = 1#32 <<< m) (hg0 : g.getLsbD m = false) :
    choose p (f + p) (g - p) =
      choose p f g - (if f.getLsbD m then (p + p + p) else p) := by
  have hbself : p.getLsbD m = true := by
    rw [hp]; simp only [BitVec.getLsbD_shiftLeft, show m < 32 by omega, decide_true,
      Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self,
      BitVec.getLsbD_one, Bool.and_true]; decide
  have hbne : ∀ j, j < 32 → j ≠ m → p.getLsbD j = false := by
    intro j hj hne
    rw [hp]; simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, BitVec.getLsbD_one]
    by_cases hlt : j < m
    · simp [hlt]
    · simp [hlt, show j - m ≠ 0 by omega]
  have hlow_g : (g - p) + p = g := BitVec.sub_add_cancel g p
  have hgm1 : (g - p).getLsbD m = true := by
    have hcar : BitVec.carry m (g - p) p false = false := by
      rw [hp]; exact add_bit_carry_zero (g - (1#32 <<< m)) m (by omega) m (Nat.le_refl m)
    have hbit := congrArg (fun w : Word => w.getLsbD m) hlow_g
    rw [BitVec.getLsbD_add (by omega), hcar, hbself, hg0, Bool.xor_false, Bool.xor_true] at hbit
    cases h : (g - p).getLsbD m <;> rw [h] at hbit <;> first | rfl | cases hbit
  have hch_f0 : choose p f g = if f.getLsbD m then g + p else g := by
    have hdisj : (g &&& p) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hjm : j = m
      · subst hjm; rw [hg0, Bool.false_and]
      · rw [hbne j hj hjm, Bool.and_false]
    cases hfm : f.getLsbD m
    · rw [ite_eq_right (by decide)]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hj, decide_true, Bool.true_and]
      by_cases hjm : j = m
      · subst hjm; rw [hbself, hfm, hg0]; rfl
      · rw [hbne j hj hjm]; simp
    · rw [ite_eq_left rfl, BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_or, hj, decide_true, Bool.true_and]
      by_cases hjm : j = m
      · subst hjm; rw [hbself, hfm, hg0]; rfl
      · rw [hbne j hj hjm]; simp
  have hfp_m : (f + p).getLsbD m = !(f.getLsbD m) := by
    rw [BitVec.getLsbD_add (by omega), show BitVec.carry m f p false = false by
      rw [hp]; exact add_bit_carry_zero f m (by omega) m (Nat.le_refl m), hbself,
      Bool.xor_false, Bool.xor_true]
  have hgp_clear : ((g - p) &&& ~~~p) = g - (p + p) := by
    have hdisj : (((g - p) &&& ~~~p) &&& p) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hj, decide_true, Bool.true_and]
      cases p.getLsbD j <;> cases (g - p).getLsbD j <;> rfl
    have hor : (((g - p) &&& ~~~p) ||| p) = g - p := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hj, decide_true, Bool.true_and]
      by_cases hjm : j = m
      · subst hjm; rw [hbself, hgm1]; rfl
      · rw [hbne j hj hjm]; simp
    have hadd : ((g - p) &&& ~~~p) + p = g - p := by
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]
    have hsub := congrArg (fun w => w - p) hadd
    rw [BitVec.add_sub_cancel] at hsub
    rw [hsub]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hch_f1 : choose p (f + p) (g - p) = if f.getLsbD m then g - (p + p) else g - p := by
    cases hfm : f.getLsbD m
    · rw [ite_eq_right (by decide)]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hj, decide_true, Bool.true_and]
      by_cases hjm : j = m
      · subst hjm; rw [hbself, hfp_m, hfm, hgm1]; rfl
      · rw [hbne j hj hjm]; simp
    · rw [ite_eq_left rfl, ← hgp_clear]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hj, decide_true, Bool.true_and]
      by_cases hjm : j = m
      · subst hjm; rw [hbself, hfp_m, hfm]; cases (g - p).getLsbD j <;> rfl
      · rw [hbne j hj hjm]; simp
  rw [hch_f0, hch_f1]
  cases f.getLsbD m
  · rfl
  · simp only [↓reduceIte, BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc g + (-p + -p) = (p + -p) + (g + (-p + -p)) := by rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = _ := by ac_rfl

private theorem impliedWord_x5_bit_ePow2 (k x0 x1 x2 x3 x4 x6 x7 next : Word)
    (m : Nat) (hm : m < 2)
    (he : x4 + (x0 - temp2 x1 x2 x3) = 1#32 <<< m)
    (h3 : x3.getLsbD m = false) (h4 : x4.getLsbD m = true) (h6 : x6.getLsbD m = false)
    (hg0 : (x6 + (x2 - temp2 x3 x4 0#32)).getLsbD m = false) :
    let p := (1#32 : Word) <<< m
    let f0 := 0#32 + (x1 - temp2 x2 x3 x4)
    impliedWord k ⟨x0, x1, x2, x3, x4, p, x6, x7⟩ next =
      impliedWord k ⟨x0, x1, x2, x3, x4, 0#32, x6, x7⟩ next +
        (if f0.getLsbD m then (1#32 <<< (m + 2)) else (1#32 <<< (m + 1))) := by
  let p : Word := 1#32 <<< m
  let f0 : Word := 0#32 + (x1 - temp2 x2 x3 x4)
  let g0 : Word := x6 + (x2 - temp2 x3 x4 0#32)
  have h1 : x4.getLsbD m ≠ x6.getLsbD m := by rw [h4, h6]; decide
  have h2 : x3.getLsbD m ≠ x4.getLsbD m := by rw [h3, h4]; decide
  have hf_eq : p + (x1 - temp2 x2 x3 x4) = f0 + p := by
    simp only [f0, BitVec.zero_add]; rw [BitVec.add_comm]
  have hg_eq : x6 + (x2 - temp2 x3 x4 p) = g0 - p := by
    simp only [g0, temp2, p]
    rw [majority_flip_bit_right x3 x4 m (by omega), ite_eq_right h2]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hh_eq : x7 + (x3 - temp2 x4 p x6) = (x7 + (x3 - temp2 x4 0#32 x6)) - p := by
    simp only [temp2, p]
    rw [majority_flip_bit_mid x4 x6 m (by omega), ite_eq_right h1]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have h2p : p + p = (1#32 : Word) <<< (m + 1) := by
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h4p : p + p + p + p = (1#32 : Word) <<< (m + 2) := by
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> decide
  simp only [impliedWord, temp1Base, stateOf]
  rw [he]
  change next - temp2 x0 x1 x2 -
      ((x7 + (x3 - temp2 x4 p x6)) +
        (bigSigma1 p + choose p (p + (x1 - temp2 x2 x3 x4)) (x6 + (x2 - temp2 x3 x4 p)) + k)) =
    next - temp2 x0 x1 x2 -
      ((x7 + (x3 - temp2 x4 0#32 x6)) + (bigSigma1 p + choose p f0 g0 + k)) +
        (if f0.getLsbD m then (1#32 <<< (m + 2)) else (1#32 <<< (m + 1)))
  rw [hh_eq, hf_eq, hg_eq, choose_pow2_sub_step p f0 g0 m hm rfl hg0]
  let T := temp2 x0 x1 x2
  let H0 := x7 + (x3 - temp2 x4 0#32 x6)
  let S := bigSigma1 p
  let C0 := choose p f0 g0
  cases hfm : f0.getLsbD m
  · simp only [Bool.false_eq_true, ↓reduceIte, ← h2p, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.neg_neg]
    ac_rfl
  · simp only [↓reduceIte, ← h4p, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl

/-- **Edge 3 (`(a11, a12)` in `R18`)**: universal across ALL `(coeff, initial, target, c5, c6)`! -/
theorem r18_couples_a11_a12 (c : Config) (h21 : c.rounds = 21) :
    ∃ a7 a8 a11a a11b a12a a12b a13 : Word,
      mixDiff (rightPart c 18)
        ⟨a7, a8, a11b, a12b, a13⟩ ⟨a7, a8, a11b, a12a, a13⟩
        ⟨a7, a8, a11a, a12b, a13⟩ ⟨a7, a8, a11a, a12a, a13⟩ ≠ 0#32 := by
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let ht := historyOf c.target
  obtain ⟨a7, a8, ha10_0⟩ := exists_a7_a8_a10_bit0_false c
  let a9v := a9 c ⟨a7, a8, 0#32, 0#32, 0#32⟩
  let a10v := a10 c ⟨a7, a8, 0#32, 0#32, 0#32⟩
  have hmix18 : ∀ a11a a11b a12a a12b a13 : Word,
      mixDiff (rightPart c 18)
        ⟨a7, a8, a11b, a12b, a13⟩ ⟨a7, a8, a11b, a12a, a13⟩
        ⟨a7, a8, a11a, a12b, a13⟩ ⟨a7, a8, a11a, a12a, a13⟩ =
      -(smallSigma1 (w c L0 ⟨a7, a8, a11b, a12b, a13⟩ 16) -
        smallSigma1 (w c L0 ⟨a7, a8, a11b, a12a, a13⟩ 16) -
        (smallSigma1 (w c L0 ⟨a7, a8, a11a, a12b, a13⟩ 16) -
         smallSigma1 (w c L0 ⟨a7, a8, a11a, a12a, a13⟩ 16))) := by
    intro a11a a11b a12a a12b a13
    have hw18 : ∀ a11 a12 : Word, w c L0 ⟨a7, a8, a11, a12, a13⟩ 18 =
        w c L0 ⟨a7, a8, 0#32, a12, a13⟩ 18 - a11 := by
      intro a11 a12; rw [w18_r21 c h21, w18_r21 c h21]
      exact impliedWord_oldest (c.coeff 18) ⟨ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a13, a12, 0#32⟩ ht.x2 a11
    have hw11 : ∀ a11 a12 : Word, w c L0 ⟨a7, a8, a11, a12, a13⟩ 11 =
        a12 + w c L0 ⟨a7, a8, a11, 0#32, a13⟩ 11 := by
      intro a11 a12; rw [w11_r21 c h21, w11_r21 c h21]
      have hnext : ∀ (k : Word) (h : History) (nxt : Word),
          impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
        intro k h nxt; simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
      exact hnext (c.coeff 11) ⟨a11, a10v, a9v, a8, a7, c.c6, c.c5, L0.a4⟩ a12
    have hr : ∀ a11 a12 : Word, rightPart c 18 ⟨a7, a8, a11, a12, a13⟩ =
        (w c L0 ⟨a7, a8, 0#32, a12, a13⟩ 18 - a12) -
        (a11 + w c L0 ⟨a7, a8, a11, 0#32, a13⟩ 11) -
        smallSigma1 (w c L0 ⟨a7, a8, a11, a12, a13⟩ 16) := by
      intro a11 a12
      change w c L0 ⟨a7, a8, a11, a12, a13⟩ 18 -
        (smallSigma1 (w c L0 ⟨a7, a8, a11, a12, a13⟩ 16) + w c L0 ⟨a7, a8, a11, a12, a13⟩ 11) = _
      rw [hw18 a11 a12, hw11 a11 a12]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    unfold mixDiff
    rw [hr a11b a12b, hr a11b a12a, hr a11a a12b, hr a11a a12a]
    have halg : ∀ Ab Aa Bb Ba s11 s10 s01 s00 : Word,
        (Ab - Bb - s11) - (Aa - Bb - s10) - ((Ab - Ba - s01) - (Aa - Ba - s00)) =
        -(s11 - s10 - (s01 - s00)) := by
      intro Ab Aa Bb Ba s11 s10 s01 s00
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc Ab + -Bb + -s11 + (-Aa + Bb + s10) + (-Ab + Ba + s01 + (Aa + -Ba + -s00))
          = (Ab + -Ab) + (-Aa + Aa) + (-Bb + Bb) + (Ba + -Ba) + (-s11 + s10 + (s01 + -s00)) := by
            ac_rfl
        _ = _ := by
            rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg, BitVec.add_right_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    exact halg _ _ _ _ _ _ _ _
  let a12Zero (a13 : Word) : Word := temp2 ht.x6 ht.x7 a13 - ht.x5
  let flipB (a12 a13 : Word) : Bool :=
    let e := a12 + (ht.x5 - temp2 ht.x6 ht.x7 a13)
    (a12.getLsbD 31 != a10v.getLsbD 31) ^^
      (if e.getLsbD 31 then true else (a13.getLsbD 31 != a12.getLsbD 31))
  have hfinish_msb : ∀ a12a a12b a13 : Word, flipB a12b a13 ≠ flipB a12a a13 →
      mixDiff (rightPart c 18)
        ⟨a7, a8, 0x80000000#32, a12b, a13⟩ ⟨a7, a8, 0x80000000#32, a12a, a13⟩
        ⟨a7, a8, 0#32, a12b, a13⟩ ⟨a7, a8, 0#32, a12a, a13⟩ ≠ 0#32 := by
    intro a12a a12b a13 hne
    rw [hmix18 0#32 0x80000000#32 a12a a12b a13]
    have hw16 : ∀ a12 : Word, w c L0 ⟨a7, a8, 0x80000000#32, a12, a13⟩ 16 =
        if flipB a12 a13 then w c L0 ⟨a7, a8, 0#32, a12, a13⟩ 16 ^^^ 0x80000000#32
        else w c L0 ⟨a7, a8, 0#32, a12, a13⟩ 16 := by
      intro a12; rw [w16_r21 c h21, w16_r21 c h21]
      exact impliedWord_x5_msb_flip (c.coeff 16) ht.x5 ht.x6 ht.x7 a13 a12 a10v a9v ht.x4
    rw [hw16 a12b, hw16 a12a]
    cases hfb : flipB a12b a13 <;> cases hfa : flipB a12a a13
    · exact absurd (hfb.trans hfa.symm) hne
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h0
      have h1 : smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12a, a13⟩ 16 ^^^ 0x80000000#32) -
          smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12a, a13⟩ 16) = 0#32 := by
        let sb := smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12b, a13⟩ 16)
        let sa := smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12a, a13⟩ 16)
        let sa' := smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12a, a13⟩ 16 ^^^ 0x80000000#32)
        have : -(sb - sa' - (sb - sa)) = sa' - sa := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc -sb + sa' + (sb + -sa) = (-sb + sb) + (sa' + -sa) := by ac_rfl
            _ = sa' + -sa := by rw [BitVec.add_left_neg, BitVec.zero_add]
        exact this.symm.trans h0
      exact smallSigma1_xor_msb_ne _ (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h0
      have h1 : -(smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12b, a13⟩ 16 ^^^ 0x80000000#32) -
          smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12b, a13⟩ 16)) = 0#32 := by
        let sb := smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12b, a13⟩ 16)
        let sb' := smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12b, a13⟩ 16 ^^^ 0x80000000#32)
        let sa := smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12a, a13⟩ 16)
        have : -(sb' - sa - (sb - sa)) = -(sb' - sb) := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc -sb' + sa + (sb + -sa) = (sa + -sa) + (-sb' + sb) := by ac_rfl
            _ = -sb' + sb := by rw [BitVec.add_right_neg, BitVec.zero_add]
        exact this.symm.trans h0
      have h2 : smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12b, a13⟩ 16 ^^^ 0x80000000#32) -
          smallSigma1 (w c L0 ⟨a7, a8, 0#32, a12b, a13⟩ 16) = 0#32 := by
        simpa only [BitVec.neg_neg, BitVec.neg_zero] using congrArg (fun u : Word => -u) h1
      exact smallSigma1_xor_msb_ne _ (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h2)
    · exact absurd (hfb.trans hfa.symm) hne
  have he_add : ∀ a13 d : Word,
      (a12Zero a13 + d) + (ht.x5 - temp2 ht.x6 ht.x7 a13) = d := by
    intro a13 d; unfold a12Zero; simp only [BitVec.sub_eq_add_neg]
    calc temp2 ht.x6 ht.x7 a13 + -ht.x5 + d + (ht.x5 + -temp2 ht.x6 ht.x7 a13)
        = (temp2 ht.x6 ht.x7 a13 + -temp2 ht.x6 ht.x7 a13) + (-ht.x5 + ht.x5) + d := by ac_rfl
      _ = d := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  have h13_nondeg : ∀ a13 : Word, a13.getLsbD 31 = false → a12Zero a13 ≠ 0#32 →
      ∃ a12a a12b : Word, flipB a12b a13 ≠ flipB a12a a13 := by
    intro a13 h13f hz0
    let z := a12Zero a13
    by_cases hz31 : z.getLsbD 31 = true
    · refine ⟨z, z + 0x80000000#32, ?_⟩
      simp only [flipB]
      rw [show z + (ht.x5 - temp2 ht.x6 ht.x7 a13) = 0#32 by
            simpa only [BitVec.add_zero] using he_add a13 0#32,
          he_add a13 0x80000000#32, add_msb_eq_xor_msb, BitVec.getLsbD_xor, hz31, h13f]
      have h0 : (0#32 : Word).getLsbD 31 = false := by decide
      have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
      rw [h0, h1]; cases a10v.getLsbD 31 <;> decide
    · have hz31f : z.getLsbD 31 = false := by cases h : z.getLsbD 31 <;> simp_all
      have hz8 : z ≠ 0x80000000#32 := by
        intro heq; have h1 := congrArg (fun w : Word => w.getLsbD 31) heq
        rw [hz31f] at h1; exact Bool.noConfusion h1
      have hsub31 : (z + 0xffffffff#32).getLsbD 31 = false :=
        (sub_one_msb_eq z hz0 hz8).trans hz31f
      refine ⟨z + 0xffffffff#32, z + 0x80000000#32, ?_⟩
      simp only [flipB]
      rw [he_add a13 0xffffffff#32, he_add a13 0x80000000#32,
        add_msb_eq_xor_msb, BitVec.getLsbD_xor, hz31f, hsub31]
      have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
      have hff : (0xffffffff#32 : Word).getLsbD 31 = true := by decide
      rw [h1, hff]; simp only [↓reduceIte]; cases a10v.getLsbD 31 <;> decide
  by_cases hz1 : a12Zero 1#32 = 0#32
  · -- Degenerate case `a12Zero 1#32 = 0#32`: `a13 = 1#32`, `a10v[0] = false`, use bit 0 (`a11 ∈ {0, 1}`)!
    refine ⟨a7, a8, 0#32, 1#32, 0#32, 0xffffffff#32, 1#32, ?_⟩
    rw [hmix18 0#32 1#32 0#32 0xffffffff#32 1#32]
    have he0 : 0#32 + (ht.x5 - temp2 ht.x6 ht.x7 1#32) = 0#32 := by
      have h := he_add 1#32 0#32; rw [hz1, BitVec.add_zero] at h; exact h
    have he1 : 0xffffffff#32 + (ht.x5 - temp2 ht.x6 ht.x7 1#32) = 0xffffffff#32 := by
      have h := he_add 1#32 0xffffffff#32; rw [hz1, BitVec.zero_add] at h; exact h
    have ha10v0 : a10v.getLsbD 0 = false := ha10_0
    have ha10_eq : ∀ u v w, a10 c ⟨a7, a8, u, v, w⟩ = a10v := fun _ _ _ => by unfold a10v a10 a9; rfl
    have ha9_eq : ∀ u v w, a9 c ⟨a7, a8, u, v, w⟩ = a9v := fun _ _ _ => by unfold a9v a9; rfl
    have hw_ff : w c L0 ⟨a7, a8, 1#32, 0xffffffff#32, 1#32⟩ 16 =
        w c L0 ⟨a7, a8, 0#32, 0xffffffff#32, 1#32⟩ 16 := by
      rw [w16_r21 c h21, w16_r21 c h21]; dsimp only; rw [ha10_eq, ha10_eq, ha9_eq, ha9_eq]
      have hbit := impliedWord_x5_bit_eAllOnes (c.coeff 16) ht.x5 ht.x6 ht.x7 1#32 0xffffffff#32
        a10v a9v ht.x4 0 (by decide) he1
      have hsh : (1#32 : Word) <<< 0 = 1#32 := by decide
      have hff0 : (0xffffffff#32 : Word).getLsbD 0 = true := by decide
      simp only [hsh, hff0, ha10v0, Bool.true_eq_false, ↓reduceIte, BitVec.add_sub_cancel] at hbit
      exact hbit
    have hw_0 : w c L0 ⟨a7, a8, 1#32, 0#32, 1#32⟩ 16 =
        w c L0 ⟨a7, a8, 0#32, 0#32, 1#32⟩ 16 + 1#32 := by
      rw [w16_r21 c h21, w16_r21 c h21]; dsimp only; rw [ha10_eq, ha10_eq, ha9_eq, ha9_eq]
      have hbit := impliedWord_x5_bit_e0 (c.coeff 16) ht.x5 ht.x6 ht.x7 1#32 0#32
        a10v a9v ht.x4 0 (by decide) he0
      have hsh : (1#32 : Word) <<< 0 = 1#32 := by decide
      have h00 : (0#32 : Word).getLsbD 0 = false := by decide
      have h10 : (1#32 : Word).getLsbD 0 = true := by decide
      simp only [hsh, h00, h10, ha10v0, Bool.true_eq_false, ↓reduceIte, BitVec.add_zero] at hbit
      exact hbit
    rw [hw_ff, hw_0]
    let sf := smallSigma1 (w c L0 ⟨a7, a8, 0#32, 0xffffffff#32, 1#32⟩ 16)
    let s0 := smallSigma1 (w c L0 ⟨a7, a8, 0#32, 0#32, 1#32⟩ 16)
    let s1 := smallSigma1 (w c L0 ⟨a7, a8, 0#32, 0#32, 1#32⟩ 16 + 1#32)
    have halg : -(sf - s1 - (sf - s0)) = s1 - s0 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc -sf + s1 + (sf + -s0) = (-sf + sf) + (s1 + -s0) := by ac_rfl
        _ = s1 + -s0 := by rw [BitVec.add_left_neg, BitVec.zero_add]
    rw [halg]
    intro h0
    exact smallSigma1_add_one_ne _ (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h0)
  · obtain ⟨a12a, a12b, hne⟩ := h13_nondeg 1#32 (by decide) hz1
    exact ⟨a7, a8, 0#32, 0x80000000#32, a12a, a12b, 1#32, hfinish_msb a12a a12b 1#32 hne⟩

/-- **Edge 4 (`(a12, a13)` in `R19`)**: universal across ALL `(coeff, initial, target, c5, c6)`! -/
theorem r19_couples_a12_a13 (c : Config) (h21 : c.rounds = 21) :
    ∃ a7 a8 a11 a12a a12b a13a a13b : Word,
      mixDiff (rightPart c 19)
        ⟨a7, a8, a11, a12b, a13b⟩ ⟨a7, a8, a11, a12b, a13a⟩
        ⟨a7, a8, a11, a12a, a13b⟩ ⟨a7, a8, a11, a12a, a13a⟩ ≠ 0#32 := by
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let ht := historyOf c.target
  let a10v := a10 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
  have hmix19 : ∀ a11 a12a a12b a13a a13b : Word,
      mixDiff (rightPart c 19)
        ⟨0#32, 0#32, a11, a12b, a13b⟩ ⟨0#32, 0#32, a11, a12b, a13a⟩
        ⟨0#32, 0#32, a11, a12a, a13b⟩ ⟨0#32, 0#32, a11, a12a, a13a⟩ =
      -(smallSigma1 (w c L0 ⟨0#32, 0#32, a11, a12b, a13b⟩ 17) -
        smallSigma1 (w c L0 ⟨0#32, 0#32, a11, a12b, a13a⟩ 17) -
        (smallSigma1 (w c L0 ⟨0#32, 0#32, a11, a12a, a13b⟩ 17) -
         smallSigma1 (w c L0 ⟨0#32, 0#32, a11, a12a, a13a⟩ 17))) := by
    intro a11 a12a a12b a13a a13b
    have hw19 : ∀ a12 a13 : Word, w c L0 ⟨0#32, 0#32, a11, a12, a13⟩ 19 =
        w c L0 ⟨0#32, 0#32, a11, 0#32, a13⟩ 19 - a12 := by
      intro a12 a13; rw [w19_r21 c h21, w19_r21 c h21]
      exact impliedWord_oldest (c.coeff 19) ⟨ht.x2, ht.x3, ht.x4, ht.x5, ht.x6, ht.x7, a13, 0#32⟩ ht.x1 a12
    have hw12 : ∀ a12 a13 : Word, w c L0 ⟨0#32, 0#32, a11, a12, a13⟩ 12 =
        a13 + w c L0 ⟨0#32, 0#32, a11, a12, 0#32⟩ 12 := by
      intro a12 a13; rw [w12_r21 c h21, w12_r21 c h21]
      have hnext : ∀ (k : Word) (h : History) (nxt : Word),
          impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
        intro k h nxt; simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]
      exact hnext (c.coeff 12) ⟨a12, a11, a10v, a9 c ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩, 0#32, 0#32, c.c6, c.c5⟩ a13
    have hr : ∀ a12 a13 : Word, rightPart c 19 ⟨0#32, 0#32, a11, a12, a13⟩ =
        (w c L0 ⟨0#32, 0#32, a11, 0#32, a13⟩ 19 - a13) -
        (a12 + w c L0 ⟨0#32, 0#32, a11, a12, 0#32⟩ 12) -
        smallSigma1 (w c L0 ⟨0#32, 0#32, a11, a12, a13⟩ 17) := by
      intro a12 a13
      change w c L0 ⟨0#32, 0#32, a11, a12, a13⟩ 19 -
        (smallSigma1 (w c L0 ⟨0#32, 0#32, a11, a12, a13⟩ 17) + w c L0 ⟨0#32, 0#32, a11, a12, a13⟩ 12) = _
      rw [hw19 a12 a13, hw12 a12 a13]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    unfold mixDiff
    rw [hr a12b a13b, hr a12b a13a, hr a12a a13b, hr a12a a13a]
    have halg : ∀ Ab Aa Bb Ba s11 s10 s01 s00 : Word,
        (Ab - Bb - s11) - (Aa - Bb - s10) - ((Ab - Ba - s01) - (Aa - Ba - s00)) =
        -(s11 - s10 - (s01 - s00)) := by
      intro Ab Aa Bb Ba s11 s10 s01 s00
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc Ab + -Bb + -s11 + (-Aa + Bb + s10) + (-Ab + Ba + s01 + (Aa + -Ba + -s00))
          = (Ab + -Ab) + (-Aa + Aa) + (-Bb + Bb) + (Ba + -Ba) + (-s11 + s10 + (s01 + -s00)) := by
            ac_rfl
        _ = _ := by
            rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_left_neg, BitVec.add_right_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    exact halg _ _ _ _ _ _ _ _
  let z : Word := temp2 ht.x5 ht.x6 ht.x7 - ht.x4
  have he_add : ∀ d : Word, (z + d) + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = d := by
    intro d; unfold z; simp only [BitVec.sub_eq_add_neg]
    calc temp2 ht.x5 ht.x6 ht.x7 + -ht.x4 + d + (ht.x4 + -temp2 ht.x5 ht.x6 ht.x7)
        = (temp2 ht.x5 ht.x6 ht.x7 + -temp2 ht.x5 ht.x6 ht.x7) + (-ht.x4 + ht.x4) + d := by ac_rfl
      _ = d := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.zero_add, BitVec.zero_add]
  let flipB (a13 : Word) : Bool :=
    let e := a13 + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7)
    (a13.getLsbD 31 != (0#32 : Word).getLsbD 31) ^^
      (if e.getLsbD 31 then true else (ht.x7.getLsbD 31 != a13.getLsbD 31))
  have hfinish_msb : ∀ a13a a13b : Word, flipB a13b ≠ flipB a13a →
      mixDiff (rightPart c 19)
        ⟨0#32, 0#32, 0#32, 0x80000000#32, a13b⟩ ⟨0#32, 0#32, 0#32, 0x80000000#32, a13a⟩
        ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ ⟨0#32, 0#32, 0#32, 0#32, a13a⟩ ≠ 0#32 := by
    intro a13a a13b hne
    rw [hmix19 0#32 0#32 0x80000000#32 a13a a13b]
    have hw17 : ∀ a13 : Word, w c L0 ⟨0#32, 0#32, 0#32, 0x80000000#32, a13⟩ 17 =
        if flipB a13 then w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13⟩ 17 ^^^ 0x80000000#32
        else w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13⟩ 17 := by
      intro a13; rw [w17_r21 c h21, w17_r21 c h21]
      exact impliedWord_x5_msb_flip (c.coeff 17) ht.x4 ht.x5 ht.x6 ht.x7 a13 0#32 a10v ht.x3
    rw [hw17 a13b, hw17 a13a]
    cases hfb : flipB a13b <;> cases hfa : flipB a13a
    · exact absurd (hfb.trans hfa.symm) hne
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h0
      have h1 : smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13a⟩ 17 ^^^ 0x80000000#32) -
          smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13a⟩ 17) = 0#32 := by
        let sb := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ 17)
        let sa := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13a⟩ 17)
        let sa' := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13a⟩ 17 ^^^ 0x80000000#32)
        have : -(sb - sa' - (sb - sa)) = sa' - sa := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc -sb + sa' + (sb + -sa) = (-sb + sb) + (sa' + -sa) := by ac_rfl
            _ = sa' + -sa := by rw [BitVec.add_left_neg, BitVec.zero_add]
        exact this.symm.trans h0
      exact smallSigma1_xor_msb_ne _ (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro h0
      have h1 : -(smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ 17 ^^^ 0x80000000#32) -
          smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ 17)) = 0#32 := by
        let sb := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ 17)
        let sb' := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ 17 ^^^ 0x80000000#32)
        let sa := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13a⟩ 17)
        have : -(sb' - sa - (sb - sa)) = -(sb' - sb) := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc -sb' + sa + (sb + -sa) = (sa + -sa) + (-sb' + sb) := by ac_rfl
            _ = -sb' + sb := by rw [BitVec.add_right_neg, BitVec.zero_add]
        exact this.symm.trans h0
      have h2 : smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ 17 ^^^ 0x80000000#32) -
          smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, a13b⟩ 17) = 0#32 := by
        simpa only [BitVec.neg_neg, BitVec.neg_zero] using congrArg (fun u : Word => -u) h1
      exact smallSigma1_xor_msb_ne _ (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h2)
    · exact absurd (hfb.trans hfa.symm) hne
  by_cases hz31 : z.getLsbD 31 ≠ ht.x7.getLsbD 31
  · refine ⟨0#32, 0#32, 0#32, 0#32, 0x80000000#32, z, z + 0x80000000#32,
      hfinish_msb z (z + 0x80000000#32) ?_⟩
    simp only [flipB]
    rw [show z + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = 0#32 by
          simpa only [BitVec.add_zero] using he_add 0#32,
        he_add 0x80000000#32, add_msb_eq_xor_msb, BitVec.getLsbD_xor]
    have h0 : (0#32 : Word).getLsbD 31 = false := by decide
    have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
    rw [h0, h1]
    cases hz : z.getLsbD 31 <;> cases hx : ht.x7.getLsbD 31 <;>
      rw [hz, hx] at hz31 <;> first | exact absurd rfl hz31 | decide
  · by_cases hznon : z ≠ 0#32 ∧ z ≠ 0x80000000#32
    · refine ⟨0#32, 0#32, 0#32, 0#32, 0x80000000#32, z + 0xffffffff#32, z + 0x80000000#32,
        hfinish_msb (z + 0xffffffff#32) (z + 0x80000000#32) ?_⟩
      simp only [flipB]
      rw [he_add 0xffffffff#32, he_add 0x80000000#32,
        add_msb_eq_xor_msb, BitVec.getLsbD_xor, sub_one_msb_eq z hznon.1 hznon.2]
      have h0 : (0#32 : Word).getLsbD 31 = false := by decide
      have h1 : (0x80000000#32 : Word).getLsbD 31 = true := by decide
      have hff : (0xffffffff#32 : Word).getLsbD 31 = true := by decide
      rw [h0, h1, hff]; simp only [↓reduceIte]; cases z.getLsbD 31 <;> decide
    · -- Degenerate case `z = 0#32 ∨ z = 0x80000000#32` (so `z[0] = false, z[1] = false`):
      have ha10_eq : ∀ u v w, a10 c ⟨0#32, 0#32, u, v, w⟩ = a10v := fun _ _ _ => by unfold a10v a10 a9; rfl
      have hz_or : z = 0#32 ∨ z = 0x80000000#32 := by
        apply Classical.byContradiction; intro h; exact hznon ⟨fun h0 => h (Or.inl h0), fun h8 => h (Or.inr h8)⟩
      have hz0 : z.getLsbD 0 = false := by rcases hz_or with h | h <;> rw [h] <;> decide
      have hz1 : z.getLsbD 1 = false := by rcases hz_or with h | h <;> rw [h] <;> decide
      have hzm_ff : ∀ m, m < 2 → (z + 0xffffffff#32).getLsbD m = true := by
        intro m hm; rcases hz_or with h | h <;> rw [h]
        · have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> decide
        · have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> decide
      have hcase_ht : ∀ m, m < 2 → ht.x7.getLsbD m = true →
          mixDiff (rightPart c 19)
            ⟨0#32, 0#32, 0#32, 1#32 <<< m, z + 0xffffffff#32⟩ ⟨0#32, 0#32, 0#32, 1#32 <<< m, z⟩
            ⟨0#32, 0#32, 0#32, 0#32, z + 0xffffffff#32⟩ ⟨0#32, 0#32, 0#32, 0#32, z⟩ ≠ 0#32 := by
        intro m hm hxm
        rw [hmix19 0#32 0#32 (1#32 <<< m) z (z + 0xffffffff#32)]
        have he0 : z + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = 0#32 := by
          simpa only [BitVec.add_zero] using he_add 0#32
        have hzm : z.getLsbD m = false := by
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> assumption
        have hw_ff : w c L0 ⟨0#32, 0#32, 0#32, 1#32 <<< m, z + 0xffffffff#32⟩ 17 =
            w c L0 ⟨0#32, 0#32, 0#32, 0#32, z + 0xffffffff#32⟩ 17 := by
          rw [w17_r21 c h21, w17_r21 c h21]; dsimp only; rw [ha10_eq, ha10_eq]
          have hbit := impliedWord_x5_bit_eAllOnes (c.coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
            (z + 0xffffffff#32) 0#32 a10v ht.x3 m (by omega) (he_add 0xffffffff#32)
          rw [hzm_ff m hm, BitVec.getLsbD_zero] at hbit
          simp only [Bool.true_eq_false, ↓reduceIte, BitVec.add_sub_cancel] at hbit
          exact hbit
        have hw_0 : w c L0 ⟨0#32, 0#32, 0#32, 1#32 <<< m, z⟩ 17 =
            w c L0 ⟨0#32, 0#32, 0#32, 0#32, z⟩ 17 + (1#32 <<< m) := by
          rw [w17_r21 c h21, w17_r21 c h21]; dsimp only; rw [ha10_eq, ha10_eq]
          have hbit := impliedWord_x5_bit_e0 (c.coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
            z 0#32 a10v ht.x3 m (by omega) he0
          rw [hzm, hxm, BitVec.getLsbD_zero] at hbit
          simp only [↓reduceIte, Bool.true_eq_false, BitVec.add_zero] at hbit
          exact hbit
        rw [hw_ff, hw_0]
        let sf := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, z + 0xffffffff#32⟩ 17)
        let s0 := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, z⟩ 17)
        let s1 := smallSigma1 (w c L0 ⟨0#32, 0#32, 0#32, 0#32, z⟩ 17 + (1#32 <<< m))
        have halg : -(sf - s1 - (sf - s0)) = s1 - s0 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc -sf + s1 + (sf + -s0) = (-sf + sf) + (s1 + -s0) := by ac_rfl
            _ = s1 + -s0 := by rw [BitVec.add_left_neg, BitVec.zero_add]
        rw [halg]; intro h0
        exact smallSigma1_add_pow2_ne _ m (by omega)
          (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h0)
      cases hx0 : ht.x7.getLsbD 0
      · cases hx1 : ht.x7.getLsbD 1
        · -- Both `ht.x7[0] = false` and `ht.x7[1] = false`: use `a11` to set `g0[m] = false` (`m ∈ {0, 1}`)!
          have hcase_pow2 : ∀ (m : Nat) (hm : m < 2) (a11 : Word),
              a11.getLsbD m = false →
              (a11 + (ht.x6 - temp2 ht.x7 (z + (1#32 <<< m)) 0#32)).getLsbD m = false →
              mixDiff (rightPart c 19)
                ⟨0#32, 0#32, a11, 1#32 <<< m, z + (1#32 <<< m)⟩ ⟨0#32, 0#32, a11, 1#32 <<< m, z⟩
                ⟨0#32, 0#32, a11, 0#32, z + (1#32 <<< m)⟩ ⟨0#32, 0#32, a11, 0#32, z⟩ ≠ 0#32 := by
            intro m hm a11 ha11m hg0m
            rw [hmix19 a11 0#32 (1#32 <<< m) z (z + (1#32 <<< m))]
            have he0 : z + (ht.x4 - temp2 ht.x5 ht.x6 ht.x7) = 0#32 := by
              simpa only [BitVec.add_zero] using he_add 0#32
            have hzm : z.getLsbD m = false := by
              have : m = 0 ∨ m = 1 := by omega
              rcases this with rfl | rfl <;> assumption
            have hxm : ht.x7.getLsbD m = false := by
              have : m = 0 ∨ m = 1 := by omega
              rcases this with rfl | rfl <;> assumption
            have hzm1 : (z + (1#32 <<< m)).getLsbD m = true := by
              rcases hz_or with h | h <;> rw [h]
              · have : m = 0 ∨ m = 1 := by omega
                rcases this with rfl | rfl <;> decide
              · have : m = 0 ∨ m = 1 := by omega
                rcases this with rfl | rfl <;> decide
            have hw_0 : w c L0 ⟨0#32, 0#32, a11, 1#32 <<< m, z⟩ 17 =
                w c L0 ⟨0#32, 0#32, a11, 0#32, z⟩ 17 := by
              rw [w17_r21 c h21, w17_r21 c h21]; dsimp only; rw [ha10_eq, ha10_eq]
              have hbit := impliedWord_x5_bit_e0 (c.coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
                z a11 a10v ht.x3 m (by omega) he0
              rw [hzm, ha11m, hxm] at hbit
              simp only [↓reduceIte, BitVec.add_zero] at hbit
              exact hbit
            have hw_p : w c L0 ⟨0#32, 0#32, a11, 1#32 <<< m, z + (1#32 <<< m)⟩ 17 =
                w c L0 ⟨0#32, 0#32, a11, 0#32, z + (1#32 <<< m)⟩ 17 +
                  (if (0#32 + (ht.x5 - temp2 ht.x6 ht.x7 (z + (1#32 <<< m)))).getLsbD m
                    then (1#32 <<< (m + 2)) else (1#32 <<< (m + 1))) := by
              rw [w17_r21 c h21, w17_r21 c h21]; dsimp only; rw [ha10_eq, ha10_eq]
              exact impliedWord_x5_bit_ePow2 (c.coeff 17) ht.x4 ht.x5 ht.x6 ht.x7
                (z + (1#32 <<< m)) a11 a10v ht.x3 m hm (he_add (1#32 <<< m)) hxm hzm1 ha11m hg0m
            rw [hw_0, hw_p]
            let s0 := smallSigma1 (w c L0 ⟨0#32, 0#32, a11, 0#32, z⟩ 17)
            let sp := smallSigma1 (w c L0 ⟨0#32, 0#32, a11, 0#32, z + (1#32 <<< m)⟩ 17)
            let d : Word := if (0#32 + (ht.x5 - temp2 ht.x6 ht.x7 (z + (1#32 <<< m)))).getLsbD m
              then (1#32 <<< (m + 2)) else (1#32 <<< (m + 1))
            let sp' := smallSigma1 (w c L0 ⟨0#32, 0#32, a11, 0#32, z + (1#32 <<< m)⟩ 17 + d)
            have halg : -(sp' - s0 - (sp - s0)) = -(sp' - sp) := by
              simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
              calc -sp' + s0 + (sp + -s0) = (s0 + -s0) + (-sp' + sp) := by ac_rfl
                _ = -sp' + sp := by rw [BitVec.add_right_neg, BitVec.zero_add]
            rw [halg]; intro h0
            have h1 : sp' - sp = 0#32 := by
              simpa only [BitVec.neg_neg, BitVec.neg_zero] using congrArg (fun u : Word => -u) h0
            have h2 : sp' = sp := by
              simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h1
            cases hf0m : (0#32 + (ht.x5 - temp2 ht.x6 ht.x7 (z + (1#32 <<< m)))).getLsbD m
            · simp only [sp', d, hf0m, Bool.false_eq_true, ↓reduceIte] at h2
              exact smallSigma1_add_pow2_ne _ (m + 1) (by omega) h2
            · simp only [sp', d, hf0m, ↓reduceIte] at h2
              exact smallSigma1_add_pow2_ne _ (m + 2) (by omega) h2
          let G0 := ht.x6 - temp2 ht.x7 (z + 1#32) 0#32
          cases hG0 : G0.getLsbD 0
          · exact ⟨0#32, 0#32, 0#32, 0#32, 1#32 <<< 0, z, z + (1#32 <<< 0),
              hcase_pow2 0 (by decide) 0#32 (by decide) (by
                simpa only [show (1#32 : Word) <<< 0 = 1#32 by decide, BitVec.zero_add] using hG0)⟩
          · let G1 := ht.x6 - temp2 ht.x7 (z + 2#32) 0#32
            have hG1_0 : G1.getLsbD 0 = true := by
              have hmaj_eq : ∀ u : Word, (majority ht.x7 u 0#32).getLsbD 0 = false := by
                intro u; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
                  BitVec.getLsbD_zero, hx0]; cases u.getLsbD 0 <;> rfl
              have hlow1 : lowEq 1 (temp2 ht.x7 (z + 2#32) 0#32) (temp2 ht.x7 (z + 1#32) 0#32) := by
                intro i hi; rw [show i = 0 by omega]
                unfold temp2
                rw [BitVec.getLsbD_add (by decide), BitVec.getLsbD_add (by decide),
                  BitVec.carry_zero, BitVec.carry_zero, hmaj_eq, hmaj_eq]
              have hsub := lowEq_sub' (lowEq_refl 1 ht.x6) hlow1
              exact (hsub 0 (by decide)).trans hG0
            cases hG1 : G1.getLsbD 1
            · exact ⟨0#32, 0#32, 0#32, 0#32, 1#32 <<< 1, z, z + (1#32 <<< 1),
                hcase_pow2 1 (by decide) 0#32 (by decide) (by
                  simpa only [show (1#32 : Word) <<< 1 = 2#32 by decide, BitVec.zero_add] using hG1)⟩
            · exact ⟨0#32, 0#32, 1#32, 0#32, 1#32 <<< 1, z, z + (1#32 <<< 1),
                hcase_pow2 1 (by decide) 1#32 (by decide) (by
                  change (1#32 + G1).getLsbD 1 = false
                  rw [BitVec.getLsbD_add (by decide), BitVec.carry_succ, BitVec.carry_zero]
                  have h10 : (1#32 : Word).getLsbD 0 = true := by decide
                  have h11 : (1#32 : Word).getLsbD 1 = false := by decide
                  rw [h10, h11, hG1_0, hG1]; rfl)⟩
        · exact ⟨0#32, 0#32, 0#32, 0#32, 1#32 <<< 1, z, z + 0xffffffff#32, hcase_ht 1 (by decide) hx1⟩
      · exact ⟨0#32, 0#32, 0#32, 0#32, 1#32 <<< 0, z, z + 0xffffffff#32, hcase_ht 0 (by decide) hx0⟩

/-- **Direct `(a7, a11)` Coupling inside `R18` on `AltC6_21`**:
Even inside the dual-elimination slice `AltC6_21`, `a7` and `a11` are strictly coupled inside `R18`
with exact mixed difference `-(bigSigma1 1#32 + bigSigma1 0xffffffff#32) ≠ 0#32`! -/
theorem r18_couples_a7_a11_altC6 (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) :
    let c := altC6Config coeff initial target
    let T11 : Word := temp2 0xaaaaaaaa#32 0x55555555#32 0x55555555#32
    mixDiff (rightPart c 18)
      (mkAltR 1#32 (T11 - 1#32) a12 a13) (mkAltR 1#32 T11 a12 a13)
      (mkAltR 0#32 (T11 - 1#32) a12 a13) (mkAltR 0#32 T11 a12 a13) =
      -(bigSigma1 1#32 + bigSigma1 0xffffffff#32) ∧
    mixDiff (rightPart c 18)
      (mkAltR 1#32 (T11 - 1#32) a12 a13) (mkAltR 1#32 T11 a12 a13)
      (mkAltR 0#32 (T11 - 1#32) a12 a13) (mkAltR 0#32 T11 a12 a13) ≠ 0#32 := by
  let c := altC6Config coeff initial target
  let L0 : LeftVars := ⟨0#32, 0#32, 0#32, 0#32⟩
  let T11 : Word := temp2 0xaaaaaaaa#32 0x55555555#32 0x55555555#32
  have hw18_indep : ∀ a7 a11, w c L0 (mkAltR a7 a11 a12 a13) 18 =
      w c L0 (mkAltR 0#32 a11 a12 a13) 18 := fun a7 a11 => by rw [w18_r21 _ rfl, w18_r21 _ rfl]; rfl
  have hw11_form : ∀ a7 a11 : Word,
      w c L0 (mkAltR a7 a11 a12 a13) 11 =
        (a12 - temp2 a11 0xaaaaaaaa#32 0x55555555#32 - coeff 11) -
        (0#32 + (0x55555555#32 - temp2 a7 0x55555555#32 0xaaaaaaaa#32)) -
        bigSigma1 (a7 + (a11 - T11)) := by
    intro a7 a11
    rw [w11_r21 _ rfl, altC6_a9_eq, altC6_a10_eq]
    simp only [impliedWord, temp1Base, stateOf, c, L0, altC6Config, mkAltR]
    have he9 : 0xaaaaaaaa#32 + (0x55555555#32 - temp2 0x55555555#32 a7 0x55555555#32) = 0#32 := by
      rw [temp2_same_outer]; decide
    have he10 : 0x55555555#32 + (0xaaaaaaaa#32 - temp2 0x55555555#32 0x55555555#32 a7) = 0#32 := by
      rw [temp2_same_left]; decide
    have hch0 : choose (a7 + (a11 - T11)) 0#32 0#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
        Bool.and_false, Bool.xor_self]
    rw [he9, he10, hch0, BitVec.add_zero]
    simp only [T11, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hr : ∀ a7 a11 : Word, rightPart c 18 (mkAltR a7 a11 a12 a13) =
      (w c L0 (mkAltR 0#32 a11 a12 a13) 18 - smallSigma1 (w c L0 (mkAltR 0#32 a11 a12 a13) 16) -
        (a12 - temp2 a11 0xaaaaaaaa#32 0x55555555#32 - coeff 11)) +
      (0#32 + (0x55555555#32 - temp2 a7 0x55555555#32 0xaaaaaaaa#32)) +
      bigSigma1 (a7 + (a11 - T11)) := by
    intro a7 a11
    change w c L0 (mkAltR a7 a11 a12 a13) 18 -
      (smallSigma1 (w c L0 (mkAltR a7 a11 a12 a13) 16) + w c L0 (mkAltR a7 a11 a12 a13) 11) = _
    rw [hw18_indep a7 a11, altC6_w16_indep_a7 coeff initial target L0 a7 0#32 a11 a12 a13,
      hw11_form a7 a11]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  have heq : mixDiff (rightPart c 18)
      (mkAltR 1#32 (T11 - 1#32) a12 a13) (mkAltR 1#32 T11 a12 a13)
      (mkAltR 0#32 (T11 - 1#32) a12 a13) (mkAltR 0#32 T11 a12 a13) =
      -(bigSigma1 1#32 + bigSigma1 0xffffffff#32) := by
    unfold mixDiff
    rw [hr 1#32 (T11 - 1#32), hr 1#32 T11, hr 0#32 (T11 - 1#32), hr 0#32 T11]
    have h1 : 1#32 + ((T11 - 1#32) - T11) = 0#32 := by
      simp only [BitVec.sub_eq_add_neg]
      calc 1#32 + (T11 + -1#32 + -T11) = (1#32 + -1#32) + (T11 + -T11) := by ac_rfl
        _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add]
    have h2 : 1#32 + (T11 - T11) = 1#32 := by rw [BitVec.sub_self, BitVec.add_zero]
    have h3 : 0#32 + ((T11 - 1#32) - T11) = 0xffffffff#32 := by
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg]
      calc T11 + -1#32 + -T11 = (T11 + -T11) + -1#32 := by ac_rfl
        _ = 0xffffffff#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]; decide
    have h4 : 0#32 + (T11 - T11) = 0#32 := by rw [BitVec.sub_self, BitVec.add_zero]
    rw [h1, h2, h3, h4, show bigSigma1 0#32 = 0#32 by decide]
    let A1 := w c L0 (mkAltR 0#32 (T11 - 1#32) a12 a13) 18 -
      smallSigma1 (w c L0 (mkAltR 0#32 (T11 - 1#32) a12 a13) 16) -
      (a12 - temp2 (T11 - 1#32) 0xaaaaaaaa#32 0x55555555#32 - coeff 11)
    let A0 := w c L0 (mkAltR 0#32 T11 a12 a13) 18 -
      smallSigma1 (w c L0 (mkAltR 0#32 T11 a12 a13) 16) -
      (a12 - temp2 T11 0xaaaaaaaa#32 0x55555555#32 - coeff 11)
    let B1 := 0#32 + (0x55555555#32 - temp2 1#32 0x55555555#32 0xaaaaaaaa#32)
    let B0 := 0#32 + (0x55555555#32 - temp2 0#32 0x55555555#32 0xaaaaaaaa#32)
    change A1 + B1 + 0#32 - (A0 + B1 + bigSigma1 1#32) -
      (A1 + B0 + bigSigma1 0xffffffff#32 - (A0 + B0 + 0#32)) = _
    simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc A1 + B1 + (-A0 + -B1 + -bigSigma1 1#32) +
          (-A1 + -B0 + -bigSigma1 0xffffffff#32 + (A0 + B0))
        = (A1 + -A1) + (-A0 + A0) + (B1 + -B1) + (-B0 + B0) +
            (-bigSigma1 1#32 + -bigSigma1 0xffffffff#32) := by ac_rfl
      _ = _ := by
          rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_right_neg, BitVec.add_left_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
  refine ⟨heq, ?_⟩
  rw [heq]; decide

/-! ### Master Graph-Theoretic Obstruction: No Non-Trivial Bipartition of `{a7, a8, a11, a12, a13}` -/

/-- Projection of `RightVars` onto the coordinates assigned to `side : Bool` by a partition
`part : Fin 5 → Bool` (indexing `(0:a7, 1:a8, 2:a11, 3:a12, 4:a13)`). -/
def projPart (part : Fin 5 → Bool) (side : Bool) (R : RightVars) : RightVars :=
  ⟨if part 0 = side then R.a7 else 0#32,
   if part 1 = side then R.a8 else 0#32,
   if part 2 = side then R.a11 else 0#32,
   if part 3 = side then R.a12 else 0#32,
   if part 4 = side then R.a13 else 0#32⟩

/-- **Master Theorem (Angle 2 Universal Spanning-Tree Obstruction)**:
For EVERY Round-21 `Step21FullSeparable` configuration `c` (`c.rounds = 21`, all `2^{256}` targets,
all `(c5, c6)`) and EVERY non-trivial bipartition `part : Fin 5 → Bool` of the 5 RIGHT words
`{a7, a8, a11, a12, a13}`, `{R18, R19, R20}` CANNOT be additively separated across `part`!
(In particular, ALL 10 two-word-per-side sub-splits `|R1| ≥ 2, |R2| ≥ 2` fail universally!) -/
theorem r21_no_nontrivial_right_bipartition (c : Config) (h21 : c.rounds = 21)
    (part : Fin 5 → Bool) (h0 : ∃ i, part i = false) (h1 : ∃ j, part j = true) :
    ¬ ∃ (f g : Nat → RightVars → Word),
        ∀ i ∈ ([18, 19, 20] : List Nat), ∀ R : RightVars,
          rightPart c i R = f i (projPart part false R) + g i (projPart part true R) := by
  rintro ⟨f, g, hsep⟩
  have h18 := hsep 18 (by decide)
  have h19 := hsep 19 (by decide)
  have h20 := hsep 20 (by decide)
  have hedge04 : part 0 ≠ part 4 → False := by
    intro hne
    obtain ⟨a7a, a7b, a8, a11, a12, a13a, a13b, hnz⟩ := r20_couples_a7_a13 c h21
    cases hp0 : part 0 <;> cases hp4 : part 4
    · exact hne (hp0.trans hp4.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 20) (g 20)
        h20 _ _ _ _ (by simp [projPart, hp0, hp4]) (by simp [projPart, hp0, hp4])
        (by simp [projPart, hp0, hp4]) (by simp [projPart, hp0, hp4]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 20) (f 20)
        (fun R => (h20 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp0, hp4]) (by simp [projPart, hp0, hp4])
        (by simp [projPart, hp0, hp4]) (by simp [projPart, hp0, hp4]))
    · exact hne (hp0.trans hp4.symm)
  have hedge14 : part 1 ≠ part 4 → False := by
    intro hne
    obtain ⟨a7, a8a, a8b, a11, a12, a13a, a13b, hnz⟩ := r20_couples_a8_a13 c h21
    cases hp1 : part 1 <;> cases hp4 : part 4
    · exact hne (hp1.trans hp4.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 20) (g 20)
        h20 _ _ _ _ (by simp [projPart, hp1, hp4]) (by simp [projPart, hp1, hp4])
        (by simp [projPart, hp1, hp4]) (by simp [projPart, hp1, hp4]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 20) (f 20)
        (fun R => (h20 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp1, hp4]) (by simp [projPart, hp1, hp4])
        (by simp [projPart, hp1, hp4]) (by simp [projPart, hp1, hp4]))
    · exact hne (hp1.trans hp4.symm)
  have hedge23 : part 2 ≠ part 3 → False := by
    intro hne
    obtain ⟨a7, a8, a11a, a11b, a12a, a12b, a13, hnz⟩ := r18_couples_a11_a12 c h21
    cases hp2 : part 2 <;> cases hp3 : part 3
    · exact hne (hp2.trans hp3.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 18) (g 18)
        h18 _ _ _ _ (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3])
        (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 18) (f 18)
        (fun R => (h18 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3])
        (by simp [projPart, hp2, hp3]) (by simp [projPart, hp2, hp3]))
    · exact hne (hp2.trans hp3.symm)
  have hedge34 : part 3 ≠ part 4 → False := by
    intro hne
    obtain ⟨a7, a8, a11, a12a, a12b, a13a, a13b, hnz⟩ := r19_couples_a12_a13 c h21
    cases hp3 : part 3 <;> cases hp4 : part 4
    · exact hne (hp3.trans hp4.symm)
    · exact hnz (mixDiff_zero_of_add_sep (projPart part false) (projPart part true) (f 19) (g 19)
        h19 _ _ _ _ (by simp [projPart, hp3, hp4]) (by simp [projPart, hp3, hp4])
        (by simp [projPart, hp3, hp4]) (by simp [projPart, hp3, hp4]))
    · exact hnz (mixDiff_zero_of_add_sep (projPart part true) (projPart part false) (g 19) (f 19)
        (fun R => (h19 R).trans (BitVec.add_comm _ _)) _ _ _ _
        (by simp [projPart, hp3, hp4]) (by simp [projPart, hp3, hp4])
        (by simp [projPart, hp3, hp4]) (by simp [projPart, hp3, hp4]))
    · exact hne (hp3.trans hp4.symm)
  -- Spanning tree `{0-4, 1-4, 3-4, 2-3}` forces `part` to be constant!
  have hall : ∀ i : Fin 5, part i = part 4 := by
    intro i
    have h04 : part 0 = part 4 := Classical.byContradiction hedge04
    have h14 : part 1 = part 4 := Classical.byContradiction hedge14
    have h34 : part 3 = part 4 := Classical.byContradiction hedge34
    have h23 : part 2 = part 3 := Classical.byContradiction hedge23
    rcases i with ⟨val, hlt⟩
    rcases (show val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact h04
    · exact h14
    · exact h23.trans h34
    · exact h34
    · rfl
  obtain ⟨i0, hi0⟩ := h0
  obtain ⟨i1, hi1⟩ := h1
  have hcontra : (false : Bool) = true := (hi0.symm.trans (hall i0)).trans ((hall i1).symm.trans hi1)
  exact Bool.noConfusion hcontra

/-- **Explicit Corollary for All 2-Word-Per-Side Sub-Splits (`|R1| ≥ 2, |R2| ≥ 2`)**:
No partition of `{a7, a8, a11, a12, a13}` with at least 2 words on each side (hence none that
could beat the `2^64` Round-21 `M1 ≤ 2^32` wall!) can additively separate `{R16..R20}`! -/
theorem r21_no_two_word_right_subsplit (c : Config) (h21 : c.rounds = 21)
    (part : Fin 5 → Bool)
    (h2_false : ∃ i j : Fin 5, i ≠ j ∧ part i = false ∧ part j = false)
    (h2_true : ∃ i j : Fin 5, i ≠ j ∧ part i = true ∧ part j = true) :
    ¬ ∃ (f g : Nat → RightVars → Word),
        ∀ i, 16 ≤ i → i < 21 → ∀ R : RightVars,
          rightPart c i R = f i (projPart part false R) + g i (projPart part true R) := by
  rintro ⟨f, g, hsep⟩
  obtain ⟨i, _, _, hi, _⟩ := h2_false
  obtain ⟨j, _, _, hj, _⟩ := h2_true
  apply r21_no_nontrivial_right_bipartition c h21 part ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨f, g, fun k hk R => ?_⟩
  have hkr : 16 ≤ k ∧ k < 21 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> omega
  exact hsep k hkr.1 hkr.2 R

end WordRecurrences.StepLeanFirstR21RightBreak
