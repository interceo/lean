import StepLeanFirstFullEq
import StepLeanFirstCompKillKnot

/-!
The q0 curve cancels E17 under a5 = a6 and e10 = 0, with fixed initial/target states.
Its E16 residual cannot be constant: a suitable MSB pair changes bit 13 of W9.
This does not exclude isolated solutions or other curves.
-/

namespace WordRecurrences.StepLeanFirstR20Joint

open StepLeanFirstFullEq

def qCurve (b v x : Word) : Word := smallSigma0 (x + b) - x + v

def previousWord (C c e F G b v x : Word) : Word :=
  C + majority c (qCurve b v x) x - choose e (qCurve b v x + F) (x + G)

private theorem xor_msb_add (x b : Word) :
    (x ^^^ msb) + b = (x + b) ^^^ msb := by
  rw [← add_msb_eq_xor, ← add_msb_eq_xor]
  ac_rfl

private theorem qCurve_msb_flip (b v x : Word) :
    (qCurve b v (x ^^^ msb)).setWidth 13 = (qCurve b v x).setWidth 13 ∧
      (qCurve b v (x ^^^ msb)).getLsbD 13 = !(qCurve b v x).getLsbD 13 := by
  have hsub := sub_flip_preserve_left (k := 13) (by decide)
    (smallSigma0_xor_msb_flip13 (x + b)).1 (smallSigma0_xor_msb_flip13 (x + b)).2
    (setWidth_xor_msb x 14 (by decide))
  simpa only [qCurve, xor_msb_add] using
    add_flip_preserve (k := 13) (by decide) hsub.1 hsub.2 (rfl : v.setWidth 14 = v.setWidth 14)

private theorem previousWord_flip (C c e F G b v x : Word)
    (hx : (c.getLsbD 13 ^^ x.getLsbD 13) = !e.getLsbD 13) :
    (previousWord C c e F G b v (x ^^^ msb)).getLsbD 13 =
      !(previousWord C c e F G b v x).getLsbD 13 := by
  have hy := qCurve_msb_flip b v x
  have hx14 := setWidth_xor_msb x 14 (by decide)
  have hx13 := setWidth_le_of_setWidth (by decide : 13 ≤ 14) hx14
  have hm13 := setWidth_majority_congr (rfl : c.setWidth 13 = c.setWidth 13) hy.1 hx13
  have hf := add_flip_preserve (k := 13) (by decide) hy.1 hy.2
    (rfl : F.setWidth 14 = F.setWidth 14)
  have hg14 := setWidth_add_congr (by decide : 14 ≤ 32) hx14
    (rfl : G.setWidth 14 = G.setWidth 14)
  have ht13 := setWidth_choose_congr (by decide : 13 ≤ 32)
    (rfl : e.setWidth 13 = e.setWidth 13) hf.1
    (setWidth_le_of_setWidth (by decide : 13 ≤ 14) hg14)
  have hxb := getLsbD_eq_of_setWidth (by decide : 13 < 14) hx14
  have hgb := getLsbD_eq_of_setWidth (by decide : 13 < 14) hg14
  have hm : (majority c (qCurve b v (x ^^^ msb)) (x ^^^ msb)).getLsbD 13 =
      if e.getLsbD 13 then (majority c (qCurve b v x) x).getLsbD 13
      else !(majority c (qCurve b v x) x).getLsbD 13 := by
    cases hc : c.getLsbD 13 <;> cases he : e.getLsbD 13 <;>
      cases hxx : x.getLsbD 13 <;> cases hyy : (qCurve b v x).getLsbD 13 <;>
      simp_all [majority]
  have ht : (choose e (qCurve b v (x ^^^ msb) + F) ((x ^^^ msb) + G)).getLsbD 13 =
      if e.getLsbD 13 then !(choose e (qCurve b v x + F) (x + G)).getLsbD 13
      else (choose e (qCurve b v x + F) (x + G)).getLsbD 13 := by
    cases he : e.getLsbD 13 <;> cases hff : (qCurve b v x + F).getLsbD 13 <;>
      cases hgg : (x + G).getLsbD 13 <;>
      simp_all [choose]
  cases he : e.getLsbD 13 <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hm ht
  · have ht14 : (choose e (qCurve b v (x ^^^ msb) + F) ((x ^^^ msb) + G)).setWidth 14 =
        (choose e (qCurve b v x + F) (x + G)).setWidth 14 := by
      rw [BitVec.setWidth_succ (i := 13), BitVec.setWidth_succ (i := 13), ht, ht13]
    have hs := add_flip_preserve (k := 13) (by decide) hm13 hm
      (rfl : C.setWidth 14 = C.setWidth 14)
    simpa only [previousWord, BitVec.add_comm] using
      (sub_flip_preserve_left (k := 13) (by decide) hs.1 hs.2 ht14).2
  · have hm14 : (majority c (qCurve b v (x ^^^ msb)) (x ^^^ msb)).setWidth 14 =
        (majority c (qCurve b v x) x).setWidth 14 := by
      rw [BitVec.setWidth_succ (i := 13), BitVec.setWidth_succ (i := 13), hm, hm13]
    exact (sub_flip_preserve_right (k := 13) (by decide)
      (setWidth_add_congr (by decide) (rfl : C.setWidth 14 = C.setWidth 14) hm14)
      ht13 ht).2

theorem q0_curve_breaks_previousWord (C c e F G b v : Word) :
    ∃ x, previousWord C c e F G b v (x ^^^ msb) ≠ previousWord C c e F G b v x := by
  refine ⟨~~~(c ^^^ e), ne_of_flip_at (previousWord_flip C c e F G b v _ ?_)⟩
  cases hc : c.getLsbD 13 <;> cases he : e.getLsbD 13 <;> simp_all

open StepLeanFirstCompKillKnot

def edit34 (u : Unfrozen20) (x y : Word) : Unfrozen20 := { u with a3 := x, a4 := y }

def qFamily (u : Unfrozen20) (v x : Word) : Unfrozen20 :=
  edit34 u x (qCurve ((edit34 u 0#32 0#32).w 2) v x)

private theorem majority_left (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_right (x y : Word) : majority x y y = y := by
  simp only [majority, BitVec.and_self, BitVec.xor_self, BitVec.zero_xor]

private theorem w9_form (u : Unfrozen20) (x y : Word) (h56 : u.a5 = u.a6) :
    (edit34 u x y).w 9 =
      (u.a10 - temp2 u.a9 u.a8 u.a7 - u.a2 - u.a6 + bigSigma0 u.a6 -
        bigSigma1 (u.a6 + (u.a9 - temp2 u.a8 u.a7 u.a6)) - u.coeff 9) +
      majority u.a6 y x -
      choose (u.a6 + (u.a9 - temp2 u.a8 u.a7 u.a6))
        (y + (u.a8 - (bigSigma0 u.a7 + u.a6)))
        (x + (u.a7 - (bigSigma0 u.a6 + u.a6))) := by
  change impliedWord (u.coeff 9) ⟨u.a9, u.a8, u.a7, u.a6, u.a5, y, x, u.a2⟩ u.a10 = _
  simp only [impliedWord, temp1Base, stateOf, h56, temp2, majority_left, majority_right]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

private theorem e16_form (u : Unfrozen20) (x y : Word) :
    (edit34 u x y).localRes 16 =
      u.w 16 - (smallSigma1 (u.w 14) + (edit34 u x y).w 9 + smallSigma0 (u.w 1) + u.w 0) := by
  rfl

theorem q0_curve_e16_not_constant (u : Unfrozen20) (v : Word) (h56 : u.a5 = u.a6) :
    ∃ x, (qFamily u v (x ^^^ msb)).localRes 16 ≠ (qFamily u v x).localRes 16 := by
  have h9 : ∃ x, (qFamily u v (x ^^^ msb)).w 9 ≠ (qFamily u v x).w 9 := by
    simpa only [qFamily, w9_form u _ _ h56, previousWord] using
      q0_curve_breaks_previousWord
        (u.a10 - temp2 u.a9 u.a8 u.a7 - u.a2 - u.a6 + bigSigma0 u.a6 -
          bigSigma1 (u.a6 + (u.a9 - temp2 u.a8 u.a7 u.a6)) - u.coeff 9)
        u.a6 (u.a6 + (u.a9 - temp2 u.a8 u.a7 u.a6))
        (u.a8 - (bigSigma0 u.a7 + u.a6)) (u.a7 - (bigSigma0 u.a6 + u.a6))
        ((edit34 u 0#32 0#32).w 2) v
  refine h9.imp fun x hx heq => hx ?_
  simpa only [qFamily, e16_form, BitVec.sub_right_inj, BitVec.add_left_inj,
    BitVec.add_right_inj] using heq

private theorem w2_form (u : Unfrozen20) (x y : Word) :
    (edit34 u x y).w 2 = x + (edit34 u 0#32 0#32).w 2 := by
  change impliedWord (u.coeff 2) (streamHistory u.obs 2) x =
    x + impliedWord (u.coeff 2) (streamHistory u.obs 2) 0#32
  simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.add_assoc]

private theorem w10_form (u : Unfrozen20) (x y : Word) (h56 : u.a5 = u.a6)
    (he : u.a6 + (u.a10 - temp2 u.a9 u.a8 u.a7) = 0#32) :
    (edit34 u x y).w 10 = (edit34 u 0#32 0#32).w 10 - x - y := by
  change impliedWord (u.coeff 10) ⟨u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, y, x⟩ u.a11 =
    impliedWord (u.coeff 10) ⟨u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, 0#32, 0#32⟩ u.a11 - x - y
  rw [impliedWord_linear_d6_neg (u.coeff 10)
    ⟨u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, 0#32, x⟩ u.a11 y he h56.symm]
  exact congrArg (fun z => z - y) (impliedWord_oldest (u.coeff 10)
    ⟨u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, 0#32, 0#32⟩ u.a11 x)

private theorem add_swap (a b c : Word) : a + (b + c) = b + (a + c) := by ac_rfl

private theorem e17_form (u : Unfrozen20) (x y : Word) :
    (edit34 u x y).localRes 17 =
      u.w 17 - (smallSigma1 (u.w 15) + (edit34 u x y).w 10 +
        smallSigma0 ((edit34 u x y).w 2) + u.w 1) := by
  rfl

theorem q0_curve_e17_constant (u : Unfrozen20) (v x : Word) (h56 : u.a5 = u.a6)
    (he : u.a6 + (u.a10 - temp2 u.a9 u.a8 u.a7) = 0#32) :
    (qFamily u v x).localRes 17 =
      (edit34 u 0#32 0#32).localRes 17 + smallSigma0 ((edit34 u 0#32 0#32).w 2) + v := by
  rw [qFamily, e17_form, w10_form u x _ h56 he, w2_form u x _, e17_form]
  simp [qCurve, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
    BitVec.add_assoc, add_swap, BitVec.add_comm]
  simp only [← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]

theorem qFamily_fixed_initial_target (u : Unfrozen20) (v x : Word) :
    (qFamily u v x).initial = u.initial ∧ (qFamily u v x).target = u.target := ⟨rfl, rfl⟩

/-- This family solves E17, but cannot preserve E16 identically along its parameter. -/
theorem q0_solves_e17_but_does_not_decouple_e16 (u : Unfrozen20)
    (h56 : u.a5 = u.a6) (he : u.a6 + (u.a10 - temp2 u.a9 u.a8 u.a7) = 0#32) :
    ∃ v, (∀ x, (qFamily u v x).localRes 17 = 0#32) ∧
      (∃ x, (qFamily u v (x ^^^ msb)).localRes 16 ≠ (qFamily u v x).localRes 16) := by
  refine ⟨-((edit34 u 0#32 0#32).localRes 17 + smallSigma0 ((edit34 u 0#32 0#32).w 2)),
    fun x => (q0_curve_e17_constant u _ x h56 he).trans (BitVec.add_right_neg _),
    q0_curve_e16_not_constant u _ h56⟩

theorem e17_selector_is_target_h (u : Unfrozen20) :
    (stateOf (streamHistory u.obs 17)).e = u.target.h := by
  change (stateOf (historyOf u.target)).h = u.target.h
  rw [stateOf_historyOf]

theorem e17_zero_selector_iff (u : Unfrozen20) :
    (stateOf (streamHistory u.obs 17)).e = 0#32 ↔ u.target.h = 0#32 := by
  rw [e17_selector_is_target_h]

theorem e17_allones_selector_iff (u : Unfrozen20) :
    (stateOf (streamHistory u.obs 17)).e = 0xffffffff#32 ↔ u.target.h = 0xffffffff#32 := by
  rw [e17_selector_is_target_h]

/-- Excludes an identically solved family, not isolated simultaneous solutions. -/
theorem q0_curve_cannot_solve_all_four (u : Unfrozen20) (v : Word) (h56 : u.a5 = u.a6) :
    ¬∀ x, (qFamily u v x).localRes 16 = 0#32 ∧
      (qFamily u v x).localRes 17 = 0#32 ∧
      (qFamily u v x).localRes 18 = 0#32 ∧
      (qFamily u v x).localRes 19 = 0#32 := by
  exact fun h => (q0_curve_e16_not_constant u v h56).elim
    (fun x hx => hx ((h _).1.trans (h _).1.symm))

theorem e17_nonbinary_selector (u : Unfrozen20)
    (h0 : u.target.h ≠ 0#32) (h1 : u.target.h ≠ 0xffffffff#32) :
    (stateOf (streamHistory u.obs 17)).e ≠ 0#32 ∧
      (stateOf (streamHistory u.obs 17)).e ≠ 0xffffffff#32 := by
  simpa only [e17_selector_is_target_h] using And.intro h0 h1

end WordRecurrences.StepLeanFirstR20Joint
