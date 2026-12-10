import Trajectory
import ReferenceRoundState

namespace WordRecurrences.StepArxSymmetry

open ReferenceRoundState (step state)

theorem bitvec_not_eq_neg_sub_one (x : Word) : ~~~x = -x - 1#32 :=
  BitVec.not_eq_neg_add x

theorem bitvec_not_add_not (x y : Word) : ~~~x + ~~~y = -(x + y) - 2#32 := by
  rw [bitvec_not_eq_neg_sub_one x, bitvec_not_eq_neg_sub_one y,
    BitVec.neg_add, ← show 1#32 + 1#32 = 2#32 from rfl, ← BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

private theorem getLsbD_rotr (x : Word) (r i : Nat) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((r + i) % 32) := by
  rw [BitVec.getLsbD_rotateRight, ← Nat.mod_add_mod r 32 i]
  have hr := Nat.mod_lt r (by decide : 0 < 32)
  split
  · congr 1
    omega
  · simp only [hi, decide_true, Bool.true_and]
    congr 1
    omega

private theorem rotateRight_not (x : Word) (r : Nat) :
    (~~~x).rotateRight r = ~~~(x.rotateRight r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_rotr _ _ _ hi, BitVec.getLsbD_not, hi,
    Nat.mod_lt _ (by decide : 0 < 32), decide_true, Bool.true_and]

private theorem xor_not_not (x y : Word) : ~~~x ^^^ ~~~y = x ^^^ y := by
  rw [← BitVec.not_xor_left, ← BitVec.not_xor_right, BitVec.not_not]

theorem bigSigma0_not (x : Word) : bigSigma0 (~~~x) = ~~~(bigSigma0 x) := by
  simp only [bigSigma0, rotateRight_not, xor_not_not, BitVec.not_xor_right]

theorem bigSigma1_not (x : Word) : bigSigma1 (~~~x) = ~~~(bigSigma1 x) := by
  simp only [bigSigma1, rotateRight_not, xor_not_not, BitVec.not_xor_right]

private theorem majority_xor_mask (a b c m : Word) :
    majority (a ^^^ m) (b ^^^ m) (c ^^^ m) = majority a b c ^^^ m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hc : c.getLsbD i <;>
    cases hm : m.getLsbD i <;> simp [majority, ha, hb, hc, hm]

theorem majority_not (a b c : Word) :
    majority (~~~a) (~~~b) (~~~c) = ~~~(majority a b c) := by
  simpa only [BitVec.xor_allOnes] using majority_xor_mask a b c (BitVec.allOnes 32)

theorem choose_not_swap (e f g : Word) :
    choose (~~~e) (~~~f) (~~~g) = ~~~(choose e g f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> simp

theorem temp2_not (a b c : Word) : temp2 (~~~a) (~~~b) (~~~c) = -temp2 a b c - 2#32 := by
  rw [temp2, bigSigma0_not, majority_not, bitvec_not_add_not]
  rfl

theorem smallSigma0_not (x : Word) :
    smallSigma0 (~~~x) = smallSigma0 x ^^^ 0x1fffffff#32 := by
  simp only [smallSigma0, rotateRight_not, xor_not_not]
  rw [BitVec.not_def, BitVec.ushiftRight_xor_distrib,
    show (BitVec.allOnes 32 >>> 3) = 0x1fffffff#32 from rfl]
  ac_rfl

theorem smallSigma1_not (x : Word) :
    smallSigma1 (~~~x) = smallSigma1 x ^^^ 0x003fffff#32 := by
  simp only [smallSigma1, rotateRight_not, xor_not_not]
  rw [BitVec.not_def, BitVec.ushiftRight_xor_distrib,
    show (BitVec.allOnes 32 >>> 10) = 0x003fffff#32 from rfl]
  ac_rfl

theorem add_msb_eq_xor_msb (x : Word) : x + 0x80000000#32 = x ^^^ 0x80000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (0x80000000#32).toNat % 2^i = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show i ≤ 31 by omega))
  have hc : BitVec.carry i x 0x80000000#32 false = false := by
    rw [BitVec.carry, hm]
    simp [Nat.mod_lt x.toNat (Nat.two_pow_pos i)]
  simp only [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, hc, Bool.xor_false]

theorem majority_xor_msb (a b c : Word) :
    majority (a ^^^ 0x80000000#32) (b ^^^ 0x80000000#32) (c ^^^ 0x80000000#32) =
      majority a b c ^^^ 0x80000000#32 :=
  majority_xor_mask a b c _

theorem choose_fg_xor_msb (e f g : Word) :
    choose e (f ^^^ 0x80000000#32) (g ^^^ 0x80000000#32) = choose e f g ^^^ 0x80000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> simp

theorem step_swap_inputs (k w : Word) (s : State) : step k w s = step w k s := by
  unfold step
  ac_rfl

private theorem add_msb_twice (x : Word) : x + 0x80000000#32 + 0x80000000#32 = x := by
  rw [BitVec.add_assoc, show 0x80000000#32 + 0x80000000#32 = 0#32 from rfl, BitVec.add_zero]

theorem step_hw_msb_invariance (w k : Word) (s : State) :
    step (w ^^^ 0x80000000#32) k { s with h := s.h ^^^ 0x80000000#32 } = step w k s := by
  let base := s.h + bigSigma1 s.e + choose s.e s.f s.g + w + k
  have ht : s.h + 0x80000000#32 + bigSigma1 s.e + choose s.e s.f s.g +
      (w + 0x80000000#32) + k = base := by
    calc
      _ = base + 0x80000000#32 + 0x80000000#32 := by unfold base; ac_rfl
      _ = base := add_msb_twice base
  simp only [← add_msb_eq_xor_msb, step, ht]
  rfl

theorem step_fgw_msb_invariance (w k : Word) (s : State) :
    let t := step (w ^^^ 0x80000000#32) k
      { s with f := s.f ^^^ 0x80000000#32, g := s.g ^^^ 0x80000000#32 }
    t.a = (step w k s).a ∧ t.e = (step w k s).e := by
  let base := s.h + bigSigma1 s.e + choose s.e s.f s.g + w + k
  have ht : s.h + bigSigma1 s.e + (choose s.e s.f s.g + 0x80000000#32) +
      (w + 0x80000000#32) + k = base := by
    calc
      _ = base + 0x80000000#32 + 0x80000000#32 := by unfold base; ac_rfl
      _ = base := add_msb_twice base
  simp only [step, choose_fg_xor_msb]
  simp only [← add_msb_eq_xor_msb, ht]
  exact ⟨rfl, rfl⟩

theorem zero_rail_fixed_point (words coeff : Nat → Word) (n : Nat)
    (hwords : ∀ i < n, words i = -coeff i) :
    state words coeff ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ n = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, ih (fun i hi => hwords i (Nat.lt_trans hi (Nat.lt_succ_self n))),
      hwords n (Nat.lt_succ_self n)]
    change step (coeff n) (-(coeff n)) ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ = _
    simp only [step, show bigSigma1 0#32 = 0#32 from rfl, show choose 0#32 0#32 0#32 = 0#32 from rfl,
      show bigSigma0 0#32 = 0#32 from rfl, show majority 0#32 0#32 0#32 = 0#32 from rfl,
      BitVec.zero_add, BitVec.add_right_neg]
    rfl

abbrev Words4 := Word × Word × Word × Word

def eFlatStep (a b c d : Word) : Words4 :=
  (-d + temp2 a b c, a, b, c)

def eFlatStepInv (a1 b1 c1 d1 : Word) : Words4 :=
  (b1, c1, d1, temp2 b1 c1 d1 - a1)

theorem eFlatStep_round_trips (a b c d : Word) :
    (let t := eFlatStep a b c d; eFlatStepInv t.1 t.2.1 t.2.2.1 t.2.2.2 = (a, b, c, d)) ∧
    (let t := eFlatStepInv a b c d; eFlatStep t.1 t.2.1 t.2.2.1 t.2.2.2 = (a, b, c, d)) := by
  constructor
  · apply congrArg (fun w : Word => (a, b, c, w))
    change temp2 a b c - (-d + temp2 a b c) = d
    rw [BitVec.sub_eq_iff_eq_add, ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]
  · apply congrArg (fun w : Word => (w, b, c, d))
    change -(temp2 b c d - a) + temp2 b c d = a
    rw [BitVec.neg_sub, BitVec.add_comm _ a, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

theorem eFlatStep_bijective :
    let f := fun p : Words4 => eFlatStep p.1 p.2.1 p.2.2.1 p.2.2.2
    Function.Injective f ∧ Function.Surjective f := by
  let f := fun p : Words4 => eFlatStep p.1 p.2.1 p.2.2.1 p.2.2.2
  let g := fun p : Words4 => eFlatStepInv p.1 p.2.1 p.2.2.1 p.2.2.2
  have hl : Function.LeftInverse g f := fun ⟨a, b, c, d⟩ => (eFlatStep_round_trips a b c d).1
  have hr : Function.RightInverse g f := fun ⟨a, b, c, d⟩ => (eFlatStep_round_trips a b c d).2
  exact ⟨hl.injective, hr.surjective⟩

theorem step_eq_eFlatStep (w k : Word) (s : State)
    (hs : s.e = 0#32 ∧ s.f = 0#32 ∧ s.g = 0#32 ∧ s.h = 0#32)
    (hw : w = -s.d - k) :
    let t := step w k s
    t.e = 0#32 ∧ t.f = 0#32 ∧ t.g = 0#32 ∧ t.h = 0#32 ∧
      (t.a, t.b, t.c, t.d) = eFlatStep s.a s.b s.c s.d := by
  obtain ⟨he, hf, hg, hh⟩ := hs
  have ht : s.h + bigSigma1 s.e + choose s.e s.f s.g + w + k = -s.d := by
    rw [hh, he, hf, hg, hw]
    simp only [show bigSigma1 0#32 = 0#32 from rfl,
      show choose 0#32 0#32 0#32 = 0#32 from rfl, BitVec.zero_add, BitVec.sub_add_cancel]
  simp only [step, ht]
  simp only [he, hf, hg, BitVec.add_right_neg, eFlatStep, temp2, and_self]

theorem eFlatStep_not_comm (a b c d : Word) :
    eFlatStep (~~~a) (~~~b) (~~~c) (~~~d) = (~~~(eFlatStep a b c d).1, ~~~a, ~~~b, ~~~c) := by
  apply congrArg (fun w : Word => (w, ~~~a, ~~~b, ~~~c))
  let t := temp2 a b c
  change -~~~d + temp2 (~~~a) (~~~b) (~~~c) = ~~~(-d + t)
  rw [temp2_not, bitvec_not_eq_neg_sub_one d, BitVec.neg_sub, BitVec.neg_neg,
    BitVec.not_add_eq_not_neg, BitVec.not_neg, ← show 1#32 + 1#32 = 2#32 from rfl, ← BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg]
  calc
    _ = (1#32 + -1#32) + ((d + -1#32) + -t) := by unfold t; ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.zero_add]

def notWords4 (p : Words4) : Words4 :=
  (~~~p.1, ~~~p.2.1, ~~~p.2.2.1, ~~~p.2.2.2)

def eFlatStepIter : Nat → Words4 → Words4
  | 0, p => p
  | n + 1, p =>
    let t := eFlatStepIter n p
    eFlatStep t.1 t.2.1 t.2.2.1 t.2.2.2

theorem eFlatStep_iter_not_comm (n : Nat) (p : Words4) :
    eFlatStepIter n (notWords4 p) = notWords4 (eFlatStepIter n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eFlatStepIter, ih]
    exact eFlatStep_not_comm ..

/-- Inputs chosen on the e-flat rail realize the four-word iterate in the reference runner. -/
theorem state_eFlat_fold (words coeff : Nat → Word) (a b c d : Word) (n : Nat)
    (hwords : ∀ i < n, words i =
      -(state words coeff ⟨a, b, c, d, 0, 0, 0, 0⟩ i).d - coeff i) :
    let p := eFlatStepIter n (a, b, c, d)
    state words coeff ⟨a, b, c, d, 0, 0, 0, 0⟩ n = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, 0, 0, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := eFlatStepIter n (a, b, c, d)
    let s : State := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, 0, 0, 0, 0⟩
    have hs : state words coeff ⟨a, b, c, d, 0, 0, 0, 0⟩ n = s :=
      ih (fun i hi => hwords i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hw : words n = -s.d - coeff n := (hwords n (Nat.lt_succ_self n)).trans (by rw [hs])
    have ht := step_eq_eFlatStep (words n) (coeff n) s ⟨rfl, rfl, rfl, rfl⟩ hw
    change step (coeff n) (words n) (state words coeff ⟨a, b, c, d, 0, 0, 0, 0⟩ n) = _
    rw [hs, step_swap_inputs]
    let t := step (words n) (coeff n) s
    let q := eFlatStep s.a s.b s.c s.d
    calc
      t = ⟨t.a, t.b, t.c, t.d, t.e, t.f, t.g, t.h⟩ := rfl
      _ = ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, t.e, t.f, t.g, t.h⟩ :=
        congrArg (fun p : Words4 => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2, t.e, t.f, t.g, t.h⟩ : State))
          ht.2.2.2.2
      _ = _ := by
        change (⟨q.1, q.2.1, q.2.2.1, q.2.2.2, t.e, t.f, t.g, t.h⟩ : State) =
          ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, 0#32, 0#32, 0#32, 0#32⟩
        rw [show t.e = 0#32 from ht.1, show t.f = 0#32 from ht.2.1,
          show t.g = 0#32 from ht.2.2.1, show t.h = 0#32 from ht.2.2.2.1]

def notState (s : State) : State :=
  ⟨~~~s.a, ~~~s.b, ~~~s.c, ~~~s.d, ~~~s.e, ~~~s.f, ~~~s.g, ~~~s.h⟩

private theorem not_sub_not (x y : Word) : ~~~x - ~~~y = y - x := by
  rw [← BitVec.not_add_eq_not_neg, BitVec.add_comm, BitVec.not_add_eq_not_neg, BitVec.not_not]

private theorem sub_reverse (x y : Word) : y - x = -(x - y) := by
  rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]

private theorem step_a_sub_e (k w : Word) (s : State) :
    (step k w s).a - (step k w s).e = temp2 s.a s.b s.c - s.d := by
  let t1 := s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w
  change (t1 + temp2 s.a s.b s.c) - (s.d + t1) = temp2 s.a s.b s.c - s.d
  rw [BitVec.add_comm s.d t1, ← BitVec.sub_sub, BitVec.add_comm t1, BitVec.add_sub_cancel]

/-- Subtracting the e defect from the a defect cancels both first temporaries. -/
theorem step_complement_defect (k w w1 : Word) (s : State) :
    let s1 := step w k s
    let s1p := step w1 k (notState s)
    (s1p.a - ~~~s1.a) - (s1p.e - ~~~s1.e) = -1#32 := by
  let s1 := step w k s
  let s1p := step w1 k (notState s)
  change (s1p.a - ~~~s1.a) - (s1p.e - ~~~s1.e) = _
  calc
    _ = (s1p.a - s1p.e) - (~~~s1.a - ~~~s1.e) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      ac_rfl
    _ = ((-temp2 s.a s.b s.c - 2#32) - ~~~s.d) + (temp2 s.a s.b s.c - s.d) := by
      rw [not_sub_not, sub_reverse s1.a s1.e, BitVec.sub_neg]
      change (step w1 k (notState s)).a - (step w1 k (notState s)).e +
        ((step w k s).a - (step w k s).e) = _
      rw [step_a_sub_e, step_a_sub_e]
      simp only [notState, temp2_not]
    _ = -1#32 := by
      let u := temp2 s.a s.b s.c
      change ((-u - 2#32) - ~~~s.d) + (u - s.d) = -1#32
      rw [← show 1#32 + 1#32 = 2#32 from rfl, ← BitVec.sub_sub,
        ← bitvec_not_eq_neg_sub_one u, BitVec.sub_sub, BitVec.add_comm (1#32),
        ← BitVec.sub_sub, not_sub_not, BitVec.sub_add_comm, sub_reverse u s.d,
        BitVec.add_left_neg, BitVec.zero_sub]

theorem step_no_complement_word (k w w1 : Word) (s : State) :
    step w1 k (notState s) ≠ notState (step w k s) := by
  intro h
  have hd := step_complement_defect k w w1 s
  change ((step w1 k (notState s)).a - ~~~(step w k s).a) -
    ((step w1 k (notState s)).e - ~~~(step w k s).e) = -1#32 at hd
  rw [h] at hd
  simp only [notState, BitVec.sub_self] at hd
  exact (by decide : 0#32 ≠ -1#32) hd

theorem step_no_global_complement_symmetry (k w : Word) (s : State) :
    ¬ ∃ w1, step w1 k (notState s) = notState (step w k s) :=
  fun ⟨w1, h⟩ => step_no_complement_word k w w1 s h

private theorem rotateRight_xor (x y : Word) (r : Nat) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_rotr _ _ _ hi, BitVec.getLsbD_xor]

private theorem rotateRight_rotateRight_comm (x : Word) (r q : Nat) :
    (x.rotateRight r).rotateRight q = (x.rotateRight q).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_rotr _ _ _ hi, getLsbD_rotr _ _ _ (Nat.mod_lt _ (by decide : 0 < 32)),
    Nat.add_mod_mod]
  rw [Nat.add_left_comm r q]

theorem bigSigma0_rotr_comm (x : Word) (r : Nat) :
    bigSigma0 (x.rotateRight r) = (bigSigma0 x).rotateRight r := by
  simp only [bigSigma0, rotateRight_xor]
  rw [rotateRight_rotateRight_comm x r 2, rotateRight_rotateRight_comm x r 13,
    rotateRight_rotateRight_comm x r 22]

theorem bigSigma1_rotr_comm (x : Word) (r : Nat) :
    bigSigma1 (x.rotateRight r) = (bigSigma1 x).rotateRight r := by
  simp only [bigSigma1, rotateRight_xor]
  rw [rotateRight_rotateRight_comm x r 6, rotateRight_rotateRight_comm x r 11,
    rotateRight_rotateRight_comm x r 25]

theorem choose_rotr_comm (e f g : Word) (r : Nat) :
    choose (e.rotateRight r) (f.rotateRight r) (g.rotateRight r) =
      (choose e f g).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_rotr _ _ _ hi, hi, Nat.mod_lt _ (by decide : 0 < 32), decide_true, Bool.true_and]

theorem majority_rotr_comm (a b c : Word) (r : Nat) :
    majority (a.rotateRight r) (b.rotateRight r) (c.rotateRight r) =
      (majority a b c).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_rotr _ _ _ hi]

end WordRecurrences.StepArxSymmetry
