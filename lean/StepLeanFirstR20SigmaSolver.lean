import StepLeanFirstR20BatchAndSigmaDiff
import StepLeanFirstFullEq

/-! Complete finite sigmaDiff enumeration and an exact j10-family joint filter.
The scan checks 2^18 prefixes; eligible reconstructions depend on the target.
No nonempty output or global R20 running-time bound is assumed. -/

namespace WordRecurrences.R20SigmaSolver

open StepLeanFirstR20BatchAndSigmaDiff

/-- Reconstruct from the low 18 bits of Sigma0 and the implied low 14 bits of Sigma1. -/
def reconstruct (y : Word) (a : BitVec 18) : Word :=
  sigmaDiffPeelInv (((a.setWidth 32 - y).setWidth 14) ++ a)

private theorem pack_of_root (x y : Word) (h : sigmaDiff x = y) :
    ((((bigSigma0 x).setWidth 18).setWidth 32 - y).setWidth 14 ++
      (bigSigma0 x).setWidth 18) = sigmaDiffPeelProj x := by
  have hb : bigSigma0 x - y = bigSigma1 x :=
    BitVec.sub_eq_iff_eq_add.mpr
      ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm y (bigSigma1 x)))
  have hb14 : ((((bigSigma0 x).setWidth 18).setWidth 32 - y).setWidth 14) =
      (bigSigma1 x).setWidth 14 := by
    have ht := StepLeanFirstFullEq.setWidth_sub_congr (by decide : 14 ≤ 32)
      (a := ((bigSigma0 x).setWidth 18).setWidth 32) (a' := bigSigma0 x)
      (b := y) (b' := y)
      (by simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 14 ≤ 32),
        BitVec.setWidth_setWidth_of_le _ (by decide : 14 ≤ 18)]) rfl
    simpa only [hb] using ht
  rw [hb14]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sigmaDiffPeelProj, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  have hm18 : ∀ j : Fin 32, (0x0003ffff#32).getLsbD j.val = decide (j.val < 18) := by decide
  have hm14 : ∀ j : Fin 32, (0x00003fff#32).getLsbD j.val = decide (j.val < 14) := by decide
  rw [hm18 ⟨i, hi⟩, hm14 ⟨i - 18, by omega⟩]
  by_cases h18 : i < 18 <;> simp [h18, hi, show i - 18 < 14 by omega]

theorem reconstruct_of_root (x y : Word) (h : sigmaDiff x = y) :
    reconstruct y ((bigSigma0 x).setWidth 18) = x := by
  rw [reconstruct, pack_of_root x y h, sigmaDiffPeelInv_left]

private theorem mask_congr18 {a b m : Word} (h : a.setWidth 18 = b.setWidth 18)
    (hm : ∀ i : Fin 32, 18 ≤ i.val → m.getLsbD i.val = false) : a &&& m = b &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h18 : i < 18
  · simp only [BitVec.getLsbD_and,
      StepLeanFirstFullEq.getLsbD_eq_of_setWidth h18 h]
  · simp only [BitVec.getLsbD_and, hm ⟨i, hi⟩ (by change 18 ≤ i; omega), Bool.and_false]

def cyclicCheck (i : Nat) (mA mB a b : Word) : Bool :=
  (a.getLsbD i ^^ b.getLsbD i) ==
    (wordParity (a &&& mA) ^^ wordParity (b &&& mB))

private theorem cyclicCheck_of_low {x a b : Word} {i : Nat} (hi : i < 18)
    {mA mB : Word}
    (hmA : ∀ j : Fin 32, 18 ≤ j.val → mA.getLsbD j.val = false)
    (hmB : ∀ j : Fin 32, 18 ≤ j.val → mB.getLsbD j.val = false)
    (ha : a.setWidth 18 = (bigSigma0 x).setWidth 18)
    (hb : b.setWidth 18 = (bigSigma1 x).setWidth 18)
    (hf : sigmaDiffFilterHolds i mA mB x) : cyclicCheck i mA mB a b = true := by
  unfold cyclicCheck
  rw [StepLeanFirstFullEq.getLsbD_eq_of_setWidth hi ha,
    StepLeanFirstFullEq.getLsbD_eq_of_setWidth hi hb,
    mask_congr18 ha hmA, mask_congr18 hb hmB]
  exact beq_iff_eq.mpr hf

def prefilter (y : Word) (p : BitVec 18) : Bool :=
  let a := p.setWidth 32
  let b := a - y
  cyclicCheck 14 0x0000283b#32 0x00003b00#32 a b &&
    cyclicCheck 15 0x0000384d#32 0x00000d00#32 a b &&
    cyclicCheck 16 0x0000709a#32 0x00001a00#32 a b &&
    cyclicCheck 17 0x0000e134#32 0x00003400#32 a b

theorem prefilter_of_root (x y : Word) (h : sigmaDiff x = y) :
    prefilter y ((bigSigma0 x).setWidth 18) = true := by
  have ha : (((bigSigma0 x).setWidth 18).setWidth 32).setWidth 18 =
      (bigSigma0 x).setWidth 18 := by
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 18 ≤ 32), BitVec.setWidth_eq]
  have hbfull : bigSigma0 x - y = bigSigma1 x :=
    BitVec.sub_eq_iff_eq_add.mpr
      ((BitVec.sub_eq_iff_eq_add.mp h).trans (BitVec.add_comm y (bigSigma1 x)))
  have hb : (((bigSigma0 x).setWidth 18).setWidth 32 - y).setWidth 18 =
      (bigSigma1 x).setWidth 18 := by
    have ht := StepLeanFirstFullEq.setWidth_sub_congr (by decide : 18 ≤ 32) ha
      (rfl : y.setWidth 18 = y.setWidth 18)
    simpa only [hbfull] using ht
  simp only [prefilter, Bool.and_eq_true]
  exact ⟨⟨⟨cyclicCheck_of_low (by decide) (by decide) (by decide) ha hb
    (sigmaDiff_gf2_filter_14 x),
    cyclicCheck_of_low (by decide) (by decide) (by decide) ha hb (sigmaDiff_gf2_filter_15 x)⟩,
    cyclicCheck_of_low (by decide) (by decide) (by decide) ha hb (sigmaDiff_gf2_filter_16 x)⟩,
    cyclicCheck_of_low (by decide) (by decide) (by decide) ha hb (sigmaDiff_gf2_filter_17 x)⟩

def prefixes : List (BitVec 18) := (List.finRange (2 ^ 18)).map BitVec.ofFin

def eligiblePrefixes (y : Word) : List (BitVec 18) := prefixes.filter (prefilter y)

def candidates (y : Word) : List Word := (eligiblePrefixes y).map (reconstruct y)

def roots (y : Word) : List Word := (candidates y).filter (fun x => sigmaDiff x == y)

theorem mem_roots_iff (x y : Word) : x ∈ roots y ↔ sigmaDiff x = y := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.mem_filter.mp h).2
  · intro h
    apply List.mem_filter.mpr
    refine ⟨?_, beq_iff_eq.mpr h⟩
    apply List.mem_map.mpr
    refine ⟨(bigSigma0 x).setWidth 18, ?_, reconstruct_of_root x y h⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨((bigSigma0 x).setWidth 18).toFin,
      List.mem_finRange _, rfl⟩, prefilter_of_root x y h⟩

theorem prefixes_length : prefixes.length = 262144 := by simp [prefixes]

theorem eligiblePrefixes_length_le (y : Word) : (eligiblePrefixes y).length ≤ 262144 := by
  simpa only [eligiblePrefixes, prefixes_length] using List.length_filter_le (prefilter y) prefixes

theorem candidates_length (y : Word) : (candidates y).length = (eligiblePrefixes y).length := by
  simp only [candidates, List.length_map]

theorem roots_length_le (y : Word) : (roots y).length ≤ (eligiblePrefixes y).length := by
  simpa only [roots, candidates_length] using List.length_filter_le (fun x => sigmaDiff x == y) (candidates y)

open StepLeanFirstR20ZeroCarryAndNonAdd (r20ZeroCarryJ10 r20_zeroCarry_j10_w10_pure_sigma_diff)

def j10Rhs (coeff : Nat → Word) (initial target : State) (a1 a2 a4 : Word) : Word :=
  (r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32).localRes 17 + sigmaDiff 1#32

private theorem residual_shift (A B W D E X Y : Word) :
    A - (B + (W + X - Y) + D + E) = (A - (B + W + D + E) + Y) - X := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

theorem j10_e17_form (coeff : Nat → Word) (initial target : State) (a1 a2 a4 a6 : Word)
    (hodd : a6.getLsbD 0 = true) :
    (r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6).localRes 17 =
      j10Rhs coeff initial target a1 a2 a4 - sigmaDiff a6 := by
  have hw := (r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 a4 a6 hodd).1
  have hw1 := (r20_zeroCarry_j10_w10_pure_sigma_diff coeff initial target a1 a2 a4 1#32 (by decide)).1
  let u := r20ZeroCarryJ10 coeff initial target a1 a2 a4 a6
  let u1 := r20ZeroCarryJ10 coeff initial target a1 a2 a4 1#32
  change u1.w 17 - (smallSigma1 (u1.w 15) + u.w 10 + smallSigma0 (u1.w 2) + u1.w 1) =
    (u1.w 17 - (smallSigma1 (u1.w 15) + u1.w 10 + smallSigma0 (u1.w 2) + u1.w 1) +
      sigmaDiff 1#32) - sigmaDiff a6
  rw [hw, hw1, BitVec.add_sub_cancel]
  exact residual_shift ..

def j10OddRoots (coeff : Nat → Word) (initial target : State) (a1 a2 a4 : Word) : List Word :=
  (roots (j10Rhs coeff initial target a1 a2 a4)).filter (fun x => x.getLsbD 0)

theorem mem_j10OddRoots_iff (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 x : Word) :
    x ∈ j10OddRoots coeff initial target a1 a2 a4 ↔
      x.getLsbD 0 = true ∧
      (r20ZeroCarryJ10 coeff initial target a1 a2 a4 x).localRes 17 = 0#32 := by
  simp only [j10OddRoots, List.mem_filter, mem_roots_iff]
  constructor
  · rintro ⟨hx, ho⟩
    exact ⟨ho, by rw [j10_e17_form coeff initial target a1 a2 a4 x ho, hx, BitVec.sub_self]⟩
  · rintro ⟨ho, hz⟩
    rw [j10_e17_form coeff initial target a1 a2 a4 x ho] at hz
    exact ⟨by simpa only [BitVec.zero_add] using (BitVec.sub_eq_iff_eq_add.mp hz).symm, ho⟩

/-- Full finite solver on the j10 family for fixed a1,a2,a4; the result may be empty. -/
def j10JointRoots (coeff : Nat → Word) (initial target : State) (a1 a2 a4 : Word) : List Word :=
  (j10OddRoots coeff initial target a1 a2 a4).filter fun x =>
    let u := r20ZeroCarryJ10 coeff initial target a1 a2 a4 x
    decide (u.localRes 16 = 0#32 ∧ u.localRes 18 = 0#32 ∧ u.localRes 19 = 0#32)

theorem mem_j10JointRoots_iff (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 x : Word) :
    x ∈ j10JointRoots coeff initial target a1 a2 a4 ↔
      x.getLsbD 0 = true ∧
      let u := r20ZeroCarryJ10 coeff initial target a1 a2 a4 x
      u.localRes 16 = 0#32 ∧ u.localRes 17 = 0#32 ∧
      u.localRes 18 = 0#32 ∧ u.localRes 19 = 0#32 := by
  simp only [j10JointRoots, List.mem_filter, mem_j10OddRoots_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨ho, h17⟩, h16, h18, h19⟩ => ⟨ho, h16, h17, h18, h19⟩,
    fun ⟨ho, h16, h17, h18, h19⟩ => ⟨⟨ho, h17⟩, h16, h18, h19⟩⟩

theorem j10JointRoots_length_le (coeff : Nat → Word) (initial target : State)
    (a1 a2 a4 : Word) : (j10JointRoots coeff initial target a1 a2 a4).length ≤ 262144 := by
  have h1 := List.length_filter_le (fun x =>
    let u := r20ZeroCarryJ10 coeff initial target a1 a2 a4 x
    decide (u.localRes 16 = 0#32 ∧ u.localRes 18 = 0#32 ∧ u.localRes 19 = 0#32))
    (j10OddRoots coeff initial target a1 a2 a4)
  have h2 := List.length_filter_le (fun x : Word => x.getLsbD 0)
    (roots (j10Rhs coeff initial target a1 a2 a4))
  exact Nat.le_trans h1 (Nat.le_trans h2
    (Nat.le_trans (roots_length_le _) (eligiblePrefixes_length_le _)))

end WordRecurrences.R20SigmaSolver
