import Trajectory
import ReferenceRoundState

namespace WordRecurrences.StepArxCarryCollapse

open ReferenceRoundState (step)

theorem add_eq_xor_add_two_and (x y : Word) :
    x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by
  let a := x &&& ~~~y
  let b := ~~~x &&& y
  let c := x &&& y
  have partition :
      x = a ||| c ∧ y = b ||| c ∧ x ^^^ y = a ||| b ∧
        a &&& c = 0#32 ∧ b &&& c = 0#32 ∧ a &&& b = 0#32 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    all_goals
      simp only [a, b, c, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_xor, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have ha := partition.1.trans (BitVec.add_eq_or_of_and_eq_zero a c partition.2.2.2.1).symm
  have hb := partition.2.1.trans (BitVec.add_eq_or_of_and_eq_zero b c partition.2.2.2.2.1).symm
  have hx := partition.2.2.1.trans (BitVec.add_eq_or_of_and_eq_zero a b partition.2.2.2.2.2).symm
  have hc : c <<< 1 = c + c :=
    (BitVec.shiftLeft_eq_mul_twoPow c 1).trans BitVec.mul_two
  calc
    x + y = (a + c) + (b + c) := (congrArg (· + y) ha).trans (congrArg ((a + c) + ·) hb)
    _ = (a + b) + (c + c) := by ac_rfl
    _ = _ := by rw [← hx, ← hc]

theorem add_eq_xor_of_disjoint (x y : Word) (h : x &&& y = 0#32) :
    x + y = x ^^^ y := by
  rw [add_eq_xor_add_two_and, h, BitVec.zero_shiftLeft, BitVec.add_zero]

theorem sub_eq_xor_of_subset (x y : Word) (h : (~~~x) &&& y = 0#32) :
    x - y = x ^^^ y := by
  have hm : (x ^^^ y) &&& y = (~~~x) &&& y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have ha : (x ^^^ y) + y = x := by
    rw [add_eq_xor_of_disjoint _ _ (hm.trans h), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact (congrArg (· - y) ha).symm.trans (BitVec.add_sub_cancel _ _)

private theorem shift_one_eq_zero_iff (x : Word) : x <<< 1 = 0#32 ↔ x.setWidth 31 = 0#31 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hh := congrArg (fun w : Word => w.getLsbD (i + 1)) h
    simpa only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
      show i + 1 < 32 by omega, show ¬ i + 1 < 1 by omega, hi, decide_true, decide_false,
      Bool.not_false, Bool.true_and, Nat.add_sub_cancel] using hh
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have hh := congrArg (fun w : BitVec 31 => w.getLsbD i) h
      simpa only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        hi, show i < 31 by omega, show ¬ i + 1 < 1 by omega, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Nat.add_sub_cancel] using hh

/-- Only the 31 low overlap bits contribute a carry to the 32-bit result. -/
theorem add_commutator_zero_iff (x y : Word) :
    x + y = x ^^^ y ↔ (x &&& y).setWidth 31 = 0#31 := by
  constructor
  · intro h
    have hz : (x ^^^ y) + 0#32 = x ^^^ y := BitVec.add_zero _
    have hc := (add_eq_xor_add_two_and x y).symm.trans (h.trans hz.symm)
    exact (shift_one_eq_zero_iff (x &&& y)).mp ((BitVec.add_right_inj _).mp hc)
  · intro h
    rw [add_eq_xor_add_two_and, (shift_one_eq_zero_iff (x &&& y)).mpr h, BitVec.add_zero]

theorem add_xor_top_bit_counterexample :
    let x : Word := 0x80000000
    x + x = x ^^^ x ∧ x &&& x ≠ 0#32 := by decide

theorem add_low_bits_indep_high (x y dx dy : Word) (s : Nat) :
    ((x + (dx <<< s)) + (y + (dy <<< s))).setWidth s = (x + y).setWidth s := by
  by_cases hs : s ≤ 32
  · simp only [BitVec.setWidth_add _ _ hs, BitVec.setWidth_shiftLeft_of_le hs,
      BitVec.shiftLeft_eq_zero (Nat.le_refl s), BitVec.add_zero]
  · simp only [BitVec.shiftLeft_eq_zero (show 32 ≤ s by omega), BitVec.add_zero]

private theorem sum_toNat (xs : List Word) :
    xs.sum.toNat = (xs.map BitVec.toNat).sum % 2 ^ 32 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, BitVec.toNat_add, ih, Nat.add_mod_mod]

private theorem sum_parts (xs : List Word) (B : Nat) :
    (xs.map BitVec.toNat).sum = B * (xs.map fun x => x.toNat / B).sum + (xs.map fun x => x.toNat % B).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [ih]
    have hx := Nat.div_add_mod x.toNat B
    omega

private theorem high_sum_of_low_sum_lt (xs : List Word) (s : Nat) (hs : s ≤ 32)
    (hl : (xs.map fun x => x.toNat % 2 ^ s).sum < 2 ^ s) :
    (xs.sum >>> s).toNat = (xs.map fun (x : Word) => (x >>> s).toNat).sum % 2 ^ (32 - s) := by
  let B := 2 ^ s
  let C := 2 ^ (32 - s)
  have hpow : (2 : Nat) ^ 32 = B * C :=
    (congrArg (fun n => (2 : Nat) ^ n) (show 32 = s + (32 - s) by omega)).trans (Nat.pow_add 2 s (32 - s))
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, sum_toNat]
  change ((xs.map BitVec.toNat).sum % 2 ^ 32) / B = (xs.map fun x => x.toNat / B).sum % C
  rw [hpow, Nat.mod_mul_right_div_self, sum_parts xs B, Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hl, Nat.add_zero]

private theorem mod_power_of_bit_clear (x : Word) (b : Nat) (h : x.getLsbD b = false) :
    x.toNat % 2 ^ (b + 1) = x.toNat % 2 ^ b := by
  have hb : x.toNat.testBit b = false := h
  rw [Nat.mod_pow_succ, ← Nat.toNat_testBit x.toNat b, hb]
  simp

theorem add_zero_barrier_splits (x y : Word) (b : Nat) (hb : b < 32)
    (hx : x.getLsbD b = false) (hy : y.getLsbD b = false) :
    BitVec.carry (b + 1) x y false = false ∧
      ((x + y) >>> (b + 1)).toNat =
        ((x >>> (b + 1)).toNat + (y >>> (b + 1)).toNat) % 2 ^ (32 - (b + 1)) := by
  constructor
  · simp only [BitVec.carry_succ, hx, hy, Bool.atLeastTwo, Bool.false_and, Bool.false_or]
  · have hx' := Nat.mod_lt x.toNat (Nat.pow_pos (n := b) (by decide : 0 < 2))
    have hy' := Nat.mod_lt y.toNat (Nat.pow_pos (n := b) (by decide : 0 < 2))
    have hl : ([x, y].map fun w => w.toNat % 2 ^ (b + 1)).sum < 2 ^ (b + 1) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        mod_power_of_bit_clear x b hx, mod_power_of_bit_clear y b hy]
      rw [Nat.two_pow_succ b]
      omega
    have hz (w : Word) : w + 0 = w := BitVec.add_zero w
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hz, Nat.add_zero] using
      high_sum_of_low_sum_lt [x, y] (b + 1) (by omega) hl

theorem add_high_bits_indep_low_of_barrier (x1 x2 y1 y2 : Word) (b : Nat) (hb : b < 32)
    (hx1 : x1.getLsbD b = false) (hx2 : x2.getLsbD b = false)
    (hy1 : y1.getLsbD b = false) (hy2 : y2.getLsbD b = false)
    (hx : x1 >>> (b + 1) = x2 >>> (b + 1)) (hy : y1 >>> (b + 1) = y2 >>> (b + 1)) :
    (x1 + y1) >>> (b + 1) = (x2 + y2) >>> (b + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [(add_zero_barrier_splits x1 y1 b hb hx1 hy1).2,
    (add_zero_barrier_splits x2 y2 b hb hx2 hy2).2, hx, hy]

/-- Two consecutive zero bits in each summand isolate the high part of a four-term sum. -/
theorem add4_zero_barrier (w1 w2 w3 w4 : Word) (b : Nat) (hb : b + 1 < 32)
    (h : ∀ w ∈ [w1, w2, w3, w4], w.getLsbD b = false ∧ w.getLsbD (b + 1) = false) :
    w1.toNat % 2 ^ (b + 2) + w2.toNat % 2 ^ (b + 2) +
      w3.toNat % 2 ^ (b + 2) + w4.toNat % 2 ^ (b + 2) < 2 ^ (b + 2) ∧
      ((w1 + w2 + w3 + w4) >>> (b + 2)).toNat =
        ((w1 >>> (b + 2)).toNat + (w2 >>> (b + 2)).toNat +
          (w3 >>> (b + 2)).toNat + (w4 >>> (b + 2)).toNat) % 2 ^ (32 - (b + 2)) := by
  have low_lt (w : Word) (hw : w ∈ [w1, w2, w3, w4]) : w.toNat % 2 ^ (b + 2) < 2 ^ b := by
    rw [mod_power_of_bit_clear w (b + 1) (h w hw).2, mod_power_of_bit_clear w b (h w hw).1]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hl : ([w1, w2, w3, w4].map fun x => x.toNat % 2 ^ (b + 2)).sum < 2 ^ (b + 2) := by
    have h1 := low_lt w1 (by simp)
    have h2 := low_lt w2 (by simp)
    have h3 := low_lt w3 (by simp)
    have h4 := low_lt w4 (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    calc
      _ < (2 ^ b + 2 ^ b) + (2 ^ b + 2 ^ b) := by omega
      _ = _ := by rw [Nat.two_pow_succ (b + 1), Nat.two_pow_succ b]
  refine ⟨?_, ?_⟩
  · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc] using hl
  have hh := high_sum_of_low_sum_lt [w1, w2, w3, w4] (b + 2) (by omega) hl
  have hz (x : Word) : x + 0 = x := BitVec.add_zero x
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hz, Nat.add_zero,
    Nat.add_assoc, BitVec.add_assoc] using hh

theorem temp2_eq_xor_of_disjoint (a b c : Word) (h : bigSigma0 a &&& majority a b c = 0#32) :
    temp2 a b c = bigSigma0 a ^^^ majority a b c :=
  add_eq_xor_of_disjoint _ _ h

def xorT1 (k w : Word) (s : State) : Word :=
  s.h ^^^ bigSigma1 s.e ^^^ choose s.e s.f s.g ^^^ k ^^^ w

private theorem and_xor_left (x y z : Word) : x &&& (y ^^^ z) = (x &&& y) ^^^ (x &&& z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> rfl

private theorem disjoint_foldr_xor (x : Word) (xs : List Word)
    (h : ∀ y ∈ xs, x &&& y = 0#32) : x &&& xs.foldr (· ^^^ ·) 0#32 = 0#32 := by
  induction xs with
  | nil => exact BitVec.and_zero
  | cons y ys ih =>
    rw [List.foldr_cons, and_xor_left, h y (by simp),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), BitVec.xor_zero]

theorem sum_eq_xor_of_pairwise_disjoint (xs : List Word)
    (h : xs.Pairwise (fun x y => x &&& y = 0#32)) :
    xs.sum = xs.foldr (· ^^^ ·) 0#32 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h0, ht⟩ := List.pairwise_cons.mp h
    rw [List.sum_cons, List.foldr_cons, ih ht]
    exact add_eq_xor_of_disjoint _ _ (disjoint_foldr_xor x xs h0)

theorem step_t1_carry_free (k w : Word) (s : State)
    (h : [s.h, bigSigma1 s.e, choose s.e s.f s.g, k, w].Pairwise (fun x y => x &&& y = 0#32)) :
    s.h + bigSigma1 s.e + choose s.e s.f s.g + k + w = xorT1 k w s := by
  have hz (x : Word) : x + 0 = x := BitVec.add_zero x
  simpa only [List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil, hz, BitVec.xor_zero,
    BitVec.add_assoc, BitVec.xor_assoc, xorT1] using sum_eq_xor_of_pairwise_disjoint _ h

theorem step_low_bits_preserved_of_high_shift (k w delta : Word) (s0 : State) (s : Nat) :
    let t := step k w s0
    let u := step k (w + (delta <<< s)) s0
    u.a.setWidth s = t.a.setWidth s ∧ u.e.setWidth s = t.e.setWidth s := by
  have hl (x : Word) : (x + (delta <<< s)).setWidth s = x.setWidth s := by
    have hz (w : Word) : w + 0#32 = w := BitVec.add_zero w
    simpa only [BitVec.zero_shiftLeft, hz] using add_low_bits_indep_high x 0#32 delta 0#32 s
  let t := step k w s0
  let u := step k (w + (delta <<< s)) s0
  have hu : u = { t with a := t.a + (delta <<< s), e := t.e + (delta <<< s) } := by
    simp only [u, t, step]
    congr 1 <;> ac_rfl
  change u.a.setWidth s = t.a.setWidth s ∧ u.e.setWidth s = t.e.setWidth s
  rw [hu]
  exact ⟨hl t.a, hl t.e⟩

theorem step_eq_xor_of_zero_carries (k w : Word) (s : State)
    (h1 : [s.h, bigSigma1 s.e, choose s.e s.f s.g, k, w].Pairwise (fun x y => x &&& y = 0#32))
    (h2 : bigSigma0 s.a &&& majority s.a s.b s.c = 0#32)
    (ha : xorT1 k w s &&& (bigSigma0 s.a ^^^ majority s.a s.b s.c) = 0#32)
    (he : s.d &&& xorT1 k w s = 0#32) :
    let t1 := xorT1 k w s
    let t2 := bigSigma0 s.a ^^^ majority s.a s.b s.c
    step k w s = ⟨t1 ^^^ t2, s.a, s.b, s.c, s.d ^^^ t1, s.e, s.f, s.g⟩ := by
  dsimp only [step]
  rw [step_t1_carry_free k w s h1, add_eq_xor_of_disjoint _ _ h2,
    add_eq_xor_of_disjoint _ _ ha, add_eq_xor_of_disjoint _ _ he]

end WordRecurrences.StepArxCarryCollapse
