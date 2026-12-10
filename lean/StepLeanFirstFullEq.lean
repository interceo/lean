import Trajectory
import ReferenceSchedule
import StepSatCarryElim

namespace WordRecurrences.StepLeanFirstFullEq

open StepSatCarryElim
  (bigSigma0_xor bigSigma1_xor smallSigma0_xor smallSigma1_xor
   smallSigma0Inv smallSigma1Inv smallSigma0_inv inv_smallSigma0 smallSigma1_inv inv_smallSigma1)

/-!
# Variant 2 (Lean-First Proof-Driven Discovery): Full Unsplit Schedule Equation `E_i`

Direct algebraic audit of the full unsplit SHA-256 message-schedule residual
`fullRes coeff a i = W[i] - (s1(W[i-2]) + W[i-7] + s0(W[i-15]) + W[i-16])`
on arbitrary trajectories `a : Nat → Word` and arbitrary round constants `coeff : Nat → Word`,
without splitting into individual schedule words `W[j]` and without combinatorial killability tables.

All proofs use pure `BitVec` algebra (**zero `sorry`**, **zero `bv_decide`**,
**zero `Lean.ofReduceBool`**, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
-/

/-! ## Section 1: Core Definitions on Arbitrary Trajectories -/

/-- Eight-word chronological history window `[a(j+7), ..., a(j)]` for round `j`. -/
def histAt (a : Nat → Word) (j : Nat) : History :=
  ⟨a (j + 7), a (j + 6), a (j + 5), a (j + 4), a (j + 3), a (j + 2), a (j + 1), a j⟩

/-- Implied schedule word `W[j]` determined by trajectory words `a[j..j+8]` and constant `coeff j`. -/
def w (coeff a : Nat → Word) (j : Nat) : Word :=
  impliedWord (coeff j) (histAt a j) (a (j + 8))

/-- Full unsplit schedule recurrence residual `E_i` at index `i ≥ 16`. -/
def fullRes (coeff a : Nat → Word) (i : Nat) : Word :=
  w coeff a i -
    (smallSigma1 (w coeff a (i - 2)) + w coeff a (i - 7) +
      smallSigma0 (w coeff a (i - 15)) + w coeff a (i - 16))

/-- Point update of a trajectory at index `idx`. -/
def upd (a : Nat → Word) (idx : Nat) (x : Word) : Nat → Word :=
  fun n => if n = idx then x else a n

/-- Simultaneous update of a trajectory at two indices `u` and `v`. -/
def upd2 (a : Nat → Word) (u v : Nat) (x y : Word) : Nat → Word :=
  upd (upd a u x) v y

@[simp] theorem upd_self (a : Nat → Word) (idx : Nat) (x : Word) :
    upd a idx x idx = x := by
  simp [upd]

theorem upd_ne (a : Nat → Word) {idx n : Nat} (h : n ≠ idx) (x : Word) :
    upd a idx x n = a n := by
  simp [upd, h]

theorem upd_eq_of_not_in_window (coeff a : Nat → Word) (j idx : Nat)
    (h : idx < j ∨ j + 8 < idx) (x : Word) :
    w coeff (upd a idx x) j = w coeff a j := by
  have hne0 : j ≠ idx := by omega
  have hne (k : Nat) (hk : k ≤ 8) : j + k ≠ idx := by omega
  simp only [w, histAt, upd, hne0, hne 1 (by omega), hne 2 (by omega),
    hne 3 (by omega), hne 4 (by omega), hne 5 (by omega), hne 6 (by omega),
    hne 7 (by omega), hne 8 (by omega), ite_false]

/-- Translation invariance: `fullRes` at any `i ≥ 16` reduces to `fullRes` at `i = 16`
on the shifted trajectory and shifted round constants. -/
theorem fullRes_shift (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    fullRes coeff a i =
      fullRes (fun j => coeff (i - 16 + j)) (fun k => a (i - 16 + k)) 16 := by
  have hw (m : Nat) :
      w (fun j => coeff (i - 16 + j)) (fun k => a (i - 16 + k)) m =
        w coeff a (i - 16 + m) := by
    simp only [w, histAt, Nat.add_assoc]
  unfold fullRes
  rw [hw 16, hw 14, hw 9, hw 1, hw 0]
  have h16 : i - 16 + 16 = i := by omega
  have h14 : i - 16 + 14 = i - 2 := by omega
  have h9 : i - 16 + 9 = i - 7 := by omega
  have h1 : i - 16 + 1 = i - 15 := by omega
  have h0 : i - 16 + 0 = i - 16 := by omega
  rw [h16, h14, h9, h1, h0]

theorem upd_shift (a : Nat → Word) (base u : Nat) (x : Word) :
    (fun k => upd a (base + u) x (base + k)) = upd (fun k => a (base + k)) u x := by
  funext k
  simp only [upd]
  by_cases h : k = u
  · subst h; simp
  · simp [h]

theorem upd2_shift (a : Nat → Word) (base u v : Nat) (x y : Word) :
    (fun k => upd2 a (base + u) (base + v) x y (base + k)) =
      upd2 (fun k => a (base + k)) u v x y := by
  unfold upd2
  rw [upd_shift, upd_shift]

/-! ## Section 2: Bit-Level Helpers and MSB-Flip (`0x80000000#32`) Algebra Engine -/

/-- The 32-bit MSB flip mask `2^31 = 0x80000000#32`. -/
def msb : Word := 0x80000000#32

theorem add_msb_eq_xor (x : Word) : x + msb = x ^^^ msb := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hmsb : msb.toNat = 2 ^ 31 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_xor, hmsb]
  have hbit : x.toNat ^^^ 2 ^ 31 =
      if x.toNat < 2 ^ 31 then x.toNat + 2 ^ 31 else x.toNat - 2 ^ 31 := by
    have hsplit : x.toNat = x.toNat % 2 ^ 31 + 2 ^ 31 * (x.toNat / 2 ^ 31) :=
      (Nat.mod_add_div x.toNat (2 ^ 31)).symm
    have hdiv : x.toNat / 2 ^ 31 = 0 ∨ x.toNat / 2 ^ 31 = 1 := by omega
    have hlow : (x.toNat ^^^ 2 ^ 31) % 2 ^ 31 = x.toNat % 2 ^ 31 := by
      rw [Nat.xor_mod_two_pow]; simp
    have hhi : (x.toNat ^^^ 2 ^ 31) / 2 ^ 31 = (x.toNat / 2 ^ 31) ^^^ 1 := by
      rw [Nat.xor_div_two_pow, Nat.div_self (by decide)]
    have hrecon := (Nat.mod_add_div (x.toNat ^^^ 2 ^ 31) (2 ^ 31)).symm
    rw [hlow, hhi] at hrecon
    rcases hdiv with h0 | h1
    · rw [h0] at hrecon hsplit
      have h01 : (0 : Nat) ^^^ 1 = 1 := by decide
      rw [h01] at hrecon
      have : x.toNat < 2 ^ 31 := by omega
      simp only [this, ite_true]
      omega
    · rw [h1] at hrecon hsplit
      have h11 : (1 : Nat) ^^^ 1 = 0 := by decide
      rw [h11] at hrecon
      have : ¬ x.toNat < 2 ^ 31 := by omega
      simp only [this, ite_false]
      omega
  rw [hbit]
  split <;> omega

theorem neg_msb : -msb = msb := by decide

theorem sub_msb_eq_xor (x : Word) : x - msb = x ^^^ msb := by
  rw [BitVec.sub_eq_add_neg, neg_msb, add_msb_eq_xor]

theorem msb_xor_cancel (x : Word) : (x ^^^ msb) ^^^ msb = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem msb_getLsbD (j : Nat) (hj : j < 31) : msb.getLsbD j = false := by
  have hmsb : msb.toNat = 2 ^ 31 := by decide
  simp only [BitVec.getLsbD, hmsb]
  exact Nat.testBit_two_pow_of_ne (by omega)

theorem msb_getLsbD_31 : msb.getLsbD 31 = true := by decide

theorem setWidth_xor_msb (x : Word) (k : Nat) (hk : k ≤ 31) :
    (x ^^^ msb).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj, decide_true, Bool.true_and,
    msb_getLsbD j (by omega), Bool.xor_false]

theorem setWidth_neg (a : Word) (k : Nat) (hk : k ≤ 32) :
    (-a).setWidth k = -(a.setWidth k) := by
  have h : ((-a) + a).setWidth k = (0#32).setWidth k := by rw [BitVec.add_left_neg]
  rw [BitVec.setWidth_add _ _ hk, BitVec.setWidth_zero] at h
  calc
    (-a).setWidth k = (-a).setWidth k + a.setWidth k - a.setWidth k :=
      (BitVec.add_sub_cancel _ _).symm
    _ = 0#k - a.setWidth k := by rw [h]
    _ = -(a.setWidth k) := BitVec.zero_sub _

theorem setWidth_sub (a b : Word) (k : Nat) (hk : k ≤ 32) :
    (a - b).setWidth k = a.setWidth k - b.setWidth k := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ hk, setWidth_neg b k hk,
    ← BitVec.sub_eq_add_neg]

theorem setWidth_add_congr {k : Nat} (hk : k ≤ 32) {a a' b b' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k) :
    (a + b).setWidth k = (a' + b').setWidth k := by
  rw [BitVec.setWidth_add _ _ hk, BitVec.setWidth_add _ _ hk, ha, hb]

theorem setWidth_sub_congr {k : Nat} (hk : k ≤ 32) {a a' b b' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k) :
    (a - b).setWidth k = (a' - b').setWidth k := by
  rw [setWidth_sub _ _ k hk, setWidth_sub _ _ k hk, ha, hb]

theorem setWidth_xor_congr {k : Nat} {a a' b b' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k) :
    (a ^^^ b).setWidth k = (a' ^^^ b').setWidth k := by
  rw [BitVec.setWidth_xor, BitVec.setWidth_xor, ha, hb]

theorem setWidth_and_congr {k : Nat} {a a' b b' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k) :
    (a &&& b).setWidth k = (a' &&& b').setWidth k := by
  rw [BitVec.setWidth_and, BitVec.setWidth_and, ha, hb]

theorem setWidth_not_congr {k : Nat} (hk : k ≤ 32) {a a' : Word}
    (ha : a.setWidth k = a'.setWidth k) :
    (~~~a).setWidth k = (~~~a').setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : a.getLsbD j = a'.getLsbD j := by
    have := congrArg (fun v : BitVec k => v.getLsbD j) ha
    simpa [BitVec.getLsbD_setWidth, hj] using this
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_not, hj, show j < 32 by omega,
    decide_true, Bool.true_and, hj']

theorem setWidth_majority_congr {k : Nat} {a a' b b' c c' : Word}
    (ha : a.setWidth k = a'.setWidth k) (hb : b.setWidth k = b'.setWidth k)
    (hc : c.setWidth k = c'.setWidth k) :
    (majority a b c).setWidth k = (majority a' b' c').setWidth k := by
  unfold majority
  exact setWidth_xor_congr (setWidth_xor_congr (setWidth_and_congr ha hb) (setWidth_and_congr ha hc))
    (setWidth_and_congr hb hc)

theorem setWidth_choose_congr {k : Nat} (hk : k ≤ 32) {e e' f f' g g' : Word}
    (he : e.setWidth k = e'.setWidth k) (hf : f.setWidth k = f'.setWidth k)
    (hg : g.setWidth k = g'.setWidth k) :
    (choose e f g).setWidth k = (choose e' f' g').setWidth k := by
  unfold choose
  exact setWidth_xor_congr (setWidth_and_congr he hf)
    (setWidth_and_congr (setWidth_not_congr hk he) hg)

theorem setWidth_le_of_setWidth {k m : Nat} (hkm : k ≤ m) {a b : Word}
    (h : a.setWidth m = b.setWidth m) : a.setWidth k = b.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := congrArg (fun v : BitVec m => v.getLsbD j) h
  simpa [BitVec.getLsbD_setWidth, hj, show j < m by omega] using this

theorem getLsbD_eq_of_setWidth {k j : Nat} (hjk : j < k) {a b : Word}
    (h : a.setWidth k = b.setWidth k) : a.getLsbD j = b.getLsbD j := by
  have := congrArg (fun v : BitVec k => v.getLsbD j) h
  simpa [BitVec.getLsbD_setWidth, hjk] using this

/-- Two 32-bit words agreeing on their low 31 bits are either equal or differ by `msb`. -/
theorem eq_or_xor_msb_of_setWidth31 {a b : Word} (h : a.setWidth 31 = b.setWidth 31) :
    a = b ∨ a = b ^^^ msb := by
  by_cases h31 : a.getLsbD 31 = b.getLsbD 31
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases hj31 : j < 31
    · exact getLsbD_eq_of_setWidth hj31 h
    · have : j = 31 := by omega
      subst this; exact h31
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases hj31 : j < 31
    · simp only [BitVec.getLsbD_xor, msb_getLsbD j hj31, Bool.xor_false]
      exact getLsbD_eq_of_setWidth hj31 h
    · have : j = 31 := by omega
      subst this
      simp only [BitVec.getLsbD_xor, msb_getLsbD_31]
      cases ha : a.getLsbD 31 <;> cases hb : b.getLsbD 31 <;> simp_all

theorem sub_eq_zero_or_msb_of_setWidth31 {a b : Word} (h : a.setWidth 31 = b.setWidth 31) :
    a - b = 0#32 ∨ a - b = msb := by
  rcases eq_or_xor_msb_of_setWidth31 h with rfl | rfl
  · left; exact BitVec.sub_self a
  · right
    rw [← add_msb_eq_xor, BitVec.add_comm, BitVec.add_sub_cancel]

/-- If `a` and `b` agree on bits `< k` and differ at bit `k`, then `a - b` has low `k` bits zero
and bit `k` equal to `true`. -/
theorem sub_flip_at {k : Nat} (hk : k < 32) {a b : Word}
    (hlo : a.setWidth k = b.setWidth k) (hflip : a.getLsbD k = !b.getLsbD k) :
    (a - b).setWidth k = 0#k ∧ (a - b).getLsbD k = true := by
  have hz : (a - b).setWidth k = 0#k := by
    rw [setWidth_sub _ _ k (by omega), hlo, BitVec.sub_self]
  refine ⟨hz, ?_⟩
  have h1 : (a - b).setWidth (k + 1) = a.setWidth (k + 1) - b.setWidth (k + 1) :=
    setWidth_sub _ _ (k + 1) (by omega)
  have ha_mod : a.toNat % 2 ^ k = b.toNat % 2 ^ k := by
    have := congrArg BitVec.toNat hlo
    simpa [BitVec.toNat_setWidth] using this
  have hget (x : Word) : x.getLsbD k = decide ((x.toNat / 2 ^ k) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hsplit (n : Nat) : n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have h1' := (Nat.mod_add_div (n % (2 ^ k * 2)) (2 ^ k)).symm
    have h2' : (n % (2 ^ k * 2)) % 2 ^ k = n % 2 ^ k :=
      Nat.mod_mod_of_dvd n ⟨2, rfl⟩
    have h3' : (n % (2 ^ k * 2)) / 2 ^ k = (n / 2 ^ k) % 2 :=
      Nat.mod_mul_right_div_self n (2 ^ k) 2
    rw [hpow, h1', h2', h3']
  have ha_div := hsplit a.toNat
  have hb_div := hsplit b.toNat
  have hne : (a.toNat / 2 ^ k) % 2 ≠ (b.toNat / 2 ^ k) % 2 := by
    rw [hget, hget] at hflip
    intro heq
    rw [heq] at hflip
    cases decide ((b.toNat / 2 ^ k) % 2 = 1) <;> simp at hflip
  have hsub_toNat : ((a - b).setWidth (k + 1)).toNat = 2 ^ k := by
    rw [h1, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ha_div, hb_div, ha_mod]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have ha01 : (a.toNat / 2 ^ k) % 2 = 0 ∨ (a.toNat / 2 ^ k) % 2 = 1 := by omega
    have hb01 : (b.toNat / 2 ^ k) % 2 = 0 ∨ (b.toNat / 2 ^ k) % 2 = 1 := by omega
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hlt : b.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
    rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
    · omega
    · rw [ha0, hb1, hpow]
      have hsimp : 2 ^ k * 2 - (b.toNat % 2 ^ k + 2 ^ k * 1) + (b.toNat % 2 ^ k + 2 ^ k * 0) = 2 ^ k := by omega
      rw [hsimp, Nat.mod_eq_of_lt (by omega)]
    · rw [ha1, hb0, hpow]
      have hsimp : 2 ^ k * 2 - (b.toNat % 2 ^ k + 2 ^ k * 0) + (b.toNat % 2 ^ k + 2 ^ k * 1) = 2 ^ k + 2 ^ k * 2 := by omega
      rw [hsimp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · omega
  have hbit : ((a - b).setWidth (k + 1)).getLsbD k = true := by
    rw [BitVec.getLsbD, hsub_toNat]
    simp [Nat.testBit_two_pow_self]
  simpa [BitVec.getLsbD_setWidth] using hbit

/-- Exact lifting of `a.setWidth k = b.setWidth k` and `a.getLsbD k = !b.getLsbD k` through
addition with a pair of words agreeing on `k + 1` bits. -/
theorem add_flip_preserve {k : Nat} (hk : k < 32) {a a' b b' : Word}
    (ha_lo : a.setWidth k = a'.setWidth k) (ha_fl : a.getLsbD k = !a'.getLsbD k)
    (hb : b.setWidth (k + 1) = b'.setWidth (k + 1)) :
    (a + b).setWidth k = (a' + b').setWidth k ∧
      (a + b).getLsbD k = !(a' + b').getLsbD k := by
  have hlo : (a + b).setWidth k = (a' + b').setWidth k :=
    setWidth_add_congr (by omega) ha_lo (setWidth_le_of_setWidth (by omega) hb)
  refine ⟨hlo, ?_⟩
  have hdiff : (a + b) - (a' + b') = (a - a') + (b - b') := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hsub_a := sub_flip_at hk ha_lo ha_fl
  have hsub_b : (b - b').setWidth (k + 1) = 0#(k + 1) := by
    rw [setWidth_sub _ _ (k + 1) (by omega), hb, BitVec.sub_self]
  have hsum_k : ((a + b) - (a' + b')).getLsbD k = true := by
    rw [hdiff]
    have hsw : ((a - a') + (b - b')).setWidth (k + 1) = (a - a').setWidth (k + 1) := by
      rw [BitVec.setWidth_add _ _ (by omega), hsub_b, BitVec.add_zero]
    have := getLsbD_eq_of_setWidth (Nat.lt_succ_self k) hsw
    rw [this]; exact hsub_a.2
  cases h1 : (a + b).getLsbD k <;> cases h2 : (a' + b').getLsbD k
  · exfalso
    have heq : (a + b).setWidth (k + 1) = (a' + b').setWidth (k + 1) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hjk : j < k
      · simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
        exact getLsbD_eq_of_setWidth hjk hlo
      · have : j = k := by omega
        subst this
        simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, h1, h2]
    have hz : ((a + b) - (a' + b')).setWidth (k + 1) = 0#(k + 1) := by
      rw [setWidth_sub _ _ (k + 1) (by omega), heq, BitVec.sub_self]
    have hbit := congrArg (fun v : BitVec (k + 1) => v.getLsbD k) hz
    simp [hsum_k] at hbit
  · rfl
  · rfl
  · exfalso
    have heq : (a + b).setWidth (k + 1) = (a' + b').setWidth (k + 1) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hjk : j < k
      · simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
        exact getLsbD_eq_of_setWidth hjk hlo
      · have : j = k := by omega
        subst this
        simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, h1, h2]
    have hz : ((a + b) - (a' + b')).setWidth (k + 1) = 0#(k + 1) := by
      rw [setWidth_sub _ _ (k + 1) (by omega), heq, BitVec.sub_self]
    have hbit := congrArg (fun v : BitVec (k + 1) => v.getLsbD k) hz
    simp [hsum_k] at hbit

theorem sub_flip_preserve_right {k : Nat} (hk : k < 32) {a a' b b' : Word}
    (ha : a.setWidth (k + 1) = a'.setWidth (k + 1))
    (hb_lo : b.setWidth k = b'.setWidth k) (hb_fl : b.getLsbD k = !b'.getLsbD k) :
    (a - b).setWidth k = (a' - b').setWidth k ∧
      (a - b).getLsbD k = !(a' - b').getLsbD k := by
  have hneg_lo : (-b).setWidth k = (-b').setWidth k := by
    have h := setWidth_sub_congr (by omega) (rfl : (0#32).setWidth k = (0#32).setWidth k) hb_lo
    simpa only [BitVec.zero_sub] using h
  have hneg_fl : (-b).getLsbD k = !(-b').getLsbD k := by
    have h1 := sub_flip_at hk hb_lo hb_fl
    have hdiff : (-b') - (-b) = b - b' := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_neg]; ac_rfl
    cases c1 : (-b).getLsbD k <;> cases c2 : (-b').getLsbD k
    · exfalso
      have heq : (-b').setWidth (k + 1) = (-b).setWidth (k + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        by_cases hjk : j < k
        · simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
          exact (getLsbD_eq_of_setWidth hjk hneg_lo).symm
        · have : j = k := by omega
          subst this; simp [hj, c1, c2]
      have hz : (b - b').setWidth (k + 1) = 0#(k + 1) := by
        rw [← hdiff, setWidth_sub _ _ (k + 1) (by omega), heq, BitVec.sub_self]
      have hbit := congrArg (fun v : BitVec (k + 1) => v.getLsbD k) hz
      simp [h1.2] at hbit
    · rfl
    · rfl
    · exfalso
      have heq : (-b').setWidth (k + 1) = (-b).setWidth (k + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        by_cases hjk : j < k
        · simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
          exact (getLsbD_eq_of_setWidth hjk hneg_lo).symm
        · have : j = k := by omega
          subst this; simp [hj, c1, c2]
      have hz : (b - b').setWidth (k + 1) = 0#(k + 1) := by
        rw [← hdiff, setWidth_sub _ _ (k + 1) (by omega), heq, BitVec.sub_self]
      have hbit := congrArg (fun v : BitVec (k + 1) => v.getLsbD k) hz
      simp [h1.2] at hbit
  have hres := add_flip_preserve hk hneg_lo hneg_fl ha
  simpa only [BitVec.sub_eq_add_neg, BitVec.add_comm] using hres

theorem sub_flip_preserve_left {k : Nat} (hk : k < 32) {a a' b b' : Word}
    (ha_lo : a.setWidth k = a'.setWidth k) (ha_fl : a.getLsbD k = !a'.getLsbD k)
    (hb : b.setWidth (k + 1) = b'.setWidth (k + 1)) :
    (a - b).setWidth k = (a' - b').setWidth k ∧
      (a - b).getLsbD k = !(a' - b').getLsbD k := by
  have hnb : (-b).setWidth (k + 1) = (-b').setWidth (k + 1) := by
    have h := setWidth_sub_congr (by omega)
      (rfl : (0#32).setWidth (k + 1) = (0#32).setWidth (k + 1)) hb
    simpa only [BitVec.zero_sub] using h
  simpa only [BitVec.sub_eq_add_neg] using add_flip_preserve hk ha_lo ha_fl hnb

theorem ne_of_flip_at {k : Nat} {a b : Word} (h : a.getLsbD k = !b.getLsbD k) : a ≠ b := by
  intro heq
  rw [heq] at h
  cases b.getLsbD k <;> simp at h

/-! ### Exact MSB-Flip Action of `bigSigma0`, `bigSigma1`, `smallSigma0`, `smallSigma1` -/

theorem bigSigma0_msb : bigSigma0 msb = 0x20040200#32 := by decide
theorem bigSigma1_msb : bigSigma1 msb = 0x02100040#32 := by decide
theorem smallSigma0_msb : smallSigma0 msb = 0x11002000#32 := by decide
theorem smallSigma1_msb : smallSigma1 msb = 0x00205000#32 := by decide
theorem smallSigma0Inv_msb : smallSigma0Inv msb = 0x94857ee6#32 := by decide
theorem smallSigma1Inv_msb : smallSigma1Inv msb = 0xc6eeaad6#32 := by decide

theorem bigSigma0_xor_msb_setWidth9 (x : Word) :
    (bigSigma0 (x ^^^ msb)).setWidth 9 = (bigSigma0 x).setWidth 9 := by
  rw [bigSigma0_xor, bigSigma0_msb, BitVec.setWidth_xor]
  have h0 : (0x20040200#32).setWidth 9 = 0#9 := by decide
  rw [h0, BitVec.xor_zero]

theorem bigSigma1_xor_msb_flip6 (x : Word) :
    (bigSigma1 (x ^^^ msb)).setWidth 6 = (bigSigma1 x).setWidth 6 ∧
      (bigSigma1 (x ^^^ msb)).getLsbD 6 = !(bigSigma1 x).getLsbD 6 := by
  rw [bigSigma1_xor, bigSigma1_msb]
  constructor
  · rw [BitVec.setWidth_xor]
    have h0 : (0x02100040#32).setWidth 6 = 0#6 := by decide
    rw [h0, BitVec.xor_zero]
  · simp only [BitVec.getLsbD_xor, show (0x02100040#32).getLsbD 6 = true by decide, Bool.xor_true]

theorem smallSigma0_xor_msb_flip13 (x : Word) :
    (smallSigma0 (x ^^^ msb)).setWidth 13 = (smallSigma0 x).setWidth 13 ∧
      (smallSigma0 (x ^^^ msb)).getLsbD 13 = !(smallSigma0 x).getLsbD 13 := by
  rw [smallSigma0_xor, smallSigma0_msb]
  constructor
  · rw [BitVec.setWidth_xor]
    have h0 : (0x11002000#32).setWidth 13 = 0#13 := by decide
    rw [h0, BitVec.xor_zero]
  · simp only [BitVec.getLsbD_xor, show (0x11002000#32).getLsbD 13 = true by decide, Bool.xor_true]

theorem smallSigma1_xor_msb_flip12 (x : Word) :
    (smallSigma1 (x ^^^ msb)).setWidth 12 = (smallSigma1 x).setWidth 12 ∧
      (smallSigma1 (x ^^^ msb)).getLsbD 12 = !(smallSigma1 x).getLsbD 12 := by
  rw [smallSigma1_xor, smallSigma1_msb]
  constructor
  · rw [BitVec.setWidth_xor]
    have h0 : (0x00205000#32).setWidth 12 = 0#12 := by decide
    rw [h0, BitVec.xor_zero]
  · simp only [BitVec.getLsbD_xor, show (0x00205000#32).getLsbD 12 = true by decide, Bool.xor_true]

theorem smallSigma0_of_setWidth31 {x y : Word} (h : x.setWidth 31 = y.setWidth 31) :
    (smallSigma0 x).setWidth 13 = (smallSigma0 y).setWidth 13 := by
  rcases eq_or_xor_msb_of_setWidth31 h with rfl | rfl
  · rfl
  · exact (smallSigma0_xor_msb_flip13 y).1

theorem smallSigma1_of_setWidth31 {x y : Word} (h : x.setWidth 31 = y.setWidth 31) :
    (smallSigma1 x).setWidth 12 = (smallSigma1 y).setWidth 12 := by
  rcases eq_or_xor_msb_of_setWidth31 h with rfl | rfl
  · rfl
  · exact (smallSigma1_xor_msb_flip12 y).1

/-! ### Single-Word `impliedWord` MSB-Flip Action by Offset `d ∈ {-1, 0, 4, 5, 6, 7}` -/

theorem impliedWord_msb_d_neg1 (k : Word) (h : History) (nxt : Word) :
    impliedWord k h (nxt ^^^ msb) = impliedWord k h nxt ^^^ msb := by
  rw [← add_msb_eq_xor, ← add_msb_eq_xor]
  simp only [impliedWord, BitVec.sub_eq_add_neg]
  ac_rfl

theorem impliedWord_msb_d7 (k : Word) (h : History) (nxt : Word) :
    impliedWord k { h with x7 := h.x7 ^^^ msb } nxt = impliedWord k h nxt ^^^ msb := by
  rw [impliedWord_oldest k h nxt (h.x7 ^^^ msb), impliedWord_oldest k h nxt h.x7]
  rw [← add_msb_eq_xor, ← sub_msb_eq_xor]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

theorem impliedWord_msb_d6 (k : Word) (h : History) (nxt : Word) :
    (impliedWord k { h with x6 := h.x6 ^^^ msb } nxt).setWidth 31 =
      (impliedWord k h nxt).setWidth 31 := by
  have hx6 : (h.x6 ^^^ msb).setWidth 31 = h.x6.setWidth 31 := setWidth_xor_msb h.x6 31 (by omega)
  simp only [impliedWord, temp1Base, stateOf, temp2]
  apply setWidth_sub_congr (by omega) rfl
  apply setWidth_add_congr (by omega)
  · apply setWidth_add_congr (by omega) rfl
    apply setWidth_sub_congr (by omega) rfl
    exact setWidth_add_congr (by omega) rfl (setWidth_majority_congr rfl rfl hx6)
  · apply setWidth_add_congr (by omega) _ rfl
    apply setWidth_add_congr (by omega) rfl
    apply setWidth_choose_congr (by omega) rfl rfl
    exact setWidth_add_congr (by omega) hx6 rfl

theorem impliedWord_msb_d5 (k : Word) (h : History) (nxt : Word) :
    (impliedWord k { h with x5 := h.x5 ^^^ msb } nxt).setWidth 31 =
      (impliedWord k h nxt).setWidth 31 := by
  have hx5 : (h.x5 ^^^ msb).setWidth 31 = h.x5.setWidth 31 := setWidth_xor_msb h.x5 31 (by omega)
  simp only [impliedWord, temp1Base, stateOf, temp2]
  apply setWidth_sub_congr (by omega) rfl
  apply setWidth_add_congr (by omega)
  · apply setWidth_add_congr (by omega) rfl
    apply setWidth_sub_congr (by omega) rfl
    exact setWidth_add_congr (by omega) rfl (setWidth_majority_congr rfl hx5 rfl)
  · apply setWidth_add_congr (by omega) _ rfl
    apply setWidth_add_congr (by omega) rfl
    apply setWidth_choose_congr (by omega) rfl
    · exact setWidth_add_congr (by omega) hx5 rfl
    · apply setWidth_add_congr (by omega) rfl
      apply setWidth_sub_congr (by omega) rfl
      exact setWidth_add_congr (by omega) rfl (setWidth_majority_congr rfl rfl hx5)

theorem impliedWord_msb_d4_flip6 (k : Word) (h : History) (nxt : Word) :
    (impliedWord k { h with x4 := h.x4 ^^^ msb } nxt).setWidth 6 =
      (impliedWord k h nxt).setWidth 6 ∧
    (impliedWord k { h with x4 := h.x4 ^^^ msb } nxt).getLsbD 6 =
      !(impliedWord k h nxt).getLsbD 6 := by
  have hx4 : (h.x4 ^^^ msb).setWidth 7 = h.x4.setWidth 7 := setWidth_xor_msb h.x4 7 (by omega)
  have hS0 : (bigSigma0 (h.x4 ^^^ msb)).setWidth 7 = (bigSigma0 h.x4).setWidth 7 :=
    setWidth_le_of_setWidth (by omega) (bigSigma0_xor_msb_setWidth9 h.x4)
  have he_eq :
      (h.x4 ^^^ msb) + (h.x0 - temp2 h.x1 h.x2 h.x3) =
        (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)) ^^^ msb := by
    rw [← add_msb_eq_xor, ← add_msb_eq_xor]; ac_rfl
  have he7 : ((h.x4 ^^^ msb) + (h.x0 - temp2 h.x1 h.x2 h.x3)).setWidth 7 =
      (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)).setWidth 7 := by
    rw [he_eq]; exact setWidth_xor_msb _ 7 (by omega)
  have hS1 := bigSigma1_xor_msb_flip6 (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3))
  rw [← he_eq] at hS1
  have hch7 :
      (choose ((h.x4 ^^^ msb) + (h.x0 - temp2 h.x1 h.x2 h.x3))
        (h.x5 + (h.x1 - temp2 h.x2 h.x3 (h.x4 ^^^ msb)))
        (h.x6 + (h.x2 - temp2 h.x3 (h.x4 ^^^ msb) h.x5))).setWidth 7 =
      (choose (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3))
        (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
        (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5))).setWidth 7 := by
    apply setWidth_choose_congr (by omega) he7
    · apply setWidth_add_congr (by omega) rfl
      apply setWidth_sub_congr (by omega) rfl
      exact setWidth_add_congr (by omega) rfl (setWidth_majority_congr rfl rfl hx4)
    · apply setWidth_add_congr (by omega) rfl
      apply setWidth_sub_congr (by omega) rfl
      exact setWidth_add_congr (by omega) rfl (setWidth_majority_congr rfl hx4 rfl)
  have hh7 :
      (h.x7 + (h.x3 - temp2 (h.x4 ^^^ msb) h.x5 h.x6)).setWidth 7 =
        (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)).setWidth 7 := by
    apply setWidth_add_congr (by omega) rfl
    apply setWidth_sub_congr (by omega) rfl
    exact setWidth_add_congr (by omega) hS0 (setWidth_majority_congr hx4 rfl rfl)
  have hinner := add_flip_preserve (k := 6) (by omega) hS1.1 hS1.2 hch7
  have hinner2 := add_flip_preserve (k := 6) (by omega) hinner.1 hinner.2 (rfl : k.setWidth 7 = k.setWidth 7)
  have ht1 :
      (temp1Base k (stateOf { h with x4 := h.x4 ^^^ msb })).setWidth 6 =
        (temp1Base k (stateOf h)).setWidth 6 ∧
      (temp1Base k (stateOf { h with x4 := h.x4 ^^^ msb })).getLsbD 6 =
        !(temp1Base k (stateOf h)).getLsbD 6 := by
    simp only [temp1Base, stateOf]
    have hcomm := add_flip_preserve (k := 6) (by omega) hinner2.1 hinner2.2 hh7
    simpa only [BitVec.add_comm] using hcomm
  simp only [impliedWord]
  exact sub_flip_preserve_right (k := 6) (by omega) rfl ht1.1 ht1.2

theorem impliedWord_msb_d0_flip6 (k : Word) (h : History) (nxt : Word) :
    (impliedWord k { h with x0 := h.x0 ^^^ msb } nxt).setWidth 6 =
      (impliedWord k h nxt).setWidth 6 ∧
    (impliedWord k { h with x0 := h.x0 ^^^ msb } nxt).getLsbD 6 =
      !(impliedWord k h nxt).getLsbD 6 := by
  have hx0 : (h.x0 ^^^ msb).setWidth 7 = h.x0.setWidth 7 := setWidth_xor_msb h.x0 7 (by omega)
  have hS0 : (bigSigma0 (h.x0 ^^^ msb)).setWidth 7 = (bigSigma0 h.x0).setWidth 7 :=
    setWidth_le_of_setWidth (by omega) (bigSigma0_xor_msb_setWidth9 h.x0)
  have he_eq :
      h.x4 + ((h.x0 ^^^ msb) - temp2 h.x1 h.x2 h.x3) =
        (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)) ^^^ msb := by
    rw [← add_msb_eq_xor, ← add_msb_eq_xor]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  have he7 : (h.x4 + ((h.x0 ^^^ msb) - temp2 h.x1 h.x2 h.x3)).setWidth 7 =
      (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)).setWidth 7 := by
    rw [he_eq]; exact setWidth_xor_msb _ 7 (by omega)
  have hS1 := bigSigma1_xor_msb_flip6 (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3))
  rw [← he_eq] at hS1
  have hch7 :
      (choose (h.x4 + ((h.x0 ^^^ msb) - temp2 h.x1 h.x2 h.x3))
        (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
        (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5))).setWidth 7 =
      (choose (h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3))
        (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
        (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5))).setWidth 7 :=
    setWidth_choose_congr (by omega) he7 rfl rfl
  have hinner := add_flip_preserve (k := 6) (by omega) hS1.1 hS1.2 hch7
  have hinner2 := add_flip_preserve (k := 6) (by omega) hinner.1 hinner.2 (rfl : k.setWidth 7 = k.setWidth 7)
  have ht1 :
      (temp1Base k (stateOf { h with x0 := h.x0 ^^^ msb })).setWidth 6 =
        (temp1Base k (stateOf h)).setWidth 6 ∧
      (temp1Base k (stateOf { h with x0 := h.x0 ^^^ msb })).getLsbD 6 =
        !(temp1Base k (stateOf h)).getLsbD 6 := by
    simp only [temp1Base, stateOf]
    have hcomm := add_flip_preserve (k := 6) (by omega) hinner2.1 hinner2.2
      (rfl : (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)).setWidth 7 = _)
    simpa only [BitVec.add_comm] using hcomm
  have ht2 : (nxt - temp2 (h.x0 ^^^ msb) h.x1 h.x2).setWidth 7 =
      (nxt - temp2 h.x0 h.x1 h.x2).setWidth 7 := by
    apply setWidth_sub_congr (by omega) rfl
    exact setWidth_add_congr (by omega) hS0 (setWidth_majority_congr hx0 rfl rfl)
  simp only [impliedWord]
  exact sub_flip_preserve_right (k := 6) (by omega) ht2 ht1.1 ht1.2

/-! ## Section 3: Complete Single-Variable Cross-Term Audit across `fullRes` (`Question A`) -/

/-! ### Boolean and Complement Algebraic Primitives -/

private theorem choose_zero (y z : Word) : choose 0#32 y z = z := by
  simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]

private theorem choose_allOnes (y z : Word) : choose 0xffffffff#32 y z = y := by
  change choose (BitVec.allOnes 32) y z = y
  simp only [choose, BitVec.allOnes_and, BitVec.not_allOnes, BitVec.zero_and, BitVec.xor_zero]

private theorem choose_same (e f : Word) : choose e f f = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> rfl

private theorem majority_repeat_left (x y : Word) : majority x x y = x := by
  simp only [majority, BitVec.and_self, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem majority_repeat_right (x y : Word) : majority x y y = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_repeat_outer (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_outer_right (c y : Word) : majority c y (~~~c) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_comp_left_right (c y : Word) : majority c (~~~c) y = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_zero_allOnes (x : Word) : majority x 0#32 0xffffffff#32 = x := by
  have hnot : (~~~(0#32 : Word)) = 0xffffffff#32 := by decide
  rw [← hnot]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

private theorem add_not_self (x : Word) : x + ~~~x = 0xffffffff#32 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  have hnot : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := by simp only [BitVec.toNat_not]
  have hpow : (0xffffffff#32 : Word).toNat = 2 ^ 32 - 1 := by decide
  simp only [BitVec.toNat_add, hnot, hpow]
  omega

private theorem not_eq_xor_allOnes (x : Word) : ~~~x = x ^^^ 0xffffffff#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and,
    show (0xffffffff#32 : Word).getLsbD i = true by
      have : (0xffffffff#32 : Word) = BitVec.allOnes 32 := by decide
      rw [this, BitVec.getLsbD_allOnes]; simp [hi],
    Bool.xor_true]

private theorem not_add_eq (x c : Word) : ~~~(x + c) = ~~~x - c := by
  have h1 : (x + c) + ~~~(x + c) = 0xffffffff#32 := add_not_self (x + c)
  have h2 : (x + c) + (~~~x - c) = 0xffffffff#32 := by
    calc
      (x + c) + (~~~x - c) = (x + ~~~x) + (c - c) := by
        simp only [BitVec.sub_eq_add_neg]; ac_rfl
      _ = 0xffffffff#32 + 0#32 := by rw [add_not_self, BitVec.sub_self]
      _ = 0xffffffff#32 := BitVec.add_zero _
  have h := congrArg (fun v => v - (x + c)) (h1.trans h2.symm)
  simpa only [BitVec.add_comm (x + c), BitVec.add_sub_cancel] using h

private theorem bigSigma0_not (x : Word) : bigSigma0 (~~~x) = ~~~bigSigma0 x := by
  rw [not_eq_xor_allOnes x, bigSigma0_xor, show bigSigma0 0xffffffff#32 = 0xffffffff#32 by decide,
    ← not_eq_xor_allOnes]

private theorem bigSigma1_not (x : Word) : bigSigma1 (~~~x) = ~~~bigSigma1 x := by
  rw [not_eq_xor_allOnes x, bigSigma1_xor, show bigSigma1 0xffffffff#32 = 0xffffffff#32 by decide,
    ← not_eq_xor_allOnes]

private theorem bigSigma0_zero : bigSigma0 0#32 = 0#32 := by decide
private theorem bigSigma1_zero : bigSigma1 0#32 = 0#32 := by decide

/-! ### Part 3A: All 5 Exact Single-Variable Kill Witnesses (`u ∈ {2, 10, 11, 13, 18}`) -/

/-- Single-word `d = 6` kill: `e = 0xffffffff` and `x4 = x5` eliminates `x6`. -/
theorem impliedWord_kill_d6 (k : Word) (h : History) (nxt x : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32) (h45 : h.x4 = h.x5) :
    impliedWord k { h with x6 := x } nxt = impliedWord k { h with x6 := 0#32 } nxt := by
  have heval (z : Word) :
      impliedWord k { h with x6 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (h.x3 - (bigSigma0 h.x4 + h.x4)) +
            (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, choose_allOnes]
    simp only [temp2, ← h45, majority_repeat_left]
  rw [heval x, heval 0#32]

/-- Single-word `d = 5` kill (mode 1): `e = 0` and `x3 = x4 = x6` eliminates `x5`. -/
theorem impliedWord_kill_d5_zero (k : Word) (h : History) (nxt x : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32) (h34 : h.x3 = h.x4) (h46 : h.x4 = h.x6) :
    impliedWord k { h with x5 := x } nxt = impliedWord k { h with x5 := 0#32 } nxt := by
  have heval (z : Word) :
      impliedWord k { h with x5 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (h.x3 - (bigSigma0 h.x4 + h.x4)) +
            (bigSigma1 0#32 + (h.x6 + (h.x2 - (bigSigma0 h.x3 + h.x3))) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, choose_zero]
    simp only [temp2, ← h34, ← h46, majority_repeat_left, majority_repeat_outer]
  rw [heval x, heval 0#32]

/-- Single-word `d = 5` kill (mode 2, complementary): `e = 0xffffffff`, `x6 = ~~~x4`
cancels `+x5` (from `-h`) against `-x5` (from `-f`). -/
theorem impliedWord_kill_d5_comp (k : Word) (h : History) (nxt x : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32)
    (h46 : h.x6 = ~~~h.x4) :
    impliedWord k { h with x5 := x } nxt = impliedWord k { h with x5 := 0#32 } nxt := by
  have heval (z : Word) :
      impliedWord k { h with x5 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (h.x3 - bigSigma0 h.x4) +
            (bigSigma1 0xffffffff#32 + (h.x1 - temp2 h.x2 h.x3 h.x4) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he, choose_allOnes]
    have hm : majority h.x4 z h.x6 = z := by rw [h46]; exact majority_comp_outer_right h.x4 z
    have ht : temp2 h.x4 z h.x6 = bigSigma0 h.x4 + z := by simp only [temp2, hm]
    rw [ht]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      nxt + -temp2 h.x0 h.x1 h.x2 +
          (-h.x7 + (-h.x3 + (bigSigma0 h.x4 + z)) +
            (-bigSigma1 0xffffffff#32 + (-z + (-h.x1 + temp2 h.x2 h.x3 h.x4)) + -k))
          = (z + -z) + (nxt + -temp2 h.x0 h.x1 h.x2 +
              (-h.x7 + (-h.x3 + bigSigma0 h.x4) +
                (-bigSigma1 0xffffffff#32 + (-h.x1 + temp2 h.x2 h.x3 h.x4) + -k))) := by ac_rfl
      _ = nxt + -temp2 h.x0 h.x1 h.x2 +
            (-h.x7 + (-h.x3 + bigSigma0 h.x4) +
              (-bigSigma1 0xffffffff#32 + (-h.x1 + temp2 h.x2 h.x3 h.x4) + -k)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval x, heval 0#32]

/-- Single-word `d = 3` kill: `e = 0xffffffff`, `x1 = x2`, `x4 = ~~~x2` eliminates `x3`. -/
theorem impliedWord_kill_d3 (k : Word) (h : History) (nxt x : Word)
    (h12 : h.x1 = h.x2) (h42 : h.x4 = ~~~h.x2)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x } nxt = impliedWord k { h with x3 := 0#32 } nxt := by
  have he_z (z : Word) : h.x4 + (h.x0 - temp2 h.x1 h.x2 z) = 0xffffffff#32 := by
    simp only [temp2, ← h12, majority_repeat_left]; exact he
  have heval (z : Word) :
      impliedWord k { h with x3 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + -temp2 h.x4 h.x5 h.x6 +
            (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - bigSigma0 h.x2)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]
    rw [he_z, choose_allOnes]
    have hm : majority h.x2 z h.x4 = z := by rw [h42]; exact majority_comp_outer_right h.x2 z
    have ht : temp2 h.x2 z h.x4 = bigSigma0 h.x2 + z := by simp only [temp2, hm]
    rw [ht]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      nxt + -temp2 h.x0 h.x1 h.x2 +
          (-h.x7 + (-z + temp2 h.x4 h.x5 h.x6) +
            (-bigSigma1 0xffffffff#32 + (-h.x5 + (-h.x1 + (bigSigma0 h.x2 + z))) + -k))
          = (z + -z) + (nxt + -temp2 h.x0 h.x1 h.x2 +
              (-h.x7 + temp2 h.x4 h.x5 h.x6 +
                (-bigSigma1 0xffffffff#32 + (-h.x5 + (-h.x1 + bigSigma0 h.x2)) + -k))) := by ac_rfl
      _ = nxt + -temp2 h.x0 h.x1 h.x2 +
            (-h.x7 + temp2 h.x4 h.x5 h.x6 +
              (-bigSigma1 0xffffffff#32 + (-h.x5 + (-h.x1 + bigSigma0 h.x2)) + -k)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
  rw [heval x, heval 0#32]

/-- **Killable #1 (`u = 2`, `a(i-14)`)**: simultaneously killable in `W[i-15]` (`d=6`) and
`W[i-16]` (`d=5`) for every `i ≥ 16` and arbitrary `coeff`. -/
theorem single_var_kill_u2 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ∃ a : Nat → Word, ∀ x : Word,
      fullRes coeff (upd a (i - 14) x) i = fullRes coeff (upd a (i - 14) 0#32) i := by
  let a : Nat → Word := fun n =>
    if n = i - 8 then 0xffffffff#32 else 0#32
  refine ⟨a, fun x => ?_⟩
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h14 : i - 14 = i - 16 + 2 := by omega
  rw [h14, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  have ha'_eq (k : Nat) : a' k = if k = 8 then 0xffffffff#32 else 0#32 := by
    simp only [a', a]
    by_cases hk : k = 8
    · subst hk; rw [ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 2 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 2 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 2 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 2 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 2 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 2 (by omega)]
  have hw1 : w coeff' (upd a' 2 x) 1 = w coeff' (upd a' 2 0#32) 1 := by
    have hhist (z : Word) : histAt (upd a' 2 z) 1 = { histAt a' 1 with x6 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 2 z 9 = a' 9 := by simp [upd]
    simp only [w, hhist, hnxt]
    apply impliedWord_kill_d6 (coeff' 1) (histAt a' 1) (a' 9) x
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
  have hw0 : w coeff' (upd a' 2 x) 0 = w coeff' (upd a' 2 0#32) 0 := by
    have hhist (z : Word) : histAt (upd a' 2 z) 0 = { histAt a' 0 with x5 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 2 z 8 = a' 8 := by simp [upd]
    simp only [w, hhist, hnxt]
    apply impliedWord_kill_d5_zero (coeff' 0) (histAt a' 0) (a' 8) x
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
  rw [hw1, hw0]

/-- **Killable #2 (`u = 10`, `a(i-6)`)**: killable in `W[i-7]` (`d=6`) for every `i ≥ 16`. -/
theorem single_var_kill_u10 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ∃ a : Nat → Word, ∀ x : Word,
      fullRes coeff (upd a (i - 6) x) i = fullRes coeff (upd a (i - 6) 0#32) i := by
  let a : Nat → Word := fun n => if n = i then 0xffffffff#32 else 0#32
  refine ⟨a, fun x => ?_⟩
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h10 : i - 6 = i - 16 + 10 := by omega
  rw [h10, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  have ha'_eq (k : Nat) : a' k = if k = 16 then 0xffffffff#32 else 0#32 := by
    simp only [a', a]
    by_cases hk : k = 16
    · subst hk; rw [ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 10 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 10 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 10 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 10 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 10 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 10 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 10 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 10 (by omega)]
  have hw9 : w coeff' (upd a' 10 x) 9 = w coeff' (upd a' 10 0#32) 9 := by
    have hhist (z : Word) : histAt (upd a' 10 z) 9 = { histAt a' 9 with x6 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 10 z 17 = a' 17 := by simp [upd]
    simp only [w, hhist, hnxt]
    apply impliedWord_kill_d6 (coeff' 9) (histAt a' 9) (a' 17) x
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
  rw [hw9]

/-- **Killable #3 (`u = 11`, `a(i-5)`)**: killable in `W[i-7]` (`d=5`) for every `i ≥ 16`. -/
theorem single_var_kill_u11 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ∃ a : Nat → Word, ∀ x : Word,
      fullRes coeff (upd a (i - 5) x) i = fullRes coeff (upd a (i - 5) 0#32) i := by
  let a : Nat → Word := fun _ => 0#32
  refine ⟨a, fun x => ?_⟩
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h11 : i - 5 = i - 16 + 11 := by omega
  rw [h11, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 11 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 11 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 11 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 11 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 11 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 11 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 11 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 11 (by omega)]
  have hw9 : w coeff' (upd a' 11 x) 9 = w coeff' (upd a' 11 0#32) 9 := by
    have hhist (z : Word) : histAt (upd a' 11 z) 9 = { histAt a' 9 with x5 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 11 z 17 = a' 17 := by simp [upd]
    simp only [w, hhist, hnxt]
    apply impliedWord_kill_d5_zero (coeff' 9) (histAt a' 9) (a' 17) x
    · simp only [histAt, a', a]; decide
    · rfl
    · rfl
  rw [hw9]

/-- **Killable #4 (`u = 13`, `a(i-3)`)**: killable in `W[i-7]` (`d=3`) for every `i ≥ 16`. -/
theorem single_var_kill_u13 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ∃ a : Nat → Word, ∀ x : Word,
      fullRes coeff (upd a (i - 3) x) i = fullRes coeff (upd a (i - 3) 0#32) i := by
  let a : Nat → Word := fun n => if n = i - 4 then 0xffffffff#32 else 0#32
  refine ⟨a, fun x => ?_⟩
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h13 : i - 3 = i - 16 + 13 := by omega
  rw [h13, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  have ha'_eq (k : Nat) : a' k = if k = 12 then 0xffffffff#32 else 0#32 := by
    simp only [a', a]
    by_cases hk : k = 12
    · subst hk; rw [ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 13 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 13 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 13 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 13 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 13 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 13 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 13 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 13 (by omega)]
  have hw9 : w coeff' (upd a' 13 x) 9 = w coeff' (upd a' 13 0#32) 9 := by
    have hhist (z : Word) : histAt (upd a' 13 z) 9 = { histAt a' 9 with x3 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 13 z 17 = a' 17 := by simp [upd]
    simp only [w, hhist, hnxt]
    apply impliedWord_kill_d3 (coeff' 9) (histAt a' 9) (a' 17) x
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
  rw [hw9]

/-- **Killable #5 (`u = 18`, `a(i+2)`)**: simultaneously killable in `W[i]` (`d=5`, complementary
mode `e_i = 0xffffffff, a(i+1) = ~~~a(i+3)`) and `W[i-2]` (`d=3`, `e_{i-2} = 0xffffffff,
a(i+4) = a(i+3) = ~~~a(i+1)`) for every `i ≥ 16`. -/
theorem single_var_kill_u18 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ∃ a : Nat → Word, ∀ x : Word,
      fullRes coeff (upd a (i + 2) x) i = fullRes coeff (upd a (i + 2) 0#32) i := by
  let a : Nat → Word := fun n =>
    if n = i + 1 then 0xffffffff#32
    else if n = i + 7 then 0xffffffff#32
    else 0#32
  refine ⟨a, fun x => ?_⟩
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h18 : i + 2 = i - 16 + 18 := by omega
  rw [h18, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  have ha'_eq (k : Nat) : a' k = if k = 17 then 0xffffffff#32 else if k = 23 then 0xffffffff#32 else 0#32 := by
    simp only [a', a]
    by_cases h17 : k = 17
    · subst h17; rw [ite_eq_left (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right h17]
      by_cases h23 : k = 23
      · subst h23; rw [ite_eq_left (by omega), ite_eq_left rfl]
      · rw [ite_eq_right (by omega), ite_eq_right h23]
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 9 18 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 18 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 18 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 18 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 18 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 18 (by omega)]
  have hw16 : w coeff' (upd a' 18 x) 16 = w coeff' (upd a' 18 0#32) 16 := by
    have hhist (z : Word) : histAt (upd a' 18 z) 16 = { histAt a' 16 with x5 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 18 z 24 = a' 24 := by simp [upd]
    simp only [w, hhist, hnxt]
    apply impliedWord_kill_d5_comp (coeff' 16) (histAt a' 16) (a' 24) x
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
  have hw14 : w coeff' (upd a' 18 x) 14 = w coeff' (upd a' 18 0#32) 14 := by
    have hhist (z : Word) : histAt (upd a' 18 z) 14 = { histAt a' 14 with x3 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 18 z 22 = a' 22 := by simp [upd]
    simp only [w, hhist, hnxt]
    apply impliedWord_kill_d3 (coeff' 14) (histAt a' 14) (a' 22) x
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
    · simp only [histAt, ha'_eq]; decide
  rw [hw16, hw14]

/-! ### Part 3B: Exact Single-Variable Cross-Term Obstructions (Zero Cross-Term Holes) -/

/-- **`u = 0` (`a(i-16)`)**: exact linear bijection `+x` in `fullRes` across all backgrounds. -/
theorem single_var_bijective_u0 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i - 16) x) i = fullRes coeff (upd a (i - 16) 0#32) i + x := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have hsh (z : Word) : (fun k => upd a (i - 16) z (i - 16 + k)) = upd (fun k => a (i - 16 + k)) 0 z := by
    simpa only [Nat.add_zero] using upd_shift a (i - 16) 0 z
  rw [hsh x, hsh 0#32]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  change fullRes coeff' (upd a' 0 x) 16 = fullRes coeff' (upd a' 0 0#32) 16 + x
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 0 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 0 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 0 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 0 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 0 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 0 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 0 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 0 (by omega)]
  have hw0 : w coeff' (upd a' 0 x) 0 = w coeff' (upd a' 0 0#32) 0 - x := by
    have hhist (z : Word) : histAt (upd a' 0 z) 0 = { histAt a' 0 with x7 := z } := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 0 z 8 = a' 8 := by simp [upd]
    simp only [w, hhist, hnxt]
    exact impliedWord_oldest (coeff' 0) (histAt a' 0) (a' 8) x
  rw [hw0]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- **`u = 24` (`a(i+8)`)**: exact linear bijection `+x` in `fullRes` across all backgrounds. -/
theorem single_var_bijective_u24 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i + 8) x) i = fullRes coeff (upd a (i + 8) 0#32) i + x := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h24 : i + 8 = i - 16 + 24 := by omega
  rw [h24, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  change fullRes coeff' (upd a' 24 x) 16 = fullRes coeff' (upd a' 24 0#32) 16 + x
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 14 24 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 24 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 24 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 24 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 24 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 24 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 24 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 24 (by omega)]
  have hw16 : w coeff' (upd a' 24 x) 16 = w coeff' (upd a' 24 0#32) 16 + x := by
    have hhist (z : Word) : histAt (upd a' 24 z) 16 = histAt a' 16 := by
      simp [histAt, upd]
    have hnxt (z : Word) : upd a' 24 z 24 = z := by simp [upd]
    simp only [w, hhist, hnxt, impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add]
    ac_rfl
  rw [hw16]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

/-- **`u = 1` (`a(i-15)`, `s0(W[i-15]) ∩ W[i-16]`)**: unconditionally non-constant across all
backgrounds; bit 13 always flips under `a(i-15) ↦ a(i-15) ^^^ msb`. -/
theorem single_var_no_msb_collision_u1 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i - 15) (x ^^^ msb)) i ≠ fullRes coeff (upd a (i - 15) x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h1 : i - 15 = i - 16 + 1 := by omega
  rw [h1, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 1 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 1 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 1 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 1 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 1 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 1 (by omega)]
  have hw1 : w coeff' (upd a' 1 (x ^^^ msb)) 1 = w coeff' (upd a' 1 x) 1 ^^^ msb := by
    have h1' : histAt (upd a' 1 (x ^^^ msb)) 1 = { histAt (upd a' 1 x) 1 with x7 := (histAt (upd a' 1 x) 1).x7 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 1 (x ^^^ msb) 9 = upd a' 1 x 9 := by simp [upd]
    simp only [w, h1', hnxt]
    exact impliedWord_msb_d7 (coeff' 1) (histAt (upd a' 1 x) 1) (upd a' 1 x 9)
  have hs0 :
      (smallSigma0 (w coeff' (upd a' 1 (x ^^^ msb)) 1)).setWidth 13 =
        (smallSigma0 (w coeff' (upd a' 1 x) 1)).setWidth 13 ∧
      (smallSigma0 (w coeff' (upd a' 1 (x ^^^ msb)) 1)).getLsbD 13 =
        !(smallSigma0 (w coeff' (upd a' 1 x) 1)).getLsbD 13 := by
    rw [hw1]; exact smallSigma0_xor_msb_flip13 _
  have hw0 : (w coeff' (upd a' 1 (x ^^^ msb)) 0).setWidth 14 = (w coeff' (upd a' 1 x) 0).setWidth 14 := by
    have h0' : histAt (upd a' 1 (x ^^^ msb)) 0 = { histAt (upd a' 1 x) 0 with x6 := (histAt (upd a' 1 x) 0).x6 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 1 (x ^^^ msb) 8 = upd a' 1 x 8 := by simp [upd]
    simp only [w, h0', hnxt]
    exact setWidth_le_of_setWidth (by omega)
      (impliedWord_msb_d6 (coeff' 0) (histAt (upd a' 1 x) 0) (upd a' 1 x 8))
  have hsum1 := add_flip_preserve (k := 13) (by omega) hs0.1 hs0.2
    (rfl : (smallSigma1 (w coeff' a' 14) + w coeff' a' 9).setWidth 14 = _)
  have hsum1' :
      (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 1 (x ^^^ msb)) 1)).setWidth 13 =
        (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 1 x) 1)).setWidth 13 ∧
      (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 1 (x ^^^ msb)) 1)).getLsbD 13 =
        !(smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 1 x) 1)).getLsbD 13 := by
    simpa only [BitVec.add_comm] using hsum1
  have hsum2 := add_flip_preserve (k := 13) (by omega) hsum1'.1 hsum1'.2 hw0
  have hfin := sub_flip_preserve_right (k := 13) (by omega)
    (rfl : (w coeff' a' 16).setWidth 14 = _) hsum2.1 hsum2.2
  exact ne_of_flip_at hfin.2

/-- **`u = 3` (`a(i-13)`, `s0(W[i-15]) ∩ W[i-16]`)**: unconditionally non-constant across all
backgrounds; bit 6 always flips under `a(i-13) ↦ a(i-13) ^^^ msb`. -/
theorem single_var_no_msb_collision_u3 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i - 13) (x ^^^ msb)) i ≠ fullRes coeff (upd a (i - 13) x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h3 : i - 13 = i - 16 + 3 := by omega
  rw [h3, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 3 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 3 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 3 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 3 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 3 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 3 (by omega)]
  have hw1_31 : (w coeff' (upd a' 3 (x ^^^ msb)) 1).setWidth 31 = (w coeff' (upd a' 3 x) 1).setWidth 31 := by
    have h1' : histAt (upd a' 3 (x ^^^ msb)) 1 = { histAt (upd a' 3 x) 1 with x5 := (histAt (upd a' 3 x) 1).x5 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 3 (x ^^^ msb) 9 = upd a' 3 x 9 := by simp [upd]
    simp only [w, h1', hnxt]
    exact impliedWord_msb_d5 (coeff' 1) (histAt (upd a' 3 x) 1) (upd a' 3 x 9)
  have hs0_7 : (smallSigma0 (w coeff' (upd a' 3 (x ^^^ msb)) 1)).setWidth 7 =
      (smallSigma0 (w coeff' (upd a' 3 x) 1)).setWidth 7 :=
    setWidth_le_of_setWidth (by omega) (smallSigma0_of_setWidth31 hw1_31)
  have hw0 :
      (w coeff' (upd a' 3 (x ^^^ msb)) 0).setWidth 6 = (w coeff' (upd a' 3 x) 0).setWidth 6 ∧
      (w coeff' (upd a' 3 (x ^^^ msb)) 0).getLsbD 6 = !(w coeff' (upd a' 3 x) 0).getLsbD 6 := by
    have h0' : histAt (upd a' 3 (x ^^^ msb)) 0 = { histAt (upd a' 3 x) 0 with x4 := (histAt (upd a' 3 x) 0).x4 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 3 (x ^^^ msb) 8 = upd a' 3 x 8 := by simp [upd]
    simp only [w, h0', hnxt]
    exact impliedWord_msb_d4_flip6 (coeff' 0) (histAt (upd a' 3 x) 0) (upd a' 3 x 8)
  have hpre7 :
      (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 3 (x ^^^ msb)) 1)).setWidth 7 =
      (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 3 x) 1)).setWidth 7 :=
    setWidth_add_congr (by omega) rfl hs0_7
  have hsum := add_flip_preserve (k := 6) (by omega) hw0.1 hw0.2 hpre7
  have hsum' :
      (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 3 (x ^^^ msb)) 1) +
        w coeff' (upd a' 3 (x ^^^ msb)) 0).setWidth 6 =
      (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 3 x) 1) +
        w coeff' (upd a' 3 x) 0).setWidth 6 ∧
      (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 3 (x ^^^ msb)) 1) +
        w coeff' (upd a' 3 (x ^^^ msb)) 0).getLsbD 6 =
      !(smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' (upd a' 3 x) 1) +
        w coeff' (upd a' 3 x) 0).getLsbD 6 := by
    simpa only [BitVec.add_comm] using hsum
  have hfin := sub_flip_preserve_right (k := 6) (by omega)
    (rfl : (w coeff' a' 16).setWidth 7 = _) hsum'.1 hsum'.2
  exact ne_of_flip_at hfin.2

/-- **`u = 8` (`a(i-8)`, `s0(W[i-15]) ∩ W[i-16]`)**: unconditionally non-constant across all
backgrounds. Under `a(i-8) ↦ a(i-8) ^^^ msb`, `W[i-16]` flips `msb` while `W[i-15]` flips bit 6
with low 6 bits unchanged; canceling would require `W'[i-15] ^^^ W[i-15] = s0⁻¹(msb) = 0x94857ee6`,
whose bit 1 is `1` (contradiction). -/
theorem single_var_no_msb_collision_u8 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i - 8) (x ^^^ msb)) i ≠ fullRes coeff (upd a (i - 8) x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h8 : i - 8 = i - 16 + 8 := by omega
  rw [h8, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 8 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 8 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 8 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 8 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 8 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 8 (by omega)]
  have hw0 : w coeff' (upd a' 8 (x ^^^ msb)) 0 = w coeff' (upd a' 8 x) 0 ^^^ msb := by
    have h0' : histAt (upd a' 8 (x ^^^ msb)) 0 = histAt (upd a' 8 x) 0 := by simp [histAt, upd]
    have hnxt1 : upd a' 8 (x ^^^ msb) 8 = x ^^^ msb := by simp [upd]
    have hnxt2 : upd a' 8 x 8 = x := by simp [upd]
    simp only [w, h0', hnxt1, hnxt2]
    exact impliedWord_msb_d_neg1 (coeff' 0) (histAt (upd a' 8 x) 0) x
  have hw1 :
      (w coeff' (upd a' 8 (x ^^^ msb)) 1).setWidth 6 = (w coeff' (upd a' 8 x) 1).setWidth 6 ∧
      (w coeff' (upd a' 8 (x ^^^ msb)) 1).getLsbD 6 = !(w coeff' (upd a' 8 x) 1).getLsbD 6 := by
    have h1' : histAt (upd a' 8 (x ^^^ msb)) 1 = { histAt (upd a' 8 x) 1 with x0 := (histAt (upd a' 8 x) 1).x0 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 8 (x ^^^ msb) 9 = upd a' 8 x 9 := by simp [upd]
    simp only [w, h1', hnxt]
    exact impliedWord_msb_d0_flip6 (coeff' 1) (histAt (upd a' 8 x) 1) (upd a' 8 x 9)
  intro heq
  let w1' := w coeff' (upd a' 8 (x ^^^ msb)) 1
  let w1 := w coeff' (upd a' 8 x) 1
  let w0 := w coeff' (upd a' 8 x) 0
  change w coeff' a' 16 - (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 w1' +
      w coeff' (upd a' 8 (x ^^^ msb)) 0) =
    w coeff' a' 16 - (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 w1 + w0) at heq
  rw [hw0] at heq
  have hs0_eq : smallSigma0 w1' = smallSigma0 w1 ^^^ msb := by
    have h1 : smallSigma0 w1' + (w0 ^^^ msb) = smallSigma0 w1 + w0 := by
      have hsub := congrArg (fun v => w coeff' a' 16 - v - (smallSigma1 (w coeff' a' 14) + w coeff' a' 9)) heq
      have halg (A B C D : Word) : A - (A - (B + C + D)) - B = C + D := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc
          A + (-A + (B + C + D)) + -B = (A + -A) + (B + -B) + (C + D) := by ac_rfl
          _ = C + D := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      simpa only [halg] using hsub
    rw [← add_msb_eq_xor w0] at h1
    rw [← add_msb_eq_xor (smallSigma0 w1)]
    have h2 := congrArg (fun v => v - w0 - msb) h1
    have hL : smallSigma0 w1' + (w0 + msb) - w0 - msb = smallSigma0 w1' := by
      simp only [BitVec.sub_eq_add_neg]
      calc
        smallSigma0 w1' + (w0 + msb) + -w0 + -msb = smallSigma0 w1' + (w0 + -w0) + (msb + -msb) := by ac_rfl
        _ = smallSigma0 w1' := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
    have hR : smallSigma0 w1 + w0 - w0 - msb = smallSigma0 w1 + msb := by
      rw [BitVec.add_sub_cancel, BitVec.sub_eq_add_neg, neg_msb]
    rw [hL, hR] at h2
    exact h2
  have hxor_s0 : smallSigma0 (w1' ^^^ w1) = msb := by
    rw [smallSigma0_xor, hs0_eq]
    calc
      smallSigma0 w1 ^^^ msb ^^^ smallSigma0 w1 = (smallSigma0 w1 ^^^ smallSigma0 w1) ^^^ msb := by ac_rfl
      _ = msb := by rw [BitVec.xor_self, BitVec.zero_xor]
  have hdiff : w1' ^^^ w1 = 0x94857ee6#32 := by
    have := congrArg smallSigma0Inv hxor_s0
    rw [inv_smallSigma0, smallSigma0Inv_msb] at this
    exact this
  have hbit1_zero : (w1' ^^^ w1).getLsbD 1 = false := by
    have h1 := getLsbD_eq_of_setWidth (by omega : 1 < 6) hw1.1
    rw [BitVec.getLsbD_xor, h1, Bool.xor_self]
  have hbit1_one : (0x94857ee6#32 : Word).getLsbD 1 = true := by decide
  rw [hdiff, hbit1_one] at hbit1_zero
  exact Bool.noConfusion hbit1_zero

/-- **`u = 9` (`a(i-7)`, `q0` pair `W[i-7] ∩ s0(W[i-15])`)**: unconditionally non-constant across
all backgrounds; bit 13 always flips under `a(i-7) ↦ a(i-7) ^^^ msb`. -/
theorem single_var_no_msb_collision_u9 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i - 7) (x ^^^ msb)) i ≠ fullRes coeff (upd a (i - 7) x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h9 : i - 7 = i - 16 + 9 := by omega
  rw [h9, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 9 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 9 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 9 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 9 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 9 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 9 (by omega)]
  have hw9 : w coeff' (upd a' 9 (x ^^^ msb)) 9 = w coeff' (upd a' 9 x) 9 ^^^ msb := by
    have h9' : histAt (upd a' 9 (x ^^^ msb)) 9 = { histAt (upd a' 9 x) 9 with x7 := (histAt (upd a' 9 x) 9).x7 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 9 (x ^^^ msb) 17 = upd a' 9 x 17 := by simp [upd]
    simp only [w, h9', hnxt]
    exact impliedWord_msb_d7 (coeff' 9) (histAt (upd a' 9 x) 9) (upd a' 9 x 17)
  have hw1 : w coeff' (upd a' 9 (x ^^^ msb)) 1 = w coeff' (upd a' 9 x) 1 ^^^ msb := by
    have h1' : histAt (upd a' 9 (x ^^^ msb)) 1 = histAt (upd a' 9 x) 1 := by simp [histAt, upd]
    have hnxt1 : upd a' 9 (x ^^^ msb) 9 = x ^^^ msb := by simp [upd]
    have hnxt2 : upd a' 9 x 9 = x := by simp [upd]
    simp only [w, h1', hnxt1, hnxt2]
    exact impliedWord_msb_d_neg1 (coeff' 1) (histAt (upd a' 9 x) 1) x
  have hw9_14 : (w coeff' (upd a' 9 (x ^^^ msb)) 9).setWidth 14 = (w coeff' (upd a' 9 x) 9).setWidth 14 := by
    rw [hw9]; exact setWidth_xor_msb _ 14 (by omega)
  have hs0 :
      (smallSigma0 (w coeff' (upd a' 9 (x ^^^ msb)) 1)).setWidth 13 =
        (smallSigma0 (w coeff' (upd a' 9 x) 1)).setWidth 13 ∧
      (smallSigma0 (w coeff' (upd a' 9 (x ^^^ msb)) 1)).getLsbD 13 =
        !(smallSigma0 (w coeff' (upd a' 9 x) 1)).getLsbD 13 := by
    rw [hw1]; exact smallSigma0_xor_msb_flip13 _
  have hpre14 :
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 9 (x ^^^ msb)) 9).setWidth 14 =
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 9 x) 9).setWidth 14 :=
    setWidth_add_congr (by omega) rfl hw9_14
  have hsum1 := add_flip_preserve (k := 13) (by omega) hs0.1 hs0.2 hpre14
  have hsum1' :
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 9 (x ^^^ msb)) 9 +
        smallSigma0 (w coeff' (upd a' 9 (x ^^^ msb)) 1)).setWidth 13 =
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 9 x) 9 +
        smallSigma0 (w coeff' (upd a' 9 x) 1)).setWidth 13 ∧
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 9 (x ^^^ msb)) 9 +
        smallSigma0 (w coeff' (upd a' 9 (x ^^^ msb)) 1)).getLsbD 13 =
      !(smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 9 x) 9 +
        smallSigma0 (w coeff' (upd a' 9 x) 1)).getLsbD 13 := by
    simpa only [BitVec.add_comm] using hsum1
  have hsum2 := add_flip_preserve (k := 13) (by omega) hsum1'.1 hsum1'.2
    (rfl : (w coeff' a' 0).setWidth 14 = _)
  have hfin := sub_flip_preserve_right (k := 13) (by omega)
    (rfl : (w coeff' a' 16).setWidth 14 = _) hsum2.1 hsum2.2
  exact ne_of_flip_at hfin.2

/-- **`u = 12` (`a(i-4)`, isolated `d=4` in `W[i-7]`)**: unconditionally non-constant across all
backgrounds; bit 6 always flips under `a(i-4) ↦ a(i-4) ^^^ msb`. -/
theorem single_var_no_msb_collision_u12 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i - 4) (x ^^^ msb)) i ≠ fullRes coeff (upd a (i - 4) x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h12 : i - 4 = i - 16 + 12 := by omega
  rw [h12, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 16 12 (by omega),
      upd_eq_of_not_in_window coeff' a' 16 12 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 12 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 12 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 12 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 12 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 12 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 12 (by omega)]
  have hw9 :
      (w coeff' (upd a' 12 (x ^^^ msb)) 9).setWidth 6 = (w coeff' (upd a' 12 x) 9).setWidth 6 ∧
      (w coeff' (upd a' 12 (x ^^^ msb)) 9).getLsbD 6 = !(w coeff' (upd a' 12 x) 9).getLsbD 6 := by
    have h9' : histAt (upd a' 12 (x ^^^ msb)) 9 = { histAt (upd a' 12 x) 9 with x4 := (histAt (upd a' 12 x) 9).x4 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 12 (x ^^^ msb) 17 = upd a' 12 x 17 := by simp [upd]
    simp only [w, h9', hnxt]
    exact impliedWord_msb_d4_flip6 (coeff' 9) (histAt (upd a' 12 x) 9) (upd a' 12 x 17)
  have h1 := add_flip_preserve (k := 6) (by omega) hw9.1 hw9.2
    (rfl : (smallSigma1 (w coeff' a' 14)).setWidth 7 = _)
  have h1' :
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 12 (x ^^^ msb)) 9).setWidth 6 =
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 12 x) 9).setWidth 6 ∧
      (smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 12 (x ^^^ msb)) 9).getLsbD 6 =
      !(smallSigma1 (w coeff' a' 14) + w coeff' (upd a' 12 x) 9).getLsbD 6 := by
    simpa only [BitVec.add_comm] using h1
  have h2 := add_flip_preserve (k := 6) (by omega) h1'.1 h1'.2
    (rfl : (smallSigma0 (w coeff' a' 1)).setWidth 7 = _)
  have h3 := add_flip_preserve (k := 6) (by omega) h2.1 h2.2
    (rfl : (w coeff' a' 0).setWidth 7 = _)
  have hfin := sub_flip_preserve_right (k := 6) (by omega)
    (rfl : (w coeff' a' 16).setWidth 7 = _) h3.1 h3.2
  exact ne_of_flip_at hfin.2

/-- **`u = 16` (`a(i)`, triple overlap `W[i] ∩ s1(W[i-2]) ∩ W[i-7]`)**: unconditionally
non-constant across all backgrounds; bit 6 always flips under `a(i) ↦ a(i) ^^^ msb`. -/
theorem single_var_no_msb_collision_u16 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a i (x ^^^ msb)) i ≠ fullRes coeff (upd a i x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have hsh (z : Word) : (fun k => upd a i z (i - 16 + k)) = upd (fun k => a (i - 16 + k)) 16 z := by
    simpa only [show i - 16 + 16 = i by omega] using upd_shift a (i - 16) 16 z
  rw [hsh (x ^^^ msb), hsh x]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 1 16 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 16 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 16 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 16 (by omega)]
  have hw16 : (w coeff' (upd a' 16 (x ^^^ msb)) 16).setWidth 7 = (w coeff' (upd a' 16 x) 16).setWidth 7 := by
    have h16' : histAt (upd a' 16 (x ^^^ msb)) 16 = { histAt (upd a' 16 x) 16 with x7 := (histAt (upd a' 16 x) 16).x7 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 16 (x ^^^ msb) 24 = upd a' 16 x 24 := by simp [upd]
    simp only [w, h16', hnxt]
    rw [impliedWord_msb_d7]
    exact setWidth_xor_msb _ 7 (by omega)
  have hw14_31 : (w coeff' (upd a' 16 (x ^^^ msb)) 14).setWidth 31 = (w coeff' (upd a' 16 x) 14).setWidth 31 := by
    have h14' : histAt (upd a' 16 (x ^^^ msb)) 14 = { histAt (upd a' 16 x) 14 with x5 := (histAt (upd a' 16 x) 14).x5 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 16 (x ^^^ msb) 22 = upd a' 16 x 22 := by simp [upd]
    simp only [w, h14', hnxt]
    exact impliedWord_msb_d5 (coeff' 14) (histAt (upd a' 16 x) 14) (upd a' 16 x 22)
  have hs1_7 : (smallSigma1 (w coeff' (upd a' 16 (x ^^^ msb)) 14)).setWidth 7 =
      (smallSigma1 (w coeff' (upd a' 16 x) 14)).setWidth 7 :=
    setWidth_le_of_setWidth (by omega) (smallSigma1_of_setWidth31 hw14_31)
  have hw9 :
      (w coeff' (upd a' 16 (x ^^^ msb)) 9).setWidth 6 = (w coeff' (upd a' 16 x) 9).setWidth 6 ∧
      (w coeff' (upd a' 16 (x ^^^ msb)) 9).getLsbD 6 = !(w coeff' (upd a' 16 x) 9).getLsbD 6 := by
    have h9' : histAt (upd a' 16 (x ^^^ msb)) 9 = { histAt (upd a' 16 x) 9 with x0 := (histAt (upd a' 16 x) 9).x0 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 16 (x ^^^ msb) 17 = upd a' 16 x 17 := by simp [upd]
    simp only [w, h9', hnxt]
    exact impliedWord_msb_d0_flip6 (coeff' 9) (histAt (upd a' 16 x) 9) (upd a' 16 x 17)
  have h1 := add_flip_preserve (k := 6) (by omega) hw9.1 hw9.2 hs1_7
  have h1' :
      (smallSigma1 (w coeff' (upd a' 16 (x ^^^ msb)) 14) + w coeff' (upd a' 16 (x ^^^ msb)) 9).setWidth 6 =
      (smallSigma1 (w coeff' (upd a' 16 x) 14) + w coeff' (upd a' 16 x) 9).setWidth 6 ∧
      (smallSigma1 (w coeff' (upd a' 16 (x ^^^ msb)) 14) + w coeff' (upd a' 16 (x ^^^ msb)) 9).getLsbD 6 =
      !(smallSigma1 (w coeff' (upd a' 16 x) 14) + w coeff' (upd a' 16 x) 9).getLsbD 6 := by
    simpa only [BitVec.add_comm] using h1
  have h2 := add_flip_preserve (k := 6) (by omega) h1'.1 h1'.2
    (rfl : (smallSigma0 (w coeff' a' 1)).setWidth 7 = _)
  have h3 := add_flip_preserve (k := 6) (by omega) h2.1 h2.2
    (rfl : (w coeff' a' 0).setWidth 7 = _)
  have hfin := sub_flip_preserve_right (k := 6) (by omega) hw16 h3.1 h3.2
  exact ne_of_flip_at hfin.2

/-- **`u = 17` (`a(i+1)`) partial cross-term cancellation**: `W[i] - W[i-7]` CAN cancel `a(i+1)`
identically (with `e_i = 0xffffffff` and `a(i+2) = ~~~a(i+3)`), isolating `s1(W[i-2])`. -/
theorem a_ip1_w_i_minus_w_im7_cancel (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i)
    (he : a (i + 3) + (a (i + 7) - temp2 (a (i + 6)) (a (i + 5)) (a (i + 4))) = 0xffffffff#32)
    (hcomp : a (i + 2) = ~~~a (i + 3)) (x : Word) :
    w coeff (upd a (i + 1) x) i - w coeff (upd a (i + 1) x) (i - 7) =
      w coeff (upd a (i + 1) 0#32) i - w coeff (upd a (i + 1) 0#32) (i - 7) := by
  have hwi (z : Word) : w coeff (upd a (i + 1) z) i = w coeff (upd a (i + 1) 0#32) i + z := by
    have hhist (v : Word) : histAt (upd a (i + 1) v) i = { histAt a i with x6 := v } := by
      simp only [histAt, upd]
      have h7 : i + 7 ≠ i + 1 := by omega
      have h6 : i + 6 ≠ i + 1 := by omega
      have h5 : i + 5 ≠ i + 1 := by omega
      have h4 : i + 4 ≠ i + 1 := by omega
      have h3 : i + 3 ≠ i + 1 := by omega
      have h2 : i + 2 ≠ i + 1 := by omega
      have h0 : i ≠ i + 1 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h0, ite_false, ite_true]
    have hnxt (v : Word) : upd a (i + 1) v (i + 8) = a (i + 8) := by simp [upd]
    simp only [w]
    rw [hhist z, hhist 0#32, hnxt z, hnxt 0#32]
    simp only [impliedWord, temp1Base, stateOf, histAt, he, choose_allOnes]
    have hm (v : Word) : majority (a (i + 3)) (a (i + 2)) v = v := by
      rw [hcomp]; exact majority_comp_left_right (a (i + 3)) v
    simp only [temp2, hm, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_zero]
    ac_rfl
  have hw9 (z : Word) : w coeff (upd a (i + 1) z) (i - 7) = w coeff (upd a (i + 1) 0#32) (i - 7) + z := by
    have hhist : histAt (upd a (i + 1) z) (i - 7) = histAt a (i - 7) := by
      simp only [histAt, upd]
      have h7 : i - 7 + 7 ≠ i + 1 := by omega
      have h6 : i - 7 + 6 ≠ i + 1 := by omega
      have h5 : i - 7 + 5 ≠ i + 1 := by omega
      have h4 : i - 7 + 4 ≠ i + 1 := by omega
      have h3 : i - 7 + 3 ≠ i + 1 := by omega
      have h2 : i - 7 + 2 ≠ i + 1 := by omega
      have h1 : i - 7 + 1 ≠ i + 1 := by omega
      have h0 : i - 7 ≠ i + 1 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_false]
    have hhist0 : histAt (upd a (i + 1) 0#32) (i - 7) = histAt a (i - 7) := by
      simp only [histAt, upd]
      have h7 : i - 7 + 7 ≠ i + 1 := by omega
      have h6 : i - 7 + 6 ≠ i + 1 := by omega
      have h5 : i - 7 + 5 ≠ i + 1 := by omega
      have h4 : i - 7 + 4 ≠ i + 1 := by omega
      have h3 : i - 7 + 3 ≠ i + 1 := by omega
      have h2 : i - 7 + 2 ≠ i + 1 := by omega
      have h1 : i - 7 + 1 ≠ i + 1 := by omega
      have h0 : i - 7 ≠ i + 1 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_false]
    have hnxt : upd a (i + 1) z (i - 7 + 8) = z := by
      have : i - 7 + 8 = i + 1 := by omega
      simp [upd, this]
    have hnxt0 : upd a (i + 1) 0#32 (i - 7 + 8) = 0#32 := by
      have : i - 7 + 8 = i + 1 := by omega
      simp [upd, this]
    simp only [w, hhist, hhist0, hnxt, hnxt0, impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add]
    ac_rfl
  rw [hwi x, hw9 x]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    w coeff (upd a (i + 1) 0#32) i + x + (-w coeff (upd a (i + 1) 0#32) (i - 7) + -x)
        = (x + -x) + (w coeff (upd a (i + 1) 0#32) i + -w coeff (upd a (i + 1) 0#32) (i - 7)) := by ac_rfl
    _ = w coeff (upd a (i + 1) 0#32) i + -w coeff (upd a (i + 1) 0#32) (i - 7) := by
      rw [BitVec.add_right_neg, BitVec.zero_add]

/-- **`u = 17` (`a(i+1)`, triple overlap `W[i] ∩ s1(W[i-2]) ∩ W[i-7]`)**: unconditionally
non-constant across all backgrounds! Even when `W[i] - W[i-7]` cancels `a(i+1)`, under
`a(i+1) ↦ a(i+1) ^^^ msb`, `W[i-2]` flips bit 6 with low 6 bits unchanged, whereas
`s1⁻¹(0) = 0` (bit 6 = 0) and `s1⁻¹(msb) = 0xc6eeaad6` (bit 1 = 1). -/
theorem single_var_no_msb_collision_u17 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i + 1) (x ^^^ msb)) i ≠ fullRes coeff (upd a (i + 1) x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h17 : i + 1 = i - 16 + 17 := by omega
  rw [h17, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 1 17 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 17 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 17 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 17 (by omega)]
  have hw16_31 : (w coeff' (upd a' 17 (x ^^^ msb)) 16).setWidth 31 = (w coeff' (upd a' 17 x) 16).setWidth 31 := by
    have h16' : histAt (upd a' 17 (x ^^^ msb)) 16 = { histAt (upd a' 17 x) 16 with x6 := (histAt (upd a' 17 x) 16).x6 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 17 (x ^^^ msb) 24 = upd a' 17 x 24 := by simp [upd]
    simp only [w, h16', hnxt]
    exact impliedWord_msb_d6 (coeff' 16) (histAt (upd a' 17 x) 16) (upd a' 17 x 24)
  have hw9_31 : (w coeff' (upd a' 17 (x ^^^ msb)) 9).setWidth 31 = (w coeff' (upd a' 17 x) 9).setWidth 31 := by
    have h9' : histAt (upd a' 17 (x ^^^ msb)) 9 = histAt (upd a' 17 x) 9 := by simp [histAt, upd]
    have hnxt1 : upd a' 17 (x ^^^ msb) 17 = x ^^^ msb := by simp [upd]
    have hnxt2 : upd a' 17 x 17 = x := by simp [upd]
    simp only [w, h9', hnxt1, hnxt2]
    rw [impliedWord_msb_d_neg1]
    exact setWidth_xor_msb _ 31 (by omega)
  have hw14 :
      (w coeff' (upd a' 17 (x ^^^ msb)) 14).setWidth 6 = (w coeff' (upd a' 17 x) 14).setWidth 6 ∧
      (w coeff' (upd a' 17 (x ^^^ msb)) 14).getLsbD 6 = !(w coeff' (upd a' 17 x) 14).getLsbD 6 := by
    have h14' : histAt (upd a' 17 (x ^^^ msb)) 14 = { histAt (upd a' 17 x) 14 with x4 := (histAt (upd a' 17 x) 14).x4 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 17 (x ^^^ msb) 22 = upd a' 17 x 22 := by simp [upd]
    simp only [w, h14', hnxt]
    exact impliedWord_msb_d4_flip6 (coeff' 14) (histAt (upd a' 17 x) 14) (upd a' 17 x 22)
  intro heq
  let w16' := w coeff' (upd a' 17 (x ^^^ msb)) 16
  let w16 := w coeff' (upd a' 17 x) 16
  let w14' := w coeff' (upd a' 17 (x ^^^ msb)) 14
  let w14 := w coeff' (upd a' 17 x) 14
  let w9' := w coeff' (upd a' 17 (x ^^^ msb)) 9
  let w9 := w coeff' (upd a' 17 x) 9
  change w16' - (smallSigma1 w14' + w9' + smallSigma0 (w coeff' a' 1) + w coeff' a' 0) =
    w16 - (smallSigma1 w14 + w9 + smallSigma0 (w coeff' a' 1) + w coeff' a' 0) at heq
  have hs1_diff : smallSigma1 w14' - smallSigma1 w14 = (w16' - w9') - (w16 - w9) := by
    have h0 := congrArg (fun v => v - (w16' - (smallSigma1 w14' + w9' + smallSigma0 (w coeff' a' 1) + w coeff' a' 0))) heq.symm
    rw [BitVec.sub_self] at h0
    have hrearr :
        (w16 - (smallSigma1 w14 + w9 + smallSigma0 (w coeff' a' 1) + w coeff' a' 0)) -
          (w16' - (smallSigma1 w14' + w9' + smallSigma0 (w coeff' a' 1) + w coeff' a' 0)) =
        (smallSigma1 w14' - smallSigma1 w14) - ((w16' - w9') - (w16 - w9)) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        w16 + (-smallSigma1 w14 + -w9 + -smallSigma0 (w coeff' a' 1) + -w coeff' a' 0) +
            (-w16' + (smallSigma1 w14' + w9' + smallSigma0 (w coeff' a' 1) + w coeff' a' 0))
            = (smallSigma0 (w coeff' a' 1) + -smallSigma0 (w coeff' a' 1)) +
              (w coeff' a' 0 + -w coeff' a' 0) +
              (smallSigma1 w14' + -smallSigma1 w14 + (-w16' + w9' + (w16 + -w9))) := by ac_rfl
        _ = smallSigma1 w14' + -smallSigma1 w14 + (-w16' + w9' + (w16 + -w9)) := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    rw [hrearr] at h0
    simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h0
  have h31 : (w16' - w9').setWidth 31 = (w16 - w9).setWidth 31 :=
    setWidth_sub_congr (by omega) hw16_31 hw9_31
  rcases sub_eq_zero_or_msb_of_setWidth31 h31 with hzero | hmsb
  · rw [hzero] at hs1_diff
    have hs1_eq : smallSigma1 w14' = smallSigma1 w14 := by
      simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp hs1_diff
    have hw14_eq : w14' = w14 := by
      have := congrArg smallSigma1Inv hs1_eq
      rwa [inv_smallSigma1, inv_smallSigma1] at this
    exact ne_of_flip_at hw14.2 hw14_eq
  · rw [hmsb] at hs1_diff
    have hs1_eq : smallSigma1 w14' = smallSigma1 w14 ^^^ msb := by
      have := BitVec.sub_eq_iff_eq_add.mp hs1_diff
      rw [BitVec.add_comm, add_msb_eq_xor] at this
      exact this
    have hxor_s1 : smallSigma1 (w14' ^^^ w14) = msb := by
      rw [smallSigma1_xor, hs1_eq]
      calc
        smallSigma1 w14 ^^^ msb ^^^ smallSigma1 w14 = (smallSigma1 w14 ^^^ smallSigma1 w14) ^^^ msb := by ac_rfl
        _ = msb := by rw [BitVec.xor_self, BitVec.zero_xor]
    have hdiff : w14' ^^^ w14 = 0xc6eeaad6#32 := by
      have := congrArg smallSigma1Inv hxor_s1
      rw [inv_smallSigma1, smallSigma1Inv_msb] at this
      exact this
    have hbit1_zero : (w14' ^^^ w14).getLsbD 1 = false := by
      have h1 := getLsbD_eq_of_setWidth (by omega : 1 < 6) hw14.1
      rw [BitVec.getLsbD_xor, h1, Bool.xor_self]
    have hbit1_one : (0xc6eeaad6#32 : Word).getLsbD 1 = true := by decide
    rw [hdiff, hbit1_one] at hbit1_zero
    exact Bool.noConfusion hbit1_zero

/-- **`u = 23` (`a(i+7)`, isolated `d=0` in `W[i]`)**: unconditionally non-constant across all
backgrounds; bit 6 always flips under `a(i+7) ↦ a(i+7) ^^^ msb`. -/
theorem single_var_no_msb_collision_u23 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) (x : Word) :
    fullRes coeff (upd a (i + 7) (x ^^^ msb)) i ≠ fullRes coeff (upd a (i + 7) x) i := by
  rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi]
  have h23 : i + 7 = i - 16 + 23 := by omega
  rw [h23, upd_shift, upd_shift]
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  unfold fullRes
  rw [upd_eq_of_not_in_window coeff' a' 14 23 (by omega),
      upd_eq_of_not_in_window coeff' a' 14 23 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 23 (by omega),
      upd_eq_of_not_in_window coeff' a' 9 23 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 23 (by omega),
      upd_eq_of_not_in_window coeff' a' 1 23 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 23 (by omega),
      upd_eq_of_not_in_window coeff' a' 0 23 (by omega)]
  have hw16 :
      (w coeff' (upd a' 23 (x ^^^ msb)) 16).setWidth 6 = (w coeff' (upd a' 23 x) 16).setWidth 6 ∧
      (w coeff' (upd a' 23 (x ^^^ msb)) 16).getLsbD 6 = !(w coeff' (upd a' 23 x) 16).getLsbD 6 := by
    have h16' : histAt (upd a' 23 (x ^^^ msb)) 16 = { histAt (upd a' 23 x) 16 with x0 := (histAt (upd a' 23 x) 16).x0 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 23 (x ^^^ msb) 24 = upd a' 23 x 24 := by simp [upd]
    simp only [w, h16', hnxt]
    exact impliedWord_msb_d0_flip6 (coeff' 16) (histAt (upd a' 23 x) 16) (upd a' 23 x 24)
  have hfin := sub_flip_preserve_left (k := 6) (by omega) hw16.1 hw16.2
    (rfl : (smallSigma1 (w coeff' a' 14) + w coeff' a' 9 + smallSigma0 (w coeff' a' 1) + w coeff' a' 0).setWidth 7 = _)
  exact ne_of_flip_at hfin.2

/-- Helper for `u = 14` (`a(i-2)`): subtracting `2^9` mod `2^13` leaves bit 12 unchanged whenever
bits `9..11` are not all zero (`(v.toNat / 2^9) % 8 ≠ 0`). -/
private theorem sub_2pow9_preserves_bit12 (v : Word) (hne : (v.toNat / 512) % 8 ≠ 0) :
    (v - 0x200#32).getLsbD 12 = v.getLsbD 12 := by
  have hvlt : v.toNat < 2 ^ 32 := v.isLt
  have h512 : (0x200#32 : Word).toNat = 512 := by decide
  have hsub : (v - 0x200#32).toNat = v.toNat - 512 := by
    rw [BitVec.toNat_sub, h512]
    have hge : 512 ≤ v.toNat := by omega
    have : 2 ^ 32 - 512 + v.toNat = (v.toNat - 512) + 2 ^ 32 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (v.toNat - 512) / 4096 = v.toNat / 4096 := by omega
  simp only [BitVec.getLsbD, hsub, Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 12 = 4096 by decide, hdiv]

/-- Helper for `u = 14` (`a(i-2)`): among `u` and `u - 0x400#32`, at least one has bits `9..11`
nonzero (blocking borrow from bit 9 to bit 12). -/
private theorem exists_borrow_blocker_9_11 (u : Word) :
    (u.toNat / 512) % 8 ≠ 0 ∨ ((u - 0x400#32).toNat / 512) % 8 ≠ 0 := by
  by_cases h : (u.toNat / 512) % 8 ≠ 0
  · exact Or.inl h
  · right
    have h0 : (u.toNat / 512) % 8 = 0 := Classical.not_not.mp h
    have hlt : u.toNat < 2 ^ 32 := u.isLt
    have h1024 : (0x400#32 : Word).toNat = 1024 := by decide
    rw [BitVec.toNat_sub, h1024]
    by_cases hge : 1024 ≤ u.toNat
    · have : (2 ^ 32 - 1024 + u.toNat) % 2 ^ 32 = u.toNat - 1024 := by
        have he : 2 ^ 32 - 1024 + u.toNat = (u.toNat - 1024) + 2 ^ 32 := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · have : (2 ^ 32 - 1024 + u.toNat) % 2 ^ 32 = 2 ^ 32 - 1024 + u.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [this]; omega

/-- **`u = 14` (`a(i-2)`, `s1(W[i-2]) ∩ W[i-7]`)**: unconditionally non-constant across all
backgrounds! `fullRes` cannot be constant across the 4 points
`{0#32, msb, 0x1000#32, 0x1000#32 ^^^ msb}`:
- if `a(i-1)[31] ≠ a(i-3)[31]`, bit 6 flips between `0` and `msb`;
- if `a(i-1)[31] = a(i-3)[31]`, at least one of `x ∈ {0#32, 0x1000#32}` blocks the bit-9 borrow
  in `f_{i-7}` from reaching bit 12, preventing `W[i-7]` from canceling `s1(W[i-2])`'s bit-12 flip. -/
theorem single_var_nonconst_u14 (coeff a : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ¬ (∀ x : Word, fullRes coeff (upd a (i - 2) x) i = fullRes coeff (upd a (i - 2) 0#32) i) := by
  intro hconst
  have hshift (x : Word) :
      fullRes (fun j => coeff (i - 16 + j)) (upd (fun k => a (i - 16 + k)) 14 x) 16 =
      fullRes (fun j => coeff (i - 16 + j)) (upd (fun k => a (i - 16 + k)) 14 0#32) 16 := by
    have h14 : i - 2 = i - 16 + 14 := by omega
    have h := hconst x
    rw [fullRes_shift coeff _ i hi, fullRes_shift coeff _ i hi, h14, upd_shift, upd_shift] at h
    exact h
  let coeff' := fun j => coeff (i - 16 + j)
  let a' := fun k => a (i - 16 + k)
  have hpair (x : Word) :
      fullRes coeff' (upd a' 14 (x ^^^ msb)) 16 = fullRes coeff' (upd a' 14 x) 16 :=
    (hshift (x ^^^ msb)).trans (hshift x).symm
  have hstep (x : Word) :
      smallSigma1 (w coeff' (upd a' 14 (x ^^^ msb)) 14) + w coeff' (upd a' 14 (x ^^^ msb)) 9 =
      smallSigma1 (w coeff' (upd a' 14 x) 14) + w coeff' (upd a' 14 x) 9 := by
    have hp := hpair x
    unfold fullRes at hp
    rw [upd_eq_of_not_in_window coeff' a' 16 14 (by omega),
        upd_eq_of_not_in_window coeff' a' 16 14 (by omega),
        upd_eq_of_not_in_window coeff' a' 1 14 (by omega),
        upd_eq_of_not_in_window coeff' a' 1 14 (by omega),
        upd_eq_of_not_in_window coeff' a' 0 14 (by omega),
        upd_eq_of_not_in_window coeff' a' 0 14 (by omega)] at hp
    have halg (A B C D : Word) : A - (A - (B + C + D)) - C - D = B := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        A + (-A + (B + C + D)) + -C + -D = (A + -A) + (C + -C) + (D + -D) + B := by ac_rfl
        _ = B := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
            BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    have h := congrArg (fun v => w coeff' a' 16 - v - smallSigma0 (w coeff' a' 1) - w coeff' a' 0) hp
    simpa only [halg] using h
  have hw14_msb (x : Word) :
      w coeff' (upd a' 14 (x ^^^ msb)) 14 = w coeff' (upd a' 14 x) 14 ^^^ msb := by
    have h14' : histAt (upd a' 14 (x ^^^ msb)) 14 =
        { histAt (upd a' 14 x) 14 with x7 := (histAt (upd a' 14 x) 14).x7 ^^^ msb } := by
      simp [histAt, upd]
    have hnxt : upd a' 14 (x ^^^ msb) 22 = upd a' 14 x 22 := by simp [upd]
    simp only [w, h14', hnxt]
    exact impliedWord_msb_d7 (coeff' 14) (histAt (upd a' 14 x) 14) (upd a' 14 x 22)
  have hhist9 (z : Word) : histAt (upd a' 14 z) 9 = { histAt a' 9 with x2 := z } := by
    simp [histAt, upd]
  have hnxt9 (z : Word) : upd a' 14 z 17 = a' 17 := by simp [upd]
  by_cases h31 : (a' 15).getLsbD 31 = (a' 13).getLsbD 31
  · -- Case 2: a' 15 and a' 13 agree at bit 31, so e_9 is unchanged under x ↦ x ^^^ msb.
    have hmaj_e (x : Word) : majority (a' 15) (x ^^^ msb) (a' 13) = majority (a' 15) x (a' 13) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hj31 : j < 31
      · simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_getLsbD j hj31, Bool.xor_false]
      · have : j = 31 := by omega
        subst this
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_getLsbD_31, h31]
        cases (a' 13).getLsbD 31 <;> cases x.getLsbD 31 <;> rfl
    have he_eq (x : Word) :
        a' 12 + (a' 16 - temp2 (a' 15) (x ^^^ msb) (a' 13)) =
        a' 12 + (a' 16 - temp2 (a' 15) x (a' 13)) := by
      simp only [temp2, hmaj_e]
    -- Define f_9(x) = a' 11 + a' 15 - bigSigma0 x - majority x (a' 13) (a' 12)
    let f9 (x : Word) : Word := a' 11 + (a' 15 - temp2 x (a' 13) (a' 12))
    -- Pick x ∈ {0#32, 0x1000#32} blocking the bit-9 borrow in f9(x).
    have hf9_1000 : (f9 0x1000#32).setWidth 12 = (f9 0#32 - 0x400#32).setWidth 12 := by
      have hm12 : (majority 0x1000#32 (a' 13) (a' 12)).setWidth 12 =
          (majority 0#32 (a' 13) (a' 12)).setWidth 12 :=
        setWidth_majority_congr (by decide) rfl rfl
      have hS12 : (bigSigma0 0x1000#32).setWidth 12 = (0x400#32 : Word).setWidth 12 := by decide
      simp only [f9, temp2]
      rw [setWidth_sub _ _ 12 (by omega), BitVec.setWidth_add _ _ (by omega),
        BitVec.setWidth_add _ _ (by omega), setWidth_sub _ _ 12 (by omega),
        setWidth_sub _ _ 12 (by omega), BitVec.setWidth_add _ _ (by omega),
        BitVec.setWidth_add _ _ (by omega), hm12, hS12, show bigSigma0 0#32 = 0#32 by decide]
      simp only [BitVec.setWidth_zero, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    have hblock :
        ∃ x : Word, (x = 0#32 ∨ x = 0x1000#32) ∧ ((f9 x).toNat / 512) % 8 ≠ 0 := by
      rcases exists_borrow_blocker_9_11 (f9 0#32) with h0 | h1
      · exact ⟨0#32, Or.inl rfl, h0⟩
      · refine ⟨0x1000#32, Or.inr rfl, ?_⟩
        have hmod : (f9 0x1000#32).toNat % 4096 = (f9 0#32 - 0x400#32).toNat % 4096 := by
          have := congrArg BitVec.toNat hf9_1000
          simpa only [BitVec.toNat_setWidth, show 2 ^ 12 = 4096 by decide] using this
        have hdiv : ((f9 0x1000#32).toNat / 512) % 8 = ((f9 0#32 - 0x400#32).toNat / 512) % 8 := by
          have h1' : (f9 0x1000#32).toNat % 4096 / 512 = (f9 0x1000#32).toNat / 512 % 8 :=
            Nat.mod_mul_right_div_self _ 512 8
          have h2' : (f9 0#32 - 0x400#32).toNat % 4096 / 512 = (f9 0#32 - 0x400#32).toNat / 512 % 8 :=
            Nat.mod_mul_right_div_self _ 512 8
          omega
        rw [hdiv]; exact h1
    rcases hblock with ⟨x, hx01, hxblk⟩
    -- For x ∈ {0, 0x1000}, bigSigma0 (x ^^^ msb) agrees with bigSigma0 x + 0x200 on low 13 bits!
    have hS0_13 : (bigSigma0 (x ^^^ msb)).setWidth 13 = (bigSigma0 x + 0x200#32).setWidth 13 := by
      rcases hx01 with rfl | rfl <;> decide
    have hf9_13 : (f9 (x ^^^ msb)).setWidth 13 = (f9 x - 0x200#32).setWidth 13 := by
      have hm13 : (majority (x ^^^ msb) (a' 13) (a' 12)).setWidth 13 =
          (majority x (a' 13) (a' 12)).setWidth 13 :=
        setWidth_majority_congr (setWidth_xor_msb x 13 (by omega)) rfl rfl
      simp only [f9, temp2]
      rw [setWidth_sub _ _ 13 (by omega), BitVec.setWidth_add _ _ (by omega),
        BitVec.setWidth_add _ _ (by omega), setWidth_sub _ _ 13 (by omega),
        setWidth_sub _ _ 13 (by omega), BitVec.setWidth_add _ _ (by omega),
        BitVec.setWidth_add _ _ (by omega), hm13, hS0_13, BitVec.setWidth_add _ _ (by omega)]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    have hf9_bit12 : (f9 (x ^^^ msb)).getLsbD 12 = (f9 x).getLsbD 12 := by
      rw [getLsbD_eq_of_setWidth (by omega : 12 < 13) hf9_13]
      exact sub_2pow9_preserves_bit12 (f9 x) hxblk
    -- Meanwhile from hstep x: w9(x ^^^ msb) and w9(x) MUST agree on low 12 bits and flip bit 12!
    have hs1_fl :
        (smallSigma1 (w coeff' (upd a' 14 (x ^^^ msb)) 14)).setWidth 12 =
          (smallSigma1 (w coeff' (upd a' 14 x) 14)).setWidth 12 ∧
        (smallSigma1 (w coeff' (upd a' 14 (x ^^^ msb)) 14)).getLsbD 12 =
          !(smallSigma1 (w coeff' (upd a' 14 x) 14)).getLsbD 12 := by
      rw [hw14_msb x]; exact smallSigma1_xor_msb_flip12 _
    have hs1_sub := sub_flip_at (k := 12) (by omega) hs1_fl.1 hs1_fl.2
    have hw9_sub_eq :
        w coeff' (upd a' 14 x) 9 - w coeff' (upd a' 14 (x ^^^ msb)) 9 =
          smallSigma1 (w coeff' (upd a' 14 (x ^^^ msb)) 14) - smallSigma1 (w coeff' (upd a' 14 x) 14) := by
      have h := hstep x
      have h1 := congrArg (fun v => v - smallSigma1 (w coeff' (upd a' 14 x) 14) - w coeff' (upd a' 14 (x ^^^ msb)) 9) h
      have hL (A B C : Word) : A + B - C - B = A - C := by
        simp only [BitVec.sub_eq_add_neg]
        calc A + B + -C + -B = (B + -B) + (A + -C) := by ac_rfl
          _ = A + -C := by rw [BitVec.add_right_neg, BitVec.zero_add]
      have hR (A B C : Word) : A + B - A - C = B - C := by
        simp only [BitVec.sub_eq_add_neg]
        calc A + B + -A + -C = (A + -A) + (B + -C) := by ac_rfl
          _ = B + -C := by rw [BitVec.add_right_neg, BitVec.zero_add]
      rw [hL, hR] at h1
      exact h1.symm
    -- In w9(x ^^^ msb) vs w9(x), EVERY term except choose(e, f, g) agrees on setWidth 13!
    have hch_sub13 :
        (choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 (x ^^^ msb))
            (a' 10 + ((x ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11))) -
         choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 x)
            (a' 10 + (x - temp2 (a' 13) (a' 12) (a' 11)))).setWidth 13 =
        (w coeff' (upd a' 14 x) 9 - w coeff' (upd a' 14 (x ^^^ msb)) 9).setWidth 13 := by
      have hT : (temp2 (a' 16) (a' 15) x).setWidth 13 =
          (temp2 (a' 16) (a' 15) (x ^^^ msb)).setWidth 13 :=
        setWidth_add_congr (by omega) rfl
          (setWidth_majority_congr rfl rfl (setWidth_xor_msb x 13 (by omega)).symm)
      have hcancel (N T1 T2 H S C1 C2 K : Word) (hTeq : T1.setWidth 13 = T2.setWidth 13) :
          (C2 - C1).setWidth 13 =
            ((N - T1 - (H + (S + C1 + K))) - (N - T2 - (H + (S + C2 + K)))).setWidth 13 := by
        have hdiff : (N - T1 - (H + (S + C1 + K))) - (N - T2 - (H + (S + C2 + K))) =
            (T2 - T1) + (C2 - C1) := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
          calc
            N + -T1 + (-H + (-S + -C1 + -K)) + (-N + T2 + (H + (S + C2 + K)))
                = (N + -N) + (H + -H) + (S + -S) + (K + -K) + ((T2 + -T1) + (C2 + -C1)) := by ac_rfl
            _ = (T2 + -T1) + (C2 + -C1) := by
                rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
                  BitVec.zero_add, BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
        rw [hdiff, BitVec.setWidth_add _ _ (by omega), setWidth_sub T2 T1 13 (by omega),
          hTeq, BitVec.sub_self, BitVec.zero_add]
      simp only [w]
      rw [hhist9 x, hhist9 (x ^^^ msb), hnxt9 x, hnxt9 (x ^^^ msb)]
      simp only [impliedWord, temp1Base, stateOf, histAt, Nat.reduceAdd, he_eq, f9]
      exact hcancel _ _ _ _ _ _ _ _ hT
    -- Therefore choose' and choose agree on bits 0..11 AND differ at bit 12!
    have hch_lo12 :
        (choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 (x ^^^ msb))
            (a' 10 + ((x ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11)))).setWidth 12 =
        (choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 x)
            (a' 10 + (x - temp2 (a' 13) (a' 12) (a' 11)))).setWidth 12 := by
      have h12 := setWidth_le_of_setWidth (by omega : 12 ≤ 13) hch_sub13
      rw [hw9_sub_eq, hs1_sub.1, setWidth_sub _ _ 12 (by omega)] at h12
      simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp h12
    -- And at bit 12, choose' and choose AGREE because f9(x ^^^ msb)[12] = f9(x)[12] and g9 agrees on bits 0..30!
    have hg_bit12 :
        (a' 10 + ((x ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11))).getLsbD 12 =
        (a' 10 + (x - temp2 (a' 13) (a' 12) (a' 11))).getLsbD 12 := by
      apply getLsbD_eq_of_setWidth (by omega : 12 < 13)
      exact setWidth_add_congr (by omega) rfl (setWidth_sub_congr (by omega) (setWidth_xor_msb x 13 (by omega)) rfl)
    have hch_bit12 :
        (choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 (x ^^^ msb))
            (a' 10 + ((x ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11)))).getLsbD 12 =
        (choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 x)
            (a' 10 + (x - temp2 (a' 13) (a' 12) (a' 11)))).getLsbD 12 := by
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        hf9_bit12, hg_bit12]
    -- Together hch_lo12 and hch_bit12 force choose' = choose on setWidth 13, contradicting hs1_sub.2!
    have hch_eq13 :
        (choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 (x ^^^ msb))
            (a' 10 + ((x ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11)))).setWidth 13 =
        (choose (a' 12 + (a' 16 - temp2 (a' 15) x (a' 13))) (f9 x)
            (a' 10 + (x - temp2 (a' 13) (a' 12) (a' 11)))).setWidth 13 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hj12 : j < 12
      · simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
        exact getLsbD_eq_of_setWidth hj12 hch_lo12
      · have : j = 12 := by omega
        subst this
        simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, hch_bit12]
    rw [setWidth_sub _ _ 13 (by omega), hch_eq13, BitVec.sub_self, hw9_sub_eq] at hch_sub13
    have hbit := congrArg (fun v : BitVec 13 => v.getLsbD 12) hch_sub13
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and, hs1_sub.2] at hbit
    exact Bool.noConfusion hbit
  · -- Case 1: a' 15 and a' 13 differ at bit 31, so e_9 flips msb and bigSigma1(e_9) flips bit 6!
    have hmaj_e : majority (a' 15) (0#32 ^^^ msb) (a' 13) = majority (a' 15) 0#32 (a' 13) ^^^ msb := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hj31 : j < 31
      · simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_getLsbD j hj31, Bool.xor_false]
      · have : j = 31 := by omega
        subst this
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, msb_getLsbD_31, BitVec.getLsbD_zero]
        cases h15 : (a' 15).getLsbD 31 <;> cases h13 : (a' 13).getLsbD 31 <;> simp_all
    have he_flip :
        a' 12 + (a' 16 - temp2 (a' 15) (0#32 ^^^ msb) (a' 13)) =
        (a' 12 + (a' 16 - temp2 (a' 15) 0#32 (a' 13))) ^^^ msb := by
      simp only [temp2, hmaj_e]
      rw [← add_msb_eq_xor (majority (a' 15) 0#32 (a' 13)), ← sub_msb_eq_xor]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hS1 := bigSigma1_xor_msb_flip6 (a' 12 + (a' 16 - temp2 (a' 15) 0#32 (a' 13)))
    rw [← he_flip] at hS1
    have h0m : (0#32 ^^^ msb).setWidth 7 = (0#32 : Word).setWidth 7 := setWidth_xor_msb 0#32 7 (by omega)
    have hS0_7 : (bigSigma0 (0#32 ^^^ msb)).setWidth 7 = (bigSigma0 0#32).setWidth 7 :=
      setWidth_le_of_setWidth (by omega) (bigSigma0_xor_msb_setWidth9 0#32)
    have he7 :
        (a' 12 + (a' 16 - temp2 (a' 15) (0#32 ^^^ msb) (a' 13))).setWidth 7 =
        (a' 12 + (a' 16 - temp2 (a' 15) 0#32 (a' 13))).setWidth 7 := by
      rw [he_flip]; exact setWidth_xor_msb _ 7 (by omega)
    have hf7 :
        (a' 11 + (a' 15 - temp2 (0#32 ^^^ msb) (a' 13) (a' 12))).setWidth 7 =
        (a' 11 + (a' 15 - temp2 0#32 (a' 13) (a' 12))).setWidth 7 :=
      setWidth_add_congr (by omega) rfl
        (setWidth_sub_congr (by omega) rfl (setWidth_add_congr (by omega) hS0_7 (setWidth_majority_congr h0m rfl rfl)))
    have hg7 :
        (a' 10 + ((0#32 ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11))).setWidth 7 =
        (a' 10 + (0#32 - temp2 (a' 13) (a' 12) (a' 11))).setWidth 7 :=
      setWidth_add_congr (by omega) rfl (setWidth_sub_congr (by omega) h0m rfl)
    have hch7 := setWidth_choose_congr (by omega) he7 hf7 hg7
    have ht1_in := add_flip_preserve (k := 6) (by omega) hS1.1 hS1.2 hch7
    have ht1_in2 := add_flip_preserve (k := 6) (by omega) ht1_in.1 ht1_in.2 (rfl : (coeff' 9).setWidth 7 = _)
    have ht1 := add_flip_preserve (k := 6) (by omega) ht1_in2.1 ht1_in2.2
      (rfl : (a' 9 + (a' 13 - temp2 (a' 12) (a' 11) (a' 10))).setWidth 7 = _)
    have ht2_7 :
        (a' 17 - temp2 (a' 16) (a' 15) (0#32 ^^^ msb)).setWidth 7 =
        (a' 17 - temp2 (a' 16) (a' 15) 0#32).setWidth 7 :=
      setWidth_sub_congr (by omega) rfl (setWidth_add_congr (by omega) rfl (setWidth_majority_congr rfl rfl h0m))
    have hw9_fl :
        (w coeff' (upd a' 14 (0#32 ^^^ msb)) 9).setWidth 6 = (w coeff' (upd a' 14 0#32) 9).setWidth 6 ∧
        (w coeff' (upd a' 14 (0#32 ^^^ msb)) 9).getLsbD 6 = !(w coeff' (upd a' 14 0#32) 9).getLsbD 6 := by
      simp only [w]
      rw [hhist9 (0#32 ^^^ msb), hhist9 0#32, hnxt9 (0#32 ^^^ msb), hnxt9 0#32]
      simp only [impliedWord, temp1Base, stateOf, histAt]
      have ht1' :
          (a' 9 + (a' 13 - temp2 (a' 12) (a' 11) (a' 10)) +
            (bigSigma1 (a' 12 + (a' 16 - temp2 (a' 15) (0#32 ^^^ msb) (a' 13))) +
              choose (a' 12 + (a' 16 - temp2 (a' 15) (0#32 ^^^ msb) (a' 13)))
                (a' 11 + (a' 15 - temp2 (0#32 ^^^ msb) (a' 13) (a' 12)))
                (a' 10 + ((0#32 ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11))) +
              coeff' 9)).setWidth 6 =
          (a' 9 + (a' 13 - temp2 (a' 12) (a' 11) (a' 10)) +
            (bigSigma1 (a' 12 + (a' 16 - temp2 (a' 15) 0#32 (a' 13))) +
              choose (a' 12 + (a' 16 - temp2 (a' 15) 0#32 (a' 13)))
                (a' 11 + (a' 15 - temp2 0#32 (a' 13) (a' 12)))
                (a' 10 + (0#32 - temp2 (a' 13) (a' 12) (a' 11))) +
              coeff' 9)).setWidth 6 ∧
          (a' 9 + (a' 13 - temp2 (a' 12) (a' 11) (a' 10)) +
            (bigSigma1 (a' 12 + (a' 16 - temp2 (a' 15) (0#32 ^^^ msb) (a' 13))) +
              choose (a' 12 + (a' 16 - temp2 (a' 15) (0#32 ^^^ msb) (a' 13)))
                (a' 11 + (a' 15 - temp2 (0#32 ^^^ msb) (a' 13) (a' 12)))
                (a' 10 + ((0#32 ^^^ msb) - temp2 (a' 13) (a' 12) (a' 11))) +
              coeff' 9)).getLsbD 6 =
          !(a' 9 + (a' 13 - temp2 (a' 12) (a' 11) (a' 10)) +
            (bigSigma1 (a' 12 + (a' 16 - temp2 (a' 15) 0#32 (a' 13))) +
              choose (a' 12 + (a' 16 - temp2 (a' 15) 0#32 (a' 13)))
                (a' 11 + (a' 15 - temp2 0#32 (a' 13) (a' 12)))
                (a' 10 + (0#32 - temp2 (a' 13) (a' 12) (a' 11))) +
              coeff' 9)).getLsbD 6 := by
        simpa only [BitVec.add_comm] using ht1
      exact sub_flip_preserve_right (k := 6) (by omega) ht2_7 ht1'.1 ht1'.2
    have hs1_7 :
        (smallSigma1 (w coeff' (upd a' 14 (0#32 ^^^ msb)) 14)).setWidth 7 =
        (smallSigma1 (w coeff' (upd a' 14 0#32) 14)).setWidth 7 := by
      rw [hw14_msb 0#32]
      exact setWidth_le_of_setWidth (by omega) (smallSigma1_xor_msb_flip12 _).1
    have hsum := add_flip_preserve (k := 6) (by omega) hw9_fl.1 hw9_fl.2 hs1_7
    have hne :
        smallSigma1 (w coeff' (upd a' 14 (0#32 ^^^ msb)) 14) + w coeff' (upd a' 14 (0#32 ^^^ msb)) 9 ≠
        smallSigma1 (w coeff' (upd a' 14 0#32) 14) + w coeff' (upd a' 14 0#32) 9 := by
      simpa only [BitVec.add_comm] using ne_of_flip_at hsum.2
    exact hne (hstep 0#32)

/-! ## Section 4: Genuine Cross-Word 2-Variable Cancellation Identities (`Question B` — Discoveries) -/

/-- Pull back an `i = 16` trajectory `a16` to arbitrary `i ≥ 16` with `base = i - 16`. -/
def shiftBack (base : Nat) (a16 : Nat → Word) : Nat → Word :=
  fun n => a16 (n - base)

theorem shiftBack_apply (base : Nat) (a16 : Nat → Word) :
    (fun k => shiftBack base a16 (base + k)) = a16 := by
  funext k; simp [shiftBack]

theorem w_shift (coeff a : Nat → Word) (base m : Nat) :
    w coeff a (base + m) = w (fun j => coeff (base + j)) (fun k => a (base + k)) m := by
  simp only [w, histAt, Nat.add_assoc]

theorem fullRes_shiftBack_upd2 (coeff a16 : Nat → Word) (i : Nat) (hi : 16 ≤ i)
    (u v : Nat) (x y : Word) :
    fullRes coeff (upd2 (shiftBack (i - 16) a16) (i - 16 + u) (i - 16 + v) x y) i =
      fullRes (fun j => coeff (i - 16 + j)) (upd2 a16 u v x y) 16 := by
  rw [fullRes_shift coeff _ i hi, upd2_shift, shiftBack_apply]

theorem w_shiftBack_upd2 (coeff a16 : Nat → Word) (base m u v : Nat) (x y : Word) :
    w coeff (upd2 (shiftBack base a16) (base + u) (base + v) x y) (base + m) =
      w (fun j => coeff (base + j)) (upd2 a16 u v x y) m := by
  rw [w_shift, upd2_shift, shiftBack_apply]

theorem upd2_eq_of_not_in_window (coeff a : Nat → Word) (j u v : Nat)
    (hu : u < j ∨ j + 8 < u) (hv : v < j ∨ j + 8 < v) (x y : Word) :
    w coeff (upd2 a u v x y) j = w coeff a j := by
  unfold upd2
  rw [upd_eq_of_not_in_window coeff (upd a u x) j v hv y,
      upd_eq_of_not_in_window coeff a j u hu x]

theorem upd2_eq_left_of_not_in_window (coeff a : Nat → Word) (j u v : Nat)
    (hv : v < j ∨ j + 8 < v) (x y : Word) :
    w coeff (upd2 a u v x y) j = w coeff (upd a u x) j :=
  upd_eq_of_not_in_window coeff (upd a u x) j v hv y

theorem upd2_eq_right_of_not_in_window (coeff a : Nat → Word) (j u v : Nat)
    (huv : u ≠ v) (hu : u < j ∨ j + 8 < u) (x y : Word) :
    w coeff (upd2 a u v x y) j = w coeff (upd a v y) j := by
  have hcomm : upd2 a u v x y = upd (upd a v y) u x := by
    funext n; simp only [upd2, upd]
    by_cases hnv : n = v
    · subst hnv; simp [Ne.symm huv]
    · simp [hnv]
  rw [hcomm]
  exact upd_eq_of_not_in_window coeff (upd a v y) j u hu x

/-- Single-word `d = 6` linear `-x` mode: `e = 0` and `x4 = x5` makes `W = W(0) - x`. -/
theorem impliedWord_linear_d6_neg (k : Word) (h : History) (nxt x : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32) (h45 : h.x4 = h.x5) :
    impliedWord k { h with x6 := x } nxt = impliedWord k { h with x6 := 0#32 } nxt - x := by
  have heval (z : Word) :
      impliedWord k { h with x6 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (h.x3 - (bigSigma0 h.x4 + h.x4)) +
            (bigSigma1 0#32 + (z + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]; rw [he, choose_zero]
    simp only [temp2, ← h45, majority_repeat_left]
  rw [heval x, heval 0#32]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- Single-word `d = 5` linear `-x` mode: `e = 0xffffffff` and `x4 = x6` makes `W = W(0) - x`. -/
theorem impliedWord_linear_d5_neg (k : Word) (h : History) (nxt x : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0xffffffff#32) (h46 : h.x4 = h.x6) :
    impliedWord k { h with x5 := x } nxt = impliedWord k { h with x5 := 0#32 } nxt - x := by
  have heval (z : Word) :
      impliedWord k { h with x5 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (h.x3 - (bigSigma0 h.x4 + h.x4)) +
            (bigSigma1 0xffffffff#32 + (z + (h.x1 - temp2 h.x2 h.x3 h.x4)) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]; rw [he, choose_allOnes]
    simp only [temp2, ← h46, majority_repeat_outer]
  rw [heval x, heval 0#32]
  simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- Single-word `d = 5` linear `+x` mode: `e = 0`, `x3 = x4`, `x6 = ~~~x4` makes `W = W(0) + x`. -/
theorem impliedWord_linear_d5_pos (k : Word) (h : History) (nxt x : Word)
    (he : h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3) = 0#32) (h34 : h.x3 = h.x4) (h46 : h.x6 = ~~~h.x4) :
    impliedWord k { h with x5 := x } nxt = impliedWord k { h with x5 := 0#32 } nxt + x := by
  have heval (z : Word) :
      impliedWord k { h with x5 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (h.x3 - (bigSigma0 h.x4 + z)) +
            (bigSigma1 0#32 + (h.x6 + (h.x2 - (bigSigma0 h.x3 + h.x3))) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]; rw [he, choose_zero]
    have hm1 : majority h.x4 z h.x6 = z := by rw [h46]; exact majority_comp_outer_right h.x4 z
    have hm2 : majority h.x3 h.x4 z = h.x3 := by rw [← h34]; exact majority_repeat_left h.x3 z
    simp only [temp2, hm1, hm2]
  rw [heval x, heval 0#32]
  simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-- Single-word `d = 3` linear `-x` mode: `x1 = x2 = x4` and `e = 0xffffffff` makes `W = W(0) - x`. -/
theorem impliedWord_linear_d3_neg (k : Word) (h : History) (nxt x : Word)
    (h12 : h.x1 = h.x2) (h24 : h.x2 = h.x4)
    (he : h.x4 + (h.x0 - (bigSigma0 h.x1 + h.x1)) = 0xffffffff#32) :
    impliedWord k { h with x3 := x } nxt = impliedWord k { h with x3 := 0#32 } nxt - x := by
  have he_z (z : Word) : h.x4 + (h.x0 - temp2 h.x1 h.x2 z) = 0xffffffff#32 := by
    simp only [temp2, ← h12, majority_repeat_left]; exact he
  have heval (z : Word) :
      impliedWord k { h with x3 := z } nxt =
        nxt - temp2 h.x0 h.x1 h.x2 -
          (h.x7 + (z - temp2 h.x4 h.x5 h.x6) +
            (bigSigma1 0xffffffff#32 + (h.x5 + (h.x1 - (bigSigma0 h.x2 + h.x2))) + k)) := by
    simp only [impliedWord, temp1Base, stateOf]; rw [he_z, choose_allOnes]
    have hm : majority h.x2 z h.x4 = h.x2 := by rw [← h24]; exact majority_repeat_outer h.x2 z
    simp only [temp2, hm]
  rw [heval x, heval 0#32]
  simp only [BitVec.zero_sub, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem impliedWord_d4_zero_bg (k x7 nxt x : Word) :
    impliedWord k ⟨0#32, 0#32, 0#32, 0#32, x, 0#32, 0#32, x7⟩ nxt =
      nxt - x7 + bigSigma0 x - bigSigma1 x - k := by
  have hm1 : majority 0#32 0#32 x = 0#32 := majority_repeat_left 0#32 x
  have hm2 : majority 0#32 x 0#32 = 0#32 := majority_repeat_outer 0#32 x
  have hm3 : majority x 0#32 0#32 = 0#32 := majority_repeat_right x 0#32
  have hm0 : majority 0#32 0#32 0#32 = 0#32 := by decide
  simp only [impliedWord, temp1Base, stateOf, temp2, bigSigma0_zero, hm0, hm1, hm2, hm3,
    BitVec.add_zero, BitVec.zero_add, BitVec.sub_zero, BitVec.zero_sub, choose_same]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem sub_sub_self_cancel (A B : Word) : A - (A - B) = B := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc A + (-A + B) = (A + -A) + B := by ac_rfl
    _ = B := by rw [BitVec.add_right_neg, BitVec.zero_add]

private theorem xor_msb_ne (x : Word) : x ^^^ msb ≠ x := by
  intro h
  have hb := congrArg (fun u : Word => u.getLsbD 31) h
  simp only [BitVec.getLsbD_xor, msb_getLsbD_31, Bool.xor_true] at hb
  cases x.getLsbD 31 <;> simp at hb

/-- **Discovery 1 (Non-Absorber Complement Identity: `a(i-4) = x, a(i-13) = ~~~x`)**:
Neither `a(i-4)` (`d=4` in `W[i-7]`) nor `a(i-13)` (`d=4` in `W[i-16]`, `d=5` in `W[i-15]`)
is single-variable killable or a linear/bijective absorber. Yet on `(a(i-4) = x, a(i-13) = ~~~x)`,
BOTH `W[i-7]` and `W[i-16]` are non-constant while `W[i-7](x) + W[i-16](~~~x)` and `fullRes`
are 100% identically constant! -/
theorem crossword_d4_d4_complement (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ∃ a : Nat → Word,
      (∀ x : Word,
        fullRes coeff (upd2 a (i - 4) (i - 13) x (~~~x)) i =
          fullRes coeff (upd2 a (i - 4) (i - 13) 0#32 (~~~0#32)) i) ∧
      w coeff (upd2 a (i - 4) (i - 13) msb (~~~msb)) (i - 7) ≠
        w coeff (upd2 a (i - 4) (i - 13) 0#32 (~~~0#32)) (i - 7) ∧
      w coeff (upd2 a (i - 4) (i - 13) msb (~~~msb)) (i - 16) ≠
        w coeff (upd2 a (i - 4) (i - 13) 0#32 (~~~0#32)) (i - 16) := by
  let a16 : Nat → Word := fun _ => 0#32
  let coeff' : Nat → Word := fun j => coeff (i - 16 + j)
  refine ⟨shiftBack (i - 16) a16, ?_, ?_, ?_⟩
  · intro x
    have h12 : i - 4 = i - 16 + 12 := by omega
    have h3 : i - 13 = i - 16 + 3 := by omega
    rw [h12, h3, fullRes_shiftBack_upd2 coeff a16 i hi, fullRes_shiftBack_upd2 coeff a16 i hi]
    change fullRes coeff' (upd2 a16 12 3 x (~~~x)) 16 = fullRes coeff' (upd2 a16 12 3 0#32 (~~~0#32)) 16
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff' a16 16 12 3 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 16 12 3 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 14 12 3 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 14 12 3 (by omega) (by omega)]
    have hw1 : w coeff' (upd2 a16 12 3 x (~~~x)) 1 = w coeff' (upd2 a16 12 3 0#32 (~~~0#32)) 1 := by
      rw [upd2_eq_right_of_not_in_window coeff' a16 1 12 3 (by omega) (by omega),
          upd2_eq_right_of_not_in_window coeff' a16 1 12 3 (by omega) (by omega)]
      have hhist (z : Word) : histAt (upd a16 3 z) 1 = { histAt a16 1 with x5 := z } := by simp [histAt, upd]
      have hnxt (z : Word) : upd a16 3 z 9 = a16 9 := by simp [upd]
      simp only [w, hhist, hnxt]
      exact (impliedWord_kill_d5_zero (coeff' 1) (histAt a16 1) (a16 9) (~~~x) (by decide) rfl rfl).trans
        (impliedWord_kill_d5_zero (coeff' 1) (histAt a16 1) (a16 9) (~~~0#32) (by decide) rfl rfl).symm
    have hsum (z : Word) :
        w coeff' (upd2 a16 12 3 z (~~~z)) 9 + w coeff' (upd2 a16 12 3 z (~~~z)) 0 = -coeff' 9 - coeff' 0 := by
      have hw9 : w coeff' (upd2 a16 12 3 z (~~~z)) 9 = bigSigma0 z - bigSigma1 z - coeff' 9 := by
        have h9 : histAt (upd2 a16 12 3 z (~~~z)) 9 = ⟨0#32, 0#32, 0#32, 0#32, z, 0#32, 0#32, 0#32⟩ := by
          simp [histAt, upd2, upd, a16]
        have hn9 : upd2 a16 12 3 z (~~~z) 17 = 0#32 := by simp [upd2, upd, a16]
        simp only [w, h9, hn9, impliedWord_d4_zero_bg, BitVec.sub_zero, BitVec.zero_add]
      have hw0 : w coeff' (upd2 a16 12 3 z (~~~z)) 0 = bigSigma0 (~~~z) - bigSigma1 (~~~z) - coeff' 0 := by
        have h0 : histAt (upd2 a16 12 3 z (~~~z)) 0 = ⟨0#32, 0#32, 0#32, 0#32, ~~~z, 0#32, 0#32, 0#32⟩ := by
          simp [histAt, upd2, upd, a16]
        have hn0 : upd2 a16 12 3 z (~~~z) 8 = 0#32 := by simp [upd2, upd, a16]
        simp only [w, h0, hn0, impliedWord_d4_zero_bg, BitVec.sub_zero, BitVec.zero_add]
      rw [hw9, hw0, bigSigma0_not, bigSigma1_not]
      calc
        (bigSigma0 z - bigSigma1 z - coeff' 9) + (~~~bigSigma0 z - ~~~bigSigma1 z - coeff' 0)
            = (bigSigma0 z + ~~~bigSigma0 z) - (bigSigma1 z + ~~~bigSigma1 z) - coeff' 9 - coeff' 0 := by
              simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
        _ = 0xffffffff#32 - 0xffffffff#32 - coeff' 9 - coeff' 0 := by rw [add_not_self, add_not_self]
        _ = -coeff' 9 - coeff' 0 := by rw [BitVec.sub_self, BitVec.zero_sub]
    have hrearr (A B C D E : Word) : A - (B + C + D + E) = A - (B + D + (C + E)) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hrearr, hrearr, hw1, hsum x, hsum 0#32]
  · have h12 : i - 4 = i - 16 + 12 := by omega
    have h3 : i - 13 = i - 16 + 3 := by omega
    have h9 : i - 7 = i - 16 + 9 := by omega
    rw [h12, h3, h9, w_shiftBack_upd2, w_shiftBack_upd2]
    have hw9 (z : Word) : w coeff' (upd2 a16 12 3 z (~~~z)) 9 = bigSigma0 z - bigSigma1 z - coeff' 9 := by
      have h : histAt (upd2 a16 12 3 z (~~~z)) 9 = ⟨0#32, 0#32, 0#32, 0#32, z, 0#32, 0#32, 0#32⟩ := by
        simp [histAt, upd2, upd, a16]
      have hn : upd2 a16 12 3 z (~~~z) 17 = 0#32 := by simp [upd2, upd, a16]
      simp only [w, h, hn, impliedWord_d4_zero_bg, BitVec.sub_zero, BitVec.zero_add]
    change w coeff' (upd2 a16 12 3 msb (~~~msb)) 9 ≠ w coeff' (upd2 a16 12 3 0#32 (~~~0#32)) 9
    rw [hw9 msb, hw9 0#32]
    intro heq
    have h1 := congrArg (· + coeff' 9) heq
    simp only [BitVec.sub_add_cancel] at h1
    exact (by decide : bigSigma0 msb - bigSigma1 msb ≠ bigSigma0 0#32 - bigSigma1 0#32) h1
  · have h12 : i - 4 = i - 16 + 12 := by omega
    have h3 : i - 13 = i - 16 + 3 := by omega
    have h0 : i - 16 = i - 16 + 0 := by omega
    conv =>
      lhs
      rw [h12, h3]
      arg 3
      rw [h0]
    conv =>
      rhs
      rw [h12, h3]
      arg 3
      rw [h0]
    rw [w_shiftBack_upd2, w_shiftBack_upd2]
    have hw0 (z : Word) : w coeff' (upd2 a16 12 3 z (~~~z)) 0 = bigSigma0 (~~~z) - bigSigma1 (~~~z) - coeff' 0 := by
      have h : histAt (upd2 a16 12 3 z (~~~z)) 0 = ⟨0#32, 0#32, 0#32, 0#32, ~~~z, 0#32, 0#32, 0#32⟩ := by
        simp [histAt, upd2, upd, a16]
      have hn : upd2 a16 12 3 z (~~~z) 8 = 0#32 := by simp [upd2, upd, a16]
      simp only [w, h, hn, impliedWord_d4_zero_bg, BitVec.sub_zero, BitVec.zero_add]
    change w coeff' (upd2 a16 12 3 msb (~~~msb)) 0 ≠ w coeff' (upd2 a16 12 3 0#32 (~~~0#32)) 0
    rw [hw0 msb, hw0 0#32]
    intro heq
    have h1 := congrArg (· + coeff' 0) heq
    simp only [BitVec.sub_add_cancel] at h1
    exact (by decide : bigSigma0 (~~~msb) - bigSigma1 (~~~msb) ≠ bigSigma0 (~~~0#32) - bigSigma1 (~~~0#32)) h1

/-- **Discovery 2 (Non-Absorber Diagonal Identity: `a(i) = x, a(i+7) = x`)**:
Neither `a(i)` (triple overlap `W[i] ∩ s1(W[i-2]) ∩ W[i-7]`) nor `a(i+7)` (`d=0` in `W[i]`)
is single-variable killable or a linear/bijective absorber. Yet on `(a(i) = x, a(i+7) = x)`,
`W[i-2]` is constant (`d=5` killed), BOTH `W[i]` and `W[i-7]` vary nonlinearly as
`-(bigSigma0 x + x) - bigSigma1 x + const`, and `W[i](x) - W[i-7](x)` and `fullRes` are constant! -/
theorem crossword_d0_d07_diagonal (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) :
    ∃ a : Nat → Word,
      (∀ x : Word,
        fullRes coeff (upd2 a i (i + 7) x x) i =
          fullRes coeff (upd2 a i (i + 7) 0#32 0#32) i) ∧
      w coeff (upd2 a i (i + 7) msb msb) i ≠
        w coeff (upd2 a i (i + 7) 0#32 0#32) i ∧
      w coeff (upd2 a i (i + 7) msb msb) (i - 7) ≠
        w coeff (upd2 a i (i + 7) 0#32 0#32) (i - 7) := by
  let a16 : Nat → Word := fun k =>
    if k = 14 then 0xffffffff#32 else if k = 10 then 2#32 else 0#32
  let coeff' : Nat → Word := fun j => coeff (i - 16 + j)
  have hw16 (z : Word) : w coeff' (upd2 a16 16 23 z z) 16 = -(bigSigma0 z + z) - bigSigma1 z - coeff' 16 := by
    have h : histAt (upd2 a16 16 23 z z) 16 = ⟨z, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, z⟩ := by
      simp [histAt, upd2, upd, a16]
    have hn : upd2 a16 16 23 z z 24 = 0#32 := by simp [upd2, upd, a16]
    have hm : majority z 0#32 0#32 = 0#32 := majority_repeat_right z 0#32
    have hm0 : majority 0#32 0#32 0#32 = 0#32 := by decide
    simp only [w, h, hn, impliedWord, temp1Base, stateOf, temp2, bigSigma0_zero, hm, hm0,
      BitVec.add_zero, BitVec.zero_add, BitVec.sub_zero, BitVec.zero_sub, choose_same]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hw9 (z : Word) : w coeff' (upd2 a16 16 23 z z) 9 = -(bigSigma0 z + z) - bigSigma1 z - 1#32 - coeff' 9 := by
    have h : histAt (upd2 a16 16 23 z z) 9 = ⟨z, 0#32, 0xffffffff#32, 0#32, 0#32, 0#32, 2#32, 0#32⟩ := by
      simp [histAt, upd2, upd, a16]
    have hn : upd2 a16 16 23 z z 17 = 0#32 := by simp [upd2, upd, a16]
    have hm_top : majority z 0#32 0xffffffff#32 = z := majority_zero_allOnes z
    have hc1 : temp2 0#32 0xffffffff#32 0#32 = 0#32 := by decide
    have hc2 : 0#32 + (0#32 - temp2 0xffffffff#32 0#32 0#32) = 1#32 := by decide
    have hc3 : 2#32 + (0xffffffff#32 - temp2 0#32 0#32 0#32) = 1#32 := by decide
    have hc4 : 0#32 + (0#32 - temp2 0#32 0#32 2#32) = 0#32 := by decide
    simp only [w, h, hn, impliedWord, temp1Base, stateOf]
    rw [hc1, hc2, hc3, hc4, choose_same]
    simp only [temp2, hm_top, BitVec.sub_zero, BitVec.zero_add, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  refine ⟨shiftBack (i - 16) a16, ?_, ?_, ?_⟩
  · intro x
    have h16 : i = i - 16 + 16 := by omega
    have h23 : i + 7 = i - 16 + 23 := by omega
    have hlhs : fullRes coeff (upd2 (shiftBack (i - 16) a16) i (i + 7) x x) i =
        fullRes coeff' (upd2 a16 16 23 x x) 16 := by
      simpa only [← h16, ← h23] using fullRes_shiftBack_upd2 coeff a16 i hi 16 23 x x
    have hrhs : fullRes coeff (upd2 (shiftBack (i - 16) a16) i (i + 7) 0#32 0#32) i =
        fullRes coeff' (upd2 a16 16 23 0#32 0#32) 16 := by
      simpa only [← h16, ← h23] using fullRes_shiftBack_upd2 coeff a16 i hi 16 23 0#32 0#32
    rw [hlhs, hrhs]
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff' a16 1 16 23 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 1 16 23 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 0 16 23 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 0 16 23 (by omega) (by omega)]
    have hw14 : w coeff' (upd2 a16 16 23 x x) 14 = w coeff' (upd2 a16 16 23 0#32 0#32) 14 := by
      rw [upd2_eq_left_of_not_in_window coeff' a16 14 16 23 (by omega),
          upd2_eq_left_of_not_in_window coeff' a16 14 16 23 (by omega)]
      have hhist (z : Word) : histAt (upd a16 16 z) 14 = { histAt a16 14 with x5 := z } := by simp [histAt, upd]
      have hnxt (z : Word) : upd a16 16 z 22 = a16 22 := by simp [upd]
      simp only [w, hhist, hnxt]
      exact impliedWord_kill_d5_zero (coeff' 14) (histAt a16 14) (a16 22) x
        (by simp [histAt, a16]; decide) (by simp [histAt, a16]) (by simp [histAt, a16])
    have hdiff (z : Word) : w coeff' (upd2 a16 16 23 z z) 16 - w coeff' (upd2 a16 16 23 z z) 9 =
        1#32 + coeff' 9 - coeff' 16 := by
      rw [hw16 z, hw9 z]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        (-bigSigma0 z + -z) + -bigSigma1 z + -coeff' 16 + (bigSigma0 z + z + bigSigma1 z + 1#32 + coeff' 9)
            = (bigSigma0 z + -bigSigma0 z) + (z + -z) + (bigSigma1 z + -bigSigma1 z) + (1#32 + coeff' 9 + -coeff' 16) := by ac_rfl
        _ = 1#32 + coeff' 9 + -coeff' 16 := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]
    have hrearr (A B C D E : Word) : A - (B + C + D + E) = (A - C) - (B + D + E) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hrearr, hrearr, hw14, hdiff x, hdiff 0#32]
  · have h16 : i = i - 16 + 16 := by omega
    have h23 : i + 7 = i - 16 + 23 := by omega
    have hsh (z : Word) : w coeff (upd2 (shiftBack (i - 16) a16) i (i + 7) z z) i =
        w coeff' (upd2 a16 16 23 z z) 16 := by
      simpa only [← h16, ← h23] using w_shiftBack_upd2 coeff a16 (i - 16) 16 16 23 z z
    rw [hsh msb, hsh 0#32, hw16 msb, hw16 0#32]
    intro heq
    have h1 := congrArg (· + coeff' 16) heq
    simp only [BitVec.sub_add_cancel] at h1
    exact (by decide : -(bigSigma0 msb + msb) - bigSigma1 msb ≠ -(bigSigma0 0#32 + 0#32) - bigSigma1 0#32) h1
  · have h16 : i = i - 16 + 16 := by omega
    have h23 : i + 7 = i - 16 + 23 := by omega
    have h9 : i - 7 = i - 16 + 9 := by omega
    have hsh (z : Word) : w coeff (upd2 (shiftBack (i - 16) a16) i (i + 7) z z) (i - 7) =
        w coeff' (upd2 a16 16 23 z z) 9 := by
      simpa only [← h16, ← h23, ← h9] using w_shiftBack_upd2 coeff a16 (i - 16) 9 16 23 z z
    rw [hsh msb, hsh 0#32, hw9 msb, hw9 0#32]
    intro heq
    have h1 := congrArg (· + coeff' 9 + 1#32) heq
    simp only [BitVec.sub_add_cancel] at h1
    exact (by decide : -(bigSigma0 msb + msb) - bigSigma1 msb ≠ -(bigSigma0 0#32 + 0#32) - bigSigma1 0#32) h1

/-- **Discovery 3a (`q0` Cross-Word Cancellation via Interior Linear Absorber `a(i-6)`)**:
Along `(a(i-7) = x, a(i-6) = smallSigma0 (b + x) - x + v)`, BOTH `W[i-7]` and `W[i-15]` are
non-constant, yet `W[i-7] + s0(W[i-15])` and `fullRes` are 100% identically constant! -/
theorem crossword_q0_via_a_im6 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) (v : Word) :
    ∃ (a : Nat → Word) (f : Word → Word),
      (∀ x : Word,
        fullRes coeff (upd2 a (i - 7) (i - 6) x (f x)) i =
          fullRes coeff (upd2 a (i - 7) (i - 6) 0#32 (f 0#32)) i) ∧
      w coeff (upd2 a (i - 7) (i - 6) msb (f msb)) (i - 7) ≠
        w coeff (upd2 a (i - 7) (i - 6) 0#32 (f 0#32)) (i - 7) ∧
      w coeff (upd2 a (i - 7) (i - 6) msb (f msb)) (i - 15) ≠
        w coeff (upd2 a (i - 7) (i - 6) 0#32 (f 0#32)) (i - 15) := by
  let a16 : Nat → Word := fun _ => 0#32
  let coeff' : Nat → Word := fun j => coeff (i - 16 + j)
  let b : Word := w coeff' a16 1
  let f : Word → Word := fun x => smallSigma0 (b + x) - x + v
  have hw1 (x : Word) : w coeff' (upd2 a16 9 10 x (f x)) 1 = b + x := by
    rw [upd2_eq_left_of_not_in_window coeff' a16 1 9 10 (by omega)]
    have hhist : histAt (upd a16 9 x) 1 = histAt a16 1 := by simp [histAt, upd]
    have hnxt : upd a16 9 x 9 = x := by simp [upd]
    simp only [b, w, hhist, hnxt, a16, impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add]; ac_rfl
  have hw9 (x : Word) : w coeff' (upd2 a16 9 10 x (f x)) 9 = w coeff' a16 9 - x - f x := by
    have hhist : histAt (upd2 a16 9 10 x (f x)) 9 = { { histAt a16 9 with x7 := x } with x6 := f x } := by
      simp [histAt, upd2, upd]
    have hnxt : upd2 a16 9 10 x (f x) 17 = a16 17 := by simp [upd2, upd]
    simp only [w, hhist, hnxt]
    rw [impliedWord_linear_d6_neg (coeff' 9) { histAt a16 9 with x7 := x } (a16 17) (f x) (by decide : (0#32 + (0#32 - temp2 0#32 0#32 0#32)) = 0#32) rfl]
    have h0 : { { histAt a16 9 with x7 := x } with x6 := 0#32 } = { histAt a16 9 with x7 := x } := rfl
    rw [h0, impliedWord_oldest (coeff' 9) (histAt a16 9) (a16 17) x]
    rfl
  refine ⟨shiftBack (i - 16) a16, f, ?_, ?_, ?_⟩
  · intro x
    have h9 : i - 7 = i - 16 + 9 := by omega
    have h10 : i - 6 = i - 16 + 10 := by omega
    rw [h9, h10, fullRes_shiftBack_upd2 coeff a16 i hi, fullRes_shiftBack_upd2 coeff a16 i hi]
    change fullRes coeff' (upd2 a16 9 10 x (f x)) 16 = fullRes coeff' (upd2 a16 9 10 0#32 (f 0#32)) 16
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff' a16 16 9 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 16 9 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 14 9 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 14 9 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 0 9 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 0 9 10 (by omega) (by omega)]
    have hsum (z : Word) : w coeff' (upd2 a16 9 10 z (f z)) 9 + smallSigma0 (w coeff' (upd2 a16 9 10 z (f z)) 1) =
        w coeff' a16 9 - v := by
      rw [hw9 z, hw1 z]; simp only [f, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        w coeff' a16 9 + -z + (-smallSigma0 (b + z) + z + -v) + smallSigma0 (b + z)
            = (z + -z) + (smallSigma0 (b + z) + -smallSigma0 (b + z)) + (w coeff' a16 9 + -v) := by ac_rfl
        _ = w coeff' a16 9 + -v := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
    have hrearr (A B C D E : Word) : A - (B + C + D + E) = A - (B + (C + D) + E) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hrearr, hrearr, hsum x, hsum 0#32]
  · have h9 : i - 7 = i - 16 + 9 := by omega
    have h10 : i - 6 = i - 16 + 10 := by omega
    rw [h9, h10, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 9 10 msb (f msb)) 9 ≠ w coeff' (upd2 a16 9 10 0#32 (f 0#32)) 9
    rw [hw9 msb, hw9 0#32]
    have hclean (W S V : Word) : W - S - (smallSigma0 (b + S) - S + V) = W - smallSigma0 (b + S) - V := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc W + -S + (-smallSigma0 (b + S) + S + -V) = (S + -S) + (W + -smallSigma0 (b + S) + -V) := by ac_rfl
        _ = W + -smallSigma0 (b + S) + -V := by rw [BitVec.add_right_neg, BitVec.zero_add]
    simp only [f]; rw [hclean, hclean, BitVec.add_zero]
    intro heq
    have hs0 : smallSigma0 (b + msb) = smallSigma0 b := by
      have h1 := congrArg (fun u => w coeff' a16 9 - (u + v)) heq
      simp only [BitVec.sub_add_cancel, sub_sub_self_cancel] at h1
      exact h1
    rw [add_msb_eq_xor] at hs0
    exact ne_of_flip_at (smallSigma0_xor_msb_flip13 b).2 hs0
  · have h9 : i - 7 = i - 16 + 9 := by omega
    have h10 : i - 6 = i - 16 + 10 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    rw [h9, h10, h1, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 9 10 msb (f msb)) 1 ≠ w coeff' (upd2 a16 9 10 0#32 (f 0#32)) 1
    rw [hw1 msb, hw1 0#32, BitVec.add_zero, add_msb_eq_xor]
    exact xor_msb_ne b

/-- **Discovery 3b (Unkillable `d=4` `a(i-4)` Cancelled Against `W[i-16]` via Interior Absorber `a(i-14)`)**:
`W[i-15]` is constant (`d=6` killed), BOTH `W[i-7]` and `W[i-16]` are non-constant, yet
`fullRes` is identically constant for all `x : Word`! -/
theorem crossword_d4_via_a_im14 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) (v : Word) :
    ∃ (a : Nat → Word) (f : Word → Word),
      (∀ x : Word,
        fullRes coeff (upd2 a (i - 4) (i - 14) x (f x)) i =
          fullRes coeff (upd2 a (i - 4) (i - 14) 0#32 (f 0#32)) i) ∧
      w coeff (upd2 a (i - 4) (i - 14) msb (f msb)) (i - 7) ≠
        w coeff (upd2 a (i - 4) (i - 14) 0#32 (f 0#32)) (i - 7) ∧
      w coeff (upd2 a (i - 4) (i - 14) msb (f msb)) (i - 16) ≠
        w coeff (upd2 a (i - 4) (i - 14) 0#32 (f 0#32)) (i - 16) := by
  let a : Nat → Word := fun n =>
    if n = i - 8 then 0xfffffffe#32
    else if n = i - 9 then 0xffffffff#32
    else 0#32
  let f : Word → Word := fun x => w coeff (upd a (i - 4) x) (i - 7) + v
  have hw9 (x : Word) : w coeff (upd2 a (i - 4) (i - 14) x (f x)) (i - 7) =
      w coeff (upd a (i - 4) x) (i - 7) :=
    upd2_eq_left_of_not_in_window coeff a (i - 7) (i - 4) (i - 14) (by omega) x (f x)
  have hw0 (x : Word) : w coeff (upd2 a (i - 4) (i - 14) x (f x)) (i - 16) =
      w coeff (upd a (i - 14) 0#32) (i - 16) - f x := by
    rw [upd2_eq_right_of_not_in_window coeff a (i - 16) (i - 4) (i - 14) (by omega) (by omega)]
    have hhist (z : Word) : histAt (upd a (i - 14) z) (i - 16) = { histAt a (i - 16) with x5 := z } := by
      simp only [histAt, upd]
      have h7 : i - 16 + 7 ≠ i - 14 := by omega
      have h6 : i - 16 + 6 ≠ i - 14 := by omega
      have h5 : i - 16 + 5 ≠ i - 14 := by omega
      have h4 : i - 16 + 4 ≠ i - 14 := by omega
      have h3 : i - 16 + 3 ≠ i - 14 := by omega
      have h2 : i - 16 + 2 = i - 14 := by omega
      have h1 : i - 16 + 1 ≠ i - 14 := by omega
      have h0 : i - 16 ≠ i - 14 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_true, ite_false]
    have hnxt (z : Word) : upd a (i - 14) z (i - 16 + 8) = a (i - 16 + 8) := by
      simp only [upd, ite_eq_right (show i - 16 + 8 ≠ i - 14 by omega)]
    simp only [w, hhist, hnxt]
    apply impliedWord_linear_d5_neg (coeff (i - 16)) (histAt a (i - 16)) (a (i - 16 + 8)) (f x)
    · simp only [histAt, a,
        ite_eq_right (show i - 16 + 3 ≠ i - 8 by omega), ite_eq_right (show i - 16 + 3 ≠ i - 9 by omega),
        ite_eq_right (show i - 16 + 7 ≠ i - 8 by omega), ite_eq_left (show i - 16 + 7 = i - 9 by omega),
        ite_eq_right (show i - 16 + 6 ≠ i - 8 by omega), ite_eq_right (show i - 16 + 6 ≠ i - 9 by omega),
        ite_eq_right (show i - 16 + 5 ≠ i - 8 by omega), ite_eq_right (show i - 16 + 5 ≠ i - 9 by omega),
        ite_eq_right (show i - 16 + 4 ≠ i - 8 by omega), ite_eq_right (show i - 16 + 4 ≠ i - 9 by omega)]
      decide
    · simp only [histAt, a,
        ite_eq_right (show i - 16 + 3 ≠ i - 8 by omega), ite_eq_right (show i - 16 + 3 ≠ i - 9 by omega),
        ite_eq_right (show i - 16 + 1 ≠ i - 8 by omega), ite_eq_right (show i - 16 + 1 ≠ i - 9 by omega)]
  have hw9_ne : w coeff (upd a (i - 4) msb) (i - 7) ≠ w coeff (upd a (i - 4) 0#32) (i - 7) := by
    have hhist (z : Word) : histAt (upd a (i - 4) z) (i - 7) = { histAt a (i - 7) with x4 := z } := by
      simp only [histAt, upd]
      have h7 : i - 7 + 7 ≠ i - 4 := by omega
      have h6 : i - 7 + 6 ≠ i - 4 := by omega
      have h5 : i - 7 + 5 ≠ i - 4 := by omega
      have h4 : i - 7 + 4 ≠ i - 4 := by omega
      have h3 : i - 7 + 3 = i - 4 := by omega
      have h2 : i - 7 + 2 ≠ i - 4 := by omega
      have h1 : i - 7 + 1 ≠ i - 4 := by omega
      have h0 : i - 7 ≠ i - 4 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_true, ite_false]
    have hnxt (z : Word) : upd a (i - 4) z (i - 7 + 8) = a (i - 7 + 8) := by
      simp only [upd, ite_eq_right (show i - 7 + 8 ≠ i - 4 by omega)]
    simp only [w, hhist, hnxt]
    have h0m : (0#32 : Word) ^^^ msb = msb := by decide
    have hfl := impliedWord_msb_d4_flip6 (coeff (i - 7)) { histAt a (i - 7) with x4 := 0#32 } (a (i - 7 + 8))
    simpa only [h0m] using ne_of_flip_at hfl.2
  refine ⟨a, f, ?_, ?_, ?_⟩
  · intro x
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff a i (i - 4) (i - 14) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a i (i - 4) (i - 14) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 2) (i - 4) (i - 14) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 2) (i - 4) (i - 14) (by omega) (by omega)]
    have hw1 : w coeff (upd2 a (i - 4) (i - 14) x (f x)) (i - 15) =
        w coeff (upd2 a (i - 4) (i - 14) 0#32 (f 0#32)) (i - 15) := by
      rw [upd2_eq_right_of_not_in_window coeff a (i - 15) (i - 4) (i - 14) (by omega) (by omega),
          upd2_eq_right_of_not_in_window coeff a (i - 15) (i - 4) (i - 14) (by omega) (by omega)]
      have hhist (z : Word) : histAt (upd a (i - 14) z) (i - 15) = { histAt a (i - 15) with x6 := z } := by
        simp only [histAt, upd]
        have h7 : i - 15 + 7 ≠ i - 14 := by omega
        have h6 : i - 15 + 6 ≠ i - 14 := by omega
        have h5 : i - 15 + 5 ≠ i - 14 := by omega
        have h4 : i - 15 + 4 ≠ i - 14 := by omega
        have h3 : i - 15 + 3 ≠ i - 14 := by omega
        have h2 : i - 15 + 2 ≠ i - 14 := by omega
        have h1 : i - 15 + 1 = i - 14 := by omega
        have h0 : i - 15 ≠ i - 14 := by omega
        simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_true, ite_false]
      have hnxt (z : Word) : upd a (i - 14) z (i - 15 + 8) = a (i - 15 + 8) := by
        simp only [upd, ite_eq_right (show i - 15 + 8 ≠ i - 14 by omega)]
      simp only [w, hhist, hnxt]
      have he1 : (histAt a (i - 15)).x4 + ((histAt a (i - 15)).x0 -
          temp2 (histAt a (i - 15)).x1 (histAt a (i - 15)).x2 (histAt a (i - 15)).x3) = 0xffffffff#32 := by
        simp only [histAt, a,
          ite_eq_right (show i - 15 + 3 ≠ i - 8 by omega), ite_eq_right (show i - 15 + 3 ≠ i - 9 by omega),
          ite_eq_left (show i - 15 + 7 = i - 8 by omega),
          ite_eq_right (show i - 15 + 6 ≠ i - 8 by omega), ite_eq_left (show i - 15 + 6 = i - 9 by omega),
          ite_eq_right (show i - 15 + 5 ≠ i - 8 by omega), ite_eq_right (show i - 15 + 5 ≠ i - 9 by omega),
          ite_eq_right (show i - 15 + 4 ≠ i - 8 by omega), ite_eq_right (show i - 15 + 4 ≠ i - 9 by omega)]
        -- temp2 0xffffffff 0 0 = 0xffffffff, so 0 + (0xfffffffe - 0xffffffff) = 0xffffffff!
        decide
      exact (impliedWord_kill_d6 (coeff (i - 15)) (histAt a (i - 15)) (a (i - 15 + 8)) (f x) he1
        (by simp only [histAt, a, ite_eq_right (show i - 15 + 3 ≠ i - 8 by omega),
          ite_eq_right (show i - 15 + 3 ≠ i - 9 by omega),
          ite_eq_right (show i - 15 + 2 ≠ i - 8 by omega),
          ite_eq_right (show i - 15 + 2 ≠ i - 9 by omega)])).trans
        (impliedWord_kill_d6 (coeff (i - 15)) (histAt a (i - 15)) (a (i - 15 + 8)) (f 0#32) he1
        (by simp only [histAt, a, ite_eq_right (show i - 15 + 3 ≠ i - 8 by omega),
          ite_eq_right (show i - 15 + 3 ≠ i - 9 by omega),
          ite_eq_right (show i - 15 + 2 ≠ i - 8 by omega),
          ite_eq_right (show i - 15 + 2 ≠ i - 9 by omega)])).symm
    have hsum (z : Word) :
        w coeff (upd2 a (i - 4) (i - 14) z (f z)) (i - 7) +
          w coeff (upd2 a (i - 4) (i - 14) z (f z)) (i - 16) =
        w coeff (upd a (i - 14) 0#32) (i - 16) - v := by
      rw [hw9 z, hw0 z]
      simp only [f, BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc
        w coeff (upd a (i - 4) z) (i - 7) +
            (w coeff (upd a (i - 14) 0#32) (i - 16) + (-w coeff (upd a (i - 4) z) (i - 7) + -v))
            = (w coeff (upd a (i - 4) z) (i - 7) + -w coeff (upd a (i - 4) z) (i - 7)) +
              (w coeff (upd a (i - 14) 0#32) (i - 16) + -v) := by ac_rfl
        _ = w coeff (upd a (i - 14) 0#32) (i - 16) + -v := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
    have hrearr (A B C D E : Word) : A - (B + C + D + E) = A - (B + D + (C + E)) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hrearr, hrearr, hw1, hsum x, hsum 0#32]
  · rw [hw9 msb, hw9 0#32]; exact hw9_ne
  · rw [hw0 msb, hw0 0#32]
    intro heq
    have hf : f msb = f 0#32 := by
      have h1 := congrArg (fun u => w coeff (upd a (i - 14) 0#32) (i - 16) - u) heq
      have h2 (A B : Word) : A - (A - B) = B := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc A + (-A + B) = (A + -A) + B := by ac_rfl
          _ = B := by rw [BitVec.add_right_neg, BitVec.zero_add]
      simpa only [h2] using h1
    have h3 := congrArg (· - v) hf
    simp only [f, BitVec.add_sub_cancel] at h3
    exact hw9_ne h3

/-- **Discovery 3c (Unkillable `d=4` `a(i-4)` Cancelled Against `W[i]` via Interior Absorber `a(i+2)`)**:
`W[i-2]` is constant (`d=3` killed), BOTH `W[i-7]` and `W[i]` are non-constant, yet
`fullRes` is identically constant for all `x : Word`! -/
theorem crossword_d4_via_a_ip2 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) (v : Word) :
    ∃ (a : Nat → Word) (f : Word → Word),
      (∀ x : Word,
        fullRes coeff (upd2 a (i - 4) (i + 2) x (f x)) i =
          fullRes coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) i) ∧
      w coeff (upd2 a (i - 4) (i + 2) msb (f msb)) (i - 7) ≠
        w coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) (i - 7) ∧
      w coeff (upd2 a (i - 4) (i + 2) msb (f msb)) i ≠
        w coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) i := by
  -- Set a(i+1) = 0xffffffff, all else 0:
  -- In W[i-2]: x1=a(i+4)=0, x2=a(i+3)=0, x4=a(i+1)=0xffffffff=~~~0, x0=a(i+5)=0 => e_{i-2} = 0xffffffff => d=3 KILLED!
  -- In W[i]: x3=a(i+4)=0, x4=a(i+3)=0, x6=a(i+1)=0xffffffff=~~~0, x0=a(i+7)=0 => e_i = 0 => d=5 LINEAR `+a(i+2)`!
  let a : Nat → Word := fun n => if n = i + 1 then 0xffffffff#32 else 0#32
  let f : Word → Word := fun x => w coeff (upd a (i - 4) x) (i - 7) + v
  have hw9 (x : Word) : w coeff (upd2 a (i - 4) (i + 2) x (f x)) (i - 7) =
      w coeff (upd a (i - 4) x) (i - 7) :=
    upd2_eq_left_of_not_in_window coeff a (i - 7) (i - 4) (i + 2) (by omega) x (f x)
  have hwi (x : Word) : w coeff (upd2 a (i - 4) (i + 2) x (f x)) i =
      w coeff (upd a (i + 2) 0#32) i + f x := by
    rw [upd2_eq_right_of_not_in_window coeff a i (i - 4) (i + 2) (by omega) (by omega)]
    have hhist (z : Word) : histAt (upd a (i + 2) z) i = { histAt a i with x5 := z } := by
      simp only [histAt, upd]
      have h7 : i + 7 ≠ i + 2 := by omega
      have h6 : i + 6 ≠ i + 2 := by omega
      have h5 : i + 5 ≠ i + 2 := by omega
      have h4 : i + 4 ≠ i + 2 := by omega
      have h3 : i + 3 ≠ i + 2 := by omega
      have h1 : i + 1 ≠ i + 2 := by omega
      have h0 : i ≠ i + 2 := by omega
      simp only [h7, h6, h5, h4, h3, h1, h0, ite_true, ite_false]
    have hnxt (z : Word) : upd a (i + 2) z (i + 8) = a (i + 8) := by
      simp only [upd, ite_eq_right (show i + 8 ≠ i + 2 by omega)]
    simp only [w, hhist, hnxt]
    apply impliedWord_linear_d5_pos (coeff i) (histAt a i) (a (i + 8)) (f x)
    · simp only [histAt, a,
        ite_eq_right (show i + 3 ≠ i + 1 by omega), ite_eq_right (show i + 7 ≠ i + 1 by omega),
        ite_eq_right (show i + 6 ≠ i + 1 by omega), ite_eq_right (show i + 5 ≠ i + 1 by omega),
        ite_eq_right (show i + 4 ≠ i + 1 by omega)]
      decide
    · simp only [histAt, a, ite_eq_right (show i + 4 ≠ i + 1 by omega),
        ite_eq_right (show i + 3 ≠ i + 1 by omega)]
    · simp only [histAt, a, ite_eq_left rfl, ite_eq_right (show i + 3 ≠ i + 1 by omega)]; decide
  have hw9_ne : w coeff (upd a (i - 4) msb) (i - 7) ≠ w coeff (upd a (i - 4) 0#32) (i - 7) := by
    have hhist (z : Word) : histAt (upd a (i - 4) z) (i - 7) = { histAt a (i - 7) with x4 := z } := by
      simp only [histAt, upd]
      have h7 : i - 7 + 7 ≠ i - 4 := by omega
      have h6 : i - 7 + 6 ≠ i - 4 := by omega
      have h5 : i - 7 + 5 ≠ i - 4 := by omega
      have h4 : i - 7 + 4 ≠ i - 4 := by omega
      have h3 : i - 7 + 3 = i - 4 := by omega
      have h2 : i - 7 + 2 ≠ i - 4 := by omega
      have h1 : i - 7 + 1 ≠ i - 4 := by omega
      have h0 : i - 7 ≠ i - 4 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_true, ite_false]
    have hnxt (z : Word) : upd a (i - 4) z (i - 7 + 8) = a (i - 7 + 8) := by
      simp only [upd, ite_eq_right (show i - 7 + 8 ≠ i - 4 by omega)]
    simp only [w, hhist, hnxt]
    have h0m : (0#32 : Word) ^^^ msb = msb := by decide
    have hfl := impliedWord_msb_d4_flip6 (coeff (i - 7)) { histAt a (i - 7) with x4 := 0#32 } (a (i - 7 + 8))
    simpa only [h0m] using ne_of_flip_at hfl.2
  refine ⟨a, f, ?_, ?_, ?_⟩
  · intro x
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff a (i - 15) (i - 4) (i + 2) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 15) (i - 4) (i + 2) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 16) (i - 4) (i + 2) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 16) (i - 4) (i + 2) (by omega) (by omega)]
    have hw14 : w coeff (upd2 a (i - 4) (i + 2) x (f x)) (i - 2) =
        w coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) (i - 2) := by
      rw [upd2_eq_right_of_not_in_window coeff a (i - 2) (i - 4) (i + 2) (by omega) (by omega),
          upd2_eq_right_of_not_in_window coeff a (i - 2) (i - 4) (i + 2) (by omega) (by omega)]
      have hhist (z : Word) : histAt (upd a (i + 2) z) (i - 2) = { histAt a (i - 2) with x3 := z } := by
        simp only [histAt, upd]
        have h7 : i - 2 + 7 ≠ i + 2 := by omega
        have h6 : i - 2 + 6 ≠ i + 2 := by omega
        have h5 : i - 2 + 5 ≠ i + 2 := by omega
        have h4 : i - 2 + 4 = i + 2 := by omega
        have h3 : i - 2 + 3 ≠ i + 2 := by omega
        have h2 : i - 2 + 2 ≠ i + 2 := by omega
        have h1 : i - 2 + 1 ≠ i + 2 := by omega
        have h0 : i - 2 ≠ i + 2 := by omega
        simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_true, ite_false]
      have hnxt (z : Word) : upd a (i + 2) z (i - 2 + 8) = a (i - 2 + 8) := by
        simp only [upd, ite_eq_right (show i - 2 + 8 ≠ i + 2 by omega)]
      simp only [w, hhist, hnxt]
      have h12 : (histAt a (i - 2)).x1 = (histAt a (i - 2)).x2 := by
        simp only [histAt, a, ite_eq_right (show i - 2 + 6 ≠ i + 1 by omega),
          ite_eq_right (show i - 2 + 5 ≠ i + 1 by omega)]
      have h42 : (histAt a (i - 2)).x4 = ~~~(histAt a (i - 2)).x2 := by
        simp only [histAt, a, ite_eq_left (show i - 2 + 3 = i + 1 by omega),
          ite_eq_right (show i - 2 + 5 ≠ i + 1 by omega)]; decide
      have he14 : (histAt a (i - 2)).x4 + ((histAt a (i - 2)).x0 -
          (bigSigma0 (histAt a (i - 2)).x1 + (histAt a (i - 2)).x1)) = 0xffffffff#32 := by
        simp only [histAt, a, ite_eq_left (show i - 2 + 3 = i + 1 by omega),
          ite_eq_right (show i - 2 + 7 ≠ i + 1 by omega),
          ite_eq_right (show i - 2 + 6 ≠ i + 1 by omega)]; decide
      exact (impliedWord_kill_d3 (coeff (i - 2)) (histAt a (i - 2)) (a (i - 2 + 8)) (f x) h12 h42 he14).trans
        (impliedWord_kill_d3 (coeff (i - 2)) (histAt a (i - 2)) (a (i - 2 + 8)) (f 0#32) h12 h42 he14).symm
    have hdiff (z : Word) :
        w coeff (upd2 a (i - 4) (i + 2) z (f z)) i - w coeff (upd2 a (i - 4) (i + 2) z (f z)) (i - 7) =
        w coeff (upd a (i + 2) 0#32) i + v := by
      rw [hwi z, hw9 z]
      simp only [f, BitVec.sub_eq_add_neg]
      calc
        w coeff (upd a (i + 2) 0#32) i + (w coeff (upd a (i - 4) z) (i - 7) + v) + -w coeff (upd a (i - 4) z) (i - 7)
            = (w coeff (upd a (i - 4) z) (i - 7) + -w coeff (upd a (i - 4) z) (i - 7)) +
              (w coeff (upd a (i + 2) 0#32) i + v) := by ac_rfl
        _ = w coeff (upd a (i + 2) 0#32) i + v := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hrearr (A B C D E : Word) : A - (B + C + D + E) = (A - C) - (B + D + E) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hrearr, hrearr, hw14, hdiff x, hdiff 0#32]
  · rw [hw9 msb, hw9 0#32]; exact hw9_ne
  · rw [hwi msb, hwi 0#32]
    intro heq
    have h1 := congrArg (fun u => u - w coeff (upd a (i + 2) 0#32) i - v) heq
    simp only [f, BitVec.add_comm (w coeff (upd a (i + 2) 0#32) i), BitVec.add_sub_cancel] at h1
    exact hw9_ne h1

/-- **Discovery 3d (Triple-Overlap `a(i+1)` Cancelled by Interior Linear Absorber `a(i-6)`)**:
`W[i]` and `W[i-7]` cancel `a(i+1)` directly while `a(i-6)` absorbs `-smallSigma1(W[i-2](x))`
via `W[i-7]`. ALL THREE words `W[i]`, `W[i-2]`, `W[i-7]` are simultaneously non-constant! -/
theorem crossword_triple_a_ip1_via_a_im6 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) (v : Word) :
    ∃ (a : Nat → Word) (f : Word → Word),
      (∀ x : Word,
        fullRes coeff (upd2 a (i + 1) (i - 6) x (f x)) i =
          fullRes coeff (upd2 a (i + 1) (i - 6) 0#32 (f 0#32)) i) ∧
      w coeff (upd2 a (i + 1) (i - 6) msb (f msb)) i ≠
        w coeff (upd2 a (i + 1) (i - 6) 0#32 (f 0#32)) i ∧
      w coeff (upd2 a (i + 1) (i - 6) msb (f msb)) (i - 2) ≠
        w coeff (upd2 a (i + 1) (i - 6) 0#32 (f 0#32)) (i - 2) ∧
      w coeff (upd2 a (i + 1) (i - 6) msb (f msb)) (i - 7) ≠
        w coeff (upd2 a (i + 1) (i - 6) 0#32 (f 0#32)) (i - 7) := by
  let a16 : Nat → Word := fun k =>
    if k = 18 then 0xffffffff#32 else if k = 23 then 0xffffffff#32 else 0#32
  let coeff' : Nat → Word := fun j => coeff (i - 16 + j)
  let f : Word → Word := fun x => smallSigma1 (w coeff' (upd a16 17 x) 14) + v
  have hw16 (x : Word) : w coeff' (upd2 a16 17 10 x (f x)) 16 = w coeff' (upd a16 17 x) 16 :=
    upd2_eq_left_of_not_in_window coeff' a16 16 17 10 (by omega) x (f x)
  have hw14 (x : Word) : w coeff' (upd2 a16 17 10 x (f x)) 14 = w coeff' (upd a16 17 x) 14 :=
    upd2_eq_left_of_not_in_window coeff' a16 14 17 10 (by omega) x (f x)
  have hw9 (x : Word) : w coeff' (upd2 a16 17 10 x (f x)) 9 = w coeff' (upd a16 17 x) 9 - f x := by
    have hhist : histAt (upd2 a16 17 10 x (f x)) 9 = { histAt (upd a16 17 x) 9 with x6 := f x } := by
      simp [histAt, upd2, upd]
    have hnxt : upd2 a16 17 10 x (f x) 17 = upd a16 17 x 17 := by simp [upd2, upd]
    have h0 : { histAt (upd a16 17 x) 9 with x6 := 0#32 } = histAt (upd a16 17 x) 9 := by
      simp [histAt, upd, a16]
    simp only [w, hhist, hnxt]
    have hlin := impliedWord_linear_d6_neg (coeff' 9) (histAt (upd a16 17 x) 9) (upd a16 17 x 17) (f x)
      (by simp [histAt, upd, a16]; decide) (by simp [histAt, upd, a16])
    rwa [h0] at hlin
  have hcancel (x : Word) :
      w coeff' (upd a16 17 x) 16 - w coeff' (upd a16 17 x) 9 =
      w coeff' (upd a16 17 0#32) 16 - w coeff' (upd a16 17 0#32) 9 :=
    a_ip1_w_i_minus_w_im7_cancel coeff' a16 16 (by omega) (by decide) (by decide) x
  have hw14_fl :
      (w coeff' (upd a16 17 msb) 14).setWidth 6 = (w coeff' (upd a16 17 0#32) 14).setWidth 6 ∧
      (w coeff' (upd a16 17 msb) 14).getLsbD 6 = !(w coeff' (upd a16 17 0#32) 14).getLsbD 6 := by
    have hhist (z : Word) : histAt (upd a16 17 z) 14 = { histAt a16 14 with x4 := z } := by simp [histAt, upd]
    have hnxt (z : Word) : upd a16 17 z 22 = a16 22 := by simp [upd]
    simp only [w, hhist, hnxt]
    have h0m : (0#32 : Word) ^^^ msb = msb := by decide
    simpa only [h0m] using impliedWord_msb_d4_flip6 (coeff' 14) { histAt a16 14 with x4 := 0#32 } (a16 22)
  have hw9_base : w coeff' (upd a16 17 msb) 9 = w coeff' (upd a16 17 0#32) 9 ^^^ msb := by
    have hhist (z : Word) : histAt (upd a16 17 z) 9 = histAt a16 9 := by simp [histAt, upd]
    have hn1 : upd a16 17 msb 17 = 0#32 ^^^ msb := by simp [upd]
    have hn0 : upd a16 17 0#32 17 = 0#32 := by simp [upd]
    simp only [w, hhist, hn1, hn0]
    exact impliedWord_msb_d_neg1 (coeff' 9) (histAt a16 9) 0#32
  refine ⟨shiftBack (i - 16) a16, f, ?_, ?_, ?_, ?_⟩
  · intro x
    have h17 : i + 1 = i - 16 + 17 := by omega
    have h10 : i - 6 = i - 16 + 10 := by omega
    rw [h17, h10, fullRes_shiftBack_upd2 coeff a16 i hi, fullRes_shiftBack_upd2 coeff a16 i hi]
    change fullRes coeff' (upd2 a16 17 10 x (f x)) 16 = fullRes coeff' (upd2 a16 17 10 0#32 (f 0#32)) 16
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff' a16 1 17 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 1 17 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 0 17 10 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 0 17 10 (by omega) (by omega)]
    rw [hw16 x, hw16 0#32, hw14 x, hw14 0#32, hw9 x, hw9 0#32]
    have halg (W1 S1 W9 V D E : Word) : W1 - (S1 + (W9 - (S1 + V)) + D + E) = (W1 - W9) + V - (D + E) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc W1 + (-S1 + (-W9 + (S1 + V)) + -D + -E) = (S1 + -S1) + ((W1 + -W9) + V + (-D + -E)) := by ac_rfl
        _ = (W1 + -W9) + V + (-D + -E) := by rw [BitVec.add_right_neg, BitVec.zero_add]
    simp only [f]
    rw [halg, halg, hcancel x]
  · have h17 : i + 1 = i - 16 + 17 := by omega
    have h10 : i - 6 = i - 16 + 10 := by omega
    have h16 : i = i - 16 + 16 := by omega
    conv =>
      lhs
      rw [h17, h10]
      arg 3
      rw [h16]
    conv =>
      rhs
      rw [h17, h10]
      arg 3
      rw [h16]
    rw [w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 17 10 msb (f msb)) 16 ≠ w coeff' (upd2 a16 17 10 0#32 (f 0#32)) 16
    rw [hw16 msb, hw16 0#32]
    intro heq
    have hc := hcancel msb; rw [heq] at hc
    have hw9eq : w coeff' (upd a16 17 msb) 9 = w coeff' (upd a16 17 0#32) 9 := by
      simpa only [sub_sub_self_cancel] using congrArg (fun u => w coeff' (upd a16 17 0#32) 16 - u) hc
    rw [hw9_base] at hw9eq
    exact xor_msb_ne _ hw9eq
  · have h17 : i + 1 = i - 16 + 17 := by omega
    have h10 : i - 6 = i - 16 + 10 := by omega
    have h14 : i - 2 = i - 16 + 14 := by omega
    rw [h17, h10, h14, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 17 10 msb (f msb)) 14 ≠ w coeff' (upd2 a16 17 10 0#32 (f 0#32)) 14
    rw [hw14 msb, hw14 0#32]
    exact ne_of_flip_at hw14_fl.2
  · have h17 : i + 1 = i - 16 + 17 := by omega
    have h10 : i - 6 = i - 16 + 10 := by omega
    have h9 : i - 7 = i - 16 + 9 := by omega
    rw [h17, h10, h9, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 17 10 msb (f msb)) 9 ≠ w coeff' (upd2 a16 17 10 0#32 (f 0#32)) 9
    rw [hw9 msb, hw9 0#32, hw9_base]
    intro heq
    have hs1_eq : smallSigma1 (w coeff' (upd a16 17 msb) 14) = smallSigma1 (w coeff' (upd a16 17 0#32) 14) ^^^ msb := by
      simp only [f] at heq
      rw [← add_msb_eq_xor] at heq ⊢
      have h1 := congrArg (fun u => w coeff' (upd a16 17 0#32) 9 + msb - u - v) heq
      have hL (W S V : Word) : W + msb - (W + msb - (S + V)) - V = S := by
        rw [sub_sub_self_cancel, BitVec.add_sub_cancel]
      have hR (W S V : Word) : W + msb - (W - (S + V)) - V = S + msb := by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc W + msb + (-W + (S + V)) + -V = (W + -W) + (V + -V) + (S + msb) := by ac_rfl
          _ = S + msb := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
      rwa [hL, hR] at h1
    have hxor : smallSigma1 (w coeff' (upd a16 17 msb) 14 ^^^ w coeff' (upd a16 17 0#32) 14) = msb := by
      rw [smallSigma1_xor, hs1_eq]
      calc smallSigma1 (w coeff' (upd a16 17 0#32) 14) ^^^ msb ^^^ smallSigma1 (w coeff' (upd a16 17 0#32) 14)
          = (smallSigma1 (w coeff' (upd a16 17 0#32) 14) ^^^ smallSigma1 (w coeff' (upd a16 17 0#32) 14)) ^^^ msb := by ac_rfl
        _ = msb := by rw [BitVec.xor_self, BitVec.zero_xor]
    have hdiff : w coeff' (upd a16 17 msb) 14 ^^^ w coeff' (upd a16 17 0#32) 14 = 0xc6eeaad6#32 := by
      have := congrArg smallSigma1Inv hxor
      rwa [inv_smallSigma1, smallSigma1Inv_msb] at this
    have hb1 : (w coeff' (upd a16 17 msb) 14 ^^^ w coeff' (upd a16 17 0#32) 14).getLsbD 1 = false := by
      rw [BitVec.getLsbD_xor, getLsbD_eq_of_setWidth (by omega : 1 < 6) hw14_fl.1, Bool.xor_self]
    rw [hdiff, show (0xc6eeaad6#32 : Word).getLsbD 1 = true by decide] at hb1
    exact Bool.noConfusion hb1

/-- **Discovery 4a (`s0`-Bijective Absorber `a(i-15)` Cancelling `s0(W[i-15]) + W[i-16]` on `a(i-8)`)**:
Even though `a(i-15)` is NOT single-variable killable in `fullRes`, killing it at `d=6` in `W[i-16]`
turns `a(i-15)` into a GF(2)-bijective absorber `-smallSigma0(b - a(i-15))` that cancels `a(i-8)`'s
overlap `s0(W[i-15]) + W[i-16]` identically while BOTH `W[i-15]` and `W[i-16]` remain non-constant! -/
theorem crossword_a_im8_via_s0inv_a_im15 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) (v : Word) :
    ∃ (a : Nat → Word) (f : Word → Word),
      (∀ x : Word,
        fullRes coeff (upd2 a (i - 8) (i - 15) x (f x)) i =
          fullRes coeff (upd2 a (i - 8) (i - 15) 0#32 (f 0#32)) i) ∧
      w coeff (upd2 a (i - 8) (i - 15) msb (f msb)) (i - 15) ≠
        w coeff (upd2 a (i - 8) (i - 15) 0#32 (f 0#32)) (i - 15) ∧
      w coeff (upd2 a (i - 8) (i - 15) msb (f msb)) (i - 16) ≠
        w coeff (upd2 a (i - 8) (i - 15) 0#32 (f 0#32)) (i - 16) := by
  let a16 : Nat → Word := fun k => if k = 7 then 0xffffffff#32 else 0#32
  let coeff' : Nat → Word := fun j => coeff (i - 16 + j)
  let f : Word → Word := fun x => w coeff' (upd a16 8 x) 1 - smallSigma0Inv (v - x)
  have hw0 (x : Word) : w coeff' (upd2 a16 8 1 x (f x)) 0 = w coeff' (upd a16 8 0#32) 0 + x := by
    have hhist : histAt (upd2 a16 8 1 x (f x)) 0 = { histAt a16 0 with x6 := f x } := by simp [histAt, upd2, upd]
    have hnxt : upd2 a16 8 1 x (f x) 8 = x := by simp [upd2, upd]
    have h0 : { histAt a16 0 with x6 := 0#32 } = histAt (upd a16 8 0#32) 0 := by simp [histAt, upd, a16]
    have hn0 : upd a16 8 0#32 8 = 0#32 := by simp [upd]
    simp only [w, hhist, hnxt, hn0]
    rw [impliedWord_kill_d6 (coeff' 0) (histAt a16 0) x (f x) (by decide) rfl, h0]
    simp only [impliedWord, BitVec.sub_eq_add_neg, BitVec.zero_add]; ac_rfl
  have hw1 (x : Word) : w coeff' (upd2 a16 8 1 x (f x)) 1 = smallSigma0Inv (v - x) := by
    have hhist : histAt (upd2 a16 8 1 x (f x)) 1 = { histAt (upd a16 8 x) 1 with x7 := f x } := by
      simp [histAt, upd2, upd]
    have hnxt : upd2 a16 8 1 x (f x) 9 = upd a16 8 x 9 := by simp [upd2, upd]
    have h0 : { histAt (upd a16 8 x) 1 with x7 := 0#32 } = histAt (upd a16 8 x) 1 := by simp [histAt, upd, a16]
    simp only [w, hhist, hnxt]
    rw [impliedWord_oldest (coeff' 1) (histAt (upd a16 8 x) 1) (upd a16 8 x 9) (f x), h0]
    exact sub_sub_self_cancel (w coeff' (upd a16 8 x) 1) (smallSigma0Inv (v - x))
  refine ⟨shiftBack (i - 16) a16, f, ?_, ?_, ?_⟩
  · intro x
    have h8 : i - 8 = i - 16 + 8 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    rw [h8, h1, fullRes_shiftBack_upd2 coeff a16 i hi, fullRes_shiftBack_upd2 coeff a16 i hi]
    change fullRes coeff' (upd2 a16 8 1 x (f x)) 16 = fullRes coeff' (upd2 a16 8 1 0#32 (f 0#32)) 16
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff' a16 16 8 1 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 16 8 1 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 14 8 1 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 14 8 1 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 9 8 1 (by omega) (by omega),
        upd2_eq_of_not_in_window coeff' a16 9 8 1 (by omega) (by omega)]
    have hsum (z : Word) : smallSigma0 (w coeff' (upd2 a16 8 1 z (f z)) 1) + w coeff' (upd2 a16 8 1 z (f z)) 0 =
        v + w coeff' (upd a16 8 0#32) 0 := by
      rw [hw1 z, smallSigma0_inv, hw0 z]; simp only [BitVec.sub_eq_add_neg]
      calc v + -z + (w coeff' (upd a16 8 0#32) 0 + z) = (z + -z) + (v + w coeff' (upd a16 8 0#32) 0) := by ac_rfl
        _ = v + w coeff' (upd a16 8 0#32) 0 := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hrearr (A B C D E : Word) : A - (B + C + D + E) = A - (B + C + (D + E)) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    rw [hrearr, hrearr, hsum x, hsum 0#32]
  · have h8 : i - 8 = i - 16 + 8 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    rw [h8, h1, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 8 1 msb (f msb)) 1 ≠ w coeff' (upd2 a16 8 1 0#32 (f 0#32)) 1
    rw [hw1 msb, hw1 0#32]
    intro heq
    have hs := congrArg smallSigma0 heq
    rw [smallSigma0_inv, smallSigma0_inv, BitVec.sub_zero, sub_msb_eq_xor] at hs
    exact xor_msb_ne v hs
  · have h8 : i - 8 = i - 16 + 8 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    have h0 : i - 16 = i - 16 + 0 := by omega
    conv =>
      lhs
      rw [h8, h1]
      arg 3
      rw [h0]
    conv =>
      rhs
      rw [h8, h1]
      arg 3
      rw [h0]
    rw [w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 8 1 msb (f msb)) 0 ≠ w coeff' (upd2 a16 8 1 0#32 (f 0#32)) 0
    rw [hw0 msb, hw0 0#32, BitVec.add_zero, add_msb_eq_xor]
    exact xor_msb_ne _

/-- **Discovery 4b (4-of-5 Non-Constant Words Cross-Sigma Cancellation `(a(i+1), a(i-15))`)**:
With `W[i] - W[i-7]` cancelling `a(i+1)` directly and `a(i-15)` acting as an `s0`-bijective
absorber (killed in `W[i-16]`), **FOUR OF THE FIVE SCHEDULE WORDS**
(`W[i]`, `W[i-2]`, `W[i-7]`, `W[i-15]`) are ALL simultaneously non-constant while `fullRes`
is 100% identically constant! -/
theorem crossword_4of5_a_ip1_via_s0inv_a_im15 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) (v : Word) :
    ∃ (a : Nat → Word) (f : Word → Word),
      (∀ x : Word,
        fullRes coeff (upd2 a (i + 1) (i - 15) x (f x)) i =
          fullRes coeff (upd2 a (i + 1) (i - 15) 0#32 (f 0#32)) i) ∧
      w coeff (upd2 a (i + 1) (i - 15) msb (f msb)) i ≠
        w coeff (upd2 a (i + 1) (i - 15) 0#32 (f 0#32)) i ∧
      w coeff (upd2 a (i + 1) (i - 15) msb (f msb)) (i - 2) ≠
        w coeff (upd2 a (i + 1) (i - 15) 0#32 (f 0#32)) (i - 2) ∧
      w coeff (upd2 a (i + 1) (i - 15) msb (f msb)) (i - 7) ≠
        w coeff (upd2 a (i + 1) (i - 15) 0#32 (f 0#32)) (i - 7) ∧
      w coeff (upd2 a (i + 1) (i - 15) msb (f msb)) (i - 15) ≠
        w coeff (upd2 a (i + 1) (i - 15) 0#32 (f 0#32)) (i - 15) := by
  let a16 : Nat → Word := fun k =>
    if k = 7 then 0xffffffff#32 else if k = 18 then 0xffffffff#32 else if k = 23 then 0xffffffff#32 else 0#32
  let coeff' : Nat → Word := fun j => coeff (i - 16 + j)
  let f : Word → Word := fun x =>
    w coeff' a16 1 - smallSigma0Inv (v - smallSigma1 (w coeff' (upd a16 17 x) 14))
  have hw16 (x : Word) : w coeff' (upd2 a16 17 1 x (f x)) 16 = w coeff' (upd a16 17 x) 16 :=
    upd2_eq_left_of_not_in_window coeff' a16 16 17 1 (by omega) x (f x)
  have hw14 (x : Word) : w coeff' (upd2 a16 17 1 x (f x)) 14 = w coeff' (upd a16 17 x) 14 :=
    upd2_eq_left_of_not_in_window coeff' a16 14 17 1 (by omega) x (f x)
  have hw9 (x : Word) : w coeff' (upd2 a16 17 1 x (f x)) 9 = w coeff' (upd a16 17 x) 9 :=
    upd2_eq_left_of_not_in_window coeff' a16 9 17 1 (by omega) x (f x)
  have hw1 (x : Word) : w coeff' (upd2 a16 17 1 x (f x)) 1 =
      smallSigma0Inv (v - smallSigma1 (w coeff' (upd a16 17 x) 14)) := by
    rw [upd2_eq_right_of_not_in_window coeff' a16 1 17 1 (by omega) (by omega)]
    have hhist : histAt (upd a16 1 (f x)) 1 = { histAt a16 1 with x7 := f x } := by simp [histAt, upd]
    have hnxt : upd a16 1 (f x) 9 = a16 9 := by simp [upd]
    have h0 : { histAt a16 1 with x7 := 0#32 } = histAt a16 1 := by simp [histAt, a16]
    simp only [w, hhist, hnxt]
    rw [impliedWord_oldest (coeff' 1) (histAt a16 1) (a16 9) (f x), h0]
    exact sub_sub_self_cancel (w coeff' a16 1) _
  have hcancel (x : Word) :
      w coeff' (upd a16 17 x) 16 - w coeff' (upd a16 17 x) 9 =
      w coeff' (upd a16 17 0#32) 16 - w coeff' (upd a16 17 0#32) 9 :=
    a_ip1_w_i_minus_w_im7_cancel coeff' a16 16 (by omega) (by decide) (by decide) x
  have hw14_ne : w coeff' (upd a16 17 msb) 14 ≠ w coeff' (upd a16 17 0#32) 14 := by
    have hhist (z : Word) : histAt (upd a16 17 z) 14 = { histAt a16 14 with x4 := z } := by simp [histAt, upd]
    have hnxt (z : Word) : upd a16 17 z 22 = a16 22 := by simp [upd]
    simp only [w, hhist, hnxt]
    have h0m : (0#32 : Word) ^^^ msb = msb := by decide
    simpa only [h0m] using ne_of_flip_at (impliedWord_msb_d4_flip6 (coeff' 14) { histAt a16 14 with x4 := 0#32 } (a16 22)).2
  have hw9_ne : w coeff' (upd a16 17 msb) 9 ≠ w coeff' (upd a16 17 0#32) 9 := by
    have hhist (z : Word) : histAt (upd a16 17 z) 9 = histAt a16 9 := by simp [histAt, upd]
    have hn1 : upd a16 17 msb 17 = 0#32 ^^^ msb := by simp [upd]
    have hn0 : upd a16 17 0#32 17 = 0#32 := by simp [upd]
    simp only [w, hhist, hn1, hn0, impliedWord_msb_d_neg1]
    exact xor_msb_ne _
  refine ⟨shiftBack (i - 16) a16, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h17 : i + 1 = i - 16 + 17 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    rw [h17, h1, fullRes_shiftBack_upd2 coeff a16 i hi, fullRes_shiftBack_upd2 coeff a16 i hi]
    change fullRes coeff' (upd2 a16 17 1 x (f x)) 16 = fullRes coeff' (upd2 a16 17 1 0#32 (f 0#32)) 16
    unfold fullRes
    rw [hw16 x, hw16 0#32, hw14 x, hw14 0#32, hw9 x, hw9 0#32, hw1 x, hw1 0#32,
        smallSigma0_inv, smallSigma0_inv]
    have hw0 : w coeff' (upd2 a16 17 1 x (f x)) 0 = w coeff' (upd2 a16 17 1 0#32 (f 0#32)) 0 := by
      rw [upd2_eq_right_of_not_in_window coeff' a16 0 17 1 (by omega) (by omega),
          upd2_eq_right_of_not_in_window coeff' a16 0 17 1 (by omega) (by omega)]
      have hhist (z : Word) : histAt (upd a16 1 z) 0 = { histAt a16 0 with x6 := z } := by simp [histAt, upd]
      have hnxt (z : Word) : upd a16 1 z 8 = a16 8 := by simp [upd]
      simp only [w, hhist, hnxt]
      exact (impliedWord_kill_d6 (coeff' 0) (histAt a16 0) (a16 8) (f x) (by decide) rfl).trans
        (impliedWord_kill_d6 (coeff' 0) (histAt a16 0) (a16 8) (f 0#32) (by decide) rfl).symm
    have halg (W1 S1 W9 V W0 : Word) : W1 - (S1 + W9 + (V - S1) + W0) = (W1 - W9) - (V + W0) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc W1 + (-S1 + -W9 + (-V + S1) + -W0) = (S1 + -S1) + ((W1 + -W9) + (-V + -W0)) := by ac_rfl
        _ = (W1 + -W9) + (-V + -W0) := by rw [BitVec.add_right_neg, BitVec.zero_add]
    rw [halg, halg, hcancel x, hw0]
  · have h17 : i + 1 = i - 16 + 17 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    have h16 : i = i - 16 + 16 := by omega
    conv =>
      lhs
      rw [h17, h1]
      arg 3
      rw [h16]
    conv =>
      rhs
      rw [h17, h1]
      arg 3
      rw [h16]
    rw [w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 17 1 msb (f msb)) 16 ≠ w coeff' (upd2 a16 17 1 0#32 (f 0#32)) 16
    rw [hw16 msb, hw16 0#32]
    intro heq
    have hc := hcancel msb; rw [heq] at hc
    exact hw9_ne (by simpa only [sub_sub_self_cancel] using congrArg (fun u => w coeff' (upd a16 17 0#32) 16 - u) hc)
  · have h17 : i + 1 = i - 16 + 17 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    have h14 : i - 2 = i - 16 + 14 := by omega
    rw [h17, h1, h14, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 17 1 msb (f msb)) 14 ≠ w coeff' (upd2 a16 17 1 0#32 (f 0#32)) 14
    rw [hw14 msb, hw14 0#32]; exact hw14_ne
  · have h17 : i + 1 = i - 16 + 17 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    have h9 : i - 7 = i - 16 + 9 := by omega
    rw [h17, h1, h9, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 17 1 msb (f msb)) 9 ≠ w coeff' (upd2 a16 17 1 0#32 (f 0#32)) 9
    rw [hw9 msb, hw9 0#32]; exact hw9_ne
  · have h17 : i + 1 = i - 16 + 17 := by omega
    have h1 : i - 15 = i - 16 + 1 := by omega
    rw [h17, h1, w_shiftBack_upd2, w_shiftBack_upd2]
    change w coeff' (upd2 a16 17 1 msb (f msb)) 1 ≠ w coeff' (upd2 a16 17 1 0#32 (f 0#32)) 1
    rw [hw1 msb, hw1 0#32]
    intro heq
    have hs0 := congrArg smallSigma0 heq
    rw [smallSigma0_inv, smallSigma0_inv] at hs0
    have hs1 : smallSigma1 (w coeff' (upd a16 17 msb) 14) = smallSigma1 (w coeff' (upd a16 17 0#32) 14) := by
      simpa only [sub_sub_self_cancel] using congrArg (fun u => v - u) hs0
    have hw := congrArg smallSigma1Inv hs1
    rw [inv_smallSigma1, inv_smallSigma1] at hw
    exact hw14_ne hw

/-- **Discovery 4c (`s1`-Bijective Absorber `a(i+2)` Cancelling `W[i-7]` Through `smallSigma1(W[i-2])`)**:
Killing `a(i+2)` at `d=5` in `W[i]` (`e_i = 0, a(i+4) = a(i+3) = a(i+1) = 0`) and linearizing it
at `d=3` in `W[i-2]` (`e_{i-2} = 0xffffffff`) turns `a(i+2)` into a `smallSigma1`-bijective
absorber that cancels `W[i-7]` (`a(i-4)`) directly against `s1(W[i-2])`! -/
theorem crossword_d4_via_s1inv_a_ip2 (coeff : Nat → Word) (i : Nat) (hi : 16 ≤ i) (v : Word) :
    ∃ (a : Nat → Word) (f : Word → Word),
      (∀ x : Word,
        fullRes coeff (upd2 a (i - 4) (i + 2) x (f x)) i =
          fullRes coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) i) ∧
      w coeff (upd2 a (i - 4) (i + 2) msb (f msb)) (i - 7) ≠
        w coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) (i - 7) ∧
      w coeff (upd2 a (i - 4) (i + 2) msb (f msb)) (i - 2) ≠
        w coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) (i - 2) := by
  -- Set a(i+5) = 0xffffffff (so e_{i-2} = 0xffffffff, while in W[i]: x2 = a(i+5) = 0xffffffff,
  -- temp2 0 0xffffffff 0 = 0 => e_i = 0, and x3=x4=x6=0 => d=5 KILLED in W[i]!).
  let a : Nat → Word := fun n => if n = i + 5 then 0xffffffff#32 else 0#32
  let f : Word → Word := fun x =>
    w coeff (upd a (i + 2) 0#32) (i - 2) - smallSigma1Inv (v - w coeff (upd a (i - 4) x) (i - 7))
  have hw9 (x : Word) : w coeff (upd2 a (i - 4) (i + 2) x (f x)) (i - 7) = w coeff (upd a (i - 4) x) (i - 7) :=
    upd2_eq_left_of_not_in_window coeff a (i - 7) (i - 4) (i + 2) (by omega) x (f x)
  have hw14 (x : Word) : w coeff (upd2 a (i - 4) (i + 2) x (f x)) (i - 2) =
      smallSigma1Inv (v - w coeff (upd a (i - 4) x) (i - 7)) := by
    rw [upd2_eq_right_of_not_in_window coeff a (i - 2) (i - 4) (i + 2) (by omega) (by omega)]
    have hhist (z : Word) : histAt (upd a (i + 2) z) (i - 2) = { histAt a (i - 2) with x3 := z } := by
      simp only [histAt, upd]
      have h7 : i - 2 + 7 ≠ i + 2 := by omega
      have h6 : i - 2 + 6 ≠ i + 2 := by omega
      have h5 : i - 2 + 5 ≠ i + 2 := by omega
      have h4 : i - 2 + 4 = i + 2 := by omega
      have h3 : i - 2 + 3 ≠ i + 2 := by omega
      have h2 : i - 2 + 2 ≠ i + 2 := by omega
      have h1 : i - 2 + 1 ≠ i + 2 := by omega
      have h0 : i - 2 ≠ i + 2 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_true, ite_false]
    have hnxt (z : Word) : upd a (i + 2) z (i - 2 + 8) = a (i - 2 + 8) := by
      simp only [upd, ite_eq_right (show i - 2 + 8 ≠ i + 2 by omega)]
    have hlin : w coeff (upd a (i + 2) (f x)) (i - 2) = w coeff (upd a (i + 2) 0#32) (i - 2) - f x := by
      simp only [w, hhist, hnxt]
      apply impliedWord_linear_d3_neg (coeff (i - 2)) (histAt a (i - 2)) (a (i - 2 + 8)) (f x)
      · simp only [histAt, a, ite_eq_right (show i - 2 + 6 ≠ i + 5 by omega),
          ite_eq_right (show i - 2 + 5 ≠ i + 5 by omega)]
      · simp only [histAt, a, ite_eq_right (show i - 2 + 5 ≠ i + 5 by omega),
          ite_eq_right (show i - 2 + 3 ≠ i + 5 by omega)]
      · simp only [histAt, a, ite_eq_right (show i - 2 + 3 ≠ i + 5 by omega),
          ite_eq_left (show i - 2 + 7 = i + 5 by omega),
          ite_eq_right (show i - 2 + 6 ≠ i + 5 by omega)]; decide
    rw [hlin]
    simp only [f, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      w coeff (upd a (i + 2) 0#32) (i - 2) +
          (-w coeff (upd a (i + 2) 0#32) (i - 2) + smallSigma1Inv (v + -w coeff (upd a (i - 4) x) (i - 7)))
          = (w coeff (upd a (i + 2) 0#32) (i - 2) + -w coeff (upd a (i + 2) 0#32) (i - 2)) +
              smallSigma1Inv (v + -w coeff (upd a (i - 4) x) (i - 7)) := by ac_rfl
      _ = smallSigma1Inv (v + -w coeff (upd a (i - 4) x) (i - 7)) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
  have hw9_ne : w coeff (upd a (i - 4) msb) (i - 7) ≠ w coeff (upd a (i - 4) 0#32) (i - 7) := by
    have hhist (z : Word) : histAt (upd a (i - 4) z) (i - 7) = { histAt a (i - 7) with x4 := z } := by
      simp only [histAt, upd]
      have h7 : i - 7 + 7 ≠ i - 4 := by omega
      have h6 : i - 7 + 6 ≠ i - 4 := by omega
      have h5 : i - 7 + 5 ≠ i - 4 := by omega
      have h4 : i - 7 + 4 ≠ i - 4 := by omega
      have h3 : i - 7 + 3 = i - 4 := by omega
      have h2 : i - 7 + 2 ≠ i - 4 := by omega
      have h1 : i - 7 + 1 ≠ i - 4 := by omega
      have h0 : i - 7 ≠ i - 4 := by omega
      simp only [h7, h6, h5, h4, h3, h2, h1, h0, ite_true, ite_false]
    have hnxt (z : Word) : upd a (i - 4) z (i - 7 + 8) = a (i - 7 + 8) := by
      simp only [upd, ite_eq_right (show i - 7 + 8 ≠ i - 4 by omega)]
    simp only [w, hhist, hnxt]
    have h0m : (0#32 : Word) ^^^ msb = msb := by decide
    have hfl := impliedWord_msb_d4_flip6 (coeff (i - 7)) { histAt a (i - 7) with x4 := 0#32 } (a (i - 7 + 8))
    simpa only [h0m] using ne_of_flip_at hfl.2
  refine ⟨a, f, ?_, ?_, ?_⟩
  · intro x
    unfold fullRes
    rw [upd2_eq_of_not_in_window coeff a (i - 15) (i - 4) (i + 2) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 15) (i - 4) (i + 2) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 16) (i - 4) (i + 2) (by omega) (by omega),
        upd2_eq_of_not_in_window coeff a (i - 16) (i - 4) (i + 2) (by omega) (by omega)]
    have hwi : w coeff (upd2 a (i - 4) (i + 2) x (f x)) i =
        w coeff (upd2 a (i - 4) (i + 2) 0#32 (f 0#32)) i := by
      rw [upd2_eq_right_of_not_in_window coeff a i (i - 4) (i + 2) (by omega) (by omega),
          upd2_eq_right_of_not_in_window coeff a i (i - 4) (i + 2) (by omega) (by omega)]
      have hhist (z : Word) : histAt (upd a (i + 2) z) i = { histAt a i with x5 := z } := by
        simp only [histAt, upd]
        have h7 : i + 7 ≠ i + 2 := by omega
        have h6 : i + 6 ≠ i + 2 := by omega
        have h5 : i + 5 ≠ i + 2 := by omega
        have h4 : i + 4 ≠ i + 2 := by omega
        have h3 : i + 3 ≠ i + 2 := by omega
        have h1 : i + 1 ≠ i + 2 := by omega
        have h0 : i ≠ i + 2 := by omega
        simp only [h7, h6, h5, h4, h3, h1, h0, ite_true, ite_false]
      have hnxt (z : Word) : upd a (i + 2) z (i + 8) = a (i + 8) := by
        simp only [upd, ite_eq_right (show i + 8 ≠ i + 2 by omega)]
      simp only [w, hhist, hnxt]
      have hei : (histAt a i).x4 + ((histAt a i).x0 -
          temp2 (histAt a i).x1 (histAt a i).x2 (histAt a i).x3) = 0#32 := by
        simp only [histAt, a,
          ite_eq_right (show i + 3 ≠ i + 5 by omega), ite_eq_right (show i + 7 ≠ i + 5 by omega),
          ite_eq_right (show i + 6 ≠ i + 5 by omega), ite_eq_left rfl,
          ite_eq_right (show i + 4 ≠ i + 5 by omega)]; decide
      have h34 : (histAt a i).x3 = (histAt a i).x4 := by
        simp only [histAt, a, ite_eq_right (show i + 4 ≠ i + 5 by omega),
          ite_eq_right (show i + 3 ≠ i + 5 by omega)]
      have h46 : (histAt a i).x4 = (histAt a i).x6 := by
        simp only [histAt, a, ite_eq_right (show i + 3 ≠ i + 5 by omega),
          ite_eq_right (show i + 1 ≠ i + 5 by omega)]
      exact (impliedWord_kill_d5_zero (coeff i) (histAt a i) (a (i + 8)) (f x) hei h34 h46).trans
        (impliedWord_kill_d5_zero (coeff i) (histAt a i) (a (i + 8)) (f 0#32) hei h34 h46).symm
    have hsum (z : Word) :
        smallSigma1 (w coeff (upd2 a (i - 4) (i + 2) z (f z)) (i - 2)) +
          w coeff (upd2 a (i - 4) (i + 2) z (f z)) (i - 7) = v := by
      rw [hw14 z, smallSigma1_inv, hw9 z, BitVec.sub_add_cancel]
    rw [hwi, hsum x, hsum 0#32]
  · rw [hw9 msb, hw9 0#32]; exact hw9_ne
  · rw [hw14 msb, hw14 0#32]
    intro heq
    have hs1 := congrArg smallSigma1 heq
    rw [smallSigma1_inv, smallSigma1_inv] at hs1
    have hw := congrArg (fun u => v - u) hs1
    have h2 (A B : Word) : A - (A - B) = B := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc A + (-A + B) = (A + -A) + B := by ac_rfl
        _ = B := by rw [BitVec.add_right_neg, BitVec.zero_add]
    simp only [h2] at hw
    exact hw9_ne hw

end WordRecurrences.StepLeanFirstFullEq
