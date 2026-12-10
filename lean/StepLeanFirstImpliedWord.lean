import Trajectory

namespace WordRecurrences.StepLeanFirstImpliedWord

/-!
# Lean-First Universal Analysis of `WordRecurrences.impliedWord`

Direct, model-free formalization on `WordRecurrences.impliedWord` across ALL `2^256`
backgrounds (`k`, `nxt`, and the 7 other history words), with **zero `sorry`**,
**zero `bv_decide`**, **zero `Lean.ofReduceBool`**, and strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

/-! ## Section 1: Predicates, Slice Definitions, and General BitVec Lemmas -/

def IsConst (f : Word → Word) : Prop :=
  ∀ x y : Word, f x = f y

def IsModAffine (f : Word → Word) : Prop :=
  ∀ x y : Word, f (x + y) - f x - f y + f 0#32 = 0#32

def IsModAffineSlope (f : Word → Word) (α : Word) : Prop :=
  ∀ x : Word, f x = f 0#32 + α * x

def IsXorAffine (f : Word → Word) : Prop :=
  ∀ x y : Word, f (x ^^^ y) ^^^ f x ^^^ f y ^^^ f 0#32 = 0#32

def sliceNext (k : Word) (x : History) : Word → Word :=
  fun nxt => impliedWord k x nxt

def sliceX0 (k : Word) (x : History) (nxt : Word) : Word → Word :=
  fun v => impliedWord k { x with x0 := v } nxt

def sliceX1 (k : Word) (x : History) (nxt : Word) : Word → Word :=
  fun v => impliedWord k { x with x1 := v } nxt

def sliceX2 (k : Word) (x : History) (nxt : Word) : Word → Word :=
  fun v => impliedWord k { x with x2 := v } nxt

def sliceX4 (k : Word) (x : History) (nxt : Word) : Word → Word :=
  fun v => impliedWord k { x with x4 := v } nxt

def sliceX7 (k : Word) (x : History) (nxt : Word) : Word → Word :=
  fun v => impliedWord k { x with x7 := v } nxt

/-- Every constant function is modularly affine with slope `0`. -/
theorem isModAffine_of_isConst {f : Word → Word} (hc : IsConst f) : IsModAffine f := by
  intro x y
  rw [hc (x + y) 0#32, hc x 0#32, hc y 0#32]
  simp only [BitVec.sub_eq_add_neg]
  calc
    f 0#32 + -f 0#32 + -f 0#32 + f 0#32
        = (f 0#32 + -f 0#32) + (f 0#32 + -f 0#32) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.zero_add]

theorem isModAffine_of_slope {f : Word → Word} {α : Word} (h : IsModAffineSlope f α) :
    IsModAffine f := by
  intro x y
  rw [h (x + y), h x, h y, BitVec.mul_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    f 0#32 + (α * x + α * y) + (-f 0#32 + -(α * x)) + (-f 0#32 + -(α * y)) + f 0#32
        = (f 0#32 + -f 0#32) + (f 0#32 + -f 0#32) + (α * x + -(α * x)) + (α * y + -(α * y)) := by
          ac_rfl
    _ = 0#32 := by
          rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
              BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]

private theorem modAffine_ofNat {f : Word → Word} (h : IsModAffine f) (n : Nat) :
    f (BitVec.ofNat 32 n) = f 0#32 + (f 1#32 - f 0#32) * BitVec.ofNat 32 n := by
  induction n with
  | zero =>
    change f 0#32 = f 0#32 + (f 1#32 - f 0#32) * 0#32
    rw [BitVec.mul_zero, BitVec.add_zero]
  | succ k ih =>
    have hstep := h (BitVec.ofNat 32 k) 1#32
    have hadd : BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.add_mod]
    rw [hadd]
    have hsub : f (BitVec.ofNat 32 k + 1#32) = f (BitVec.ofNat 32 k) + (f 1#32 - f 0#32) := by
      have h0 := congrArg (· + f (BitVec.ofNat 32 k) + (f 1#32 - f 0#32)) hstep
      simp only [BitVec.zero_add] at h0
      rw [← h0]
      simp only [BitVec.sub_eq_add_neg]
      calc
        f (BitVec.ofNat 32 k + 1#32)
            = f (BitVec.ofNat 32 k + 1#32) + (f (BitVec.ofNat 32 k) + -f (BitVec.ofNat 32 k)) +
              (f 1#32 + -f 1#32) + (f 0#32 + -f 0#32) := by
              rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
                  BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
        _ = f (BitVec.ofNat 32 k + 1#32) + -f (BitVec.ofNat 32 k) + -f 1#32 + f 0#32 +
              f (BitVec.ofNat 32 k) + (f 1#32 + -f 0#32) := by ac_rfl
    rw [hsub, ih, BitVec.mul_add, BitVec.mul_one, BitVec.add_assoc]

theorem isModAffine_iff_exists_slope (f : Word → Word) :
    IsModAffine f ↔ ∃ α : Word, IsModAffineSlope f α := by
  constructor
  · intro h
    refine ⟨f 1#32 - f 0#32, fun x => ?_⟩
    have hx : BitVec.ofNat 32 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)
    simpa [hx] using modAffine_ofNat h x.toNat
  · rintro ⟨α, hα⟩
    exact isModAffine_of_slope hα

theorem modAffine_slope_unique {f : Word → Word} {α β : Word}
    (hα : IsModAffineSlope f α) (hβ : IsModAffineSlope f β) : α = β := by
  have h1 := (hα 1#32).symm.trans (hβ 1#32)
  rw [BitVec.mul_one, BitVec.mul_one] at h1
  have h2 := congrArg (fun z => z - f 0#32) h1
  simpa [BitVec.add_comm, BitVec.add_sub_cancel] using h2

/-! ### Bit-level carry and arithmetic helpers -/

theorem carry_eq_of_low_eq {n : Nat} (a a' b b' : Word) (c : Bool)
    (ha : ∀ i, i < n → a.getLsbD i = a'.getLsbD i)
    (hb : ∀ i, i < n → b.getLsbD i = b'.getLsbD i) :
    BitVec.carry n a b c = BitVec.carry n a' b' c := by
  induction n with
  | zero => simp [BitVec.carry_zero]
  | succ k ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ, ih (fun i hi => ha i (by omega))
      (fun i hi => hb i (by omega)), ha k (by omega), hb k (by omega)]

theorem carry_false_of_disjoint {n : Nat} (a b : Word)
    (hd : ∀ i, i < n → (a.getLsbD i && b.getLsbD i) = false) :
    BitVec.carry n a b false = false := by
  induction n with
  | zero => simp [BitVec.carry_zero]
  | succ k ih =>
    rw [BitVec.carry_succ, ih (fun i hi => hd i (by omega))]
    have hk := hd k (by omega)
    cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all

theorem add_eq_xor_of_disjoint (a b : Word)
    (hd : ∀ i, i < 32 → (a.getLsbD i && b.getLsbD i) = false) :
    a + b = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor,
      carry_false_of_disjoint a b (fun j hj => hd j (by omega)), Bool.xor_false]

theorem one_shl_toNat (j : Nat) (hj : j < 32) : (1#32 <<< j).toNat = 2 ^ j := by
  rw [BitVec.toNat_shiftLeft]
  change (1 <<< j) % 2 ^ 32 = 2 ^ j
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hj)

theorem one_shl_getLsbD (j i : Nat) (hj : j < 32) (_hi : i < 32) :
    (1#32 <<< j).getLsbD i = decide (i = j) := by
  rw [BitVec.getLsbD, one_shl_toNat j hj, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem xor_one_shl_eq_add {x : Word} {j : Nat} (hj : j < 32) (hxj : x.getLsbD j = false) :
    x ^^^ (1#32 <<< j) = x + (1#32 <<< j) := by
  symm
  apply add_eq_xor_of_disjoint
  intro i hi
  rw [one_shl_getLsbD j i hj hi]
  by_cases h : i = j
  · subst h; simp [hxj]
  · simp [h]

theorem xor_msb_eq_add (x : Word) : x ^^^ 0x80000000#32 = x + 0x80000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi]
  have hc : BitVec.carry i x 0x80000000#32 false = false := by
    apply carry_false_of_disjoint
    intro k hk
    have hm : (0x80000000#32 : Word).getLsbD k = false := by
      have h1 : (0x80000000#32 : Word) = 1#32 <<< 31 := rfl
      rw [h1, one_shl_getLsbD 31 k (by omega) (by omega)]
      have : k ≠ 31 := by omega
      simp [this]
    simp [hm]
  rw [hc, Bool.xor_false]

theorem sub_msb_eq_xor (x : Word) : x - 0x80000000#32 = x ^^^ 0x80000000#32 := by
  have hneg : -(0x80000000#32 : Word) = 0x80000000#32 := rfl
  rw [BitVec.sub_eq_add_neg, hneg, ← xor_msb_eq_add]

theorem add_msb_left (a b : Word) : (a ^^^ 0x80000000#32) + b = (a + b) ^^^ 0x80000000#32 := by
  rw [xor_msb_eq_add, xor_msb_eq_add]; ac_rfl

theorem add_msb_right (a b : Word) : a + (b ^^^ 0x80000000#32) = (a + b) ^^^ 0x80000000#32 := by
  rw [xor_msb_eq_add, xor_msb_eq_add]; ac_rfl

theorem sub_msb_left (a b : Word) : (a ^^^ 0x80000000#32) - b = (a - b) ^^^ 0x80000000#32 := by
  rw [xor_msb_eq_add, xor_msb_eq_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl

theorem sub_msb_right (a b : Word) : a - (b ^^^ 0x80000000#32) = (a - b) ^^^ 0x80000000#32 := by
  rw [xor_msb_eq_add, xor_msb_eq_add]
  have h1 : (a - (b + 0x80000000#32)) + (b + 0x80000000#32) =
      ((a - b) + 0x80000000#32) + (b + 0x80000000#32) := by
    rw [BitVec.sub_add_cancel]
    have h2 : (0x80000000#32 : Word) + 0x80000000#32 = 0#32 := rfl
    calc
      a = (a - b) + b + 0#32 := by rw [BitVec.sub_add_cancel, BitVec.add_zero]
      _ = (a - b) + b + (0x80000000#32 + 0x80000000#32) := by rw [h2]
      _ = ((a - b) + 0x80000000#32) + (b + 0x80000000#32) := by ac_rfl
  simpa [BitVec.add_sub_cancel] using congrArg (· - (b + 0x80000000#32)) h1

theorem neg_eq_not_add_one (b : Word) : -b = ~~~b + 1#32 := by
  have h1 : b + (~~~b + 1#32) = 0#32 := by
    rw [← BitVec.add_assoc, BitVec.add_not_self]; rfl
  have h2 := congrArg (fun z => -b + z) h1
  rw [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add, BitVec.add_zero] at h2
  exact h2.symm

/-- Exact bit formula for modular subtraction via carry with `~~~b` and carry-in `true`. -/
theorem getLsbD_sub_eq (a b : Word) (i : Nat) (hi : i < 32) :
    (a - b).getLsbD i = (a.getLsbD i ^^ !(b.getLsbD i) ^^ BitVec.carry i a (~~~b) true) := by
  have hsub : a - b = a + ~~~b + 1#32 := by
    rw [BitVec.sub_eq_add_neg, neg_eq_not_add_one]
    ac_rfl
  rw [hsub]
  -- Relate bit i of (a + ~~~b + 1#32) directly to carry i a (~~~b) true via div/mod by 2^i
  have hcarry_val : ∀ n, (a.toNat % 2 ^ n + (~~~b).toNat % 2 ^ n + 1) / 2 ^ n =
      (BitVec.carry n a (~~~b) true).toNat := by
    intro n
    rw [BitVec.carry]
    have ha := Nat.mod_lt a.toNat (Nat.two_pow_pos n)
    have hb := Nat.mod_lt (~~~b).toNat (Nat.two_pow_pos n)
    by_cases hge : 2 ^ n ≤ a.toNat % 2 ^ n + (~~~b).toNat % 2 ^ n + 1
    · have hdiv : (a.toNat % 2 ^ n + (~~~b).toNat % 2 ^ n + 1) / 2 ^ n = 1 := by
        rw [Nat.div_eq_sub_div (Nat.two_pow_pos n) hge, Nat.div_eq_of_lt (by omega)]
      rw [hdiv]
      change 1 = (decide (a.toNat % 2 ^ n + (~~~b).toNat % 2 ^ n + 1 ≥ 2 ^ n)).toNat
      rw [decide_eq_true hge]; rfl
    · have hdiv : (a.toNat % 2 ^ n + (~~~b).toNat % 2 ^ n + 1) / 2 ^ n = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [hdiv]
      change 0 = (decide (a.toNat % 2 ^ n + (~~~b).toNat % 2 ^ n + 1 ≥ 2 ^ n)).toNat
      rw [decide_eq_false hge]; rfl
  have hsum_mod : (a + ~~~b + 1#32).toNat = (a.toNat + (~~~b).toNat + 1) % 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    change (((a.toNat + (~~~b).toNat) % 2 ^ 32) + 1) % 2 ^ 32 = (a.toNat + (~~~b).toNat + 1) % 2 ^ 32
    rw [Nat.mod_add_mod]
  rw [BitVec.getLsbD, hsum_mod, Nat.testBit_mod_two_pow, show decide (i < 32) = true by simp [hi],
      Bool.true_and]
  have hdiv_split : (a.toNat + (~~~b).toNat + 1) / 2 ^ i =
      a.toNat / 2 ^ i + (~~~b).toNat / 2 ^ i + (BitVec.carry i a (~~~b) true).toNat := by
    rw [← hcarry_val i]
    have ha := Nat.div_add_mod a.toNat (2 ^ i)
    have hb := Nat.div_add_mod (~~~b).toNat (2 ^ i)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have htot : a.toNat + (~~~b).toNat + 1 =
        2 ^ i * (a.toNat / 2 ^ i + (~~~b).toNat / 2 ^ i) +
          (a.toNat % 2 ^ i + (~~~b).toNat % 2 ^ i + 1) := by
      rw [Nat.mul_add]
      omega
    rw [htot, Nat.mul_add_div hpos]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_split]
  have ha_bit : a.getLsbD i = decide (a.toNat / 2 ^ i % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hb_bit : (~~~b).getLsbD i = decide ((~~~b).toNat / 2 ^ i % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hnb : (~~~b).getLsbD i = !(b.getLsbD i) := by
    rw [BitVec.getLsbD_not, show decide (i < 32) = true by simp [hi], Bool.true_and]
  rw [ha_bit, ← hnb, hb_bit]
  have hmod2 : ∀ (p q : Nat) (c : Bool),
      decide ((p + q + c.toNat) % 2 = 1) = (decide (p % 2 = 1) ^^ decide (q % 2 = 1) ^^ c) := by
    intro p q c
    have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
    have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
    cases c <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      simp [Nat.add_mod, hp, hq]
  exact hmod2 (a.toNat / 2 ^ i) ((~~~b).toNat / 2 ^ i) (BitVec.carry i a (~~~b) true)

/-- Zero Downward Diffusion: any modularly affine map cannot change bits `< j`
when adding `2^j`. -/
theorem modAffine_zero_downward_diffusion {f : Word → Word} (h : IsModAffine f)
    (x : Word) (j i : Nat) (hij : i < j) (hj : j < 32) :
    (f (x + (1#32 <<< j))).getLsbD i = (f x).getLsbD i := by
  obtain ⟨α, hα⟩ := (isModAffine_iff_exists_slope f).mp h
  rw [hα (x + (1#32 <<< j)), hα x, BitVec.mul_add, ← BitVec.add_assoc]
  have hpow := one_shl_toNat j hj
  have hdvd : 2 ^ j ∣ (α * (1#32 <<< j)).toNat := by
    rw [BitVec.toNat_mul, hpow]
    have h2 : 2 ^ j ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    exact (Nat.dvd_mod_iff h2).mpr (Nat.dvd_mul_left (2 ^ j) α.toNat)
  have hset : (f 0#32 + α * x + α * (1#32 <<< j)).setWidth j = (f 0#32 + α * x).setWidth j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
    have h2 : 2 ^ j ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ h2]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left]
  have hbit := congrArg (fun v : BitVec j => v.getLsbD i) hset
  simpa [BitVec.getLsbD_setWidth, hij] using hbit

theorem modAffine_zero_downward_xor {f : Word → Word} (h : IsModAffine f)
    (x : Word) (j i : Nat) (hij : i < j) (hj : j < 32) (hxj : x.getLsbD j = false) :
    (f (x ^^^ (1#32 <<< j))).getLsbD i = (f x).getLsbD i := by
  rw [xor_one_shl_eq_add hj hxj]
  exact modAffine_zero_downward_diffusion h x j i hij hj

theorem modAffine_msb_diff_low_zero {f : Word → Word} (h : IsModAffine f)
    (x : Word) (i : Nat) (hi : i < 31) :
    (f (x ^^^ 0x80000000#32) - f x).getLsbD i = false := by
  obtain ⟨α, hα⟩ := (isModAffine_iff_exists_slope f).mp h
  rw [xor_msb_eq_add, hα (x + 0x80000000#32), hα x, BitVec.mul_add]
  have hdiff : f 0#32 + (α * x + α * 0x80000000#32) - (f 0#32 + α * x) = α * 0x80000000#32 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc
      f 0#32 + (α * x + α * 0x80000000#32) + (-f 0#32 + -(α * x))
          = (f 0#32 + -f 0#32) + (α * x + -(α * x)) + α * 0x80000000#32 := by ac_rfl
      _ = α * 0x80000000#32 := by
            rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]
  rw [hdiff]
  have hset : (α * 0x80000000#32).setWidth 31 = 0#31 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul]
    change (α.toNat * 2 ^ 31 % 2 ^ 32) % 2 ^ 31 = 0
    have h2 : 2 ^ 31 ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ h2, Nat.mul_mod_left]
  have hbit := congrArg (fun v : BitVec 31 => v.getLsbD i) hset
  simpa [BitVec.getLsbD_setWidth, hi] using hbit

theorem rotateRight_xor (a b : Word) (r : Nat) :
    (a ^^^ b).rotateRight r = a.rotateRight r ^^^ b.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

/-- Exact MSB-flip linearity of `bigSigma0` and `bigSigma1`. -/
theorem bigSigma0_xor (a b : Word) : bigSigma0 (a ^^^ b) = bigSigma0 a ^^^ bigSigma0 b := by
  simp only [bigSigma0, rotateRight_xor]
  ac_rfl

theorem bigSigma1_xor (a b : Word) : bigSigma1 (a ^^^ b) = bigSigma1 a ^^^ bigSigma1 b := by
  simp only [bigSigma1, rotateRight_xor]
  ac_rfl

theorem bigSigma0_msb : bigSigma0 0x80000000#32 = 0x20040200#32 := by decide
theorem bigSigma1_msb : bigSigma1 0x80000000#32 = 0x02100040#32 := by decide

theorem majority_comm12 (a b c : Word) : majority a b c = majority b a c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem majority_comm23 (a b c : Word) : majority a b c = majority a c b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem majority_eq_left (c x : Word) : majority c c x = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

theorem majority_eq_outer (c x : Word) : majority c x c = c := by
  rw [majority_comm23, majority_eq_left]

theorem majority_comp_left (c x : Word) : majority (~~~c) c x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases x.getLsbD i <;> rfl

/-- Subtraction bit-7 flip lemma used for universal GF(2) non-affinity of `d = 0` and `d = 4`:
if `u` and `u'` agree on bits `0..5` and flip at bit `6`, and `v` agrees with `v'` on bits `0..7`,
while `δ` agrees with `0` on bits `0..5`, has bit `6 = true`, and bit `7 = false`,
then `((u - (v ^^^ δ)) ^^^ (u - v))[7]` flips between `u` and `u'`. -/
theorem sub_xor_bit6_diff_bit7 (u u' v δ : Word)
    (hu_low : ∀ i, i < 6 → u'.getLsbD i = u.getLsbD i)
    (hu6 : u'.getLsbD 6 = !(u.getLsbD 6))
    (hδ_low : ∀ i, i < 6 → δ.getLsbD i = false)
    (hδ6 : δ.getLsbD 6 = true)
    (hδ7 : δ.getLsbD 7 = false) :
    ((u' - (v ^^^ δ)) ^^^ (u' - v)).getLsbD 7 =
      !(((u - (v ^^^ δ)) ^^^ (u - v)).getLsbD 7) := by
  have hv_low : ∀ i, i < 6 → (~~~(v ^^^ δ)).getLsbD i = (~~~v).getLsbD i := by
    intro i hi
    simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, show i < 32 by omega, decide_true,
      Bool.true_and, hδ_low i hi, Bool.xor_false]
  have hc6_u : BitVec.carry 6 u (~~~(v ^^^ δ)) true = BitVec.carry 6 u (~~~v) true :=
    carry_eq_of_low_eq u u (~~~(v ^^^ δ)) (~~~v) true (fun _ _ => rfl) hv_low
  have hc6_u' : BitVec.carry 6 u' (~~~(v ^^^ δ)) true = BitVec.carry 6 u (~~~v) true :=
    carry_eq_of_low_eq u' u (~~~(v ^^^ δ)) (~~~v) true hu_low hv_low
  have hc6_u'_v : BitVec.carry 6 u' (~~~v) true = BitVec.carry 6 u (~~~v) true :=
    carry_eq_of_low_eq u' u (~~~v) (~~~v) true hu_low (fun _ _ => rfl)
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      getLsbD_sub_eq u' (v ^^^ δ) 7 (by omega), getLsbD_sub_eq u' v 7 (by omega),
      getLsbD_sub_eq u (v ^^^ δ) 7 (by omega), getLsbD_sub_eq u v 7 (by omega)]
  rw [show (7 : Nat) = 6 + 1 from rfl,
      BitVec.carry_succ 6 u' (~~~(v ^^^ δ)) true, BitVec.carry_succ 6 u' (~~~v) true,
      BitVec.carry_succ 6 u (~~~(v ^^^ δ)) true, BitVec.carry_succ 6 u (~~~v) true,
      hc6_u, hc6_u', hc6_u'_v]
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_xor, show (6 : Nat) < 32 by omega,
    decide_true, Bool.true_and, hδ6, hδ7, hu6, Bool.xor_false, Bool.xor_true]
  cases u.getLsbD 6 <;> cases u.getLsbD 7 <;> cases u'.getLsbD 7 <;>
  cases v.getLsbD 6 <;> cases v.getLsbD 7 <;> cases BitVec.carry 6 u (~~~v) true <;> rfl

/-- Exact low-bit propagation for subtraction when `u` agrees on `0..k` and `v` agrees on `0..(k-1)`
and flips at bit `k`. -/
theorem sub_flip_right_at (u u' v v' : Word) (k : Nat) (hk : k < 32)
    (hu : ∀ i, i ≤ k → u'.getLsbD i = u.getLsbD i)
    (hv_low : ∀ i, i < k → v'.getLsbD i = v.getLsbD i)
    (hvk : v'.getLsbD k = !(v.getLsbD k)) :
    (∀ i, i < k → (u' - v').getLsbD i = (u - v).getLsbD i) ∧
    (u' - v').getLsbD k = !((u - v).getLsbD k) := by
  have hnv : ∀ i, i < k → (~~~v').getLsbD i = (~~~v).getLsbD i := by
    intro i hi
    simp only [BitVec.getLsbD_not, show i < 32 by omega, decide_true, Bool.true_and, hv_low i hi]
  constructor
  · intro i hi
    rw [getLsbD_sub_eq u' v' i (by omega), getLsbD_sub_eq u v i (by omega),
        hu i (by omega), hv_low i hi,
        carry_eq_of_low_eq u' u (~~~v') (~~~v) true
          (fun j hj => hu j (by omega)) (fun j hj => hnv j (by omega))]
  · rw [getLsbD_sub_eq u' v' k hk, getLsbD_sub_eq u v k hk,
        hu k (by omega), hvk,
        carry_eq_of_low_eq u' u (~~~v') (~~~v) true
          (fun j hj => hu j (by omega)) hnv]
    cases u.getLsbD k <;> cases v.getLsbD k <;> cases BitVec.carry k u (~~~v) true <;> rfl

theorem add_agree_low (a a' b b' : Word) (k : Nat) (hk : k ≤ 32)
    (ha : ∀ i, i < k → a'.getLsbD i = a.getLsbD i)
    (hb : ∀ i, i < k → b'.getLsbD i = b.getLsbD i) :
    ∀ i, i < k → (a' + b').getLsbD i = (a + b).getLsbD i := by
  intro i hi
  rw [BitVec.getLsbD_add (by omega), BitVec.getLsbD_add (by omega),
      ha i hi, hb i hi,
      carry_eq_of_low_eq a' a b' b false
        (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]

theorem sub_agree_low (a a' b b' : Word) (k : Nat) (hk : k ≤ 32)
    (ha : ∀ i, i < k → a'.getLsbD i = a.getLsbD i)
    (hb : ∀ i, i < k → b'.getLsbD i = b.getLsbD i) :
    ∀ i, i < k → (a' - b').getLsbD i = (a - b).getLsbD i := by
  intro i hi
  have hnb : ∀ j, j < i → (~~~b').getLsbD j = (~~~b).getLsbD j := by
    intro j hj
    simp only [BitVec.getLsbD_not, show j < 32 by omega, decide_true, Bool.true_and,
      hb j (by omega)]
  rw [getLsbD_sub_eq a' b' i (by omega), getLsbD_sub_eq a b i (by omega),
      ha i hi, hb i hi,
      carry_eq_of_low_eq a' a (~~~b') (~~~b) true (fun j hj => ha j (by omega)) hnb]

theorem add_flip_left_at (a a' b b' : Word) (k : Nat) (hk : k < 32)
    (ha_low : ∀ i, i < k → a'.getLsbD i = a.getLsbD i)
    (hak : a'.getLsbD k = !(a.getLsbD k))
    (hb : ∀ i, i ≤ k → b'.getLsbD i = b.getLsbD i) :
    (∀ i, i < k → (a' + b').getLsbD i = (a + b).getLsbD i) ∧
    (a' + b').getLsbD k = !((a + b).getLsbD k) := by
  constructor
  · exact add_agree_low a a' b b' k (by omega) ha_low (fun i hi => hb i (by omega))
  · rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk, hak, hb k (by omega),
        carry_eq_of_low_eq a' a b' b false ha_low (fun j hj => hb j (by omega))]
    cases a.getLsbD k <;> cases b.getLsbD k <;> cases BitVec.carry k a b false <;> rfl

theorem sub_flip_left_at (a a' b b' : Word) (k : Nat) (hk : k < 32)
    (ha_low : ∀ i, i < k → a'.getLsbD i = a.getLsbD i)
    (hak : a'.getLsbD k = !(a.getLsbD k))
    (hb : ∀ i, i ≤ k → b'.getLsbD i = b.getLsbD i) :
    (∀ i, i < k → (a' - b').getLsbD i = (a - b).getLsbD i) ∧
    (a' - b').getLsbD k = !((a - b).getLsbD k) := by
  have hnb : ∀ j, j < k → (~~~b').getLsbD j = (~~~b).getLsbD j := by
    intro j hj
    simp only [BitVec.getLsbD_not, show j < 32 by omega, decide_true, Bool.true_and,
      hb j (by omega)]
  constructor
  · exact sub_agree_low a a' b b' k (by omega) ha_low (fun i hi => hb i (by omega))
  · rw [getLsbD_sub_eq a' b' k hk, getLsbD_sub_eq a b k hk, hak, hb k (by omega),
        carry_eq_of_low_eq a' a (~~~b') (~~~b) true ha_low hnb]
    cases a.getLsbD k <;> cases b.getLsbD k <;> cases BitVec.carry k a (~~~b) true <;> rfl

/-! ## Section 2: Reference Offsets `d = -1` (`next`) and `d = 7` (`x7`) -/

theorem d_neg1_modAffine_slope_pos1 (k : Word) (x : History) :
    IsModAffineSlope (sliceNext k x) 1#32 := by
  intro nxt
  simp only [sliceNext, impliedWord, BitVec.one_mul, BitVec.sub_eq_add_neg, BitVec.zero_add]
  ac_rfl

theorem d_neg1_modAffine (k : Word) (x : History) : IsModAffine (sliceNext k x) :=
  isModAffine_of_slope (d_neg1_modAffine_slope_pos1 k x)

theorem d_neg1_nonConst (k : Word) (x : History) : ¬ IsConst (sliceNext k x) := by
  intro hc
  have h := hc 1#32 0#32
  rw [d_neg1_modAffine_slope_pos1 k x 1#32, BitVec.mul_one] at h
  have h0 := congrArg (fun z => z - sliceNext k x 0#32) h
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at h0
  exact absurd h0 (by decide)

theorem d_7_modAffine_slope_neg1 (k : Word) (x : History) (nxt : Word) :
    IsModAffineSlope (sliceX7 k x nxt) 0xffffffff#32 := by
  intro v
  change impliedWord k { x with x7 := v } nxt =
    impliedWord k { x with x7 := 0#32 } nxt + 0xffffffff#32 * v
  rw [impliedWord_oldest]
  have hm : (0xffffffff#32 : Word) * v = -v := by
    have : (0xffffffff#32 : Word) = -1#32 := rfl
    rw [this, BitVec.neg_mul, BitVec.one_mul]
  rw [hm, BitVec.sub_eq_add_neg]

theorem d_7_modAffine (k : Word) (x : History) (nxt : Word) : IsModAffine (sliceX7 k x nxt) :=
  isModAffine_of_slope (d_7_modAffine_slope_neg1 k x nxt)

theorem d_7_nonConst (k : Word) (x : History) (nxt : Word) : ¬ IsConst (sliceX7 k x nxt) := by
  intro hc
  have h := hc 1#32 0#32
  rw [d_7_modAffine_slope_neg1 k x nxt 1#32, BitVec.mul_one] at h
  have h0 := congrArg (fun z => z - sliceX7 k x nxt 0#32) h
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at h0
  exact absurd h0 (by decide)

/-- Exact characterization of GF(2)-affinity for modular translation `v ↦ v + c`:
`v + c` is XOR-affine iff `c` is supported only on the top two bits `{30, 31}`
(since bit 30's carry into bit 31 is linear in `v[30]`, and bit 31 generates no carry). -/
theorem add_const_xorAffine_iff (c : Word) :
    IsXorAffine (fun v => v + c) ↔ c.setWidth 30 = 0#30 := by
  constructor
  · intro haff
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    simp only [hi, decide_true, Bool.true_and]
    cases hct : c.getLsbD i with
    | false => rfl
    | true =>
      exfalso
      suffices ∀ m, m < 30 → c.getLsbD m = true → False from this i hi hct
      intro m hm hcm
      induction m using Nat.strongRecOn with
      | ind r ih =>
        by_cases hlow : ∃ j, j < r ∧ c.getLsbD j = true
        · rcases hlow with ⟨j, hjr, hcj⟩
          exact ih j hjr (by omega) hcj
        · have hc_low : ∀ j, j < r → c.getLsbD j = false := by
            intro j hjr
            cases hc : c.getLsbD j with
            | false => rfl
            | true => exact False.elim (hlow ⟨j, hjr, hc⟩)
          have hxy := congrArg (fun w : Word => w.getLsbD (r + 2))
            (haff (1#32 <<< r) (1#32 <<< (r + 1)))
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero,
            BitVec.getLsbD_add (show r + 2 < 32 by omega), BitVec.zero_add] at hxy
          have hcr : ∀ w : Word, (∀ j, j < r → w.getLsbD j = false) →
              BitVec.carry r w c false = false := by
            intro w hw
            apply carry_false_of_disjoint
            intro j hj; simp [hw j hj]
          have hx_low : ∀ j, j < r → (1#32 <<< r).getLsbD j = false := by
            intro j hj; rw [one_shl_getLsbD r j (by omega) (by omega)]; simp [Nat.ne_of_lt hj]
          have hy_low : ∀ j, j < r → (1#32 <<< (r + 1)).getLsbD j = false := by
            intro j hj; rw [one_shl_getLsbD (r + 1) j (by omega) (by omega)]; simp [show j ≠ r + 1 by omega]
          have hxy_low : ∀ j, j < r → ((1#32 <<< r) ^^^ (1#32 <<< (r + 1))).getLsbD j = false := by
            intro j hj; simp [hx_low j hj, hy_low j hj]
          have hcr_x := hcr (1#32 <<< r) hx_low
          have hcr_y := hcr (1#32 <<< (r + 1)) hy_low
          have hcr_xy := hcr ((1#32 <<< r) ^^^ (1#32 <<< (r + 1))) hxy_low
          have hxr : (1#32 <<< r).getLsbD r = true := by
            rw [one_shl_getLsbD r r (by omega) (by omega)]; simp
          have hxr1 : (1#32 <<< r).getLsbD (r + 1) = false := by
            rw [one_shl_getLsbD r (r + 1) (by omega) (by omega)]; simp
          have hxr2 : (1#32 <<< r).getLsbD (r + 2) = false := by
            rw [one_shl_getLsbD r (r + 2) (by omega) (by omega)]; simp
          have hyr : (1#32 <<< (r + 1)).getLsbD r = false := by
            rw [one_shl_getLsbD (r + 1) r (by omega) (by omega)]; simp
          have hyr1 : (1#32 <<< (r + 1)).getLsbD (r + 1) = true := by
            rw [one_shl_getLsbD (r + 1) (r + 1) (by omega) (by omega)]; simp
          have hyr2 : (1#32 <<< (r + 1)).getLsbD (r + 2) = false := by
            rw [one_shl_getLsbD (r + 1) (r + 2) (by omega) (by omega)]; simp
          rw [BitVec.carry_succ (r + 1), BitVec.carry_succ r,
              BitVec.carry_succ (r + 1), BitVec.carry_succ r,
              BitVec.carry_succ (r + 1), BitVec.carry_succ r,
              hcr_x, hcr_y, hcr_xy] at hxy
          simp only [BitVec.getLsbD_xor, hxr, hxr1, hxr2, hyr, hyr1, hyr2, hcm] at hxy
          cases hc1 : c.getLsbD (r + 1) <;> cases hc2 : c.getLsbD (r + 2) <;>
            simp [hc1, hc2] at hxy
  · intro hset x y
    have hc_low : ∀ i, i < 30 → c.getLsbD i = false := by
      intro i hi
      have hb := congrArg (fun v : BitVec 30 => v.getLsbD i) hset
      simpa [BitVec.getLsbD_setWidth, hi] using hb
    have hcarry30 : ∀ w : Word, BitVec.carry 30 w c false = false := by
      intro w
      apply carry_false_of_disjoint
      intro j hj; simp [hc_low j hj]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, BitVec.getLsbD_add hi, BitVec.zero_add]
    by_cases hlt : i < 30
    · have hc_i : ∀ w : Word, BitVec.carry i w c false = false := by
        intro w
        apply carry_false_of_disjoint
        intro j hj; simp [hc_low j (by omega)]
      simp only [hc_i, hc_low i hlt, Bool.xor_false]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    · have hi30 : i = 30 ∨ i = 31 := by omega
      rcases hi30 with rfl | rfl
      · simp only [hcarry30, Bool.xor_false]
        cases x.getLsbD 30 <;> cases y.getLsbD 30 <;> cases c.getLsbD 30 <;> rfl
      · rw [show (31 : Nat) = 30 + 1 from rfl,
            BitVec.carry_succ 30 (x ^^^ y) c false, BitVec.carry_succ 30 x c false,
            BitVec.carry_succ 30 y c false, hcarry30, hcarry30, hcarry30]
        simp only [BitVec.getLsbD_xor]
        cases x.getLsbD 30 <;> cases y.getLsbD 30 <;> cases c.getLsbD 30 <;>
        cases x.getLsbD 31 <;> cases y.getLsbD 31 <;> cases c.getLsbD 31 <;> rfl

theorem d_neg1_xorAffine_iff (k : Word) (x : History) :
    IsXorAffine (sliceNext k x) ↔ (sliceNext k x 0#32).setWidth 30 = 0#30 := by
  let c := sliceNext k x 0#32
  have heq : sliceNext k x = fun v => v + c := by
    funext v
    rw [d_neg1_modAffine_slope_pos1 k x v, BitVec.one_mul, BitVec.add_comm]
  rw [heq]
  simpa [c] using add_const_xorAffine_iff c

theorem d_7_xorAffine_iff (k : Word) (x : History) (nxt : Word) :
    IsXorAffine (sliceX7 k x nxt) ↔ (sliceX7 k x nxt 0#32).setWidth 30 = 0x3fffffff#30 := by
  let c := sliceX7 k x nxt 0#32
  have heq : sliceX7 k x nxt = fun v => ~~~v + (c + 1#32) := by
    funext v
    have h1 := d_7_modAffine_slope_neg1 k x nxt v
    have hm : (0xffffffff#32 : Word) * v = -v := by
      have : (0xffffffff#32 : Word) = -1#32 := rfl
      rw [this, BitVec.neg_mul, BitVec.one_mul]
    rw [h1, hm, neg_eq_not_add_one]
    change c + (~~~v + 1#32) = ~~~v + (c + 1#32)
    ac_rfl
  have hnot_equiv : IsXorAffine (fun v => ~~~v + (c + 1#32)) ↔ IsXorAffine (fun v => v + (c + 1#32)) := by
    have haux : ∀ (g : Word → Word), IsXorAffine (fun v => g (~~~v)) → IsXorAffine g := by
      intro g hg a b
      have hnn : ∀ u : Word, ~~~(~~~u) = u := by
        intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and, Bool.not_not]
      have hnot_all : ∀ u : Word, u ^^^ 0xffffffff#32 = ~~~u := by
        intro u; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
        simp only [hall, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not,
          hi, decide_true, Bool.true_and, Bool.xor_true]
      have hp1 := hg a 0xffffffff#32
      have hp2 := hg b 0xffffffff#32
      have hp3 := hg (a ^^^ b) 0xffffffff#32
      have hp4 := hg a b
      dsimp only at hp1 hp2 hp3 hp4
      rw [hnot_all, hnn, show ~~~(0#32 : Word) = 0xffffffff#32 from rfl,
          show ~~~(0xffffffff#32 : Word) = 0#32 from rfl] at hp1 hp2 hp3
      rw [show ~~~(0#32 : Word) = 0xffffffff#32 from rfl] at hp4
      have hcomb : ((g a ^^^ g (~~~a) ^^^ g 0#32 ^^^ g 0xffffffff#32) ^^^
                    (g b ^^^ g (~~~b) ^^^ g 0#32 ^^^ g 0xffffffff#32) ^^^
                    (g (a ^^^ b) ^^^ g (~~~(a ^^^ b)) ^^^ g 0#32 ^^^ g 0xffffffff#32) ^^^
                    (g (~~~(a ^^^ b)) ^^^ g (~~~a) ^^^ g (~~~b) ^^^ g 0xffffffff#32)) = 0#32 := by
        rw [hp1, hp2, hp3, hp4]; rfl
      calc
        g (a ^^^ b) ^^^ g a ^^^ g b ^^^ g 0#32
            = (g a ^^^ g (~~~a) ^^^ g 0#32 ^^^ g 0xffffffff#32) ^^^
              (g b ^^^ g (~~~b) ^^^ g 0#32 ^^^ g 0xffffffff#32) ^^^
              (g (a ^^^ b) ^^^ g (~~~(a ^^^ b)) ^^^ g 0#32 ^^^ g 0xffffffff#32) ^^^
              (g (~~~(a ^^^ b)) ^^^ g (~~~a) ^^^ g (~~~b) ^^^ g 0xffffffff#32) := by
                apply BitVec.eq_of_getLsbD_eq; intro i _hi
                simp only [BitVec.getLsbD_xor]
                cases (g (a ^^^ b)).getLsbD i <;> cases (g a).getLsbD i <;>
                cases (g b).getLsbD i <;> cases (g 0#32).getLsbD i <;>
                cases (g (~~~a)).getLsbD i <;> cases (g (~~~b)).getLsbD i <;>
                cases (g (~~~(a ^^^ b))).getLsbD i <;> cases (g 0xffffffff#32).getLsbD i <;> rfl
        _ = 0#32 := hcomb
    constructor
    · exact haux (fun v => v + (c + 1#32))
    · intro h
      have hnn : (fun v => v + (c + 1#32)) = (fun v => (fun u => ~~~u + (c + 1#32)) (~~~v)) := by
        funext v
        dsimp only
        have : ~~~(~~~v) = v := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and, Bool.not_not]
        rw [this]
      rw [hnn] at h
      exact haux (fun u => ~~~u + (c + 1#32)) h
  rw [heq, hnot_equiv, add_const_xorAffine_iff]
  have hval : (fun v => ~~~v + (c + 1#32)) 0#32 = c := by
    dsimp only
    rw [show ~~~(0#32 : Word) = 0xffffffff#32 from rfl]
    calc
      0xffffffff#32 + (c + 1#32) = c + (0xffffffff#32 + 1#32) := by ac_rfl
      _ = c := by rw [show (0xffffffff#32 : Word) + 1#32 = 0#32 from rfl, BitVec.add_zero]
  rw [hval]
  constructor
  · intro h
    have h1 : c.setWidth 30 + 1#30 = 0#30 := by
      simpa [BitVec.setWidth_add _ _ (by decide : 30 ≤ 32)] using h
    have h2 := congrArg (fun z : BitVec 30 => z - 1#30) h1
    simpa [BitVec.add_sub_cancel] using h2
  · intro h
    rw [BitVec.setWidth_add _ _ (by decide : 30 ≤ 32), h]
    decide

/-! ## Section 3: Universal Non-Constancy, Non-Modular-Affinity, and Non-GF(2)-Affinity for `d = 0` and `d = 4` -/

theorem impliedWord_split_bigSigma1 (k : Word) (x : History) (nxt : Word) :
    impliedWord k x nxt =
      (nxt - temp2 x.x0 x.x1 x.x2 - (stateOf x).h -
        choose (stateOf x).e (stateOf x).f (stateOf x).g - k) -
      bigSigma1 (stateOf x).e := by
  simp only [impliedWord, temp1Base, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

theorem getLsbD_rotateRight_mod (a : Word) (r i : Nat) (hr : r < 32) (hi : i < 32) :
    (a.rotateRight r).getLsbD i = a.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hr]
  by_cases h : i < 32 - r
  · simp only [h, ite_true]
    have hm : (i + r) % 32 = r + i := by omega
    rw [hm]
  · simp only [h, ite_false]
    have hm : (i + r) % 32 = i - (32 - r) := by omega
    rw [hm]

theorem getLsbD_bigSigma0 (a : Word) (i : Nat) (hi : i < 32) :
    (bigSigma0 a).getLsbD i =
      (a.getLsbD ((i + 2) % 32) ^^ a.getLsbD ((i + 13) % 32) ^^ a.getLsbD ((i + 22) % 32)) := by
  simp only [bigSigma0, BitVec.getLsbD_xor,
    getLsbD_rotateRight_mod a 2 i (by omega) hi,
    getLsbD_rotateRight_mod a 13 i (by omega) hi,
    getLsbD_rotateRight_mod a 22 i (by omega) hi]

theorem getLsbD_bigSigma1 (a : Word) (i : Nat) (hi : i < 32) :
    (bigSigma1 a).getLsbD i =
      (a.getLsbD ((i + 6) % 32) ^^ a.getLsbD ((i + 11) % 32) ^^ a.getLsbD ((i + 25) % 32)) := by
  simp only [bigSigma1, BitVec.getLsbD_xor,
    getLsbD_rotateRight_mod a 6 i (by omega) hi,
    getLsbD_rotateRight_mod a 11 i (by omega) hi,
    getLsbD_rotateRight_mod a 25 i (by omega) hi]

theorem carry_eq_above {m : Nat} (a a' b : Word) (c : Bool)
    (hcm : BitVec.carry m a b c = BitVec.carry m a' b c)
    (hhi : ∀ i, m ≤ i → a.getLsbD i = a'.getLsbD i) :
    ∀ n, m ≤ n → BitVec.carry n a b c = BitVec.carry n a' b c := by
  intro n hmn
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact hcm
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [BitVec.carry_succ, BitVec.carry_succ, ih hmk, hhi k hmk]
    · have : m = k + 1 := by omega
      subst this; exact hcm

theorem getLsbD_const_lt (c : Word) (n : Nat) (h : ∀ j : Fin n, c.getLsbD j.val = false)
    (i : Nat) (hi : i < n) : c.getLsbD i = false := h ⟨i, hi⟩

theorem getLsbD_const_ge (c : Word) (lo : Nat)
    (h : ∀ j : Fin (32 - lo), c.getLsbD (lo + j.val) = false)
    (i : Nat) (hlo : lo ≤ i) : c.getLsbD i = false := by
  by_cases hlt : i < 32
  · simpa [Nat.add_sub_cancel' hlo] using h ⟨i - lo, by omega⟩
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

theorem carry_self_not_true (n : Nat) (hn : n ≤ 32) (a : Word) :
    BitVec.carry n a (~~~a) true = true := by
  induction n with
  | zero => simp [BitVec.carry_zero]
  | succ m ih =>
    rw [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_not,
        show decide (m < 32) = true by simp [show m < 32 by omega], Bool.true_and]
    cases a.getLsbD m <;> rfl

theorem xorAffine_delta_eq {f : Word → Word} (haff : IsXorAffine f) (a b d : Word) :
    f (a ^^^ d) ^^^ f a = f (b ^^^ d) ^^^ f b := by
  have h1 := haff a d
  have h2 := haff b d
  apply BitVec.eq_of_getLsbD_eq; intro i _hi
  have b1 := congrArg (fun w : Word => w.getLsbD i) h1
  have b2 := congrArg (fun w : Word => w.getLsbD i) h2
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at b1 b2 ⊢
  cases ha : (f (a ^^^ d)).getLsbD i <;> cases hb : (f a).getLsbD i <;>
  cases hc : (f (b ^^^ d)).getLsbD i <;> cases hd : (f b).getLsbD i <;>
  cases he : (f d).getLsbD i <;> cases hf : (f 0#32).getLsbD i <;>
    simp [ha, hb, hc, hd, he, hf] at b1 b2 ⊢

theorem exists_a1_a2_add_diff_19_20 (u : Word) :
    ∃ a1 : Word,
      (a1 = 0#32 ∨ a1 = 0x00100000#32) ∧
      ∀ i, i < 32 → i ≠ 19 → i ≠ 20 →
        ((a1 ^^^ 0x00080000#32) + u).getLsbD i = (a1 + u).getLsbD i := by
  by_cases h19 : u.getLsbD 19 = true ∧ u.getLsbD 20 = true
  · refine ⟨0x00100000#32, Or.inr rfl, ?_⟩
    have hxor : (0x00100000#32 : Word) ^^^ 0x00080000#32 = 0x00180000#32 := rfl
    rw [hxor]
    have hlow1 : ∀ j, j < 19 → (0x00180000#32 : Word).getLsbD j = false :=
      getLsbD_const_lt 0x00180000#32 19 (by decide)
    have hlow2 : ∀ j, j < 19 → (0x00100000#32 : Word).getLsbD j = false :=
      getLsbD_const_lt 0x00100000#32 19 (by decide)
    have hlow : ∀ j, j < 19 → (0x00180000#32 : Word).getLsbD j = (0x00100000#32 : Word).getLsbD j := by
      intro j hj; rw [hlow1 j hj, hlow2 j hj]
    have hc19_1 : BitVec.carry 19 0x00180000#32 u false = false := by
      apply carry_false_of_disjoint; intro j hj; simp [hlow1 j hj]
    have hc19_2 : BitVec.carry 19 0x00100000#32 u false = false := by
      apply carry_false_of_disjoint; intro j hj; simp [hlow2 j hj]
    have hc21 : BitVec.carry 21 0x00180000#32 u false = BitVec.carry 21 0x00100000#32 u false := by
      rw [show (21 : Nat) = 20 + 1 from rfl, BitVec.carry_succ 20, BitVec.carry_succ 20,
          show (20 : Nat) = 19 + 1 from rfl, BitVec.carry_succ 19, BitVec.carry_succ 19,
          hc19_1, hc19_2, h19.1, h19.2]
      rfl
    have hhi1 : ∀ j, 21 ≤ j → (0x00180000#32 : Word).getLsbD j = false :=
      getLsbD_const_ge 0x00180000#32 21 (by decide)
    have hhi2 : ∀ j, 21 ≤ j → (0x00100000#32 : Word).getLsbD j = false :=
      getLsbD_const_ge 0x00100000#32 21 (by decide)
    have hhi : ∀ j, 21 ≤ j → (0x00180000#32 : Word).getLsbD j = (0x00100000#32 : Word).getLsbD j := by
      intro j hj; rw [hhi1 j hj, hhi2 j hj]
    have hc_above := carry_eq_above 0x00180000#32 0x00100000#32 u false hc21 hhi
    intro i hi hne19 hne20
    by_cases hlt : i < 19
    · exact add_agree_low 0x00100000#32 0x00180000#32 u u 19 (by omega) hlow (fun _ _ => rfl) i hlt
    · have hge : 21 ≤ i := by omega
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, hhi i hge, hc_above i hge]
  · refine ⟨0#32, Or.inl rfl, ?_⟩
    have hxor : (0#32 : Word) ^^^ 0x00080000#32 = 0x00080000#32 := rfl
    rw [hxor]
    have hlow1 : ∀ j, j < 19 → (0x00080000#32 : Word).getLsbD j = false :=
      getLsbD_const_lt 0x00080000#32 19 (by decide)
    have hlow : ∀ j, j < 19 → (0x00080000#32 : Word).getLsbD j = (0#32 : Word).getLsbD j := by
      intro j hj; simp [hlow1 j hj]
    have hc19_1 : BitVec.carry 19 0x00080000#32 u false = false := by
      apply carry_false_of_disjoint; intro j hj; simp [hlow1 j hj]
    have hc19_2 : BitVec.carry 19 0#32 u false = false := by
      apply carry_false_of_disjoint; intro j _; simp
    have hc21 : BitVec.carry 21 0x00080000#32 u false = BitVec.carry 21 0#32 u false := by
      rw [show (21 : Nat) = 20 + 1 from rfl, BitVec.carry_succ 20, BitVec.carry_succ 20,
          show (20 : Nat) = 19 + 1 from rfl, BitVec.carry_succ 19, BitVec.carry_succ 19,
          hc19_1, hc19_2]
      cases hu19 : u.getLsbD 19 <;> cases hu20 : u.getLsbD 20
      · rfl
      · rfl
      · rfl
      · exact False.elim (h19 ⟨hu19, hu20⟩)
    have hhi1 : ∀ j, 21 ≤ j → (0x00080000#32 : Word).getLsbD j = false :=
      getLsbD_const_ge 0x00080000#32 21 (by decide)
    have hhi : ∀ j, 21 ≤ j → (0x00080000#32 : Word).getLsbD j = (0#32 : Word).getLsbD j := by
      intro j hj; simp [hhi1 j hj]
    have hc_above := carry_eq_above 0x00080000#32 0#32 u false hc21 hhi
    intro i hi hne19 hne20
    by_cases hlt : i < 19
    · exact add_agree_low 0#32 0x00080000#32 u u 19 (by omega) hlow (fun _ _ => rfl) i hlt
    · have hge : 21 ≤ i := by omega
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, hhi i hge, hc_above i hge]

theorem bigSigma1_agree_low8_of_diff_19_20 (e1 e2 : Word)
    (he : ∀ i, i < 32 → i ≠ 19 → i ≠ 20 → e1.getLsbD i = e2.getLsbD i) :
    ∀ i, i < 8 → (bigSigma1 e1).getLsbD i = (bigSigma1 e2).getLsbD i := by
  intro i hi
  rw [getLsbD_bigSigma1 e1 i (by omega), getLsbD_bigSigma1 e2 i (by omega)]
  have h1 : (i + 6) % 32 < 32 ∧ (i + 6) % 32 ≠ 19 ∧ (i + 6) % 32 ≠ 20 := by omega
  have h2 : (i + 11) % 32 < 32 ∧ (i + 11) % 32 ≠ 19 ∧ (i + 11) % 32 ≠ 20 := by omega
  have h3 : (i + 25) % 32 < 32 ∧ (i + 25) % 32 ≠ 19 ∧ (i + 25) % 32 ≠ 20 := by omega
  rw [he _ h1.1 h1.2.1 h1.2.2, he _ h2.1 h2.2.1 h2.2.2, he _ h3.1 h3.2.1 h3.2.2]

theorem bigSigma0_bit19 : bigSigma0 0x00080000#32 = 0x20020040#32 := by decide

/-- Helper for `d = 0`: the `S` term of `impliedWord` agrees on bits `0..8` under `x0 ↦ x0 ^^^ M`. -/
private def d0S (k : Word) (x : History) (nxt v : Word) : Word :=
  let h := { x with x0 := v }
  nxt - temp2 h.x0 h.x1 h.x2 - (stateOf h).h -
    choose (stateOf h).e (stateOf h).f (stateOf h).g - k

private theorem d0_split (k : Word) (x : History) (nxt v : Word) :
    sliceX0 k x nxt v = d0S k x nxt v - bigSigma1 (stateOf { x with x0 := v }).e :=
  impliedWord_split_bigSigma1 k { x with x0 := v } nxt

private theorem d0_e_msb (x : History) (v : Word) :
    (stateOf { x with x0 := v ^^^ 0x80000000#32 }).e =
      (stateOf { x with x0 := v }).e ^^^ 0x80000000#32 := by
  simp only [stateOf, sub_msb_left, add_msb_right]

private theorem d0S_msb_agree_low9 (k : Word) (x : History) (nxt v : Word) :
    ∀ i, i < 9 → (d0S k x nxt (v ^^^ 0x80000000#32)).getLsbD i = (d0S k x nxt v).getLsbD i := by
  have hm_low : ∀ i, i < 9 → (0x80000000#32 : Word).getLsbD i = false :=
    getLsbD_const_lt 0x80000000#32 9 (by decide)
  have hs0_low : ∀ i, i < 9 → (0x20040200#32 : Word).getLsbD i = false :=
    getLsbD_const_lt 0x20040200#32 9 (by decide)
  have ht0 : ∀ i, i < 9 →
      (temp2 (v ^^^ 0x80000000#32) x.x1 x.x2).getLsbD i = (temp2 v x.x1 x.x2).getLsbD i := by
    apply add_agree_low _ _ _ _ 9 (by omega)
    · intro i hi
      rw [bigSigma0_xor, bigSigma0_msb, BitVec.getLsbD_xor, hs0_low i hi, Bool.xor_false]
    · intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm_low i hi, Bool.xor_false]
  have hch : ∀ i, i < 9 →
      (choose (stateOf { x with x0 := v ^^^ 0x80000000#32 }).e
              (stateOf { x with x0 := v ^^^ 0x80000000#32 }).f
              (stateOf { x with x0 := v ^^^ 0x80000000#32 }).g).getLsbD i =
      (choose (stateOf { x with x0 := v }).e
              (stateOf { x with x0 := v }).f
              (stateOf { x with x0 := v }).g).getLsbD i := by
    intro i hi
    rw [d0_e_msb]
    change (choose ((stateOf { x with x0 := v }).e ^^^ 0x80000000#32)
                   (stateOf { x with x0 := v }).f (stateOf { x with x0 := v }).g).getLsbD i = _
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show i < 32 by omega, decide_true, Bool.true_and, hm_low i hi, Bool.xor_false]
  have h1 : ∀ i, i < 9 →
      (nxt - temp2 (v ^^^ 0x80000000#32) x.x1 x.x2).getLsbD i =
      (nxt - temp2 v x.x1 x.x2).getLsbD i :=
    sub_agree_low nxt nxt _ _ 9 (by omega) (fun _ _ => rfl) ht0
  have h2 : ∀ i, i < 9 →
      (nxt - temp2 (v ^^^ 0x80000000#32) x.x1 x.x2 - (stateOf { x with x0 := v }).h).getLsbD i =
      (nxt - temp2 v x.x1 x.x2 - (stateOf { x with x0 := v }).h).getLsbD i :=
    sub_agree_low _ _ _ _ 9 (by omega) h1 (fun _ _ => rfl)
  have h3 : ∀ i, i < 9 →
      (nxt - temp2 (v ^^^ 0x80000000#32) x.x1 x.x2 - (stateOf { x with x0 := v }).h -
        choose (stateOf { x with x0 := v ^^^ 0x80000000#32 }).e
               (stateOf { x with x0 := v ^^^ 0x80000000#32 }).f
               (stateOf { x with x0 := v ^^^ 0x80000000#32 }).g).getLsbD i =
      (nxt - temp2 v x.x1 x.x2 - (stateOf { x with x0 := v }).h -
        choose (stateOf { x with x0 := v }).e
               (stateOf { x with x0 := v }).f
               (stateOf { x with x0 := v }).g).getLsbD i :=
    sub_agree_low _ _ _ _ 9 (by omega) h2 hch
  exact sub_agree_low _ _ k k 9 (by omega) h3 (fun _ _ => rfl)

/-- **Universal `d = 0` MSB-Flip Bit-6 Theorem:**
Across ALL `2^256` backgrounds and EVERY `v : Word`, flipping bit 31 of `x0` leaves bits `0..5`
of `impliedWord` unchanged and strictly flips bit `6`. -/
theorem d0_msb_flip_bit6 (k : Word) (x : History) (nxt v : Word) :
    (∀ i, i < 6 → (sliceX0 k x nxt (v ^^^ 0x80000000#32)).getLsbD i = (sliceX0 k x nxt v).getLsbD i) ∧
    (sliceX0 k x nxt (v ^^^ 0x80000000#32)).getLsbD 6 = !((sliceX0 k x nxt v).getLsbD 6) := by
  rw [d0_split k x nxt (v ^^^ 0x80000000#32), d0_split k x nxt v, d0_e_msb, bigSigma1_xor, bigSigma1_msb]
  apply sub_flip_right_at (d0S k x nxt v) (d0S k x nxt (v ^^^ 0x80000000#32))
    (bigSigma1 (stateOf { x with x0 := v }).e)
    (bigSigma1 (stateOf { x with x0 := v }).e ^^^ 0x02100040#32) 6 (by omega)
  · intro i hi; exact d0S_msb_agree_low9 k x nxt v i (by omega)
  · intro i hi
    have hb := getLsbD_const_lt 0x02100040#32 6 (by decide) i hi
    simp [hb]
  · simp

/-- **Universal `d = 0` Non-Constancy** across all `2^256` backgrounds. -/
theorem d0_nonConst (k : Word) (x : History) (nxt : Word) :
    ¬ IsConst (sliceX0 k x nxt) := by
  intro hc
  have h := congrArg (fun w : Word => w.getLsbD 6) (hc (0#32 ^^^ 0x80000000#32) 0#32)
  rw [(d0_msb_flip_bit6 k x nxt 0#32).2] at h
  cases (sliceX0 k x nxt 0#32).getLsbD 6 <;> simp at h

/-- **Universal `d = 0` Non-Modular-Affinity** across all `2^256` backgrounds. -/
theorem d0_not_modAffine (k : Word) (x : History) (nxt : Word) :
    ¬ IsModAffine (sliceX0 k x nxt) := by
  intro haff
  have h0 := modAffine_msb_diff_low_zero haff 0#32 6 (by omega)
  have h6 := d0_msb_flip_bit6 k x nxt 0#32
  have hdiff : (sliceX0 k x nxt (0#32 ^^^ 0x80000000#32) - sliceX0 k x nxt 0#32).getLsbD 6 = true := by
    have hc6 : BitVec.carry 6 (sliceX0 k x nxt (0#32 ^^^ 0x80000000#32))
        (~~~(sliceX0 k x nxt 0#32)) true = true :=
      (carry_eq_of_low_eq _ _ _ _ true h6.1 (fun _ _ => rfl)).trans
        (carry_self_not_true 6 (by omega) _)
    rw [getLsbD_sub_eq _ _ 6 (by omega), h6.2, hc6]
    cases (sliceX0 k x nxt 0#32).getLsbD 6 <;> rfl
  rw [hdiff] at h0
  exact Bool.noConfusion h0

/-- **Universal `d = 0` Non-GF(2)-Affinity** across all `2^256` backgrounds. -/
theorem d0_not_xorAffine (k : Word) (x : History) (nxt : Word) :
    ¬ IsXorAffine (sliceX0 k x nxt) := by
  intro haff
  let u : Word := x.x4 - temp2 x.x1 x.x2 x.x3
  obtain ⟨a1, _, ha_diff⟩ := exists_a1_a2_add_diff_19_20 u
  let a2 : Word := a1 ^^^ 0x00080000#32
  have hdelta_eq := xorAffine_delta_eq haff a2 a1 0x80000000#32
  have he_eq : ∀ v : Word, (stateOf { x with x0 := v }).e = v + u := by
    intro v; simp only [stateOf, u, BitVec.sub_eq_add_neg]; ac_rfl
  have he_diff : ∀ i, i < 32 → i ≠ 19 → i ≠ 20 →
      (stateOf { x with x0 := a2 }).e.getLsbD i = (stateOf { x with x0 := a1 }).e.getLsbD i := by
    intro i hi h19 h20
    rw [he_eq a2, he_eq a1]
    exact ha_diff i hi h19 h20
  have hb_low8 : ∀ i, i < 8 →
      (bigSigma1 (stateOf { x with x0 := a2 }).e).getLsbD i =
      (bigSigma1 (stateOf { x with x0 := a1 }).e).getLsbD i :=
    bigSigma1_agree_low8_of_diff_19_20 _ _ he_diff
  have hs_flip :
      (∀ i, i < 6 → (d0S k x nxt a2).getLsbD i = (d0S k x nxt a1).getLsbD i) ∧
      (d0S k x nxt a2).getLsbD 6 = !((d0S k x nxt a1).getLsbD 6) := by
    have h19_low : ∀ i, i < 7 → (0x00080000#32 : Word).getLsbD i = false :=
      getLsbD_const_lt 0x00080000#32 7 (by decide)
    have ht0 :
        (∀ i, i < 6 → (temp2 a2 x.x1 x.x2).getLsbD i = (temp2 a1 x.x1 x.x2).getLsbD i) ∧
        (temp2 a2 x.x1 x.x2).getLsbD 6 = !((temp2 a1 x.x1 x.x2).getLsbD 6) := by
      apply add_flip_left_at (bigSigma0 a1) (bigSigma0 a2) (majority a1 x.x1 x.x2) (majority a2 x.x1 x.x2) 6 (by omega)
      · intro i hi
        change (bigSigma0 (a1 ^^^ 0x00080000#32)).getLsbD i = _
        rw [bigSigma0_xor, bigSigma0_bit19, BitVec.getLsbD_xor]
        have := getLsbD_const_lt 0x20020040#32 6 (by decide) i hi
        simp [this]
      · change (bigSigma0 (a1 ^^^ 0x00080000#32)).getLsbD 6 = _
        rw [bigSigma0_xor, bigSigma0_bit19, BitVec.getLsbD_xor]
        simp
      · intro i hi
        change (majority (a1 ^^^ 0x00080000#32) x.x1 x.x2).getLsbD i = _
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h19_low i (by omega), Bool.xor_false]
    have hch : ∀ i, i ≤ 6 →
        (choose (stateOf { x with x0 := a2 }).e (stateOf { x with x0 := a2 }).f (stateOf { x with x0 := a2 }).g).getLsbD i =
        (choose (stateOf { x with x0 := a1 }).e (stateOf { x with x0 := a1 }).f (stateOf { x with x0 := a1 }).g).getLsbD i := by
      intro i hi
      have hfg : (stateOf { x with x0 := a2 }).f = (stateOf { x with x0 := a1 }).f ∧
                 (stateOf { x with x0 := a2 }).g = (stateOf { x with x0 := a1 }).g := ⟨rfl, rfl⟩
      rw [hfg.1, hfg.2]
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show i < 32 by omega, decide_true, Bool.true_and,
        he_diff i (by omega) (by omega) (by omega)]
    have h1 := sub_flip_right_at nxt nxt (temp2 a1 x.x1 x.x2) (temp2 a2 x.x1 x.x2) 6 (by omega)
      (fun _ _ => rfl) ht0.1 ht0.2
    have h2 := sub_flip_left_at _ _ (stateOf { x with x0 := a1 }).h (stateOf { x with x0 := a2 }).h 6 (by omega)
      h1.1 h1.2 (fun _ _ => rfl)
    have h3 := sub_flip_left_at _ _ _ _ 6 (by omega) h2.1 h2.2 hch
    exact sub_flip_left_at _ _ k k 6 (by omega) h3.1 h3.2 (fun _ _ => rfl)
  -- Now compare bit 7 of Δ_M(v) with (d0S(v) - (B ^^^ δ)) ^^^ (d0S(v) - B)
  have hbit7_rewrite : ∀ v : Word,
      (sliceX0 k x nxt (v ^^^ 0x80000000#32) ^^^ sliceX0 k x nxt v).getLsbD 7 =
      ((d0S k x nxt v - (bigSigma1 (stateOf { x with x0 := v }).e ^^^ 0x02100040#32)) ^^^
       (d0S k x nxt v - bigSigma1 (stateOf { x with x0 := v }).e)).getLsbD 7 := by
    intro v
    rw [d0_split k x nxt (v ^^^ 0x80000000#32), d0_split k x nxt v, d0_e_msb,
        bigSigma1_xor, bigSigma1_msb, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have h8 := sub_agree_low (d0S k x nxt v) (d0S k x nxt (v ^^^ 0x80000000#32))
      (bigSigma1 (stateOf { x with x0 := v }).e ^^^ 0x02100040#32)
      (bigSigma1 (stateOf { x with x0 := v }).e ^^^ 0x02100040#32) 8 (by omega)
      (fun i hi => d0S_msb_agree_low9 k x nxt v i (by omega)) (fun _ _ => rfl) 7 (by omega)
    rw [h8]
  have hbit7_a2_B :
      ((d0S k x nxt a2 - (bigSigma1 (stateOf { x with x0 := a2 }).e ^^^ 0x02100040#32)) ^^^
       (d0S k x nxt a2 - bigSigma1 (stateOf { x with x0 := a2 }).e)).getLsbD 7 =
      ((d0S k x nxt a2 - (bigSigma1 (stateOf { x with x0 := a1 }).e ^^^ 0x02100040#32)) ^^^
       (d0S k x nxt a2 - bigSigma1 (stateOf { x with x0 := a1 }).e)).getLsbD 7 := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have hL := sub_agree_low (d0S k x nxt a2) (d0S k x nxt a2)
      (bigSigma1 (stateOf { x with x0 := a1 }).e ^^^ 0x02100040#32)
      (bigSigma1 (stateOf { x with x0 := a2 }).e ^^^ 0x02100040#32) 8 (by omega)
      (fun _ _ => rfl) (fun i hi => by simp only [BitVec.getLsbD_xor, hb_low8 i hi]) 7 (by omega)
    have hR := sub_agree_low (d0S k x nxt a2) (d0S k x nxt a2)
      (bigSigma1 (stateOf { x with x0 := a1 }).e)
      (bigSigma1 (stateOf { x with x0 := a2 }).e) 8 (by omega)
      (fun _ _ => rfl) hb_low8 7 (by omega)
    rw [hL, hR]
  have hcontra := congrArg (fun w : Word => w.getLsbD 7) hdelta_eq
  rw [hbit7_rewrite a2, hbit7_rewrite a1, hbit7_a2_B] at hcontra
  have hflip := sub_xor_bit6_diff_bit7 (d0S k x nxt a1) (d0S k x nxt a2)
    (bigSigma1 (stateOf { x with x0 := a1 }).e) 0x02100040#32
    hs_flip.1 hs_flip.2 (getLsbD_const_lt 0x02100040#32 6 (by decide)) (by decide) (by decide)
  rw [hflip] at hcontra
  cases ((d0S k x nxt a1 - (bigSigma1 (stateOf { x with x0 := a1 }).e ^^^ 0x02100040#32)) ^^^
         (d0S k x nxt a1 - bigSigma1 (stateOf { x with x0 := a1 }).e)).getLsbD 7 <;>
    simp at hcontra

/-! ### Offset `d = 4` (`x4`) -/

private def d4S (k : Word) (x : History) (nxt v : Word) : Word :=
  let h := { x with x4 := v }
  nxt - temp2 h.x0 h.x1 h.x2 - (stateOf h).h -
    choose (stateOf h).e (stateOf h).f (stateOf h).g - k

private theorem d4_split (k : Word) (x : History) (nxt v : Word) :
    sliceX4 k x nxt v = d4S k x nxt v - bigSigma1 (stateOf { x with x4 := v }).e :=
  impliedWord_split_bigSigma1 k { x with x4 := v } nxt

private theorem d4_e_msb (x : History) (v : Word) :
    (stateOf { x with x4 := v ^^^ 0x80000000#32 }).e =
      (stateOf { x with x4 := v }).e ^^^ 0x80000000#32 := by
  simp only [stateOf, add_msb_left]

private theorem d4S_msb_agree_low9 (k : Word) (x : History) (nxt v : Word) :
    ∀ i, i < 9 → (d4S k x nxt (v ^^^ 0x80000000#32)).getLsbD i = (d4S k x nxt v).getLsbD i := by
  have hm_low : ∀ i, i < 9 → (0x80000000#32 : Word).getLsbD i = false :=
    getLsbD_const_lt 0x80000000#32 9 (by decide)
  have hs0_low : ∀ i, i < 9 → (0x20040200#32 : Word).getLsbD i = false :=
    getLsbD_const_lt 0x20040200#32 9 (by decide)
  have hf_low : ∀ i, i < 9 →
      (stateOf { x with x4 := v ^^^ 0x80000000#32 }).f.getLsbD i =
      (stateOf { x with x4 := v }).f.getLsbD i := by
    have hmaj : ∀ i, i < 9 →
        (majority x.x2 x.x3 (v ^^^ 0x80000000#32)).getLsbD i = (majority x.x2 x.x3 v).getLsbD i := by
      intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm_low i hi, Bool.xor_false]
    have ht : ∀ i, i < 9 →
        (temp2 x.x2 x.x3 (v ^^^ 0x80000000#32)).getLsbD i = (temp2 x.x2 x.x3 v).getLsbD i :=
      add_agree_low _ _ _ _ 9 (by omega) (fun _ _ => rfl) hmaj
    exact add_agree_low x.x5 x.x5 _ _ 9 (by omega) (fun _ _ => rfl)
      (sub_agree_low x.x1 x.x1 _ _ 9 (by omega) (fun _ _ => rfl) ht)
  have hg_low : ∀ i, i < 9 →
      (stateOf { x with x4 := v ^^^ 0x80000000#32 }).g.getLsbD i =
      (stateOf { x with x4 := v }).g.getLsbD i := by
    have hmaj : ∀ i, i < 9 →
        (majority x.x3 (v ^^^ 0x80000000#32) x.x5).getLsbD i = (majority x.x3 v x.x5).getLsbD i := by
      intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm_low i hi, Bool.xor_false]
    have ht : ∀ i, i < 9 →
        (temp2 x.x3 (v ^^^ 0x80000000#32) x.x5).getLsbD i = (temp2 x.x3 v x.x5).getLsbD i :=
      add_agree_low _ _ _ _ 9 (by omega) (fun _ _ => rfl) hmaj
    exact add_agree_low x.x6 x.x6 _ _ 9 (by omega) (fun _ _ => rfl)
      (sub_agree_low x.x2 x.x2 _ _ 9 (by omega) (fun _ _ => rfl) ht)
  have hh_low : ∀ i, i < 9 →
      (stateOf { x with x4 := v ^^^ 0x80000000#32 }).h.getLsbD i =
      (stateOf { x with x4 := v }).h.getLsbD i := by
    have ht : ∀ i, i < 9 →
        (temp2 (v ^^^ 0x80000000#32) x.x5 x.x6).getLsbD i = (temp2 v x.x5 x.x6).getLsbD i := by
      apply add_agree_low _ _ _ _ 9 (by omega)
      · intro i hi
        rw [bigSigma0_xor, bigSigma0_msb, BitVec.getLsbD_xor, hs0_low i hi, Bool.xor_false]
      · intro i hi
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm_low i hi, Bool.xor_false]
    exact add_agree_low x.x7 x.x7 _ _ 9 (by omega) (fun _ _ => rfl)
      (sub_agree_low x.x3 x.x3 _ _ 9 (by omega) (fun _ _ => rfl) ht)
  have hch_low : ∀ i, i < 9 →
      (choose (stateOf { x with x4 := v ^^^ 0x80000000#32 }).e
              (stateOf { x with x4 := v ^^^ 0x80000000#32 }).f
              (stateOf { x with x4 := v ^^^ 0x80000000#32 }).g).getLsbD i =
      (choose (stateOf { x with x4 := v }).e
              (stateOf { x with x4 := v }).f
              (stateOf { x with x4 := v }).g).getLsbD i := by
    intro i hi
    rw [d4_e_msb]
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show i < 32 by omega, decide_true, Bool.true_and, hm_low i hi, Bool.xor_false,
      hf_low i hi, hg_low i hi]
  have h2 := sub_agree_low (nxt - temp2 x.x0 x.x1 x.x2) (nxt - temp2 x.x0 x.x1 x.x2) _ _ 9 (by omega)
    (fun _ _ => rfl) hh_low
  have h3 := sub_agree_low _ _ _ _ 9 (by omega) h2 hch_low
  exact sub_agree_low _ _ k k 9 (by omega) h3 (fun _ _ => rfl)

/-- **Universal `d = 4` MSB-Flip Bit-6 Theorem:**
Across ALL `2^256` backgrounds and EVERY `v : Word`, flipping bit 31 of `x4` leaves bits `0..5`
of `impliedWord` unchanged and strictly flips bit `6`. -/
theorem d4_msb_flip_bit6 (k : Word) (x : History) (nxt v : Word) :
    (∀ i, i < 6 → (sliceX4 k x nxt (v ^^^ 0x80000000#32)).getLsbD i = (sliceX4 k x nxt v).getLsbD i) ∧
    (sliceX4 k x nxt (v ^^^ 0x80000000#32)).getLsbD 6 = !((sliceX4 k x nxt v).getLsbD 6) := by
  rw [d4_split k x nxt (v ^^^ 0x80000000#32), d4_split k x nxt v, d4_e_msb, bigSigma1_xor, bigSigma1_msb]
  apply sub_flip_right_at (d4S k x nxt v) (d4S k x nxt (v ^^^ 0x80000000#32))
    (bigSigma1 (stateOf { x with x4 := v }).e)
    (bigSigma1 (stateOf { x with x4 := v }).e ^^^ 0x02100040#32) 6 (by omega)
  · intro i hi; exact d4S_msb_agree_low9 k x nxt v i (by omega)
  · intro i hi
    have hb := getLsbD_const_lt 0x02100040#32 6 (by decide) i hi
    simp [hb]
  · simp

/-- **Universal `d = 4` Non-Constancy** across all `2^256` backgrounds. -/
theorem d4_nonConst (k : Word) (x : History) (nxt : Word) :
    ¬ IsConst (sliceX4 k x nxt) := by
  intro hc
  have h := congrArg (fun w : Word => w.getLsbD 6) (hc (0#32 ^^^ 0x80000000#32) 0#32)
  rw [(d4_msb_flip_bit6 k x nxt 0#32).2] at h
  cases (sliceX4 k x nxt 0#32).getLsbD 6 <;> simp at h

/-- **Universal `d = 4` Non-Modular-Affinity** across all `2^256` backgrounds. -/
theorem d4_not_modAffine (k : Word) (x : History) (nxt : Word) :
    ¬ IsModAffine (sliceX4 k x nxt) := by
  intro haff
  have h0 := modAffine_msb_diff_low_zero haff 0#32 6 (by omega)
  have h6 := d4_msb_flip_bit6 k x nxt 0#32
  have hdiff : (sliceX4 k x nxt (0#32 ^^^ 0x80000000#32) - sliceX4 k x nxt 0#32).getLsbD 6 = true := by
    have hc6 : BitVec.carry 6 (sliceX4 k x nxt (0#32 ^^^ 0x80000000#32))
        (~~~(sliceX4 k x nxt 0#32)) true = true :=
      (carry_eq_of_low_eq _ _ _ _ true h6.1 (fun _ _ => rfl)).trans
        (carry_self_not_true 6 (by omega) _)
    rw [getLsbD_sub_eq _ _ 6 (by omega), h6.2, hc6]
    cases (sliceX4 k x nxt 0#32).getLsbD 6 <;> rfl
  rw [hdiff] at h0
  exact Bool.noConfusion h0

/-- **Universal `d = 4` Non-GF(2)-Affinity** across all `2^256` backgrounds. -/
theorem d4_not_xorAffine (k : Word) (x : History) (nxt : Word) :
    ¬ IsXorAffine (sliceX4 k x nxt) := by
  intro haff
  let u : Word := x.x0 - temp2 x.x1 x.x2 x.x3
  obtain ⟨a1, _, ha_diff⟩ := exists_a1_a2_add_diff_19_20 u
  let a2 : Word := a1 ^^^ 0x00080000#32
  have hdelta_eq := xorAffine_delta_eq haff a2 a1 0x80000000#32
  have he_diff : ∀ i, i < 32 → i ≠ 19 → i ≠ 20 →
      (stateOf { x with x4 := a2 }).e.getLsbD i = (stateOf { x with x4 := a1 }).e.getLsbD i := by
    intro i hi h19 h20
    exact ha_diff i hi h19 h20
  have hb_low8 : ∀ i, i < 8 →
      (bigSigma1 (stateOf { x with x4 := a2 }).e).getLsbD i =
      (bigSigma1 (stateOf { x with x4 := a1 }).e).getLsbD i :=
    bigSigma1_agree_low8_of_diff_19_20 _ _ he_diff
  have hs_flip :
      (∀ i, i < 6 → (d4S k x nxt a2).getLsbD i = (d4S k x nxt a1).getLsbD i) ∧
      (d4S k x nxt a2).getLsbD 6 = !((d4S k x nxt a1).getLsbD 6) := by
    have h19_low : ∀ i, i < 7 → (0x00080000#32 : Word).getLsbD i = false :=
      getLsbD_const_lt 0x00080000#32 7 (by decide)
    have hf_low : ∀ i, i < 7 →
        (stateOf { x with x4 := a2 }).f.getLsbD i = (stateOf { x with x4 := a1 }).f.getLsbD i := by
      have hmaj : ∀ i, i < 7 →
          (majority x.x2 x.x3 a2).getLsbD i = (majority x.x2 x.x3 a1).getLsbD i := by
        intro i hi
        change (majority x.x2 x.x3 (a1 ^^^ 0x00080000#32)).getLsbD i = _
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h19_low i hi, Bool.xor_false]
      exact add_agree_low x.x5 x.x5 _ _ 7 (by omega) (fun _ _ => rfl)
        (sub_agree_low x.x1 x.x1 _ _ 7 (by omega) (fun _ _ => rfl)
          (add_agree_low _ _ _ _ 7 (by omega) (fun _ _ => rfl) hmaj))
    have hg_low : ∀ i, i < 7 →
        (stateOf { x with x4 := a2 }).g.getLsbD i = (stateOf { x with x4 := a1 }).g.getLsbD i := by
      have hmaj : ∀ i, i < 7 →
          (majority x.x3 a2 x.x5).getLsbD i = (majority x.x3 a1 x.x5).getLsbD i := by
        intro i hi
        change (majority x.x3 (a1 ^^^ 0x00080000#32) x.x5).getLsbD i = _
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h19_low i hi, Bool.xor_false]
      exact add_agree_low x.x6 x.x6 _ _ 7 (by omega) (fun _ _ => rfl)
        (sub_agree_low x.x2 x.x2 _ _ 7 (by omega) (fun _ _ => rfl)
          (add_agree_low _ _ _ _ 7 (by omega) (fun _ _ => rfl) hmaj))
    have hch : ∀ i, i ≤ 6 →
        (choose (stateOf { x with x4 := a2 }).e (stateOf { x with x4 := a2 }).f (stateOf { x with x4 := a2 }).g).getLsbD i =
        (choose (stateOf { x with x4 := a1 }).e (stateOf { x with x4 := a1 }).f (stateOf { x with x4 := a1 }).g).getLsbD i := by
      intro i hi
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show i < 32 by omega, decide_true, Bool.true_and,
        he_diff i (by omega) (by omega) (by omega), hf_low i (by omega), hg_low i (by omega)]
    have ht4 :
        (∀ i, i < 6 → (temp2 a2 x.x5 x.x6).getLsbD i = (temp2 a1 x.x5 x.x6).getLsbD i) ∧
        (temp2 a2 x.x5 x.x6).getLsbD 6 = !((temp2 a1 x.x5 x.x6).getLsbD 6) := by
      apply add_flip_left_at (bigSigma0 a1) (bigSigma0 a2) (majority a1 x.x5 x.x6) (majority a2 x.x5 x.x6) 6 (by omega)
      · intro i hi
        change (bigSigma0 (a1 ^^^ 0x00080000#32)).getLsbD i = _
        rw [bigSigma0_xor, bigSigma0_bit19, BitVec.getLsbD_xor]
        have := getLsbD_const_lt 0x20020040#32 6 (by decide) i hi
        simp [this]
      · change (bigSigma0 (a1 ^^^ 0x00080000#32)).getLsbD 6 = _
        rw [bigSigma0_xor, bigSigma0_bit19, BitVec.getLsbD_xor]
        simp
      · intro i hi
        change (majority (a1 ^^^ 0x00080000#32) x.x5 x.x6).getLsbD i = _
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, h19_low i (by omega), Bool.xor_false]
    have hsub3 := sub_flip_right_at x.x3 x.x3 (temp2 a1 x.x5 x.x6) (temp2 a2 x.x5 x.x6) 6 (by omega)
      (fun _ _ => rfl) ht4.1 ht4.2
    have hh_flip :
        (∀ i, i < 6 → (stateOf { x with x4 := a2 }).h.getLsbD i = (stateOf { x with x4 := a1 }).h.getLsbD i) ∧
        (stateOf { x with x4 := a2 }).h.getLsbD 6 = !((stateOf { x with x4 := a1 }).h.getLsbD 6) := by
      have hcomm : ∀ w : Word, x.x7 + w = w + x.x7 := fun w => BitVec.add_comm x.x7 w
      change (∀ i, i < 6 → (x.x7 + (x.x3 - temp2 a2 x.x5 x.x6)).getLsbD i =
                           (x.x7 + (x.x3 - temp2 a1 x.x5 x.x6)).getLsbD i) ∧
             (x.x7 + (x.x3 - temp2 a2 x.x5 x.x6)).getLsbD 6 =
               !((x.x7 + (x.x3 - temp2 a1 x.x5 x.x6)).getLsbD 6)
      rw [hcomm (x.x3 - temp2 a2 x.x5 x.x6), hcomm (x.x3 - temp2 a1 x.x5 x.x6)]
      exact add_flip_left_at _ _ x.x7 x.x7 6 (by omega) hsub3.1 hsub3.2 (fun _ _ => rfl)
    have h2 := sub_flip_right_at (nxt - temp2 x.x0 x.x1 x.x2) (nxt - temp2 x.x0 x.x1 x.x2)
      (stateOf { x with x4 := a1 }).h (stateOf { x with x4 := a2 }).h 6 (by omega)
      (fun _ _ => rfl) hh_flip.1 hh_flip.2
    have h3 := sub_flip_left_at _ _ _ _ 6 (by omega) h2.1 h2.2 hch
    exact sub_flip_left_at _ _ k k 6 (by omega) h3.1 h3.2 (fun _ _ => rfl)
  have hbit7_rewrite : ∀ v : Word,
      (sliceX4 k x nxt (v ^^^ 0x80000000#32) ^^^ sliceX4 k x nxt v).getLsbD 7 =
      ((d4S k x nxt v - (bigSigma1 (stateOf { x with x4 := v }).e ^^^ 0x02100040#32)) ^^^
       (d4S k x nxt v - bigSigma1 (stateOf { x with x4 := v }).e)).getLsbD 7 := by
    intro v
    rw [d4_split k x nxt (v ^^^ 0x80000000#32), d4_split k x nxt v, d4_e_msb,
        bigSigma1_xor, bigSigma1_msb, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have h8 := sub_agree_low (d4S k x nxt v) (d4S k x nxt (v ^^^ 0x80000000#32))
      (bigSigma1 (stateOf { x with x4 := v }).e ^^^ 0x02100040#32)
      (bigSigma1 (stateOf { x with x4 := v }).e ^^^ 0x02100040#32) 8 (by omega)
      (fun i hi => d4S_msb_agree_low9 k x nxt v i (by omega)) (fun _ _ => rfl) 7 (by omega)
    rw [h8]
  have hbit7_a2_B :
      ((d4S k x nxt a2 - (bigSigma1 (stateOf { x with x4 := a2 }).e ^^^ 0x02100040#32)) ^^^
       (d4S k x nxt a2 - bigSigma1 (stateOf { x with x4 := a2 }).e)).getLsbD 7 =
      ((d4S k x nxt a2 - (bigSigma1 (stateOf { x with x4 := a1 }).e ^^^ 0x02100040#32)) ^^^
       (d4S k x nxt a2 - bigSigma1 (stateOf { x with x4 := a1 }).e)).getLsbD 7 := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have hL := sub_agree_low (d4S k x nxt a2) (d4S k x nxt a2)
      (bigSigma1 (stateOf { x with x4 := a1 }).e ^^^ 0x02100040#32)
      (bigSigma1 (stateOf { x with x4 := a2 }).e ^^^ 0x02100040#32) 8 (by omega)
      (fun _ _ => rfl) (fun i hi => by simp only [BitVec.getLsbD_xor, hb_low8 i hi]) 7 (by omega)
    have hR := sub_agree_low (d4S k x nxt a2) (d4S k x nxt a2)
      (bigSigma1 (stateOf { x with x4 := a1 }).e)
      (bigSigma1 (stateOf { x with x4 := a2 }).e) 8 (by omega)
      (fun _ _ => rfl) hb_low8 7 (by omega)
    rw [hL, hR]
  have hcontra := congrArg (fun w : Word => w.getLsbD 7) hdelta_eq
  rw [hbit7_rewrite a2, hbit7_rewrite a1, hbit7_a2_B] at hcontra
  have hflip := sub_xor_bit6_diff_bit7 (d4S k x nxt a1) (d4S k x nxt a2)
    (bigSigma1 (stateOf { x with x4 := a1 }).e) 0x02100040#32
    hs_flip.1 hs_flip.2 (getLsbD_const_lt 0x02100040#32 6 (by decide)) (by decide) (by decide)
  rw [hflip] at hcontra
  cases ((d4S k x nxt a1 - (bigSigma1 (stateOf { x with x4 := a1 }).e ^^^ 0x02100040#32)) ^^^
         (d4S k x nxt a1 - bigSigma1 (stateOf { x with x4 := a1 }).e)).getLsbD 7 <;>
    simp at hcontra

/-! ## Section 4: Universal Non-Constancy, Non-Modular-Affinity, and Non-GF(2)-Affinity for `d = 1` -/

theorem majority_eq_and_add_masked (v y z : Word) :
    majority v y z = (y &&& z) + (v &&& (y ^^^ z)) := by
  have hdisj : ∀ i, i < 32 → ((y &&& z).getLsbD i && (v &&& (y ^^^ z)).getLsbD i) = false := by
    intro i _hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases v.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  rw [add_eq_xor_of_disjoint _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases v.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem bit_and_mask_eq (m p : Word) (k : Nat) (hk : k < 32)
    (hm : m = 1#32 <<< k) :
    (m &&& p) = if p.getLsbD k then m else 0#32 := by
  subst hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hpk : p.getLsbD k = true
  · simp only [hpk, ite_true, BitVec.getLsbD_and, one_shl_getLsbD k i hk hi]
    by_cases hik : i = k
    · subst hik; simp [hpk]
    · simp [hik]
  · have hpf : p.getLsbD k = false := by cases h : p.getLsbD k <;> simp_all
    simp only [hpf, Bool.false_eq_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      one_shl_getLsbD k i hk hi]
    by_cases hik : i = k
    · subst hik; simp [hpf]
    · simp [hik]

theorem getLsbD_eq_div_mod2 (w : Word) (i : Nat) :
    w.getLsbD i = decide (w.toNat / 2 ^ i % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

private def d1S (k : Word) (x : History) (nxt v : Word) : Word :=
  let h := { x with x1 := v }
  nxt - temp2 h.x0 h.x1 h.x2 - (stateOf h).h -
    choose (stateOf h).e (stateOf h).f (stateOf h).g - k

private theorem d1_split (k : Word) (x : History) (nxt v : Word) :
    sliceX1 k x nxt v = d1S k x nxt v - bigSigma1 (stateOf { x with x1 := v }).e :=
  impliedWord_split_bigSigma1 k { x with x1 := v } nxt

private theorem d1_e_formula (x : History) (v : Word) :
    (stateOf { x with x1 := v }).e =
      (x.x4 + x.x0 - (x.x2 &&& x.x3)) - bigSigma0 v - (v &&& (x.x2 ^^^ x.x3)) := by
  simp only [stateOf, temp2]
  rw [majority_eq_and_add_masked v x.x2 x.x3]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- For any background `(x0, x2, x3, x4)`, one of `{0, 2^11, 2^12, 2^11 + 2^12}` makes
`e(a ^^^ M)` agree with `e(a)` on bits `{0..8, 11..14, 25..28}` and strictly flip bit `9`. -/
private theorem d1_exists_clean_msb_witness (x : History) :
    ∃ a : Word,
      (a = 0#32 ∨ a = 0x00000800#32 ∨ a = 0x00001000#32 ∨ a = 0x00001800#32) ∧
      let e0 := (stateOf { x with x1 := a }).e
      let e1 := (stateOf { x with x1 := a ^^^ 0x80000000#32 }).e
      (∀ i, i < 9 → e1.getLsbD i = e0.getLsbD i) ∧
      e1.getLsbD 9 = !(e0.getLsbD 9) ∧
      (∀ i, 11 ≤ i → i < 15 → e1.getLsbD i = e0.getLsbD i) ∧
      (∀ i, 25 ≤ i → i < 29 → e1.getLsbD i = e0.getLsbD i) := by
  let c : Word := x.x4 + x.x0 - (x.x2 &&& x.x3)
  let p : Word := x.x2 ^^^ x.x3
  let b11 : Word := if p.getLsbD 11 then 0x00000800#32 else 0#32
  let b12 : Word := if p.getLsbD 12 then 0x00001000#32 else 0#32
  let b31 : Word := if p.getLsbD 31 then 0x80000000#32 else 0#32
  have hb11_eq : (0x00000800#32 &&& p) = b11 :=
    bit_and_mask_eq 0x00000800#32 p 11 (by omega) rfl
  have hb12_eq : (0x00001000#32 &&& p) = b12 :=
    bit_and_mask_eq 0x00001000#32 p 12 (by omega) rfl
  have hb31_eq : (0x80000000#32 &&& p) = b31 :=
    bit_and_mask_eq 0x80000000#32 p 31 (by omega) rfl
  have hand_add : ∀ u v : Word, (∀ i, i < 32 → (u.getLsbD i && v.getLsbD i) = false) →
      ((u ^^^ v) &&& p) = (u &&& p) + (v &&& p) := by
    intro u v hdisj
    have h1 : ((u ^^^ v) &&& p) = (u &&& p) ^^^ (v &&& p) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases u.getLsbD i <;> cases v.getLsbD i <;> cases p.getLsbD i <;> rfl
    rw [h1]
    symm
    apply add_eq_xor_of_disjoint
    intro i hi
    have hd := hdisj i hi
    simp only [BitVec.getLsbD_and]
    cases hu : u.getLsbD i <;> cases hv : v.getLsbD i <;> cases p.getLsbD i <;> simp_all
  have h11_12 : ∀ i, i < 32 → ((0x00000800#32 : Word).getLsbD i && (0x00001000#32 : Word).getLsbD i) = false := by
    intro i hi
    have : ∀ j : Fin 32, ((0x00000800#32 : Word).getLsbD j.val && (0x00001000#32 : Word).getLsbD j.val) = false := by decide
    exact this ⟨i, hi⟩
  have h_and_1800 : (0x00001800#32 &&& p) = b11 + b12 := by
    rw [show (0x00001800#32 : Word) = 0x00000800#32 ^^^ 0x00001000#32 from rfl,
        hand_add _ _ h11_12, hb11_eq, hb12_eq]
  have h_e_msb_sub : ∀ a : Word, (∀ i, i < 32 → (a.getLsbD i && (0x80000000#32 : Word).getLsbD i) = false) →
      (stateOf { x with x1 := a ^^^ 0x80000000#32 }).e =
        (stateOf { x with x1 := a }).e - (bigSigma0 (a ^^^ 0x80000000#32) - bigSigma0 a) - b31 := by
    intro a hda
    rw [d1_e_formula, d1_e_formula, hand_add a 0x80000000#32 hda, hb31_eq]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc
      x.x4 + x.x0 + -(x.x2 &&& x.x3) + -bigSigma0 (a ^^^ 0x80000000#32) + (-(a &&& p) + -b31)
          = (bigSigma0 a + -bigSigma0 a) +
            (x.x4 + x.x0 + -(x.x2 &&& x.x3) + -bigSigma0 (a ^^^ 0x80000000#32) + (-(a &&& p) + -b31)) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = x.x4 + x.x0 + -(x.x2 &&& x.x3) + -bigSigma0 a + -(a &&& (x.x2 ^^^ x.x3)) +
            (-bigSigma0 (a ^^^ 0x80000000#32) + bigSigma0 a) + -b31 := by
            dsimp only [p]; ac_rfl
  -- Helper: from modular delta on e.toNat, conclude all 4 bit properties
  have h_from_sub_case : ∀ z : Word, (z.toNat / 2 ^ 10) % 2 = 1 → (z.toNat / 2 ^ 18) % 128 ≠ 0 →
      let z' := z - 0x20040200#32 - b31
      (∀ i, i < 9 → z'.getLsbD i = z.getLsbD i) ∧
      z'.getLsbD 9 = !(z.getLsbD 9) ∧
      (∀ i, 11 ≤ i → i < 15 → z'.getLsbD i = z.getLsbD i) ∧
      (∀ i, 25 ≤ i → i < 29 → z'.getLsbD i = z.getLsbD i) := by
    intro z h10 h18
    have hz := z.isLt
    have hdiff_mod : (z - 0x20040200#32 - b31).toNat % 2 ^ 29 =
        z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18) := by
      have hb31_val : b31.toNat = 0 ∨ b31.toNat = 2 ^ 31 := by
        dsimp [b31]; split <;> simp
      have hto : (z - 0x20040200#32 - b31).toNat =
          (z.toNat + (2 ^ 32 - 0x20040200) + (2 ^ 32 - b31.toNat)) % 2 ^ 32 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rcases hb31_val with hb0 | hb1 <;> omega
      rcases hb31_val with hb0 | hb1 <;> omega
    have hbit_eq : ∀ i, i < 29 →
        (z - 0x20040200#32 - b31).getLsbD i =
          decide ((z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18)) / 2 ^ i % 2 = 1) := by
      intro i hi
      rw [getLsbD_eq_div_mod2]
      have hmod_div : ∀ n : Nat, (n % 2 ^ 29) / 2 ^ i % 2 = n / 2 ^ i % 2 := by
        intro n
        have hdvd : 2 ^ (i + 1) ∣ 2 ^ 29 := Nat.pow_dvd_pow 2 (by omega)
        have h1 : (n % 2 ^ 29) % 2 ^ (i + 1) = n % 2 ^ (i + 1) := Nat.mod_mod_of_dvd n hdvd
        have h2 : ∀ m : Nat, m / 2 ^ i % 2 = (m % 2 ^ (i + 1)) / 2 ^ i := by
          intro m
          rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        rw [h2, h2, h1]
      rw [← hmod_div, hdiff_mod]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hbit_eq i (by omega), getLsbD_eq_div_mod2]
      have hpow : 2 ^ i ∣ 2 ^ 9 := Nat.pow_dvd_pow 2 (by omega)
      have hpow2 : 2 ^ (i + 1) ∣ 2 ^ 9 := Nat.pow_dvd_pow 2 (by omega)
      have hmod9 : (z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18)) % 2 ^ 9 = z.toNat % 2 ^ 9 := by omega
      have hdiv_eq : (z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18)) / 2 ^ i % 2 = z.toNat / 2 ^ i % 2 := by
        have h2 : ∀ m : Nat, m / 2 ^ i % 2 = (m % 2 ^ (i + 1)) / 2 ^ i := fun m => by
          rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        rw [h2, h2, ← Nat.mod_mod_of_dvd _ hpow2, hmod9, Nat.mod_mod_of_dvd _ hpow2]
      rw [hdiv_eq]
    · rw [hbit_eq 9 (by omega), getLsbD_eq_div_mod2]
      have : (z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18)) / 2 ^ 9 % 2 = 1 - z.toNat / 2 ^ 9 % 2 := by omega
      rw [this]
      have : z.toNat / 2 ^ 9 % 2 = 0 ∨ z.toNat / 2 ^ 9 % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    · intro i hi1 hi2
      rw [hbit_eq i (by omega), getLsbD_eq_div_mod2]
      have hmod15 : ((z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18)) / 2 ^ 11) % 16 = (z.toNat / 2 ^ 11) % 16 := by omega
      have hdiv_eq : (z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18)) / 2 ^ i % 2 = z.toNat / 2 ^ i % 2 := by
        have h1 : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
        rcases h1 with rfl | rfl | rfl | rfl <;> omega
      rw [hdiv_eq]
    · intro i hi1 hi2
      rw [hbit_eq i (by omega), getLsbD_eq_div_mod2]
      have hdiv_eq : (z.toNat % 2 ^ 29 - (2 ^ 9 + 2 ^ 18)) / 2 ^ i % 2 = z.toNat / 2 ^ i % 2 := by
        have h1 : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
        rcases h1 with rfl | rfl | rfl | rfl <;> omega
      rw [hdiv_eq]
  have h_from_add_case : ∀ z : Word, (z.toNat / 2 ^ 10) % 2 = 0 → (z.toNat / 2 ^ 18) % 128 ≠ 0 →
      let z' := z + 0x00000200#32 - 0x20040000#32 - b31
      (∀ i, i < 9 → z'.getLsbD i = z.getLsbD i) ∧
      z'.getLsbD 9 = !(z.getLsbD 9) ∧
      (∀ i, 11 ≤ i → i < 15 → z'.getLsbD i = z.getLsbD i) ∧
      (∀ i, 25 ≤ i → i < 29 → z'.getLsbD i = z.getLsbD i) := by
    intro z h10 h18
    have hz := z.isLt
    have hdiff_mod : (z + 0x00000200#32 - 0x20040000#32 - b31).toNat % 2 ^ 29 =
        z.toNat % 2 ^ 29 + 2 ^ 9 - 2 ^ 18 := by
      have hb31_val : b31.toNat = 0 ∨ b31.toNat = 2 ^ 31 := by
        dsimp [b31]; split <;> simp
      have hto : (z + 0x00000200#32 - 0x20040000#32 - b31).toNat =
          (z.toNat + 0x00000200 + (2 ^ 32 - 0x20040000) + (2 ^ 32 - b31.toNat)) % 2 ^ 32 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        rcases hb31_val with hb0 | hb1 <;> omega
      rcases hb31_val with hb0 | hb1 <;> omega
    have hbit_eq : ∀ i, i < 29 →
        (z + 0x00000200#32 - 0x20040000#32 - b31).getLsbD i =
          decide ((z.toNat % 2 ^ 29 + 2 ^ 9 - 2 ^ 18) / 2 ^ i % 2 = 1) := by
      intro i hi
      rw [getLsbD_eq_div_mod2]
      have hmod_div : ∀ n : Nat, (n % 2 ^ 29) / 2 ^ i % 2 = n / 2 ^ i % 2 := by
        intro n
        have hdvd : 2 ^ (i + 1) ∣ 2 ^ 29 := Nat.pow_dvd_pow 2 (by omega)
        have h1 : (n % 2 ^ 29) % 2 ^ (i + 1) = n % 2 ^ (i + 1) := Nat.mod_mod_of_dvd n hdvd
        have h2 : ∀ m : Nat, m / 2 ^ i % 2 = (m % 2 ^ (i + 1)) / 2 ^ i := by
          intro m; rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        rw [h2, h2, h1]
      rw [← hmod_div, hdiff_mod]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hbit_eq i (by omega), getLsbD_eq_div_mod2]
      have hpow2 : 2 ^ (i + 1) ∣ 2 ^ 9 := Nat.pow_dvd_pow 2 (by omega)
      have hmod9 : (z.toNat % 2 ^ 29 + 2 ^ 9 - 2 ^ 18) % 2 ^ 9 = z.toNat % 2 ^ 9 := by omega
      have hdiv_eq : (z.toNat % 2 ^ 29 + 2 ^ 9 - 2 ^ 18) / 2 ^ i % 2 = z.toNat / 2 ^ i % 2 := by
        have h2 : ∀ m : Nat, m / 2 ^ i % 2 = (m % 2 ^ (i + 1)) / 2 ^ i := fun m => by
          rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        rw [h2, h2, ← Nat.mod_mod_of_dvd _ hpow2, hmod9, Nat.mod_mod_of_dvd _ hpow2]
      rw [hdiv_eq]
    · rw [hbit_eq 9 (by omega), getLsbD_eq_div_mod2]
      have : (z.toNat % 2 ^ 29 + 2 ^ 9 - 2 ^ 18) / 2 ^ 9 % 2 = 1 - z.toNat / 2 ^ 9 % 2 := by omega
      rw [this]
      have : z.toNat / 2 ^ 9 % 2 = 0 ∨ z.toNat / 2 ^ 9 % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    · intro i hi1 hi2
      rw [hbit_eq i (by omega), getLsbD_eq_div_mod2]
      have hdiv_eq : (z.toNat % 2 ^ 29 + 2 ^ 9 - 2 ^ 18) / 2 ^ i % 2 = z.toNat / 2 ^ i % 2 := by
        have h1 : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
        rcases h1 with rfl | rfl | rfl | rfl <;> omega
      rw [hdiv_eq]
    · intro i hi1 hi2
      rw [hbit_eq i (by omega), getLsbD_eq_div_mod2]
      have hdiv_eq : (z.toNat % 2 ^ 29 + 2 ^ 9 - 2 ^ 18) / 2 ^ i % 2 = z.toNat / 2 ^ i % 2 := by
        have h1 : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
        rcases h1 with rfl | rfl | rfl | rfl <;> omega
      rw [hdiv_eq]
  -- Evaluate the 4 candidates' e values
  have he0 : (stateOf { x with x1 := 0#32 }).e = c := by
    rw [d1_e_formula]
    have hs0 : bigSigma0 0#32 = 0#32 := by decide
    simp [hs0, c]
  have he12 : (stateOf { x with x1 := 0x00001000#32 }).e = c - 0x80400400#32 - b12 := by
    rw [d1_e_formula, show bigSigma0 0x00001000#32 = 0x80400400#32 by decide, hb12_eq]
  have he11 : (stateOf { x with x1 := 0x00000800#32 }).e = c - 0x40200200#32 - b11 := by
    rw [d1_e_formula, show bigSigma0 0x00000800#32 = 0x40200200#32 by decide, hb11_eq]
  have he1112 : (stateOf { x with x1 := 0x00001800#32 }).e = c - 0xc0600600#32 - (b11 + b12) := by
    rw [d1_e_formula, show bigSigma0 0x00001800#32 = 0xc0600600#32 by decide, h_and_1800]
  -- Pick the right candidate by arithmetic on c.toNat!
  have hb11_cases : b11.toNat = 0 ∨ b11.toNat = 2 ^ 11 := by dsimp [b11]; split <;> simp
  have hb12_cases : b12.toNat = 0 ∨ b12.toNat = 2 ^ 12 := by dsimp [b12]; split <;> simp
  have hc_lt := c.isLt
  by_cases hA : (c.toNat / 2 ^ 10) % 2 = 1 ∧ (c.toNat / 2 ^ 18) % 128 ≠ 0
  · refine ⟨0#32, Or.inl rfl, ?_⟩
    have hm := h_e_msb_sub 0#32 (fun _ _ => by simp)
    have hds : bigSigma0 (0#32 ^^^ 0x80000000#32) - bigSigma0 0#32 = 0x20040200#32 := by decide
    rw [hm, hds, he0]
    exact h_from_sub_case c hA.1 hA.2
  · by_cases hB : ((stateOf { x with x1 := 0x00001000#32 }).e.toNat / 2 ^ 10) % 2 = 1 ∧
                  ((stateOf { x with x1 := 0x00001000#32 }).e.toNat / 2 ^ 18) % 128 ≠ 0
    · refine ⟨0x00001000#32, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      have hda : ∀ i, i < 32 → ((0x00001000#32 : Word).getLsbD i && (0x80000000#32 : Word).getLsbD i) = false := by
        intro i hi
        have : ∀ j : Fin 32, ((0x00001000#32 : Word).getLsbD j.val && (0x80000000#32 : Word).getLsbD j.val) = false := by decide
        exact this ⟨i, hi⟩
      have hm := h_e_msb_sub 0x00001000#32 hda
      have hds : bigSigma0 (0x00001000#32 ^^^ 0x80000000#32) - bigSigma0 0x00001000#32 = 0x20040200#32 := by decide
      rw [hm, hds]
      exact h_from_sub_case _ hB.1 hB.2
    · by_cases hC : ((stateOf { x with x1 := 0x00000800#32 }).e.toNat / 2 ^ 10) % 2 = 0
      · refine ⟨0x00000800#32, Or.inr (Or.inl rfl), ?_⟩
        have hda : ∀ i, i < 32 → ((0x00000800#32 : Word).getLsbD i && (0x80000000#32 : Word).getLsbD i) = false := by
          intro i hi
          have : ∀ j : Fin 32, ((0x00000800#32 : Word).getLsbD j.val && (0x80000000#32 : Word).getLsbD j.val) = false := by decide
          exact this ⟨i, hi⟩
        have hm := h_e_msb_sub 0x00000800#32 hda
        have hds : bigSigma0 (0x00000800#32 ^^^ 0x80000000#32) - bigSigma0 0x00000800#32 =
            0x20040000#32 - 0x00000200#32 := by decide
        have hrew : (stateOf { x with x1 := 0x00000800#32 }).e - (0x20040000#32 - 0x00000200#32) - b31 =
            (stateOf { x with x1 := 0x00000800#32 }).e + 0x00000200#32 - 0x20040000#32 - b31 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
        rw [hm, hds, hrew]
        apply h_from_add_case _ hC
        rw [he11]
        rw [he12] at hB
        have h11_toNat : (c - 0x40200200#32 - b11).toNat =
            (c.toNat + (2 ^ 32 - 0x40200200) + (2 ^ 32 - b11.toNat)) % 2 ^ 32 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb11_cases with h0 | h1 <;> omega
        have h12_toNat : (c - 0x80400400#32 - b12).toNat =
            (c.toNat + (2 ^ 32 - 0x80400400) + (2 ^ 32 - b12.toNat)) % 2 ^ 32 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb12_cases with h0 | h1 <;> omega
        rw [h11_toNat]; rw [h12_toNat] at hB
        rcases hb11_cases with h11_0 | h11_1 <;> rcases hb12_cases with h12_0 | h12_1 <;> omega
      · refine ⟨0x00001800#32, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        have hda : ∀ i, i < 32 → ((0x00001800#32 : Word).getLsbD i && (0x80000000#32 : Word).getLsbD i) = false := by
          intro i hi
          have : ∀ j : Fin 32, ((0x00001800#32 : Word).getLsbD j.val && (0x80000000#32 : Word).getLsbD j.val) = false := by decide
          exact this ⟨i, hi⟩
        have hm := h_e_msb_sub 0x00001800#32 hda
        have hds : bigSigma0 (0x00001800#32 ^^^ 0x80000000#32) - bigSigma0 0x00001800#32 =
            0x20040000#32 - 0x00000200#32 := by decide
        have hrew : (stateOf { x with x1 := 0x00001800#32 }).e - (0x20040000#32 - 0x00000200#32) - b31 =
            (stateOf { x with x1 := 0x00001800#32 }).e + 0x00000200#32 - 0x20040000#32 - b31 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
        rw [hm, hds, hrew]
        rw [he11] at hC
        rw [he12] at hB
        have h11_toNat : (c - 0x40200200#32 - b11).toNat =
            (c.toNat + (2 ^ 32 - 0x40200200) + (2 ^ 32 - b11.toNat)) % 2 ^ 32 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb11_cases with h0 | h1 <;> omega
        have h12_toNat : (c - 0x80400400#32 - b12).toNat =
            (c.toNat + (2 ^ 32 - 0x80400400) + (2 ^ 32 - b12.toNat)) % 2 ^ 32 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb12_cases with h0 | h1 <;> omega
        have h1112_toNat : (stateOf { x with x1 := 0x00001800#32 }).e.toNat =
            (c.toNat + (2 ^ 32 - 0xc0600600) + (2 ^ 32 - (b11.toNat + b12.toNat))) % 2 ^ 32 := by
          rw [he1112]
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
          rcases hb11_cases with h0 | h1 <;> rcases hb12_cases with g0 | g1 <;> omega
        rw [h11_toNat] at hC
        rw [h12_toNat] at hB
        apply h_from_add_case
        · rw [h1112_toNat]
          rcases hb11_cases with h11_0 | h11_1 <;> rcases hb12_cases with h12_0 | h12_1 <;> omega
        · rw [h1112_toNat]
          rcases hb11_cases with h11_0 | h11_1 <;> rcases hb12_cases with h12_0 | h12_1 <;> omega

/-- **Universal `d = 1` MSB-Flip Bit-3 Witness Theorem:**
Across ALL `2^256` backgrounds, one of the 4 candidates `a ∈ {0, 2^11, 2^12, 2^11 + 2^12}`
leaves bits `0..2` of `impliedWord` unchanged under `x1 ↦ x1 ^^^ M` and strictly flips bit `3`. -/
theorem d1_exists_msb_flip_bit3 (k : Word) (x : History) (nxt : Word) :
    ∃ a : Word,
      (a = 0#32 ∨ a = 0x00000800#32 ∨ a = 0x00001000#32 ∨ a = 0x00001800#32) ∧
      (∀ i, i < 3 → (sliceX1 k x nxt (a ^^^ 0x80000000#32)).getLsbD i = (sliceX1 k x nxt a).getLsbD i) ∧
      (sliceX1 k x nxt (a ^^^ 0x80000000#32)).getLsbD 3 = !((sliceX1 k x nxt a).getLsbD 3) := by
  obtain ⟨a, ha_mem, he_low, he9, he11, he25⟩ := d1_exists_clean_msb_witness x
  refine ⟨a, ha_mem, ?_⟩
  rw [d1_split k x nxt (a ^^^ 0x80000000#32), d1_split k x nxt a]
  have hm_low : ∀ i, i < 4 → (0x80000000#32 : Word).getLsbD i = false :=
    getLsbD_const_lt 0x80000000#32 4 (by decide)
  have hd1S_low : ∀ i, i ≤ 3 → (d1S k x nxt (a ^^^ 0x80000000#32)).getLsbD i = (d1S k x nxt a).getLsbD i := by
    have ht0 : ∀ i, i < 4 →
        (temp2 x.x0 (a ^^^ 0x80000000#32) x.x2).getLsbD i = (temp2 x.x0 a x.x2).getLsbD i := by
      apply add_agree_low _ _ _ _ 4 (by omega) (fun _ _ => rfl)
      intro i hi
      simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hm_low i hi, Bool.xor_false]
    have hf_low : ∀ i, i < 4 →
        (stateOf { x with x1 := a ^^^ 0x80000000#32 }).f.getLsbD i =
        (stateOf { x with x1 := a }).f.getLsbD i := by
      intro i hi
      change (x.x5 + ((a ^^^ 0x80000000#32) - temp2 x.x2 x.x3 x.x4)).getLsbD i =
             (x.x5 + (a - temp2 x.x2 x.x3 x.x4)).getLsbD i
      rw [sub_msb_left, add_msb_right, BitVec.getLsbD_xor, hm_low i hi, Bool.xor_false]
    have hch : ∀ i, i < 4 →
        (choose (stateOf { x with x1 := a ^^^ 0x80000000#32 }).e
                (stateOf { x with x1 := a ^^^ 0x80000000#32 }).f
                (stateOf { x with x1 := a ^^^ 0x80000000#32 }).g).getLsbD i =
        (choose (stateOf { x with x1 := a }).e
                (stateOf { x with x1 := a }).f
                (stateOf { x with x1 := a }).g).getLsbD i := by
      intro i hi
      have hg_eq : (stateOf { x with x1 := a ^^^ 0x80000000#32 }).g = (stateOf { x with x1 := a }).g := rfl
      rw [hg_eq]
      simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
        show i < 32 by omega, decide_true, Bool.true_and,
        he_low i (by omega), hf_low i hi]
    have h1 := sub_agree_low nxt nxt _ _ 4 (by omega) (fun _ _ => rfl) ht0
    have h2 := sub_agree_low _ _ (stateOf { x with x1 := a }).h (stateOf { x with x1 := a ^^^ 0x80000000#32 }).h 4 (by omega) h1 (fun _ _ => rfl)
    have h3 := sub_agree_low _ _ _ _ 4 (by omega) h2 hch
    have h4 := sub_agree_low _ _ k k 4 (by omega) h3 (fun _ _ => rfl)
    intro i hi; exact h4 i (by omega)
  apply sub_flip_right_at (d1S k x nxt a) (d1S k x nxt (a ^^^ 0x80000000#32))
    (bigSigma1 (stateOf { x with x1 := a }).e)
    (bigSigma1 (stateOf { x with x1 := a ^^^ 0x80000000#32 }).e) 3 (by omega)
    hd1S_low
  · intro i hi
    rw [getLsbD_bigSigma1 _ i (by omega), getLsbD_bigSigma1 _ i (by omega)]
    have h6 : (i + 6) % 32 = i + 6 := by omega
    have h11' : (i + 11) % 32 = i + 11 := by omega
    have h25' : (i + 25) % 32 = i + 25 := by omega
    rw [h6, h11', h25', he_low (i + 6) (by omega), he11 (i + 11) (by omega) (by omega),
        he25 (i + 25) (by omega) (by omega)]
  · rw [getLsbD_bigSigma1 _ 3 (by omega), getLsbD_bigSigma1 _ 3 (by omega)]
    change ((stateOf { x with x1 := a ^^^ 0x80000000#32 }).e.getLsbD 9 ^^
            (stateOf { x with x1 := a ^^^ 0x80000000#32 }).e.getLsbD 14 ^^
            (stateOf { x with x1 := a ^^^ 0x80000000#32 }).e.getLsbD 28) =
           !((stateOf { x with x1 := a }).e.getLsbD 9 ^^
             (stateOf { x with x1 := a }).e.getLsbD 14 ^^
             (stateOf { x with x1 := a }).e.getLsbD 28)
    rw [he9, he11 14 (by omega) (by omega), he25 28 (by omega) (by omega)]
    cases (stateOf { x with x1 := a }).e.getLsbD 9 <;>
    cases (stateOf { x with x1 := a }).e.getLsbD 14 <;>
    cases (stateOf { x with x1 := a }).e.getLsbD 28 <;> rfl

/-- **Universal `d = 1` Non-Constancy** across all `2^256` backgrounds. -/
theorem d1_nonConst (k : Word) (x : History) (nxt : Word) :
    ¬ IsConst (sliceX1 k x nxt) := by
  intro hc
  obtain ⟨a, _, _, h3⟩ := d1_exists_msb_flip_bit3 k x nxt
  have h := congrArg (fun w : Word => w.getLsbD 3) (hc (a ^^^ 0x80000000#32) a)
  rw [h3] at h
  cases (sliceX1 k x nxt a).getLsbD 3 <;> simp at h

/-- **Universal `d = 1` Non-Modular-Affinity** across all `2^256` backgrounds. -/
theorem d1_not_modAffine (k : Word) (x : History) (nxt : Word) :
    ¬ IsModAffine (sliceX1 k x nxt) := by
  intro haff
  obtain ⟨a, _, hlow, h3⟩ := d1_exists_msb_flip_bit3 k x nxt
  have h0 := modAffine_msb_diff_low_zero haff a 3 (by omega)
  have hdiff : (sliceX1 k x nxt (a ^^^ 0x80000000#32) - sliceX1 k x nxt a).getLsbD 3 = true := by
    have hc3 : BitVec.carry 3 (sliceX1 k x nxt (a ^^^ 0x80000000#32))
        (~~~(sliceX1 k x nxt a)) true = true :=
      (carry_eq_of_low_eq _ _ _ _ true hlow (fun _ _ => rfl)).trans
        (carry_self_not_true 3 (by omega) _)
    rw [getLsbD_sub_eq _ _ 3 (by omega), h3, hc3]
    cases (sliceX1 k x nxt a).getLsbD 3 <;> rfl
  rw [hdiff] at h0
  exact Bool.noConfusion h0

private theorem d1_exists_xor_witness (x : History) :
    ∃ a : Word,
      (a = 0#32 ∨ a = 0x00000040#32 ∨ a = 0x04000000#32 ∨ a = 0x04000040#32) ∧
      ((stateOf { x with x1 := a }).e.toNat / 8) % 8 ≠ 0 ∧
      ((stateOf { x with x1 := a }).e.toNat / 2 ^ 22) % 8 ≠ 0 := by
  let c : Word := x.x4 + x.x0 - (x.x2 &&& x.x3)
  let p : Word := x.x2 ^^^ x.x3
  let b6 : Word := if p.getLsbD 6 then 0x00000040#32 else 0#32
  let b26 : Word := if p.getLsbD 26 then 0x04000000#32 else 0#32
  have hb6_eq : (0x00000040#32 &&& p) = b6 := bit_and_mask_eq 0x00000040#32 p 6 (by omega) rfl
  have hb26_eq : (0x04000000#32 &&& p) = b26 := bit_and_mask_eq 0x04000000#32 p 26 (by omega) rfl
  have hand_add : ∀ u v : Word, (∀ i, i < 32 → (u.getLsbD i && v.getLsbD i) = false) →
      ((u ^^^ v) &&& p) = (u &&& p) + (v &&& p) := by
    intro u v hdisj
    have h1 : ((u ^^^ v) &&& p) = (u &&& p) ^^^ (v &&& p) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases u.getLsbD i <;> cases v.getLsbD i <;> cases p.getLsbD i <;> rfl
    rw [h1]
    symm
    apply add_eq_xor_of_disjoint
    intro i hi
    have hd := hdisj i hi
    simp only [BitVec.getLsbD_and]
    cases hu : u.getLsbD i <;> cases hv : v.getLsbD i <;> cases p.getLsbD i <;> simp_all
  have he0 : (stateOf { x with x1 := 0#32 }).e = c := by
    rw [d1_e_formula, show bigSigma0 0#32 = 0#32 by decide]; simp [c]
  have he6 : (stateOf { x with x1 := 0x00000040#32 }).e = c - 0x02010010#32 - b6 := by
    rw [d1_e_formula, show bigSigma0 0x00000040#32 = 0x02010010#32 by decide, hb6_eq]
  have he26 : (stateOf { x with x1 := 0x04000000#32 }).e = c - 0x01002010#32 - b26 := by
    rw [d1_e_formula, show bigSigma0 0x04000000#32 = 0x01002010#32 by decide, hb26_eq]
  have h6_26 : ∀ i, i < 32 → ((0x00000040#32 : Word).getLsbD i && (0x04000000#32 : Word).getLsbD i) = false := by
    intro i hi
    have : ∀ j : Fin 32, ((0x00000040#32 : Word).getLsbD j.val && (0x04000000#32 : Word).getLsbD j.val) = false := by decide
    exact this ⟨i, hi⟩
  have he626 : (stateOf { x with x1 := 0x04000040#32 }).e = c - 0x03012000#32 - (b6 + b26) := by
    rw [d1_e_formula, show bigSigma0 0x04000040#32 = 0x03012000#32 by decide,
        show (0x04000040#32 : Word) = 0x00000040#32 ^^^ 0x04000000#32 from rfl,
        hand_add _ _ h6_26, hb6_eq, hb26_eq]
  have hb6_c : b6.toNat = 0 ∨ b6.toNat = 2 ^ 6 := by dsimp [b6]; split <;> simp
  have hb26_c : b26.toNat = 0 ∨ b26.toNat = 2 ^ 26 := by dsimp [b26]; split <;> simp
  have hc_lt := c.isLt
  by_cases h0 : (c.toNat / 8) % 8 ≠ 0 ∧ (c.toNat / 2 ^ 22) % 8 ≠ 0
  · exact ⟨0#32, Or.inl rfl, by rw [he0]; exact h0.1, by rw [he0]; exact h0.2⟩
  · by_cases h1 : (c.toNat / 8) % 8 ≠ 0
    · refine ⟨0x04000040#32, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
      · rw [he626]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        rcases hb6_c with g0 | g1 <;> rcases hb26_c with d0 | d1 <;> omega
      · rw [he626]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        rcases hb6_c with g0 | g1 <;> rcases hb26_c with d0 | d1 <;> omega
    · by_cases h2 : (c.toNat / 2 ^ 22) % 8 = 0 ∨ (c.toNat / 2 ^ 22) % 8 = 1 ∨ (c.toNat / 2 ^ 22) % 8 = 7
      · refine ⟨0x04000000#32, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩
        · rw [he26]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb26_c with d0 | d1 <;> omega
        · rw [he26]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb26_c with d0 | d1 <;> omega
      · refine ⟨0x00000040#32, Or.inr (Or.inl rfl), ?_, ?_⟩
        · rw [he6]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb6_c with g0 | g1 <;> omega
        · rw [he6]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rcases hb6_c with g0 | g1 <;> omega

private theorem d1_xor_e_bits (x : History) (a : Word)
    (ha_mem : a = 0#32 ∨ a = 0x00000040#32 ∨ a = 0x04000000#32 ∨ a = 0x04000040#32)
    (he_low3 : ((stateOf { x with x1 := a }).e.toNat / 8) % 8 ≠ 0)
    (he_hi3 : ((stateOf { x with x1 := a }).e.toNat / 2 ^ 22) % 8 ≠ 0) :
    let ea := (stateOf { x with x1 := a }).e
    let e1 := (stateOf { x with x1 := a ^^^ 1#32 }).e
    let e4 := (stateOf { x with x1 := a ^^^ 4#32 }).e
    let e5 := (stateOf { x with x1 := a ^^^ 5#32 }).e
    let p0 := (x.x2 ^^^ x.x3).getLsbD 0
    e1.getLsbD 6 = ea.getLsbD 6 ∧
    e4.getLsbD 6 = ea.getLsbD 6 ∧
    e5.getLsbD 6 = ea.getLsbD 6 ∧
    e4.getLsbD 11 = ea.getLsbD 11 ∧
    e5.getLsbD 11 = e1.getLsbD 11 ∧
    e1.getLsbD 25 = ea.getLsbD 25 ∧
    e4.getLsbD 25 = ea.getLsbD 25 ∧
    e5.getLsbD 25 = ea.getLsbD 25 ∧
    e1.getLsbD 0 = (ea.getLsbD 0 ^^ p0) ∧
    e4.getLsbD 0 = !(ea.getLsbD 0) ∧
    e5.getLsbD 0 = !(ea.getLsbD 0 ^^ p0) := by
  let p : Word := x.x2 ^^^ x.x3
  let b0 : Word := if p.getLsbD 0 then 1#32 else 0#32
  let b2 : Word := if p.getLsbD 2 then 4#32 else 0#32
  have hb0_eq : (1#32 &&& p) = b0 := bit_and_mask_eq 1#32 p 0 (by omega) rfl
  have hb2_eq : (4#32 &&& p) = b2 := bit_and_mask_eq 4#32 p 2 (by omega) rfl
  have hand_add : ∀ u v : Word, (∀ i, i < 32 → (u.getLsbD i && v.getLsbD i) = false) →
      ((u ^^^ v) &&& p) = (u &&& p) + (v &&& p) := by
    intro u v hdisj
    have h1 : ((u ^^^ v) &&& p) = (u &&& p) ^^^ (v &&& p) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases u.getLsbD i <;> cases v.getLsbD i <;> cases p.getLsbD i <;> rfl
    rw [h1]
    symm
    apply add_eq_xor_of_disjoint
    intro i hi
    have hd := hdisj i hi
    simp only [BitVec.getLsbD_and]
    cases hu : u.getLsbD i <;> cases hv : v.getLsbD i <;> cases p.getLsbD i <;> simp_all
  have he_ea_1 : (stateOf { x with x1 := a ^^^ 1#32 }).e =
      (stateOf { x with x1 := a }).e - 0x40080400#32 - b0 := by
    have hdisj : ∀ i, i < 32 → (a.getLsbD i && (1#32 : Word).getLsbD i) = false := by
      rcases ha_mem with rfl | rfl | rfl | rfl <;> intro i hi
      · simp
      · exact (by decide : ∀ j : Fin 32, ((0x00000040#32 : Word).getLsbD j.val && (1#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
      · exact (by decide : ∀ j : Fin 32, ((0x04000000#32 : Word).getLsbD j.val && (1#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
      · exact (by decide : ∀ j : Fin 32, ((0x04000040#32 : Word).getLsbD j.val && (1#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
    have hs0 : bigSigma0 (a ^^^ 1#32) - bigSigma0 a = 0x40080400#32 := by
      rcases ha_mem with rfl | rfl | rfl | rfl <;> decide
    rw [d1_e_formula, d1_e_formula, hand_add a 1#32 hdisj, hb0_eq]
    rw [show bigSigma0 (a ^^^ 1#32) = 0x40080400#32 + bigSigma0 a by
        rw [← hs0, BitVec.sub_add_cancel]]
    dsimp only [p]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have he_ea_4 : (stateOf { x with x1 := a ^^^ 4#32 }).e =
      (stateOf { x with x1 := a }).e - 0x00201001#32 - b2 := by
    have hdisj : ∀ i, i < 32 → (a.getLsbD i && (4#32 : Word).getLsbD i) = false := by
      rcases ha_mem with rfl | rfl | rfl | rfl <;> intro i hi
      · simp
      · exact (by decide : ∀ j : Fin 32, ((0x00000040#32 : Word).getLsbD j.val && (4#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
      · exact (by decide : ∀ j : Fin 32, ((0x04000000#32 : Word).getLsbD j.val && (4#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
      · exact (by decide : ∀ j : Fin 32, ((0x04000040#32 : Word).getLsbD j.val && (4#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
    have hs0 : bigSigma0 (a ^^^ 4#32) - bigSigma0 a = 0x00201001#32 := by
      rcases ha_mem with rfl | rfl | rfl | rfl <;> decide
    rw [d1_e_formula, d1_e_formula, hand_add a 4#32 hdisj, hb2_eq]
    rw [show bigSigma0 (a ^^^ 4#32) = 0x00201001#32 + bigSigma0 a by
        rw [← hs0, BitVec.sub_add_cancel]]
    dsimp only [p]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have he_ea_5 : (stateOf { x with x1 := a ^^^ 5#32 }).e =
      (stateOf { x with x1 := a }).e - 0x40281401#32 - (b0 + b2) := by
    have hdisj : ∀ i, i < 32 → (a.getLsbD i && (5#32 : Word).getLsbD i) = false := by
      rcases ha_mem with rfl | rfl | rfl | rfl <;> intro i hi
      · simp
      · exact (by decide : ∀ j : Fin 32, ((0x00000040#32 : Word).getLsbD j.val && (5#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
      · exact (by decide : ∀ j : Fin 32, ((0x04000000#32 : Word).getLsbD j.val && (5#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
      · exact (by decide : ∀ j : Fin 32, ((0x04000040#32 : Word).getLsbD j.val && (5#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
    have h14 : ∀ i, i < 32 → ((1#32 : Word).getLsbD i && (4#32 : Word).getLsbD i) = false := by
      intro i hi
      exact (by decide : ∀ j : Fin 32, ((1#32 : Word).getLsbD j.val && (4#32 : Word).getLsbD j.val) = false) ⟨i, hi⟩
    have h5p : (5#32 &&& p) = b0 + b2 := by
      rw [show (5#32 : Word) = 1#32 ^^^ 4#32 from rfl, hand_add 1#32 4#32 h14, hb0_eq, hb2_eq]
    have hs0 : bigSigma0 (a ^^^ 5#32) - bigSigma0 a = 0x40281401#32 := by
      rcases ha_mem with rfl | rfl | rfl | rfl <;> decide
    rw [d1_e_formula, d1_e_formula, hand_add a 5#32 hdisj, h5p]
    rw [show bigSigma0 (a ^^^ 5#32) = 0x40281401#32 + bigSigma0 a by
        rw [← hs0, BitVec.sub_add_cancel]]
    dsimp only [p]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  let ea := (stateOf { x with x1 := a }).e
  have hea_low3 : (ea.toNat / 8) % 8 ≠ 0 := he_low3
  have hea_hi3 : (ea.toNat / 2 ^ 22) % 8 ≠ 0 := he_hi3
  have hea_lt := ea.isLt
  have hb0_c : b0.toNat = 0 ∨ b0.toNat = 1 := by dsimp [b0]; split <;> simp
  have hb2_c : b2.toNat = 0 ∨ b2.toNat = 4 := by dsimp [b2]; split <;> simp
  have h1_toNat : (stateOf { x with x1 := a ^^^ 1#32 }).e.toNat =
      (ea.toNat + (2 ^ 32 - 0x40080400) + (2 ^ 32 - b0.toNat)) % 2 ^ 32 := by
    rw [he_ea_1]; change (ea - 0x40080400#32 - b0).toNat = _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rcases hb0_c with h0 | h1 <;> omega
  have h4_toNat : (stateOf { x with x1 := a ^^^ 4#32 }).e.toNat =
      (ea.toNat + (2 ^ 32 - 0x00201001) + (2 ^ 32 - b2.toNat)) % 2 ^ 32 := by
    rw [he_ea_4]; change (ea - 0x00201001#32 - b2).toNat = _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rcases hb2_c with h0 | h1 <;> omega
  have h5_toNat : (stateOf { x with x1 := a ^^^ 5#32 }).e.toNat =
      (ea.toNat + (2 ^ 32 - 0x40281401) + (2 ^ 32 - (b0.toNat + b2.toNat))) % 2 ^ 32 := by
    rw [he_ea_5]; change (ea - 0x40281401#32 - (b0 + b2)).toNat = _
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hb0_c with h0 | h1 <;> rcases hb2_c with g0 | g1 <;> omega
  have hsub0 : ∀ u w : Word, (u - w).getLsbD 0 = (u.getLsbD 0 ^^ w.getLsbD 0) := by
    intro u w; rw [getLsbD_sub_eq u w 0 (by omega), BitVec.carry_zero]
    cases u.getLsbD 0 <;> cases w.getLsbD 0 <;> rfl
  have hadd0 : ∀ u w : Word, (u + w).getLsbD 0 = (u.getLsbD 0 ^^ w.getLsbD 0) := by
    intro u w; rw [BitVec.getLsbD_add (by omega), BitVec.carry_zero, Bool.xor_false]
  have hb0_bit0 : b0.getLsbD 0 = p.getLsbD 0 := by
    dsimp [b0]; cases p.getLsbD 0 <;> simp
  have hb2_bit0 : b2.getLsbD 0 = false := by
    dsimp [b2]; cases p.getLsbD 2 <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h1_toNat]
    rcases hb0_c with h0 | h1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x40080400) + (2 ^ 32 - b0.toNat)) % 2 ^ 32 / 2 ^ 6 % 2 =
              ea.toNat / 2 ^ 6 % 2 by omega]
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h4_toNat]
    rcases hb2_c with h0 | h1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x00201001) + (2 ^ 32 - b2.toNat)) % 2 ^ 32 / 2 ^ 6 % 2 =
              ea.toNat / 2 ^ 6 % 2 by omega]
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h5_toNat]
    rcases hb0_c with h0 | h1 <;> rcases hb2_c with g0 | g1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x40281401) + (2 ^ 32 - (b0.toNat + b2.toNat))) % 2 ^ 32 / 2 ^ 6 % 2 =
              ea.toNat / 2 ^ 6 % 2 by omega]
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h4_toNat]
    rcases hb2_c with h0 | h1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x00201001) + (2 ^ 32 - b2.toNat)) % 2 ^ 32 / 2 ^ 11 % 2 =
              ea.toNat / 2 ^ 11 % 2 by omega]
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h5_toNat, h1_toNat]
    rcases hb0_c with h0 | h1 <;> rcases hb2_c with g0 | g1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x40281401) + (2 ^ 32 - (b0.toNat + b2.toNat))) % 2 ^ 32 / 2 ^ 11 % 2 =
              (ea.toNat + (2 ^ 32 - 0x40080400) + (2 ^ 32 - b0.toNat)) % 2 ^ 32 / 2 ^ 11 % 2 by omega]
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h1_toNat]
    rcases hb0_c with h0 | h1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x40080400) + (2 ^ 32 - b0.toNat)) % 2 ^ 32 / 2 ^ 25 % 2 =
              ea.toNat / 2 ^ 25 % 2 by omega]
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h4_toNat]
    rcases hb2_c with h0 | h1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x00201001) + (2 ^ 32 - b2.toNat)) % 2 ^ 32 / 2 ^ 25 % 2 =
              ea.toNat / 2 ^ 25 % 2 by omega]
  · rw [getLsbD_eq_div_mod2, getLsbD_eq_div_mod2, h5_toNat]
    rcases hb0_c with h0 | h1 <;> rcases hb2_c with g0 | g1 <;>
      rw [show (ea.toNat + (2 ^ 32 - 0x40281401) + (2 ^ 32 - (b0.toNat + b2.toNat))) % 2 ^ 32 / 2 ^ 25 % 2 =
              ea.toNat / 2 ^ 25 % 2 by omega]
  · rw [he_ea_1, hsub0, hsub0, hb0_bit0, show (0x40080400#32 : Word).getLsbD 0 = false by decide,
        Bool.xor_false]
  · rw [he_ea_4, hsub0, hsub0, hb2_bit0, show (0x00201001#32 : Word).getLsbD 0 = true by decide,
        Bool.xor_false, Bool.xor_true]
  · rw [he_ea_5, hsub0, hsub0, hadd0, hb0_bit0, hb2_bit0,
        show (0x40281401#32 : Word).getLsbD 0 = true by decide, Bool.xor_false, Bool.xor_true]
    cases ea.getLsbD 0 <;> cases p.getLsbD 0 <;> rfl

/-- **Universal `d = 1` Non-GF(2)-Affinity** across all `2^256` backgrounds.
Uses bit 0 of the cross-derivative `W(a ^^^ 5) ^^^ W(a ^^^ 1) ^^^ W(a ^^^ 4) ^^^ W(a)`
for a witness `a ∈ {0, 2^6, 2^26, 2^6 + 2^26}` where `e(a)[3..5] ≠ 0` and `e(a)[22..24] ≠ 0`. -/
theorem d1_not_xorAffine (k : Word) (x : History) (nxt : Word) :
    ¬ IsXorAffine (sliceX1 k x nxt) := by
  intro haff
  obtain ⟨a, ha_mem, he_low3, he_hi3⟩ := d1_exists_xor_witness x
  obtain ⟨hbit6_1, hbit6_4, hbit6_5, hbit11_4, hbit11_51, hbit25_1, hbit25_4, hbit25_5,
          he0_1, he0_4, he0_5⟩ := d1_xor_e_bits x a ha_mem he_low3 he_hi3
  let ea := (stateOf { x with x1 := a }).e
  let p : Word := x.x2 ^^^ x.x3
  have h4xor_zero :
      (sliceX1 k x nxt (a ^^^ 5#32) ^^^ sliceX1 k x nxt (a ^^^ 1#32) ^^^
       sliceX1 k x nxt (a ^^^ 4#32) ^^^ sliceX1 k x nxt a).getLsbD 0 = false := by
    have hd := xorAffine_delta_eq haff (a ^^^ 1#32) a 4#32
    have h5 : (a ^^^ 1#32) ^^^ 4#32 = a ^^^ 5#32 := by rw [BitVec.xor_assoc]; rfl
    rw [h5] at hd
    have hb := congrArg (fun w : Word => w.getLsbD 0) hd
    simp only [BitVec.getLsbD_xor] at hb ⊢
    cases hA : (sliceX1 k x nxt (a ^^^ 5#32)).getLsbD 0 <;>
    cases hB : (sliceX1 k x nxt (a ^^^ 1#32)).getLsbD 0 <;>
    cases hC : (sliceX1 k x nxt (a ^^^ 4#32)).getLsbD 0 <;>
    cases hD : (sliceX1 k x nxt a).getLsbD 0 <;>
      rw [hA, hB, hC, hD] at hb <;> simp at hb ⊢
  have hsub0 : ∀ u w : Word, (u - w).getLsbD 0 = (u.getLsbD 0 ^^ w.getLsbD 0) := by
    intro u w; rw [getLsbD_sub_eq u w 0 (by omega), BitVec.carry_zero]
    cases u.getLsbD 0 <;> cases w.getLsbD 0 <;> rfl
  have hadd0 : ∀ u w : Word, (u + w).getLsbD 0 = (u.getLsbD 0 ^^ w.getLsbD 0) := by
    intro u w; rw [BitVec.getLsbD_add (by omega), BitVec.carry_zero, Bool.xor_false]
  have hW0 : ∀ v : Word, (sliceX1 k x nxt v).getLsbD 0 =
      ((nxt.getLsbD 0 ^^ (bigSigma0 x.x0).getLsbD 0 ^^ (stateOf { x with x1 := v }).h.getLsbD 0 ^^ k.getLsbD 0) ^^
       (majority x.x0 v x.x2).getLsbD 0 ^^
       (bigSigma1 (stateOf { x with x1 := v }).e).getLsbD 0 ^^
       (choose (stateOf { x with x1 := v }).e (stateOf { x with x1 := v }).f (stateOf { x with x1 := v }).g).getLsbD 0) := by
    intro v
    simp only [sliceX1, impliedWord, temp2, temp1Base, hsub0, hadd0]
    cases nxt.getLsbD 0 <;> cases (bigSigma0 x.x0).getLsbD 0 <;>
    cases (majority x.x0 v x.x2).getLsbD 0 <;> cases (stateOf { x with x1 := v }).h.getLsbD 0 <;>
    cases (bigSigma1 (stateOf { x with x1 := v }).e).getLsbD 0 <;>
    cases (choose (stateOf { x with x1 := v }).e (stateOf { x with x1 := v }).f
           (stateOf { x with x1 := v }).g).getLsbD 0 <;> cases k.getLsbD 0 <;> rfl
  have ha0 : a.getLsbD 0 = false := by rcases ha_mem with rfl | rfl | rfl | rfl <;> decide
  have hf0 : ∀ v : Word, (stateOf { x with x1 := v }).f.getLsbD 0 =
      ((stateOf { x with x1 := 0#32 }).f.getLsbD 0 ^^ v.getLsbD 0) := by
    intro v
    simp only [stateOf, hadd0, hsub0, BitVec.getLsbD_zero, Bool.false_xor]
    cases x.x5.getLsbD 0 <;> cases (temp2 x.x2 x.x3 x.x4).getLsbD 0 <;> cases v.getLsbD 0 <;> rfl
  simp only [BitVec.getLsbD_xor, hW0] at h4xor_zero
  -- Simplify h, g, maj, bigSigma1, choose at bit 0!
  have hh_eq : ∀ v : Word, (stateOf { x with x1 := v }).h = (stateOf { x with x1 := a }).h := fun _ => rfl
  have hg_eq : ∀ v : Word, (stateOf { x with x1 := v }).g = (stateOf { x with x1 := a }).g := fun _ => rfl
  have hmaj4 : (majority x.x0 (a ^^^ 4#32) x.x2).getLsbD 0 = (majority x.x0 a x.x2).getLsbD 0 := by
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      show (4#32 : Word).getLsbD 0 = false by decide, Bool.xor_false]
  have hmaj5 : (majority x.x0 (a ^^^ 5#32) x.x2).getLsbD 0 = (majority x.x0 (a ^^^ 1#32) x.x2).getLsbD 0 := by
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      show (5#32 : Word).getLsbD 0 = true by decide,
      show (1#32 : Word).getLsbD 0 = true by decide]
  have hs1_0 : ∀ v : Word, (bigSigma1 (stateOf { x with x1 := v }).e).getLsbD 0 =
      ((stateOf { x with x1 := v }).e.getLsbD 6 ^^
       (stateOf { x with x1 := v }).e.getLsbD 11 ^^
       (stateOf { x with x1 := v }).e.getLsbD 25) := fun v =>
    getLsbD_bigSigma1 _ 0 (by omega)
  have hch_0 : ∀ v : Word,
      (choose (stateOf { x with x1 := v }).e (stateOf { x with x1 := v }).f (stateOf { x with x1 := v }).g).getLsbD 0 =
      (((stateOf { x with x1 := v }).e.getLsbD 0 && (stateOf { x with x1 := v }).f.getLsbD 0) ^^
       (!((stateOf { x with x1 := v }).e.getLsbD 0) && (stateOf { x with x1 := a }).g.getLsbD 0)) := by
    intro v
    rw [hg_eq v]
    simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show (0 : Nat) < 32 by omega, decide_true, Bool.true_and]
  rw [hh_eq (a ^^^ 5#32), hh_eq (a ^^^ 1#32), hh_eq (a ^^^ 4#32),
      hmaj4, hmaj5, hs1_0, hs1_0, hs1_0, hs1_0,
      hbit6_5, hbit6_1, hbit6_4, hbit11_51, hbit11_4, hbit25_5, hbit25_1, hbit25_4,
      hch_0, hch_0, hch_0, hch_0,
      he0_5, he0_1, he0_4, hf0 (a ^^^ 5#32), hf0 (a ^^^ 1#32), hf0 (a ^^^ 4#32), hf0 a] at h4xor_zero
  simp only [BitVec.getLsbD_xor, ha0,
    show (5#32 : Word).getLsbD 0 = true by decide,
    show (1#32 : Word).getLsbD 0 = true by decide,
    show (4#32 : Word).getLsbD 0 = false by decide,
    Bool.false_xor, Bool.xor_false] at h4xor_zero
  have hbool_contra : ∀ (c0 m0 m1 e6 e11a e11b e25 e0 p0 f0 g0 : Bool),
      ((c0 ^^ m1 ^^ (e6 ^^ e11b ^^ e25) ^^ ((!(e0 ^^ p0) && (f0 ^^ true)) ^^ (!!(e0 ^^ p0) && g0))) ^^
       (c0 ^^ m1 ^^ (e6 ^^ e11b ^^ e25) ^^ (((e0 ^^ p0) && (f0 ^^ true)) ^^ (!(e0 ^^ p0) && g0))) ^^
       (c0 ^^ m0 ^^ (e6 ^^ e11a ^^ e25) ^^ ((!e0 && f0) ^^ (!!e0 && g0))) ^^
       (c0 ^^ m0 ^^ (e6 ^^ e11a ^^ e25) ^^ ((e0 && f0) ^^ (!e0 && g0)))) = false → False := by
    intro c0 m0 m1 e6 e11a e11b e25 e0 p0 f0 g0 h
    have hcancel : ∀ x y a b : Bool, ((x ^^ a) ^^ (x ^^ b)) = (a ^^ b) := by
      intro x y a b; cases x <;> cases a <;> cases b <;> rfl
    have hcancel2 : ∀ x y z w a b c d : Bool,
        (((x ^^ a) ^^ (x ^^ b)) ^^ ((y ^^ c) ^^ (y ^^ d))) = ((a ^^ b) ^^ (c ^^ d)) := by
      intro x y z w a b c d; cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have h4 : ∀ A B C D : Bool, (((A ^^ B) ^^ C) ^^ D) = ((A ^^ B) ^^ (C ^^ D)) := by
      intro A B C D; cases A <;> cases B <;> cases C <;> cases D <;> rfl
    rw [h4] at h
    have hsimp := hcancel2 (c0 ^^ m1 ^^ (e6 ^^ e11b ^^ e25)) (c0 ^^ m0 ^^ (e6 ^^ e11a ^^ e25))
      false false
      ((!(e0 ^^ p0) && (f0 ^^ true)) ^^ (!!(e0 ^^ p0) && g0))
      (((e0 ^^ p0) && (f0 ^^ true)) ^^ (!(e0 ^^ p0) && g0))
      ((!e0 && f0) ^^ (!!e0 && g0))
      ((e0 && f0) ^^ (!e0 && g0))
    rw [hsimp] at h
    cases e0 <;> cases p0 <;> cases f0 <;> cases g0 <;> simp at h
  exact hbool_contra
    (nxt.getLsbD 0 ^^ (bigSigma0 x.x0).getLsbD 0 ^^ (stateOf { x with x1 := a }).h.getLsbD 0 ^^ k.getLsbD 0)
    ((majority x.x0 a x.x2).getLsbD 0)
    ((majority x.x0 (a ^^^ 1#32) x.x2).getLsbD 0)
    (ea.getLsbD 6) (ea.getLsbD 11) ((stateOf { x with x1 := a ^^^ 1#32 }).e.getLsbD 11) (ea.getLsbD 25)
    (ea.getLsbD 0) (x.x2.getLsbD 0 ^^ x.x3.getLsbD 0) ((stateOf { x with x1 := 0#32 }).f.getLsbD 0)
    ((stateOf { x with x1 := a }).g.getLsbD 0) h4xor_zero

/-! ### Section 6: Exact `d = 2` Affine Families (`-1` Law A and `-2` MSB-Kill Degeneracy) -/

/-- **Law A (`d = 2` affine slope `-1`)**: when `x0 = x1 = x3` and `e = 0`,
`impliedWord` is strictly modularly affine in `x2` with slope `-1#32`. -/
theorem d2_lawA_slope_neg1 (k : Word) (x : History) (nxt : Word)
    (h01 : x.x0 = x.x1) (h13 : x.x1 = x.x3)
    (he0 : x.x4 + (x.x0 - (bigSigma0 x.x1 + x.x1)) = 0#32) :
    IsModAffineSlope (sliceX2 k x nxt) (-1#32) := by
  have he_v : ∀ v : Word, (stateOf { x with x2 := v }).e = 0#32 := by
    intro v
    simp only [stateOf, temp2, ← h13, majority_eq_outer, he0]
  have ht2_v : ∀ v : Word, temp2 x.x0 x.x1 v = bigSigma0 x.x0 + x.x0 := by
    intro v
    simp only [temp2, ← h01, majority_eq_left]
  have hch0 : ∀ f g : Word, choose 0#32 f g = g := fun f g => by
    simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]
  have heval : ∀ v : Word, sliceX2 k x nxt v =
      nxt - (bigSigma0 x.x0 + x.x0) -
        ((x.x7 + (x.x3 - temp2 x.x4 x.x5 x.x6)) +
          (bigSigma1 0#32 + (x.x6 + (v - temp2 x.x3 x.x4 x.x5)) + k)) := by
    intro v
    simp only [sliceX2, impliedWord, temp1Base, ht2_v v, he_v v, hch0]
    rfl
  intro v
  rw [heval v, heval 0#32]
  have hneg1 : (-1#32 : Word) * v = -v := by
    rw [BitVec.neg_mul, BitVec.one_mul]
  have halg (A B C D E F K u : Word) :
      A - B - (C + (D + (E + (u - F)) + K)) =
        A - B - (C + (D + (E + (0#32 - F)) + K)) + -u := by
    have hswap : ∀ a b c : Word, a + (b + c) = b + (a + c) := fun a b c => by
      rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add,
      BitVec.add_assoc, BitVec.add_comm, hswap]
  rw [hneg1]
  exact halg ..

/-- **Hidden `d = 2` Partial-Bit Degeneracy (affine slope `-2` & exact MSB kill)**:
when `x0 = ~~~x1`, `x1 = x3`, and `e = 0`, `impliedWord` is modularly affine in `x2` with
slope `-2#32`, so bit 31 of `x2` is **completely killed** (`W(v ^^^ msb) = W(v)` for all `v`)! -/
theorem d2_slope_neg2_and_msb_kill (k : Word) (x : History) (nxt : Word)
    (h01 : x.x0 = ~~~x.x1) (h13 : x.x1 = x.x3)
    (he0 : x.x4 + (x.x0 - (bigSigma0 x.x1 + x.x1)) = 0#32) :
    IsModAffineSlope (sliceX2 k x nxt) (-2#32) ∧
      ∀ v : Word, sliceX2 k x nxt (v ^^^ 0x80000000#32) = sliceX2 k x nxt v := by
  have he_v : ∀ v : Word, (stateOf { x with x2 := v }).e = 0#32 := by
    intro v
    simp only [stateOf, temp2, ← h13, majority_eq_outer, he0]
  have ht2_v : ∀ v : Word, temp2 x.x0 x.x1 v = bigSigma0 x.x0 + v := by
    intro v
    simp only [temp2, h01, majority_comp_left]
  have hch0 : ∀ f g : Word, choose 0#32 f g = g := fun f g => by
    simp only [choose, BitVec.zero_and, BitVec.zero_xor, BitVec.not_zero, BitVec.allOnes_and]
  have heval : ∀ v : Word, sliceX2 k x nxt v =
      nxt - (bigSigma0 x.x0 + v) -
        ((x.x7 + (x.x3 - temp2 x.x4 x.x5 x.x6)) +
          (bigSigma1 0#32 + (x.x6 + (v - temp2 x.x3 x.x4 x.x5)) + k)) := by
    intro v
    simp only [sliceX2, impliedWord, temp1Base, ht2_v v, he_v v, hch0]
    rfl
  have hslope : IsModAffineSlope (sliceX2 k x nxt) (-2#32) := by
    intro v
    rw [heval v, heval 0#32]
    have hneg2 : (-2#32 : Word) * v = -(v + v) := by
      have h2v : (2#32 : Word) * v = v + v := by
        rw [show (2#32 : Word) = 1#32 + 1#32 by decide, BitVec.add_mul, BitVec.one_mul]
      rw [BitVec.neg_mul, h2v]
    have halg (A B C D E F K v : Word) :
        A - (B + v) - (C + (D + (E + (v - F)) + K)) =
          A - (B + 0#32) - (C + (D + (E + (0#32 - F)) + K)) + -(v + v) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
        BitVec.zero_add, BitVec.add_zero]
      ac_rfl
    rw [hneg2]
    exact halg ..
  refine ⟨hslope, ?_⟩
  intro v
  rw [hslope (v ^^^ 0x80000000#32), hslope v, xor_msb_eq_add, BitVec.mul_add]
  have hkill : (-2#32 : Word) * 0x80000000#32 = 0#32 := by decide
  rw [hkill, BitVec.add_zero]

end WordRecurrences.StepLeanFirstImpliedWord
