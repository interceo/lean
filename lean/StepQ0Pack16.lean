import Trajectory

namespace WordRecurrences.StepQ0Pack16

/-!
# Lossless 16-Bit Packing and Branchless Algebraic Reconstruction for `q0` Fibers

For the 32-bit SHA-256 message-schedule difference
`sigma0Difference x = smallSigma0 x - x`, every root `x : Word` of
`sigma0Difference x = rhs` is uniquely and branchlessly reconstructed from
only **16 bits** of `x`: bits `0..14` and bit `16`.

Specifically, writing `smallSigma0 x = x + rhs`:
1. `lo15 = x &&& 0x7fff#32` and `rhs &&& 0x7fff#32` determine `s15 = lo15 + (rhs &&& 0x7fff#32)`,
   which matches `(smallSigma0 x)` on bits `0..14` and yields `BitVec.carry 15 x rhs false` at bit `15`.
2. From `s15` and `lo15`, `x18_25 = s15 ^^^ (lo15 >>> 7) ^^^ (lo15 >>> 3)` recovers `x[18..25]`
   (in particular `x[18]`, `x[21]`, `x[22]`).
3. Bit `15` of `smallSigma0 x = x + rhs` yields `x[15] = x[22] ^^ x[1] ^^ x[18] ^^ rhs[15] ^^ s15[15]`.
4. Bit `14` of `smallSigma0 x = x + rhs` yields `x[17] = s15[14] ^^ x[21] ^^ x[0]`.
5. Combining `lo15`, `x[15]`, the stored bit `x[16]`, and `x[17]` yields `lo18 = x &&& 0x3ffff#32`.
6. Finally, `s = (lo18 + rhs) &&& 0x3ffff#32` recovers `x[18..28]` and `x[29..31]` directly.

Every theorem in this module is proved by pure `BitVec` bit-level algebra with **zero `bv_decide`**
and **zero `sorry`**, tightening the constructive `q0` fiber bound from `2^18` to `2^16`.
-/

/-- Extract the 16-bit lossless key `(x[0..14], x[16])` of a 32-bit word `x`. -/
def packQ0_16 (x : Word) : BitVec 16 :=
  ((x &&& 0x7fff#32) ||| ((x >>> 1) &&& 0x8000#32)).setWidth 16

/-- Branchless 18-operation reconstruction of a 32-bit `q0` root from `rhs` and its 16-bit key. -/
def unpackQ0_16 (rhs : Word) (p : BitVec 16) : Word :=
  let key := p.setWidth 32
  let lo15 := key &&& 0x7fff#32
  let s15 := lo15 + (rhs &&& 0x7fff#32)
  let x18_25 := s15 ^^^ (lo15 >>> 7) ^^^ (lo15 >>> 3)
  let x15 :=
    ((x18_25 >>> 4) ^^^ (lo15 >>> 1) ^^^ x18_25 ^^^ (rhs >>> 15) ^^^ (s15 >>> 15)) &&& 1#32
  let x17 := ((s15 >>> 14) ^^^ (x18_25 >>> 3) ^^^ lo15) &&& 1#32
  let lo18 := lo15 ||| (x15 <<< 15) ||| ((key &&& 0x8000#32) <<< 1) ||| (x17 <<< 17)
  let s := (lo18 + rhs) &&& 0x3ffff#32
  let x18_28 := (s ^^^ (lo18 >>> 7) ^^^ (lo18 >>> 3)) &&& 0x7ff#32
  let x29_31 := ((s >>> 11) ^^^ x18_28 ^^^ (lo18 >>> 14)) &&& 7#32
  lo18 ||| (x18_28 <<< 18) ||| (x29_31 <<< 29)

/-! ## Bit-Level Carry and Mask Helpers -/

private theorem carry_eq_of_getLsbD_eq {w : Nat} (a b c d : BitVec w) :
    ∀ n, (∀ j, j < n → a.getLsbD j = b.getLsbD j) →
      (∀ j, j < n → c.getLsbD j = d.getLsbD j) →
      BitVec.carry n a c false = BitVec.carry n b d false
  | 0, _, _ => by simp
  | n + 1, hab, hcd => by
    rw [BitVec.carry_succ, BitVec.carry_succ,
      hab n (Nat.lt_succ_self n), hcd n (Nat.lt_succ_self n),
      carry_eq_of_getLsbD_eq a b c d n
        (fun j hj => hab j (Nat.lt_succ_of_lt hj))
        (fun j hj => hcd j (Nat.lt_succ_of_lt hj))]

private theorem add_getLsbD_eq_of_lt {w : Nat} (a b c d : BitVec w) (n : Nat)
    (hab : ∀ j, j < n → a.getLsbD j = b.getLsbD j)
    (hcd : ∀ j, j < n → c.getLsbD j = d.getLsbD j)
    {i : Nat} (hiw : i < w) (hin : i < n) :
    (a + c).getLsbD i = (b + d).getLsbD i := by
  rw [BitVec.getLsbD_add hiw, BitVec.getLsbD_add hiw,
    hab i hin, hcd i hin,
    carry_eq_of_getLsbD_eq a b c d i
      (fun j hj => hab j (Nat.lt_trans hj hin))
      (fun j hj => hcd j (Nat.lt_trans hj hin))]

private theorem getLsbD_of_ge_32 (x : Word) {i : Nat} (hi : 32 ≤ i) :
    x.getLsbD i = false := by
  have hlt : x.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi)
  simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

private theorem mask15_getLsbD (i : Nat) :
    (0x7fff#32 : Word).getLsbD i = decide (i < 15) := by
  by_cases h : i < 32
  · revert i
    decide
  · rw [getLsbD_of_ge_32 _ (by omega)]
    have : ¬ (i < 15) := by omega
    simp [this]

private theorem mask16hi_getLsbD (i : Nat) :
    (0x8000#32 : Word).getLsbD i = decide (i = 15) := by
  by_cases h : i < 32
  · revert i
    decide
  · rw [getLsbD_of_ge_32 _ (by omega)]
    have : i ≠ 15 := by omega
    simp [this]

private theorem mask1_getLsbD (i : Nat) :
    (1#32 : Word).getLsbD i = decide (i = 0) := by
  by_cases h : i < 32
  · revert i
    decide
  · rw [getLsbD_of_ge_32 _ (by omega)]
    have : i ≠ 0 := by omega
    simp [this]

private theorem mask7_getLsbD (i : Nat) :
    (7#32 : Word).getLsbD i = decide (i < 3) := by
  by_cases h : i < 32
  · revert i
    decide
  · rw [getLsbD_of_ge_32 _ (by omega)]
    have : ¬ (i < 3) := by omega
    simp [this]

private theorem mask11_getLsbD (i : Nat) :
    (0x7ff#32 : Word).getLsbD i = decide (i < 11) := by
  by_cases h : i < 32
  · revert i
    decide
  · rw [getLsbD_of_ge_32 _ (by omega)]
    have : ¬ (i < 11) := by omega
    simp [this]

private theorem mask18_getLsbD (i : Nat) :
    (0x3ffff#32 : Word).getLsbD i = decide (i < 18) := by
  by_cases h : i < 32
  · revert i
    decide
  · rw [getLsbD_of_ge_32 _ (by omega)]
    have : ¬ (i < 18) := by omega
    simp [this]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hr : r < 32) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  have hrmod : r % 32 = r := Nat.mod_eq_of_lt hr
  simp only [hi, decide_true, Bool.true_and, hrmod]
  by_cases hlt : i < 32 - r
  · have hmod : (i + r) % 32 = r + i := by
      rw [Nat.add_comm i r]
      exact Nat.mod_eq_of_lt (by omega)
    simp [hlt, hmod]
  · have hmod : (i + r) % 32 = i - (32 - r) := by omega
    simp [hlt, hmod]

private theorem smallSigma0_getLsbD (x : Word) (i : Nat) (hi : i < 32) :
    (smallSigma0 x).getLsbD i =
      (x.getLsbD ((i + 7) % 32) ^^ x.getLsbD ((i + 18) % 32) ^^ x.getLsbD (i + 3)) := by
  simp only [smallSigma0, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotateRight_getLsbD_mod x 7 i (by decide) hi,
    rotateRight_getLsbD_mod x 18 i (by decide) hi, Nat.add_comm]

private theorem packQ0_16_setWidth_getLsbD (x : Word) (i : Nat) :
    ((packQ0_16 x).setWidth 32).getLsbD i =
      if i < 15 then x.getLsbD i else if i = 15 then x.getLsbD 16 else false := by
  simp only [packQ0_16, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, mask15_getLsbD, mask16hi_getLsbD]
  by_cases h15 : i < 15
  · have h16 : i < 16 := by omega
    have h32 : i < 32 := by omega
    have hne : i ≠ 15 := by omega
    simp [h15, h16, h32, hne]
  · by_cases heq : i = 15
    · subst heq
      simp
    · have hge : ¬ (i < 16) := by omega
      simp [h15, heq, hge]

private theorem bool_xor_solve14 {s a b c : Bool} (h : s = (a ^^ b ^^ c)) :
    c = (s ^^ a ^^ b) := by
  cases s <;> cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_xor_solve15 {a b c d e f : Bool} (h : (a ^^ b ^^ c) = (d ^^ (e ^^ f))) :
    d = (a ^^ b ^^ c ^^ e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

/-! ## Main Reconstruction and Injectivity Theorems -/

/-- Exact lossless reconstruction: for every `x` and `rhs` satisfying `sigma0Difference x = rhs`,
`unpackQ0_16 rhs (packQ0_16 x) = x`. -/
theorem unpackQ0_16_packQ0_16_eq (x rhs : Word) (h : sigma0Difference x = rhs) :
    unpackQ0_16 rhs (packQ0_16 x) = x := by
  have hadd : smallSigma0 x = x + rhs := by
    rw [← h, sigma0Difference, BitVec.add_comm x, BitVec.sub_add_cancel]
  -- Introduce the intermediate words of `unpackQ0_16 rhs (packQ0_16 x)`
  dsimp only [unpackQ0_16]
  let key : Word := (packQ0_16 x).setWidth 32
  let lo15 : Word := key &&& 0x7fff#32
  let rhs15 : Word := rhs &&& 0x7fff#32
  let s15 : Word := lo15 + rhs15
  let x18_25 : Word := s15 ^^^ (lo15 >>> 7) ^^^ (lo15 >>> 3)
  let x15 : Word :=
    ((x18_25 >>> 4) ^^^ (lo15 >>> 1) ^^^ x18_25 ^^^ (rhs >>> 15) ^^^ (s15 >>> 15)) &&& 1#32
  let x17 : Word := ((s15 >>> 14) ^^^ (x18_25 >>> 3) ^^^ lo15) &&& 1#32
  let lo18 : Word := lo15 ||| (x15 <<< 15) ||| ((key &&& 0x8000#32) <<< 1) ||| (x17 <<< 17)
  let s : Word := (lo18 + rhs) &&& 0x3ffff#32
  let x18_28 : Word := (s ^^^ (lo18 >>> 7) ^^^ (lo18 >>> 3)) &&& 0x7ff#32
  let x29_31 : Word := ((s >>> 11) ^^^ x18_28 ^^^ (lo18 >>> 14)) &&& 7#32
  change lo18 ||| (x18_28 <<< 18) ||| (x29_31 <<< 29) = x

  -- Step 1: Bit characterization of `lo15` and `rhs15`
  have hlo15 : ∀ j, lo15.getLsbD j = if j < 15 then x.getLsbD j else false := by
    intro j
    simp only [lo15, key, BitVec.getLsbD_and, packQ0_16_setWidth_getLsbD, mask15_getLsbD]
    by_cases hj : j < 15 <;> simp [hj]

  have hrhs15 : ∀ j, rhs15.getLsbD j = if j < 15 then rhs.getLsbD j else false := by
    intro j
    simp only [rhs15, BitVec.getLsbD_and, mask15_getLsbD]
    by_cases hj : j < 15 <;> simp [hj]

  -- Step 2: `s15` agrees with `smallSigma0 x` on bits `0..14`, and equals `carry 15 x rhs false` at bit `15`
  have hs15_lt : ∀ i, i < 15 → s15.getLsbD i = (smallSigma0 x).getLsbD i := by
    intro i hi
    rw [hadd]
    exact add_getLsbD_eq_of_lt lo15 x rhs15 rhs 15
      (fun j hj => by simp [hlo15 j, hj])
      (fun j hj => by simp [hrhs15 j, hj])
      (by omega) hi

  have hs15_15 : s15.getLsbD 15 = BitVec.carry 15 x rhs false := by
    rw [BitVec.getLsbD_add (by decide : 15 < 32)]
    simp only [hlo15 15, hrhs15 15, Nat.lt_irrefl, ite_false, Bool.false_xor]
    exact carry_eq_of_getLsbD_eq lo15 x rhs15 rhs 15
      (fun j hj => by simp [hlo15 j, hj])
      (fun j hj => by simp [hrhs15 j, hj])

  -- Step 3: `x18_25` recovers `x[18..25]` on bits `0..7`
  have hx18_25 : ∀ i, i < 8 → x18_25.getLsbD i = x.getLsbD (i + 18) := by
    intro i hi
    have h7 : 7 + i < 15 := by omega
    have h3 : 3 + i < 15 := by omega
    have hmod7 : (i + 7) % 32 = 7 + i := by rw [Nat.add_comm i 7]; exact Nat.mod_eq_of_lt (by omega)
    have hmod18 : (i + 18) % 32 = i + 18 := Nat.mod_eq_of_lt (by omega)
    have hc3 : i + 3 = 3 + i := Nat.add_comm i 3
    simp only [x18_25, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      hs15_lt i (by omega), smallSigma0_getLsbD x i (by omega),
      hmod7, hmod18, hc3, hlo15 (7 + i), hlo15 (3 + i), h7, h3, ite_true]
    cases x.getLsbD (7 + i) <;> cases x.getLsbD (i + 18) <;> cases x.getLsbD (3 + i) <;> rfl

  -- Step 4: `x15[0] = x[15]` and `x17[0] = x[17]`
  have hx15_0 : x15.getLsbD 0 = x.getLsbD 15 := by
    have heq15 := congrArg (fun w : Word => w.getLsbD 15) hadd
    rw [smallSigma0_getLsbD x 15 (by decide), BitVec.getLsbD_add (by decide : 15 < 32)] at heq15
    simp only [Nat.reduceAdd, Nat.reduceMod] at heq15
    have h15 := bool_xor_solve15 heq15
    simp only [x15, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      mask1_getLsbD, decide_true, Bool.and_true, Nat.add_zero,
      hx18_25 4 (by decide), hx18_25 0 (by decide), hlo15 1, (by decide : 1 < 15), ite_true,
      hs15_15]
    exact h15.symm

  have hx17_0 : x17.getLsbD 0 = x.getLsbD 17 := by
    have heq14 := hs15_lt 14 (by decide)
    rw [smallSigma0_getLsbD x 14 (by decide)] at heq14
    simp only [Nat.reduceAdd, Nat.reduceMod] at heq14
    have h17 := bool_xor_solve14 heq14
    simp only [x17, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      mask1_getLsbD, decide_true, Bool.and_true, Nat.add_zero,
      hx18_25 3 (by decide), hlo15 0, (by decide : 0 < 15), ite_true]
    exact h17.symm

  -- Step 5: `lo18` agrees with `x` on bits `0..17` and is `false` on `18..31`
  have hx15_nz : ∀ j, j ≠ 0 → x15.getLsbD j = false := by
    intro j hj
    simp only [x15, BitVec.getLsbD_and, mask1_getLsbD, hj, decide_false, Bool.and_false]

  have hx17_nz : ∀ j, j ≠ 0 → x17.getLsbD j = false := by
    intro j hj
    simp only [x17, BitVec.getLsbD_and, mask1_getLsbD, hj, decide_false, Bool.and_false]

  have hlo18 : ∀ i, lo18.getLsbD i = if i < 18 then x.getLsbD i else false := by
    intro i
    simp only [lo18, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      hlo15 i, mask16hi_getLsbD]
    by_cases h15 : i < 15
    · have h17 : i < 17 := by omega
      have h18 : i < 18 := by omega
      by_cases h1 : i < 1
      · simp only [h15, h17, h18, h1, ite_true, decide_true, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.or_false]
      · have hne : i - 1 ≠ 15 := by omega
        simp only [h15, h17, h18, hne, ite_true, decide_true, decide_false, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.or_false]
    · by_cases heq15 : i = 15
      · subst heq15
        rw [Nat.sub_self, hx15_0]
        simp
      · by_cases heq16 : i = 16
        · subst heq16
          have h15z : x15.getLsbD (16 - 15) = false := hx15_nz 1 (by decide)
          have hkey : key.getLsbD (16 - 1) = x.getLsbD 16 := by
            have hk := packQ0_16_setWidth_getLsbD x 15
            simpa only [(by decide : ¬ (15 < 15)), ite_false, ite_true] using hk
          rw [h15z, hkey]
          simp
        · by_cases heq17 : i = 17
          · subst heq17
            have h15z : x15.getLsbD (17 - 15) = false := hx15_nz 2 (by decide)
            rw [h15z, Nat.sub_self, hx17_0]
            simp
          · have hge18 : ¬ (i < 18) := by omega
            have hne15 : i - 15 ≠ 0 := by omega
            have hne17 : i - 17 ≠ 0 := by omega
            have hne16 : i - 1 ≠ 15 := by omega
            simp only [h15, hge18, hx15_nz (i - 15) hne15, hx17_nz (i - 17) hne17, hne16,
              ite_false, decide_false, Bool.and_false, Bool.or_false]

  -- Step 6: `s` agrees with `smallSigma0 x` on bits `0..17`
  have hs_lt : ∀ i, i < 18 → s.getLsbD i = (smallSigma0 x).getLsbD i := by
    intro i hi
    simp only [s, BitVec.getLsbD_and, mask18_getLsbD, hi, decide_true, Bool.and_true]
    rw [hadd]
    exact add_getLsbD_eq_of_lt lo18 x rhs rhs 18
      (fun j hj => by simp [hlo18 j, hj])
      (fun _ _ => rfl)
      (by omega) hi

  -- Step 7: `x18_28` recovers `x[18..28]` on bits `0..10` and is `false` above
  have hx18_28 : ∀ i, x18_28.getLsbD i = if i < 11 then x.getLsbD (i + 18) else false := by
    intro i
    simp only [x18_28, BitVec.getLsbD_and, mask11_getLsbD]
    by_cases hi : i < 11
    · have h7 : 7 + i < 18 := by omega
      have h3 : 3 + i < 18 := by omega
      have hmod7 : (i + 7) % 32 = 7 + i := by rw [Nat.add_comm i 7]; exact Nat.mod_eq_of_lt (by omega)
      have hmod18 : (i + 18) % 32 = i + 18 := Nat.mod_eq_of_lt (by omega)
      have hc3 : i + 3 = 3 + i := Nat.add_comm i 3
      simp only [hi, decide_true, Bool.and_true, ite_true, BitVec.getLsbD_xor,
        BitVec.getLsbD_ushiftRight, hs_lt i (by omega), smallSigma0_getLsbD x i (by omega),
        hmod7, hmod18, hc3, hlo18 (7 + i), hlo18 (3 + i), h7, h3]
      cases x.getLsbD (7 + i) <;> cases x.getLsbD (i + 18) <;> cases x.getLsbD (3 + i) <;> rfl
    · simp [hi]

  -- Step 8: `x29_31` recovers `x[29..31]` on bits `0..2` and is `false` above
  have hx29_31 : ∀ i, x29_31.getLsbD i = if i < 3 then x.getLsbD (i + 29) else false := by
    intro i
    simp only [x29_31, BitVec.getLsbD_and, mask7_getLsbD]
    by_cases hi : i < 3
    · have h11 : 11 + i < 18 := by omega
      have h14 : 14 + i < 18 := by omega
      have hmod7 : (11 + i + 7) % 32 = i + 18 := by
        have : 11 + i + 7 = i + 18 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hmod18 : (11 + i + 18) % 32 = i + 29 := by
        have : 11 + i + 18 = i + 29 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hadd3 : 11 + i + 3 = 14 + i := by omega
      simp only [hi, decide_true, Bool.and_true, ite_true, BitVec.getLsbD_xor,
        BitVec.getLsbD_ushiftRight, hs_lt (11 + i) h11, smallSigma0_getLsbD x (11 + i) (by omega),
        hmod7, hmod18, hadd3, hx18_28 i, (by omega : i < 11), hlo18 (14 + i), h14]
      cases x.getLsbD (i + 18) <;> cases x.getLsbD (i + 29) <;> cases x.getLsbD (14 + i) <;> rfl
    · simp [hi]

  -- Step 9: Assemble all 32 bits of `lo18 ||| (x18_28 <<< 18) ||| (x29_31 <<< 29)`
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hlo18 i, hx18_28, hx29_31]
  by_cases h18 : i < 18
  · have hge29 : ¬ (29 ≤ i) := by omega
    simp [h18, hge29]
  · by_cases h29 : i < 29
    · have hge29 : ¬ (29 ≤ i) := by omega
      have hsub11 : i - 18 < 11 := by omega
      have hadd18 : i - 18 + 18 = i := by omega
      simp [h18, hge29, hsub11, hadd18, hi]
    · have hge29 : 29 ≤ i := by omega
      have hsub11 : ¬ (i - 18 < 11) := by omega
      have hsub3 : i - 29 < 3 := by omega
      have hadd29 : i - 29 + 29 = i := by omega
      simp [h18, hge29, hsub11, hsub3, hadd29, hi]

/-- Injectivity of the 16-bit key on every `q0` fiber. -/
theorem packQ0_16_injective_on_fiber (x y rhs : Word)
    (hx : sigma0Difference x = rhs) (hy : sigma0Difference y = rhs)
    (hp : packQ0_16 x = packQ0_16 y) : x = y := by
  rw [← unpackQ0_16_packQ0_16_eq x rhs hx, ← unpackQ0_16_packQ0_16_eq y rhs hy, hp]

/-- Complete 16-bit parameterization of every `q0` fiber. -/
theorem sigma0Difference_eq_iff_exists_pack16 (x rhs : Word) :
    sigma0Difference x = rhs ↔
      ∃ p : BitVec 16, x = unpackQ0_16 rhs p ∧ sigma0Difference (unpackQ0_16 rhs p) = rhs := by
  constructor
  · intro hx
    refine ⟨packQ0_16 x, (unpackQ0_16_packQ0_16_eq x rhs hx).symm, ?_⟩
    rw [unpackQ0_16_packQ0_16_eq x rhs hx]
    exact hx
  · rintro ⟨p, rfl, hp⟩
    exact hp

/-- Every nodup list of distinct roots of `sigma0Difference x = rhs` has length at most `2^16`,
proved constructively from `packQ0_16` with zero `bv_decide`. -/
theorem q0_fiber_card_le_from_pack16 (xs : List Word) (rhs : Word)
    (hnd : xs.Nodup) (hmem : ∀ x ∈ xs, sigma0Difference x = rhs) :
    xs.length ≤ 2 ^ 16 := by
  have mapped : (xs.map (fun x => (packQ0_16 x).toNat)).Nodup := by
    apply List.pairwise_map.mpr
    apply hnd.imp_of_mem
    intro x y hx hy hxy heq
    apply hxy
    exact packQ0_16_injective_on_fiber x y rhs (hmem x hx) (hmem y hy) (BitVec.eq_of_toNat_eq heq)
  have subset : xs.map (fun x => (packQ0_16 x).toNat) ⊆ List.range (2 ^ 16) := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (packQ0_16 x).isLt
  simpa only [List.length_map, List.length_range] using mapped.length_le_of_subset subset

end WordRecurrences.StepQ0Pack16
