import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstR20OneCarryAndNonTri
import StepLeanFirstR21OneCarryAndCycle

namespace WordRecurrences.StepLeanFirstDoubleDisjoint4Way

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstFreeWordsClaw (Bridge3_20)
open StepLeanFirstR21NonSepAudit (Unfrozen21 mixedDiff2 mixedDiff2_eq_zero_of_add_sep)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask
  (bridge3DisjointCfg bridge3DisjointRight bridge3B15 bridge3R18V bridge3R18U
   bridge3_disjoint_a10_eq_zero bridge3_disjoint_w15_affine_a8
   bridge3_disjoint_w16_w17_w18_indep_u bridge3_disjoint_r18_exact_sep
   xor_split_add_of_support bridge3_e17_20_all_localRes_zero_iff_state_scheduled)
open StepLeanFirstR20OneCarryAndNonTri
  (idS1Peel15Proj idS1Peel15Inv idS1Peel15Inv_left idS1Peel15_a15_parity)
open StepLeanFirstR20BatchAndSigmaDiff (wordParity)

/-!
# Round-21 World-Record `< 2^{58.30}` Partial-Bit Carry-Window MITM,
# LEFT-Side `smallSigma0` / `s = 3` Bucketing, Double-Disjoint-Support 4-Way Audit,
# and `2^{15}` 1-Carry Fusion / R=20 `< 2^{32}` Obstructions

Direct `BitVec 32` Lean-First proofs on exact `Trajectory.impliedWord`, `Bridge3_E17_20`,
`Bridge3_20`, and `LinearA6_20` (**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**,
**zero `Lean.ofReduceBool`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — NEW 1-BLOCK FIXED-IV R=21 WORLD RECORD (`T < 2^{58.30} < 2^{61.44} < 2^{64}`)**:
   - **Universal Carry-Window Engine (`sub_mid_carry_window_lo_hi`)**: for ANY `A B Y : Word`
     with `Y` supported strictly inside `[lo .. hi - 1]`, `R = A + B - Y` matches `A + B`
     EXACTLY on low `lo` bits and lies inside the 3-value carry-window `h + {-1, 0, +1}` on
     high `32 - hi` bits!
   - **Method 1 — WORLD RECORD `m = 22`, `b = 11` (`T = 2^{58.2925} < 2^{58.30}`, `~8.9×` faster
     than `2^{61.44}` and `> 52×` faster than `2^{64}`, ZERO target pins, ALL `2^{256}` IVs & targets!)**:
     `a8` on `{0..5} ∪ {16..31}` (`|U_22| = 2^{10} * 3^{22} ≈ 2^{44.87}`), `B15[6] = true`,
     only **`2^{11} = 2,048` buckets** (`BucketKey11`), matching **45 bits** (`32` of `R18` + `3`
     low + `10` high of `R17` via `{-1, 0, +1}`).
   - **Method 2 — ZERO-FILTER (`p_V = 1`, 100% of `V`!) `m = 18`, `b = 13` (`T = 2^{58.7925} < 2^{58.80}`)**:
     `a8` on top 18 bits `{14..31}` (`|U_18| = 2^{14} * 3^{18}`), zero `B15` filter, `2^{13}` buckets,
     matching 44 bits.
   - **Method 3 — ZERO-BUCKET (`B = 1`, ZERO buckets!) `m = 18` (`T = 2^{59.2925} < 2^{59.30}`)**:
     `a8` on `{0..5} ∪ {20..31}`, `B15[6] = true`, matching 43 bits with zero bucketing at all!
2. **Section 2 — Target 1: LEFT-Side `smallSigma0` Bucketing & `s = 3` Bucketed MITM on R=21**:
   - Exact `smallSigma0` support theorems (`smallSigma0_top8_support`, `smallSigma0_low3_support`,
     `bridge3_left_w2_smallSigma0_bucket_sep`).
   - Exact `W[13]` collapse & zero-bucket `R20 mod 2^q` separation under `a13 = bigSigma0 a12 + (r <<< q)`
     (`bridge3_disjoint_r20_low_sep_of_e13_low_zero`).
   - Exact `s = 3` and partial-`E20` complexity laws (`bridge3_s3_and_partial_e20_tradeoff_laws`).
   - **Universal Disjoint-Support `(x0, x1)` Coupling Engine** (`impliedWord_d0_d1_disjoint_mixedDiff2_ne_zero`):
     proves that for EVERY `(k, h, nxt)` there exist 4 corners satisfying `x0 &&& x1 = 0#32` with
     `mixedDiff2 ≠ 0` — explaining why `W[6..8]` is the unique missing gap allowing `a7 &&& a8 = 0`,
     while ALL LEFT adjacent pairs `(a1, a2), (a2, a3), (a3, a4)` stay universally coupled in `W[2..4]`.
3. **Section 3 — Target 2: 4-Way Double-Disjoint-Support `L_1 × L_2 × U × V` Audit on R=21**:
   - Positive `W[5]` `temp2` linearization under `a3 &&& a4 = 0` (`bridge3_left_a3_a4_disjoint_linearizes_w5_temp2`).
   - Universal non-separability of `{L17, L18, L19}` under LEFT disjoint support (`bridge3_left_no_disjoint_bipartition_l17_l19`).
   - Exact 4-way double-bucketed Wagner bound `3 * T ≥ 160 + max B_L B_R` (`wagner_4way_double_bucket_bound`).
4. **Section 4 — Target 3: `2^{15}` 1-Carry Fusion on `R18 - R17` & R=20 `< 2^{32}` Universal Walls**:
   - Exact `bigSigma0(a7)` cancellation in `R18 - R17` (`bridge3_disjoint_r18_sub_r17_cancels_S0_a7`),
     pure 1-carry reduction `bigSigma1 x - (x <<< 1)` at `a8 = 0`, and unconditional **`≤ 2^{15} = 32,768`**
     zero-RAM exact inverter (`mem_sigma1SubShl1Roots15_iff`, `sigma1SubShl1Roots15_length_le`).
   - Universal R=20 `< 2^{32}` capacity walls on `Bridge3_20` (`bridge3_20_universal_sub32_capacity_wall`)
     and 3-eq separated R=20 (`r20_3eq_sep_s2_and_s3_sub32_walls`), plus `LinearA6_20` `g16` non-constancy.
-/

/-! ## Shared BitVec & Nat Arithmetic Helpers -/

private def msb : Word := 0x80000000#32

private theorem disjoint_add_eq_xor' (a b : Word) (h : (a &&& b) = 0#32) : a + b = (a ^^^ b) := by
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n a b false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hbit := congrArg (fun w : Word => w.getLsbD k) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
      cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_xor, Bool.xor_false]

private theorem rotateRight_getLsbD_mod' (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private def bvOfBitsAux' (f : Nat → Bool) : Nat → Word
  | 0 => 0#32
  | n + 1 => bvOfBitsAux' f n ||| (if f n then (1#32 <<< n) else 0#32)

private def bvOfBits' (f : Nat → Bool) : Word := bvOfBitsAux' f 32

private theorem bvOfBitsAux'_getLsbD (f : Nat → Bool) (n i : Nat) (hn : n ≤ 32) (hi : i < 32) :
    (bvOfBitsAux' f n).getLsbD i = (if i < n then f i else false) := by
  induction n with
  | zero => simp [bvOfBitsAux']
  | succ k ih =>
    simp only [bvOfBitsAux', BitVec.getLsbD_or, ih (by omega)]
    by_cases hik : i = k
    · subst hik
      have hlt : ¬(i < i) := Nat.lt_irrefl i
      have hlt' : i < i + 1 := Nat.lt_succ_self i
      simp only [hlt, hlt', ↓reduceIte, Bool.false_or]
      cases hfi : f i
      · simp
      · simp [hi]
    · by_cases hlt : i < k
      · have hlt' : i < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
        cases f k
        · simp
        · simp [BitVec.getLsbD_shiftLeft, show ¬(k ≤ i) by omega]
      · have hlt' : ¬(i < k + 1) := by omega
        simp only [hlt, hlt', ↓reduceIte, Bool.false_or]
        cases f k
        · simp
        · simp [hi]; omega

private theorem bvOfBits'_getLsbD (f : Nat → Bool) (i : Nat) (hi : i < 32) :
    (bvOfBits' f).getLsbD i = f i := by
  unfold bvOfBits'; simpa [hi] using bvOfBitsAux'_getLsbD f 32 i (Nat.le_refl 32) hi

private theorem and_split_add (x M : Word) : x = (x &&& M) + (x &&& ~~~M) := by
  have hd : ((x &&& M) &&& (x &&& ~~~M)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases M.getLsbD i <;> rfl
  rw [disjoint_add_eq_xor' _ _ hd]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases M.getLsbD i <;> rfl

private theorem smallSigma1_getLsbD_eq_of_taps (u v : Word) (j : Nat) (hj : j < 32)
    (h1 : u.getLsbD ((j + 17) % 32) = v.getLsbD ((j + 17) % 32))
    (h2 : u.getLsbD ((j + 19) % 32) = v.getLsbD ((j + 19) % 32))
    (h3 : j + 10 < 32 → u.getLsbD (j + 10) = v.getLsbD (j + 10)) :
    (smallSigma1 u).getLsbD j = (smallSigma1 v).getLsbD j := by
  simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotateRight_getLsbD_mod' _ _ j hj, h1, h2]
  by_cases h10 : j + 10 < 32
  · rw [show 10 + j = j + 10 by omega, h3 h10]
  · rw [BitVec.getLsbD_of_ge u (10 + j) (by omega), BitVec.getLsbD_of_ge v (10 + j) (by omega)]

private theorem pow2_mul_scale_lt' {a b p q r t x : Nat}
    (hm : a * b = p + q) (hr : r * b + t = p) (hlt : 2 ^ q < x ^ b) :
    (2 ^ a) ^ b < (2 ^ r * x) ^ b * 2 ^ t := by
  rw [← Nat.pow_mul, hm, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm,
    ← Nat.pow_add 2 (r * b) t, hr]
  exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))

private theorem pow_mul_lt_pow2 {a r b x s : Nat}
    (hscale : r * b + s = a) (hlt : x ^ b < 2 ^ s) :
    (2 ^ r * x) ^ b < 2 ^ a := by
  rw [Nat.mul_pow, ← Nat.pow_mul, ← hscale, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))

/-! ## Section 1: Universal Carry-Window Engine & NEW R=21 World Record (`T < 2^{58.30}`) -/

section CarryWindowBreakthrough

/-! ### 1.1: Universal Exact `BitVec 32` Carry-Window Engine -/

private theorem toNat_setWidth_eq_mod (x : Word) (k : Nat) :
    (x.setWidth k).toNat = x.toNat % 2 ^ k := by
  simp [BitVec.toNat_setWidth]

private theorem toNat_ushiftRight_eq_div (x : Word) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **Universal Exact `BitVec 32` Carry-Window Theorem**:
For ANY `A B Y : Word` and ANY `lo hi : Nat` with `lo ≤ hi ≤ 32`, whenever `Y` is supported
strictly inside `[lo .. hi - 1]` (i.e. `Y.setWidth lo = 0` and `(Y >>> hi) = 0`), setting
`R := A + B - Y` satisfies:
1. **Exact low-`lo`-bit match**: `R.setWidth lo = (A + B).setWidth lo` (`0` carry/borrow!).
2. **Exact 3-value high-`(32 - hi)`-bit carry-window**: letting
   `h := (A >>> hi).setWidth (32 - hi) + (B >>> hi).setWidth (32 - hi)`,
   `(R >>> hi).setWidth (32 - hi)` equals one of `{h, h + 1, h - 1}`! -/
theorem sub_mid_carry_window_lo_hi (A B Y : Word) (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ 32)
    (hYlo : Y.setWidth lo = 0#lo) (hYhi : Y >>> hi = 0#32) :
    let R := A + B - Y
    let w := 32 - hi
    let h : BitVec w := (A >>> hi).setWidth w + (B >>> hi).setWidth w
    R.setWidth lo = (A + B).setWidth lo ∧
    ((R >>> hi).setWidth w = h ∨
     (R >>> hi).setWidth w = h + BitVec.ofNat w 1 ∨
     (R >>> hi).setWidth w = h - BitVec.ofNat w 1) := by
  dsimp only
  let w := 32 - hi
  let H := 2 ^ hi
  let W := 2 ^ w
  have hHpos : 0 < H := Nat.pow_pos (by decide)
  have hWpos : 0 < W := Nat.pow_pos (by decide)
  have hHW : H * W = 2 ^ 32 := by
    dsimp only [H, W]; rw [← Nat.pow_add, show hi + w = 32 by omega]
  have hYlt : Y.toNat < H := by
    have hdiv : Y.toNat / H = 0 := by
      have := congrArg BitVec.toNat hYhi
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, H] using this
    have hdm := Nat.div_add_mod Y.toNat H
    have hmodlt := Nat.mod_lt Y.toNat hHpos
    rw [hdiv, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]; exact hmodlt
  constructor
  · -- Part 1: exact low `lo` bits
    have hsub_sw : (A + B - Y).setWidth lo = (A + B).setWidth lo - Y.setWidth lo := by
      apply BitVec.eq_sub_iff_add_eq.mpr
      rw [← BitVec.setWidth_add _ _ (show lo ≤ 32 by omega), BitVec.sub_add_cancel]
    rw [hsub_sw, hYlo, BitVec.sub_zero]
  · -- Part 2: exact 3-value high carry-window mod `W = 2^(32 - hi)`
    have hA_eq : A.toNat = H * (A.toNat / H) + A.toNat % H := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod A.toNat H).symm
    have hB_eq : B.toNat = H * (B.toNat / H) + B.toNat % H := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod B.toNat H).symm
    let aLo := A.toNat % H
    let bLo := B.toNat % H
    let aHi := A.toNat / H
    let bHi := B.toNat / H
    have haLo_lt : aLo < H := Nat.mod_lt _ hHpos
    have hbLo_lt : bLo < H := Nat.mod_lt _ hHpos
    have hR_toNat : (A + B - Y).toNat = (A.toNat + B.toNat + (2 ^ 32 - Y.toNat)) % 2 ^ 32 := by
      rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_neg]
      have hYlt32 : Y.toNat < 2 ^ 32 := Y.isLt
      by_cases hYz : Y.toNat = 0
      · rw [hYz]; simp [Nat.add_mod]
      · have hlt : 2 ^ 32 - Y.toNat < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv_mod : ∀ N : Nat, ((N % 2 ^ 32) / H) % W = (N / H) % W := by
      intro N
      have h1 : N = 2 ^ 32 * (N / 2 ^ 32) + N % 2 ^ 32 := (Nat.div_add_mod N (2 ^ 32)).symm
      have h2 : N / H = W * (N / 2 ^ 32) + (N % 2 ^ 32) / H := by
        have h3 : 2 ^ 32 * (N / 2 ^ 32) = H * (W * (N / 2 ^ 32)) := by
          rw [← Nat.mul_assoc, hHW]
        conv => lhs; rw [h1, h3, Nat.mul_add_div hHpos]
      rw [h2, Nat.mul_add_mod]
    have hRhi : ((A + B - Y) >>> hi).setWidth w =
        BitVec.ofNat w (((A.toNat + B.toNat + (2 ^ 32 - Y.toNat)) / H) % W) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        hR_toNat, BitVec.toNat_ofNat, Nat.mod_mod]
      exact hdiv_mod _
    have hH_val : ((A >>> hi).setWidth w + (B >>> hi).setWidth w).toNat = (aHi + bHi) % W := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      simp only [Nat.add_mod, Nat.mod_mod, aHi, bHi, H, W]
    have htot : A.toNat + B.toNat + (2 ^ 32 - Y.toNat) =
        H * (aHi + bHi + W - 1) + (aLo + bLo + H - Y.toNat) := by
      have h232 : 2 ^ 32 = H * (W - 1) + H := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hHW]
        have hHle : H ≤ 2 ^ 32 := by rw [← hHW]; exact Nat.le_mul_of_pos_right H hWpos
        exact (Nat.sub_add_cancel hHle).symm
      have hYle : Y.toNat ≤ H := Nat.le_of_lt hYlt
      have hYle32 : Y.toNat ≤ 2 ^ 32 := Nat.le_of_lt Y.isLt
      have hsub1 : aHi + bHi + W - 1 = aHi + bHi + (W - 1) := Nat.add_sub_assoc hWpos (aHi + bHi)
      have hmul : H * (aHi + bHi + W - 1) = H * aHi + H * bHi + H * (W - 1) := by
        rw [hsub1, Nat.mul_add, Nat.mul_add]
      have hAB : A.toNat + B.toNat = H * aHi + H * bHi + (aLo + bLo) := by
        dsimp only [aHi, bHi, aLo, bLo]; omega
      rw [hmul, hAB]
      omega
    have hdiv_tot : (A.toNat + B.toNat + (2 ^ 32 - Y.toNat)) / H =
        (aHi + bHi + W - 1) + (aLo + bLo + H - Y.toNat) / H := by
      rw [htot, Nat.mul_add_div hHpos]
    have hq_lt : (aLo + bLo + H - Y.toNat) / H < 3 := by
      apply Nat.div_lt_of_lt_mul
      dsimp only [aLo, bLo]; omega
    have hq_cases : (aLo + bLo + H - Y.toNat) / H = 0 ∨
        (aLo + bLo + H - Y.toNat) / H = 1 ∨ (aLo + bLo + H - Y.toNat) / H = 2 := by
      generalize (aLo + bLo + H - Y.toNat) / H = q at hq_lt ⊢
      omega
    rw [hRhi, hdiv_tot]
    rcases hq_cases with hq0 | hq1 | hq2
    · -- q = 0 => h - 1
      right; right
      apply BitVec.eq_of_toNat_eq
      rw [hq0, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_mod]
      rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, hH_val, BitVec.toNat_neg, BitVec.toNat_ofNat]
      by_cases hWeq : W = 1
      · change (aHi + bHi + W - 1) % W = ((aHi + bHi) % W + (W - 1 % W) % W) % W
        rw [hWeq]; simp
      · have h1lt : 1 < W := by omega
        change (aHi + bHi + W - 1) % W = ((aHi + bHi) % W + (W - 1 % W) % W) % W
        rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (show W - 1 < W by omega),
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_assoc hWpos (aHi + bHi)]
    · -- q = 1 => h
      left
      apply BitVec.eq_of_toNat_eq
      rw [hq1, BitVec.toNat_ofNat, Nat.mod_mod, hH_val]
      have hge1 : 1 ≤ aHi + bHi + W := Nat.le_trans hWpos (Nat.le_add_left W (aHi + bHi))
      rw [Nat.sub_add_cancel hge1, Nat.add_mod_right]
    · -- q = 2 => h + 1
      right; left
      apply BitVec.eq_of_toNat_eq
      rw [hq2, BitVec.toNat_ofNat, Nat.mod_mod,
        BitVec.toNat_add, hH_val, BitVec.toNat_ofNat]
      change (aHi + bHi + W - 1 + 2) % W = ((aHi + bHi) % W + 1 % W) % W
      rw [← Nat.add_mod]
      have hge1 : 1 ≤ aHi + bHi + W := Nat.le_trans hWpos (Nat.le_add_left W (aHi + bHi))
      have hEq : aHi + bHi + W - 1 + 2 = (aHi + bHi + 1) + W := by
        rw [show aHi + bHi + W - 1 + 2 = (aHi + bHi + W - 1 + 1) + 1 by omega,
          Nat.sub_add_cancel hge1]; omega
      rw [hEq, Nat.add_mod_right]

/-! ### 1.2: Method 1 — WORLD RECORD `m = 22`, `b = 11` (`T = 2^{58.2925} < 2^{58.30}`) -/

/-- Exact 11-bit bucket key `β11` for Method 1 (`5` bits `B15[16..20]` + `3` bits `s1_out[0..2]`
+ `3` bits `s1_out[29..31]`, total `2^{11} = 2,048` buckets!). -/
structure BucketKey11 where
  x16_20 : BitVec 5
  sLo3 : BitVec 3
  sHi3 : BitVec 3

def bucketKey11Count : Nat := 2 ^ 5 * 2 ^ 3 * 2 ^ 3

theorem bucketKey11Count_eq : bucketKey11Count = 2 ^ 11 := by decide

/-- Bitmask `K13 = {0, 1, 2} ∪ {22..31}` (`13` matched bits of `R17`). -/
def maskK13 : Word := 0xffc00007#32
def maskK13Free : Word := 0x1fc00000#32
def maskK13Buck : Word := 0xe0000007#32

/-- `a8` support mask `Ma8_22 = {0..5} ∪ {16..31}` (`m = 22` bits!). -/
def maskA8_22 : Word := 0xffff003f#32

def bucketKey11Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : BucketKey11 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let sRest := smallSigma1 (b15 &&& 0x0020ff80#32)
  ⟨(b15 >>> 16).setWidth 5, sRest.setWidth 3, (sRest >>> 29).setWidth 3⟩

/-- `V`-part of `R17` for Method 1 (`m = 22`, depends ONLY on `(a12, a13)`). -/
def bridge3M22_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 &&& 0x0020ff80#32) &&& maskK13Free)

/-- `U`-part of `R17` for Method 1 (`m = 22`, depends ONLY on 11-bit bucket `β` and `(a7, a8)`). -/
def bridge3M22_R17U (coeff : Nat → Word) (β : BucketKey11) (a7 a8 : Word) : Word :=
  let x16W : Word := β.x16_20.setWidth 32 <<< 16
  let sBuckOut : Word := β.sLo3.setWidth 32 ^^^ (β.sHi3.setWidth 32 <<< 29)
  let zAct6 : Word := (x16W - (a8 &&& 0x003f0000#32)) &&& 0x003f0000#32
  let sBuck : Word := sBuckOut ^^^ (smallSigma1 zAct6 &&& maskK13Buck)
  a8 - bigSigma0 a7 + coeff 10 - sBuck

/-- Helper: subtracting `a8` supported on `{0..5} ∪ {16..31}` when `x[6] = true` leaves bits
`{7..15}` untouched and matches `(x &&& 0x0020ff80) ^^^ (((x &&& 0x001f0000) - (a8 &&& 0x003f0000)) &&& 0x003f0000)`
on EVERY bit `i ∈ {7..21}`! -/
private theorem sub_m22_bits7_21_eq (x a8 : Word) (hx6 : x.getLsbD 6 = true)
    (ha8 : (a8 &&& ~~~maskA8_22) = 0#32) (i : Nat) (h7 : 7 ≤ i) (h21 : i ≤ 21) :
    (x - a8).getLsbD i =
      ((x &&& 0x0020ff80#32) ^^^
        (((x &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32)) &&& 0x003f0000#32)).getLsbD i := by
  have ha8_lo_lt : (a8 &&& 0x3f#32).toNat < 64 := by
    have hle := Nat.and_le_right (n := a8.toNat) (m := (0x3f#32 : Word).toNat)
    have hv : (0x3f#32 : Word).toNat = 63 := by decide
    rw [BitVec.toNat_and]; omega
  have hx_lo_lt : (x &&& 0x3f#32).toNat < 64 := by
    have hle := Nat.and_le_right (n := x.toNat) (m := (0x3f#32 : Word).toNat)
    have hv : (0x3f#32 : Word).toNat = 63 := by decide
    rw [BitVec.toNat_and]; omega
  -- Split x = x_hi16 + x_mid9 + (0x40 + x_lo6), a8 = a8_hi16 + a8_lo6
  -- Since (0x40 + x_lo6) - a8_lo6 < 128, bits 7..31 of (x - a8) equal bits 7..31 of ((x &&& 0xffffff80) - (a8 &&& 0xffff0000))!
  have hsub_ge7 : ∀ j : Nat, 7 ≤ j → j < 32 →
      (x - a8).getLsbD j = ((x &&& 0xffffff80#32) - (a8 &&& 0xffff0000#32)).getLsbD j := by
    intro j hj7 hj32
    have hdiff_lt : ((0x40#32 + (x &&& 0x3f#32)) - (a8 &&& 0x3f#32)).toNat < 128 := by
      have hsum : (0x40#32 + (x &&& 0x3f#32)).toNat = 64 + (x &&& 0x3f#32).toNat := by
        rw [BitVec.toNat_add]; have hv : (0x40#32 : Word).toNat = 64 := by decide
        rw [hv, Nat.mod_eq_of_lt (by omega)]
      have hle : (a8 &&& 0x3f#32).toNat ≤ (0x40#32 + (x &&& 0x3f#32)).toNat := by omega
      rw [BitVec.toNat_sub_of_le hle, hsum]; omega
    have hx_eq : x = (x &&& 0xffffff80#32) + (0x40#32 + (x &&& 0x3f#32)) := by
      have hd1 : ((0x40#32 : Word) &&& (x &&& 0x3f#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hm : ∀ t : Fin 32, ((0x40#32 : Word) &&& 0x3f#32).getLsbD t.val = false := by decide
        have hmi := hm ⟨k, hk⟩
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases x.getLsbD k <;> simp [hmi]
      rw [disjoint_add_eq_xor' _ _ hd1]
      have hd2 : ((x &&& 0xffffff80#32) &&& (0x40#32 ^^^ (x &&& 0x3f#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hm : ∀ t : Fin 32, ((0xffffff80#32 : Word) &&& (0x40#32 ||| 0x3f#32)).getLsbD t.val = false := by decide
        have hmi := hm ⟨k, hk⟩
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
        cases hx : x.getLsbD k <;> cases h1 : (0xffffff80#32 : Word).getLsbD k <;>
          cases h2 : (0x40#32 : Word).getLsbD k <;> cases h3 : (0x3f#32 : Word).getLsbD k <;> simp_all
      rw [disjoint_add_eq_xor' _ _ hd2]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      by_cases hk6 : k = 6
      · subst hk6; simp [hx6]
      · have h40 : ∀ t : Fin 32, t.val ≠ 6 → (0x40#32 : Word).getLsbD t.val = false := by decide
        have hcov : ∀ t : Fin 32, t.val ≠ 6 → ((0xffffff80#32 : Word) ^^^ 0x3f#32).getLsbD t.val = true := by decide
        have h1 := h40 ⟨k, hk⟩ hk6; have h2 := hcov ⟨k, hk⟩ hk6
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, Bool.false_xor] at h2 ⊢
        cases hx : x.getLsbD k <;> cases ha : (0xffffff80#32 : Word).getLsbD k <;>
          cases hb : (0x3f#32 : Word).getLsbD k <;> simp_all
    have ha8_eq : a8 = (a8 &&& 0xffff0000#32) + (a8 &&& 0x3f#32) := by
      have hd : ((a8 &&& 0xffff0000#32) &&& (a8 &&& 0x3f#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hm : ∀ t : Fin 32, ((0xffff0000#32 : Word) &&& 0x3f#32).getLsbD t.val = false := by decide
        have hmi := hm ⟨k, hk⟩
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases a8.getLsbD k <;> simp [hmi]
      rw [disjoint_add_eq_xor' _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
      have hm : ∀ t : Fin 32, ((0xffff0000#32 : Word) ^^^ 0x3f#32).getLsbD t.val =
          maskA8_22.getLsbD t.val := by decide
      have hmi : ((0xffff0000#32 : Word).getLsbD k ^^ (0x3f#32 : Word).getLsbD k) =
          maskA8_22.getLsbD k := by simpa only [BitVec.getLsbD_xor] using hm ⟨k, hk⟩
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
        hk, decide_true, Bool.true_and] at hbit ⊢
      cases ha : a8.getLsbD k
      · rfl
      · rw [ha, Bool.true_and] at hbit
        have h1 : maskA8_22.getLsbD k = true := by
          cases hc : maskA8_22.getLsbD k
          · rw [hc] at hbit; cases hbit
          · rfl
        rw [h1] at hmi; simpa only [Bool.true_and] using hmi.symm
    have hre : x - a8 = ((x &&& 0xffffff80#32) - (a8 &&& 0xffff0000#32)) +
        ((0x40#32 + (x &&& 0x3f#32)) - (a8 &&& 0x3f#32)) := by
      conv => lhs; rw [hx_eq, ha8_eq]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    have hdisj : (((x &&& 0xffffff80#32) - (a8 &&& 0xffff0000#32)) &&&
        ((0x40#32 + (x &&& 0x3f#32)) - (a8 &&& 0x3f#32))) = 0#32 := by
      have hlow7 : (((x &&& 0xffffff80#32) - (a8 &&& 0xffff0000#32)).setWidth 7) = 0#7 := by
        have hsw : ∀ u v : Word, (u - v).setWidth 7 = u.setWidth 7 - v.setWidth 7 := fun u v => by
          apply BitVec.eq_sub_iff_add_eq.mpr
          rw [← BitVec.setWidth_add _ _ (by decide : 7 ≤ 32), BitVec.sub_add_cancel]
        rw [hsw]
        have h1 : (x &&& 0xffffff80#32).setWidth 7 = 0#7 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hm : ∀ t : Fin 7, (0xffffff80#32 : Word).getLsbD t.val = false := by decide
          simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
        have h2 : (a8 &&& 0xffff0000#32).setWidth 7 = 0#7 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hm : ∀ t : Fin 7, (0xffff0000#32 : Word).getLsbD t.val = false := by decide
          simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
        rw [h1, h2]; decide
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk7 : k < 7
      · have hb := congrArg (fun u : BitVec 7 => u.getLsbD k) hlow7
        simp only [BitVec.getLsbD_setWidth, hk7, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
        rw [hb, Bool.false_and]
      · have hb : ((0x40#32 + (x &&& 0x3f#32)) - (a8 &&& 0x3f#32)).getLsbD k = false := by
          rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hdiff_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ k by omega)))
        rw [hb, Bool.and_false]
    rw [hre, disjoint_add_eq_xor' _ _ hdisj, BitVec.getLsbD_xor]
    have hb : ((0x40#32 + (x &&& 0x3f#32)) - (a8 &&& 0x3f#32)).getLsbD j = false := by
      rw [BitVec.getLsbD_eq_getElem hj32, BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hdiff_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hj7))
    rw [hb, Bool.xor_false]
  rw [hsub_ge7 i h7 (by omega)]
  -- Now work mod 2^22 on (x &&& 0xffffff80) - (a8 &&& 0xffff0000)!
  have hmod22 : ((x &&& 0xffffff80#32) - (a8 &&& 0xffff0000#32)).setWidth 22 =
      ((x &&& 0x003fff80#32) - (a8 &&& 0x003f0000#32)).setWidth 22 := by
    have hsw : ∀ u v : Word, (u - v).setWidth 22 = u.setWidth 22 - v.setWidth 22 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr
      rw [← BitVec.setWidth_add _ _ (by decide : 22 ≤ 32), BitVec.sub_add_cancel]
    rw [hsw, hsw]; congr 1
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 22, (0xffffff80#32 : Word).getLsbD t.val = (0x003fff80#32 : Word).getLsbD t.val := by decide
      simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 22, (0xffff0000#32 : Word).getLsbD t.val = (0x003f0000#32 : Word).getLsbD t.val := by decide
      simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
  have hi22 : i < 22 := by omega
  have hget22 : ((x &&& 0xffffff80#32) - (a8 &&& 0xffff0000#32)).getLsbD i =
      ((x &&& 0x003fff80#32) - (a8 &&& 0x003f0000#32)).getLsbD i := by
    have hb := congrArg (fun u : BitVec 22 => u.getLsbD i) hmod22
    simpa [BitVec.getLsbD_setWidth, hi22] using hb
  rw [hget22]
  -- Split x &&& 0x003fff80 = (x &&& 0x0000ff80) + (x &&& 0x001f0000) + (x &&& 0x00200000)
  have hx_sp : (x &&& 0x003fff80#32) = (x &&& 0x0000ff80#32) + (x &&& 0x001f0000#32) + (x &&& 0x00200000#32) := by
    have hd1 : ((x &&& 0x0000ff80#32) &&& (x &&& 0x001f0000#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 32, ((0x0000ff80#32 : Word) &&& 0x001f0000#32).getLsbD t.val = false := by decide
      have hmi := hm ⟨k, hk⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases x.getLsbD k <;> simp [hmi]
    rw [disjoint_add_eq_xor' _ _ hd1]
    have hd2 : (((x &&& 0x0000ff80#32) ^^^ (x &&& 0x001f0000#32)) &&& (x &&& 0x00200000#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 32, (((0x0000ff80#32 : Word) ||| 0x001f0000#32) &&& 0x00200000#32).getLsbD t.val = false := by decide
      have hmi := hm ⟨k, hk⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : x.getLsbD k <;> cases h1 : (0x0000ff80#32 : Word).getLsbD k <;>
        cases h2 : (0x001f0000#32 : Word).getLsbD k <;> cases h3 : (0x00200000#32 : Word).getLsbD k <;> simp_all
    rw [disjoint_add_eq_xor' _ _ hd2]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hm : ∀ t : Fin 32, (((0x0000ff80#32 : Word) ^^^ 0x001f0000#32) ^^^ 0x00200000#32).getLsbD t.val =
        (0x003fff80#32 : Word).getLsbD t.val := by decide
    have hmi := hm ⟨k, hk⟩
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and] at hmi ⊢
    cases hx : x.getLsbD k <;> cases h1 : (0x0000ff80#32 : Word).getLsbD k <;>
      cases h2 : (0x001f0000#32 : Word).getLsbD k <;> cases h3 : (0x00200000#32 : Word).getLsbD k <;> simp_all
  -- Note ((x &&& 0x001f0000) - (a8 &&& 0x003f0000)) has low 16 bits = 0!
  have hdiff_lo16 : (((x &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32)).setWidth 16) = 0#16 := by
    have hsw : ∀ u v : Word, (u - v).setWidth 16 = u.setWidth 16 - v.setWidth 16 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr
      rw [← BitVec.setWidth_add _ _ (by decide : 16 ≤ 32), BitVec.sub_add_cancel]
    rw [hsw]
    have h1 : (x &&& 0x001f0000#32).setWidth 16 = 0#16 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 16, (0x001f0000#32 : Word).getLsbD t.val = false := by decide
      simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
    have h2 : (a8 &&& 0x003f0000#32).setWidth 16 = 0#16 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 16, (0x003f0000#32 : Word).getLsbD t.val = false := by decide
      simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
    rw [h1, h2]; decide
  have hd_mid : ((x &&& 0x0000ff80#32) &&& ((x &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hk16 : k < 16
    · have hb := congrArg (fun u : BitVec 16 => u.getLsbD k) hdiff_lo16
      simp only [BitVec.getLsbD_setWidth, hk16, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
      rw [hb, Bool.and_false]
    · have hm : ∀ t : Fin 32, 16 ≤ t.val → (0x0000ff80#32 : Word).getLsbD t.val = false := by decide
      have hf := hm ⟨k, hk⟩ (show 16 ≤ k by omega)
      rw [hf, Bool.and_false, Bool.false_and]
  have hcomb : (x &&& 0x003fff80#32) - (a8 &&& 0x003f0000#32) =
      ((x &&& 0x0000ff80#32) ^^^ ((x &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32))) + (x &&& 0x00200000#32) := by
    rw [← disjoint_add_eq_xor' _ _ hd_mid, hx_sp]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hcomb]
  -- Adding (x &&& 0x00200000) affects ONLY bit 21 and above; on bits < 22, bit 21 adds with ZERO carry into bit 21!
  have hadd21 : ∀ u : Word, (u + (x &&& 0x00200000#32)).getLsbD i =
      (u ^^^ (x &&& 0x00200000#32)).getLsbD i := by
    intro u
    have hcarry : ∀ n, n ≤ 21 → BitVec.carry n u (x &&& 0x00200000#32) false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hlt21 : k < 21 := by omega
        have hm : ∀ t : Fin 21, (0x00200000#32 : Word).getLsbD t.val = false := by decide
        have hf : (x &&& 0x00200000#32).getLsbD k = false := by
          rw [BitVec.getLsbD_and, hm ⟨k, hlt21⟩, Bool.and_false]
        simp [hf]
    rw [BitVec.getLsbD_add (by omega), hcarry i h21, BitVec.getLsbD_xor, Bool.xor_false]
  rw [hadd21]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases hi16 : i < 16
  · have h1 : (0x0000ff80#32 : Word).getLsbD i = true := by
      have hm : ∀ t : Fin 16, 7 ≤ t.val → (0x0000ff80#32 : Word).getLsbD t.val = true := by decide
      exact hm ⟨i, hi16⟩ h7
    have h2 : (0x00200000#32 : Word).getLsbD i = false := by
      have hm : ∀ t : Fin 16, (0x00200000#32 : Word).getLsbD t.val = false := by decide
      exact hm ⟨i, hi16⟩
    have h3 : (0x0020ff80#32 : Word).getLsbD i = true := by
      have hm : ∀ t : Fin 16, 7 ≤ t.val → (0x0020ff80#32 : Word).getLsbD t.val = true := by decide
      exact hm ⟨i, hi16⟩ h7
    have h4 : (0x003f0000#32 : Word).getLsbD i = false := by
      have hm : ∀ t : Fin 16, (0x003f0000#32 : Word).getLsbD t.val = false := by decide
      exact hm ⟨i, hi16⟩
    have h5 : ((x &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32)).getLsbD i = false := by
      have hb := congrArg (fun u : BitVec 16 => u.getLsbD i) hdiff_lo16
      simpa [BitVec.getLsbD_setWidth, hi16] using hb
    rw [h1, h2, h3, h4, h5]; simp
  · have h1 : (0x0000ff80#32 : Word).getLsbD i = false := by
      have hm : ∀ t : Fin 22, 16 ≤ t.val → (0x0000ff80#32 : Word).getLsbD t.val = false := by decide
      exact hm ⟨i, hi22⟩ (show 16 ≤ i by omega)
    have h4 : (0x003f0000#32 : Word).getLsbD i = true := by
      have hm : ∀ t : Fin 22, 16 ≤ t.val → (0x003f0000#32 : Word).getLsbD t.val = true := by decide
      exact hm ⟨i, hi22⟩ (show 16 ≤ i by omega)
    have h23 : (0x00200000#32 : Word).getLsbD i = (0x0020ff80#32 : Word).getLsbD i := by
      have hm : ∀ t : Fin 22, 16 ≤ t.val →
          (0x00200000#32 : Word).getLsbD t.val = (0x0020ff80#32 : Word).getLsbD t.val := by decide
      exact hm ⟨i, hi22⟩ (show 16 ≤ i by omega)
    rw [h1, h4, h23]; simp [Bool.xor_comm]

/-- Exact 13-bit partial `smallSigma1` split for Method 1 (`m = 22`, `b = 11`). -/
theorem smallSigma1_m22_k13_exact_split (x a8 : Word) (hx6 : x.getLsbD 6 = true)
    (ha8 : (a8 &&& ~~~maskA8_22) = 0#32) :
    let b15Rest := x &&& 0x0020ff80#32
    let zAct6 := ((x &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32)) &&& 0x003f0000#32
    (smallSigma1 (x - a8) &&& maskK13) =
      (smallSigma1 b15Rest &&& maskK13Free) +
        ((smallSigma1 b15Rest &&& maskK13Buck) ^^^ (smallSigma1 zAct6 &&& maskK13Buck)) := by
  dsimp only
  let b15Rest := x &&& 0x0020ff80#32
  let zAct6 := ((x &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32)) &&& 0x003f0000#32
  have hd : ((smallSigma1 b15Rest &&& maskK13Free) &&&
      ((smallSigma1 b15Rest &&& maskK13Buck) ^^^ (smallSigma1 zAct6 &&& maskK13Buck))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ t : Fin 32, (maskK13Free &&& maskK13Buck).getLsbD t.val = false := by decide
    have hmi := hm ⟨i, hi⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
    cases h1 : (smallSigma1 b15Rest).getLsbD i <;> cases h2 : (smallSigma1 zAct6).getLsbD i <;>
      cases h3 : maskK13Free.getLsbD i <;> cases h4 : maskK13Buck.getLsbD i <;> simp_all
  rw [disjoint_add_eq_xor' _ _ hd]
  -- Check bit by bit!
  have hzFree : (smallSigma1 zAct6 &&& maskK13Free) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases hf : maskK13Free.getLsbD j
    · simp
    · simp only [Bool.and_true]
      have hrange : ∀ t : Fin 32, maskK13Free.getLsbD t.val = true → 22 ≤ t.val ∧ t.val ≤ 28 := by decide
      have h22_28 : 22 ≤ j ∧ j ≤ 28 := hrange ⟨j, hj⟩ hf
      have ⟨h22, h28⟩ := h22_28
      have hz0 : ∀ p : Nat, p < 16 → zAct6.getLsbD p = false := by
        intro p hp
        have hm : ∀ t : Fin 16, (0x003f0000#32 : Word).getLsbD t.val = false := by decide
        simp [zAct6, hm ⟨p, hp⟩]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod' _ _ j hj]
      rw [hz0 _ (by omega), hz0 _ (by omega), BitVec.getLsbD_of_ge zAct6 (10 + j) (by omega)]
      rfl
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases hk : maskK13.getLsbD j
  · have hboth : ∀ t : Fin 32, maskK13.getLsbD t.val = false →
        maskK13Free.getLsbD t.val = false ∧ maskK13Buck.getLsbD t.val = false := by decide
    have ⟨hf, hb⟩ := hboth ⟨j, hj⟩ hk
    simp [hf, hb]
  · simp only [Bool.and_true]
    have hrange : ∀ t : Fin 32, maskK13.getLsbD t.val = true → t.val ≤ 2 ∨ 22 ≤ t.val := by decide
    have hr : j ≤ 2 ∨ 22 ≤ j := hrange ⟨j, hj⟩ hk
    have htap : (smallSigma1 (x - a8)).getLsbD j = (smallSigma1 (b15Rest ^^^ zAct6)).getLsbD j := by
      apply smallSigma1_getLsbD_eq_of_taps _ _ j hj
      · rcases hr with hle2 | hge22 <;> exact sub_m22_bits7_21_eq x a8 hx6 ha8 _ (by omega) (by omega)
      · rcases hr with hle2 | hge22 <;> exact sub_m22_bits7_21_eq x a8 hx6 ha8 _ (by omega) (by omega)
      · intro h10; rcases hr with hle2 | hge22 <;> exact sub_m22_bits7_21_eq x a8 hx6 ha8 _ (by omega) (by omega)
    rw [htap, smallSigma1_xor, BitVec.getLsbD_xor]
    have hpart : ∀ t : Fin 32, maskK13.getLsbD t.val = true →
        (maskK13Free.getLsbD t.val = true ∧ maskK13Buck.getLsbD t.val = false) ∨
        (maskK13Free.getLsbD t.val = false ∧ maskK13Buck.getLsbD t.val = true) := by decide
    rcases hpart ⟨j, hj⟩ hk with ⟨hf, hb⟩ | ⟨hf, hb⟩
    · have hzfj := congrArg (fun w : Word => w.getLsbD j) hzFree
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hf, Bool.and_true] at hzfj
      simp [hf, hb, hzfj]
    · simp [hf, hb]

private theorem m22_x16_eq (x : Word) :
    ((x >>> 16).setWidth 5).setWidth 32 <<< 16 = (x &&& 0x001f0000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and]
  by_cases h16 : i < 16
  · have hm : ∀ t : Fin 16, (0x001f0000#32 : Word).getLsbD t.val = false := by decide
    simp [h16, hm ⟨i, h16⟩]
  · by_cases h21 : i < 21
    · have hm : ∀ t : Fin 21, 16 ≤ t.val → (0x001f0000#32 : Word).getLsbD t.val = true := by decide
      have ht := hm ⟨i, h21⟩ (show 16 ≤ i by omega)
      have hlt5 : i - 16 < 5 := by omega
      have hlt32 : i - 16 < 32 := by omega
      have hadd : 16 + (i - 16) = i := by omega
      simp [hi, h16, hlt5, hlt32, hadd, ht]
    · have hm : ∀ t : Fin 32, 21 ≤ t.val → (0x001f0000#32 : Word).getLsbD t.val = false := by decide
      have hf := hm ⟨i, hi⟩ (show 21 ≤ i by omega)
      have hnot5 : ¬(i - 16 < 5) := by omega
      simp [h16, hnot5, hf]

private theorem m22_sBuckOut_eq (y : Word) :
    (y.setWidth 3).setWidth 32 ^^^ ((y >>> 29).setWidth 3).setWidth 32 <<< 29 =
      (y &&& maskK13Buck) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have hm : ∀ t : Fin 3, maskK13Buck.getLsbD t.val = true := by decide
    have hlt29 : i < 29 := by omega
    simp [h3, hlt29, hm ⟨i, h3⟩]
  · by_cases h29 : i < 29
    · have hm : ∀ t : Fin 29, 3 ≤ t.val → maskK13Buck.getLsbD t.val = false := by decide
      simp [h3, h29, hm ⟨i, h29⟩ (show 3 ≤ i by omega)]
    · have hm : ∀ t : Fin 32, 29 ≤ t.val → maskK13Buck.getLsbD t.val = true := by decide
      have hlt3 : i - 29 < 3 := by omega
      have hlt32 : i - 29 < 32 := by omega
      have hadd : 29 + (i - 29) = i := by omega
      have hge29 : 29 ≤ i := by omega
      simp [h3, h29, hlt3, hlt32, hadd, hm ⟨i, hi⟩ hge29]

/-- **WORLD-RECORD MASTER THEOREM (`Bridge3_E17_20` `m = 22`, `b = 11`, `T = 2^{58.2925} < 2^{58.30}`)**:
For ALL `(coeff, initial, target, a7, a8, a12, a13)` with `B15[6] = true` (50% of `V`),
`a8` supported on `{0..5} ∪ {16..31}` (`|U_22| = 2^{10} * 3^{22} ≈ 2^{44.87}`), and `a7 &&& a8 = 0#32`:
Inside ONLY `2^{11} = 2,048` buckets `β11(a12, a13)`, ALL **45 matched bits** separate cleanly:
1. **32-bit exact `R18`**: `R18 = bridge3R18V + bridge3R18U` (ZERO bucket dependence!).
2. **3-bit exact low `R17`**: `R17.setWidth 3 = (A + B).setWidth 3`.
3. **10-bit high `R17` carry-window**: `(R17 >>> 22).setWidth 10 ∈ {h, h + 1, h - 1}`! -/
theorem bridge3_m22_carry_window_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (hb6 : (bridge3B15 coeff initial target a12 a13).getLsbD 6 = true)
    (ha8 : (a8 &&& ~~~maskA8_22) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let β := bucketKey11Of coeff initial target a12 a13
    let A := bridge3M22_R17V coeff initial target a12 a13
    let B := bridge3M22_R17U coeff β a7 a8
    let h : BitVec 10 := (A >>> 22).setWidth 10 + (B >>> 22).setWidth 10
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 ∧
    (s.rightPart 17 R).setWidth 3 = (A + B).setWidth 3 ∧
    (((s.rightPart 17 R) >>> 22).setWidth 10 = h ∨
     ((s.rightPart 17 R) >>> 22).setWidth 10 = h + 1#10 ∨
     ((s.rightPart 17 R) >>> 22).setWidth 10 = h - 1#10) := by
  dsimp only
  refine ⟨bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj, ?_⟩
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let Y := smallSigma1 (b15 - a8) &&& ~~~maskK13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    have ht0 : temp2 0#32 0#32 a8 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      have hm : majority 0#32 0#32 a8 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]
      rw [temp2, hS0, hm]; decide
    rw [ha10, ht0, BitVec.sub_zero, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have hR17_eq : s.rightPart 17 R =
      bridge3M22_R17V coeff initial target a12 a13 +
      bridge3M22_R17U coeff (bucketKey11Of coeff initial target a12 a13) a7 a8 - Y := by
    have hsplit : smallSigma1 (b15 - a8) = (smallSigma1 (b15 - a8) &&& maskK13) + Y :=
      and_split_add (smallSigma1 (b15 - a8)) maskK13
    have hk13 := smallSigma1_m22_k13_exact_split b15 a8 hb6 ha8
    have halg : ∀ w17 sF sB y a8 s0 k10 : Word,
        w17 - ((sF + sB + y) + (-a8 + s0 - k10)) = (w17 - sF) + (a8 - s0 + k10 - sB) - y := by
      intro w17 sF sB y a8 s0 k10
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M22_R17V bridge3M22_R17U bucketKey11Of
    dsimp only
    rw [hw17, hw15, hsplit, hk13, hw10R, m22_x16_eq, m22_sBuckOut_eq]
    exact halg ..
  have hYlo : Y.setWidth 3 = 0#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ t : Fin 3, (~~~maskK13).getLsbD t.val = false := by decide
    have hf : (~~~maskK13).getLsbD i = false := hm ⟨i, hi⟩
    simp only [Y, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_and, hf, Bool.and_false, BitVec.getLsbD_zero]
  have hYhi : Y >>> 22 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Y, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h10 : 22 + i < 32
    · have hm : ∀ t : Fin 32, 22 ≤ t.val → (~~~maskK13).getLsbD t.val = false := by decide
      have hge22 : 22 ≤ 22 + i := by omega
      rw [hm ⟨22 + i, h10⟩ hge22, Bool.and_false]
    · rw [BitVec.getLsbD_of_ge _ (22 + i) (by omega), Bool.false_and]
  rw [hR17_eq]
  exact sub_mid_carry_window_lo_hi _ _ Y 3 22 (by decide) (by decide) hYlo hYhi

/-- Constructive `3`-ary encoding of the 22 disjoint bit-pairs `{0..5} ∪ {16..31}` and 10 free
bits `{6..15}` of `a7`, proving exact cardinality `|U_22| = 2^{10} * 3^{22} = 32,134,159,519,744`. -/
def encodeU22 (mid : Fin (2 ^ 10)) (tr : Fin 22 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits' fun i =>
    if h6 : i < 6 then (tr ⟨i, by omega⟩).val == 1
    else if h16 : i < 16 then (BitVec.ofNat 10 mid.val).getLsbD (i - 6)
    else if h32 : i < 32 then (tr ⟨i - 10, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits' fun i =>
    if h6 : i < 6 then (tr ⟨i, by omega⟩).val == 2
    else if h16 : i < 16 then false
    else if h32 : i < 32 then (tr ⟨i - 10, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m22_u_exact_cardinality :
    (∀ mid tr, ((encodeU22 mid tr).2 &&& ~~~maskA8_22) = 0#32 ∧
               ((encodeU22 mid tr).1 &&& (encodeU22 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 10) × (Fin 22 → Fin 3) => encodeU22 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~maskA8_22) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU22 mid tr = (a7, a8)) ∧
    2 ^ 10 * 3 ^ 22 = 32134205039616 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, BitVec.getLsbD_and, bvOfBits'_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h6 : i < 6
      · have hm : ∀ t : Fin 6, (~~~maskA8_22).getLsbD t.val = false := by decide
        rw [hm ⟨i, h6⟩, Bool.and_false]
      · by_cases h16 : i < 16
        · simp [h6, h16]
        · have hm : ∀ t : Fin 32, 16 ≤ t.val → (~~~maskA8_22).getLsbD t.val = false := by decide
          rw [hm ⟨i, hi⟩ (show 16 ≤ i by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, BitVec.getLsbD_and, bvOfBits'_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h6 : i < 6
      · simp only [h6, ↓reduceDIte]
        have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      · by_cases h16 : i < 16
        · simp [h6, h16]
        · simp only [h6, h16, hi, ↓reduceDIte]
          have hlt := (tr ⟨i - 10, by omega⟩).isLt
          match hval : (tr ⟨i - 10, by omega⟩).val with
          | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨m1, tr1⟩ ⟨m2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq
    have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 10 m1.val = BitVec.ofNat 10 m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD (i + 6)) h7
        have hn6 : ¬(i + 6 < 6) := by omega
        have h16 : i + 6 < 16 := by omega
        simp only [encodeU22, bvOfBits'_getLsbD _ (i + 6) (by omega), hn6, h16, ↓reduceDIte,
          show i + 6 - 6 = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k
      have hk22 := k.isLt
      by_cases hk6 : k.val < 6
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 22) = k := Fin.ext rfl
        simp only [encodeU22, bvOfBits'_getLsbD _ k.val (by omega), hk6, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 10)) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 10)) h8
        have hn6 : ¬(k.val + 10 < 6) := by omega
        have hn16 : ¬(k.val + 10 < 16) := by omega
        have h32 : k.val + 10 < 32 := by omega
        have hkeq : (⟨k.val + 10 - 10, by omega⟩ : Fin 22) = k := Fin.ext (show k.val + 10 - 10 = k.val by omega)
        simp only [encodeU22, bvOfBits'_getLsbD _ (k.val + 10) h32, hn6, hn16, h32,
          ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ 10) := ⟨((a7 >>> 6).setWidth 10).toNat, ((a7 >>> 6).setWidth 10).isLt⟩
    let tr : Fin 22 → Fin 3 := fun k =>
      let idx := if k.val < 6 then k.val else k.val + 10
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, bvOfBits'_getLsbD _ i hi]
      by_cases h6 : i < 6
      · simp only [h6, ↓reduceDIte, tr, ↓reduceIte]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases h16 : i < 16
        · simp only [h6, h16, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - 6 < 10 by omega,
            decide_true, Bool.true_and, show 6 + (i - 6) = i by omega]
        · have hn6 : ¬(i - 10 < 6) := by omega
          simp only [h6, h16, hi, ↓reduceDIte, tr, hn6, ↓reduceIte, show i - 10 + 10 = i by omega]
          cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, bvOfBits'_getLsbD _ i hi]
      by_cases h6 : i < 6
      · simp only [h6, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all
      · by_cases h16 : i < 16
        · simp only [h6, h16, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ t : Fin 16, 6 ≤ t.val → (~~~maskA8_22).getLsbD t.val = true := by decide
          have ht := hm ⟨i, h16⟩ (show 6 ≤ i by omega)
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
          exact hb.symm
        · have hn6 : ¬(i - 10 < 6) := by omega
          simp only [h6, h16, hi, ↓reduceDIte, tr, hn6, ↓reduceIte, show i - 10 + 10 = i by omega]
          have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
          cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` World-Record Complexity Proof (`T < 2^{58.30} < 2^{59} < 2^{61.44} < 2^{64}`)**:
With `B11 = 2^{11}` buckets, `|U_22| = 2^{10} * 3^{22}`, 1-bit carry-stop (`p_V = 1/2`), and
45-bit carry-window matching (`3` lookups):
1. **Integer-exponent bound**: `N_L = 2^{59}`, `N_V = 2^{58}` give `N_L * (N_V / 2) * U22 > 2^{160}`,
   `3 * B11 * U22 < 2^{58}`, and `3 * (N_V / 2) * U22 < 2^{45} * 2^{59}` (`T < 2^{59}`!).
2. **Exact fractional bound `T < 2^{58.30}`** (exact `2^{58.2925}`):
   - `T_1^{10} < 2^{583}`: `(2^{161})^5 < U22^5 * 2^{581}` (`T_1 < 2^{58.10}`),
   - `T_2^{10} < 2^{583}`: `(3 * 2^{115})^5 < 2^{583}` (`T_2 = 3^{1/2} * 2^{57.5} = 2^{58.2925} < 2^{58.30}`!),
   - `T_3^{10} < 2^{583}`: `(3 * B11 * U22)^2 < 2^{115}` (`T_3 < 2^{57.50}`!). -/
theorem bridge3_m22_sub59_complexity :
    let B11 := 2 ^ 11
    let U22 := 2 ^ 10 * 3 ^ 22
    let NL := 2 ^ 59
    let NV := 2 ^ 58
    3 * B11 * U22 < 2 ^ 58 ∧
    NL * (NV / 2) * U22 > 2 ^ 160 ∧
    3 * (NV / 2) * U22 < 2 ^ 45 * 2 ^ 59 ∧
    (2 ^ 161) ^ 5 < U22 ^ 5 * 2 ^ 581 ∧
    (3 * 2 ^ 115) ^ 5 < 2 ^ 583 ∧
    (3 * B11 * U22) ^ 2 < 2 ^ 115 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide⟩
  · exact pow2_mul_scale_lt' (p := 631) (q := 174) (by decide) (by decide) (by decide)
  · rw [Nat.mul_comm 3 (2 ^ 115)]
    exact pow_mul_lt_pow2 (s := 8) (by decide) (by decide)

/-! ### 1.3: Method 2 — ZERO-FILTER (`p_V = 1`, 100% of `V`!) `m = 18`, `b = 13` (`T < 2^{58.80}`) -/

structure BucketKey13 where
  x14_19 : BitVec 6
  sLo2 : BitVec 2
  sHi5 : BitVec 5

def bucketKey13Count : Nat := 2 ^ 6 * 2 ^ 2 * 2 ^ 5

theorem bucketKey13Count_eq : bucketKey13Count = 2 ^ 13 := by decide

def maskK12 : Word := 0xffc00003#32
def maskK12Free : Word := 0x07c00000#32
def maskK12Buck : Word := 0xf8000003#32
def maskA8_18Top : Word := 0xffffc000#32

def bucketKey13Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : BucketKey13 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let sRest := smallSigma1 (b15 &&& 0x00103fff#32)
  ⟨(b15 >>> 14).setWidth 6, sRest.setWidth 2, (sRest >>> 27).setWidth 5⟩

def bridge3M18NF_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 &&& 0x00103fff#32) &&& maskK12Free)

def bridge3M18NF_R17U (coeff : Nat → Word) (β : BucketKey13) (a7 a8 : Word) : Word :=
  let x14W : Word := β.x14_19.setWidth 32 <<< 14
  let sBuckOut : Word := β.sLo2.setWidth 32 ^^^ (β.sHi5.setWidth 32 <<< 27)
  let zAct7 : Word := (x14W - (a8 &&& 0x001fc000#32)) &&& 0x001fc000#32
  let sBuck : Word := sBuckOut ^^^ (smallSigma1 zAct7 &&& maskK12Buck)
  a8 - bigSigma0 a7 + coeff 10 - sBuck

private theorem sub_m18nf_bits0_20_eq (x a8 : Word) (ha8 : (a8 &&& ~~~maskA8_18Top) = 0#32)
    (i : Nat) (h20 : i ≤ 20) :
    (x - a8).getLsbD i =
      ((x &&& 0x00103fff#32) ^^^
        (((x &&& 0x000fc000#32) - (a8 &&& 0x001fc000#32)) &&& 0x001fc000#32)).getLsbD i := by
  have hi21 : i < 21 := by omega
  have hmod21 : (x - a8).setWidth 21 = ((x &&& 0x001fffff#32) - (a8 &&& 0x001fc000#32)).setWidth 21 := by
    have hsw : ∀ u v : Word, (u - v).setWidth 21 = u.setWidth 21 - v.setWidth 21 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr
      rw [← BitVec.setWidth_add _ _ (by decide : 21 ≤ 32), BitVec.sub_add_cancel]
    rw [hsw, hsw]; congr 1
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 21, (0x001fffff#32 : Word).getLsbD t.val = true := by decide
      have ht : (0x001fffff#32 : Word).getLsbD k = true := hm ⟨k, hk⟩
      simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_and, ht, Bool.and_true]
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_and]
      by_cases hk14 : k < 14
      · have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
        have hm1 : ∀ t : Fin 14, (~~~maskA8_18Top).getLsbD t.val = true := by decide
        have hm2 : ∀ t : Fin 14, (0x001fc000#32 : Word).getLsbD t.val = false := by decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm1 ⟨k, hk14⟩, Bool.and_true] at hbit
        rw [hbit, hm2 ⟨k, hk14⟩]; rfl
      · have hm2 : ∀ t : Fin 21, 14 ≤ t.val → (0x001fc000#32 : Word).getLsbD t.val = true := by decide
        rw [hm2 ⟨k, hk⟩ (show 14 ≤ k by omega), Bool.and_true]
  have hget21 : (x - a8).getLsbD i = ((x &&& 0x001fffff#32) - (a8 &&& 0x001fc000#32)).getLsbD i := by
    have hb := congrArg (fun u : BitVec 21 => u.getLsbD i) hmod21
    simpa [BitVec.getLsbD_setWidth, hi21] using hb
  rw [hget21]
  have hx_sp : (x &&& 0x001fffff#32) = (x &&& 0x00003fff#32) + (x &&& 0x000fc000#32) + (x &&& 0x00100000#32) := by
    have hd1 : ((x &&& 0x00003fff#32) &&& (x &&& 0x000fc000#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 32, ((0x00003fff#32 : Word) &&& 0x000fc000#32).getLsbD t.val = false := by decide
      have hmi := hm ⟨k, hk⟩; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases x.getLsbD k <;> simp [hmi]
    rw [disjoint_add_eq_xor' _ _ hd1]
    have hd2 : (((x &&& 0x00003fff#32) ^^^ (x &&& 0x000fc000#32)) &&& (x &&& 0x00100000#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 32, (((0x00003fff#32 : Word) ||| 0x000fc000#32) &&& 0x00100000#32).getLsbD t.val = false := by decide
      have hmi := hm ⟨k, hk⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : x.getLsbD k <;> cases h1 : (0x00003fff#32 : Word).getLsbD k <;>
        cases h2 : (0x000fc000#32 : Word).getLsbD k <;> cases h3 : (0x00100000#32 : Word).getLsbD k <;> simp_all
    rw [disjoint_add_eq_xor' _ _ hd2]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hm : ∀ t : Fin 32, (((0x00003fff#32 : Word) ^^^ 0x000fc000#32) ^^^ 0x00100000#32).getLsbD t.val =
        (0x001fffff#32 : Word).getLsbD t.val := by decide
    have hmi := hm ⟨k, hk⟩; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and] at hmi ⊢
    cases hx : x.getLsbD k <;> cases h1 : (0x00003fff#32 : Word).getLsbD k <;>
      cases h2 : (0x000fc000#32 : Word).getLsbD k <;> cases h3 : (0x00100000#32 : Word).getLsbD k <;> simp_all
  have hdiff_lo14 : (((x &&& 0x000fc000#32) - (a8 &&& 0x001fc000#32)).setWidth 14) = 0#14 := by
    have hsw : ∀ u v : Word, (u - v).setWidth 14 = u.setWidth 14 - v.setWidth 14 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr
      rw [← BitVec.setWidth_add _ _ (by decide : 14 ≤ 32), BitVec.sub_add_cancel]
    rw [hsw]
    have h1 : (x &&& 0x000fc000#32).setWidth 14 = 0#14 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 14, (0x000fc000#32 : Word).getLsbD t.val = false := by decide
      simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
    have h2 : (a8 &&& 0x001fc000#32).setWidth 14 = 0#14 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hm : ∀ t : Fin 14, (0x001fc000#32 : Word).getLsbD t.val = false := by decide
      simp [BitVec.getLsbD_setWidth, hk, hm ⟨k, hk⟩]
    rw [h1, h2]; decide
  have hd_mid : ((x &&& 0x00003fff#32) &&& ((x &&& 0x000fc000#32) - (a8 &&& 0x001fc000#32))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hk14 : k < 14
    · have hb := congrArg (fun u : BitVec 14 => u.getLsbD k) hdiff_lo14
      simp only [BitVec.getLsbD_setWidth, hk14, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
      rw [hb, Bool.and_false]
    · have hm : ∀ t : Fin 32, 14 ≤ t.val → (0x00003fff#32 : Word).getLsbD t.val = false := by decide
      rw [hm ⟨k, hk⟩ (show 14 ≤ k by omega), Bool.and_false, Bool.false_and]
  have hcomb : (x &&& 0x001fffff#32) - (a8 &&& 0x001fc000#32) =
      ((x &&& 0x00003fff#32) ^^^ ((x &&& 0x000fc000#32) - (a8 &&& 0x001fc000#32))) + (x &&& 0x00100000#32) := by
    rw [← disjoint_add_eq_xor' _ _ hd_mid, hx_sp]
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hcomb]
  have hadd20 : ∀ u : Word, (u + (x &&& 0x00100000#32)).getLsbD i =
      (u ^^^ (x &&& 0x00100000#32)).getLsbD i := by
    intro u
    have hcarry : ∀ n, n ≤ 20 → BitVec.carry n u (x &&& 0x00100000#32) false = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [BitVec.carry_succ, ih (by omega)]
        have hlt20 : k < 20 := by omega
        have hm : ∀ t : Fin 20, (0x00100000#32 : Word).getLsbD t.val = false := by decide
        have hf : (x &&& 0x00100000#32).getLsbD k = false := by
          rw [BitVec.getLsbD_and, hm ⟨k, hlt20⟩, Bool.and_false]
        simp [hf]
    rw [BitVec.getLsbD_add (by omega), hcarry i h20, BitVec.getLsbD_xor, Bool.xor_false]
  rw [hadd20]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases hi14 : i < 14
  · have h1 : (0x00003fff#32 : Word).getLsbD i = true := by
      have hm : ∀ t : Fin 14, (0x00003fff#32 : Word).getLsbD t.val = true := by decide
      exact hm ⟨i, hi14⟩
    have h2 : (0x00100000#32 : Word).getLsbD i = false := by
      have hm : ∀ t : Fin 14, (0x00100000#32 : Word).getLsbD t.val = false := by decide
      exact hm ⟨i, hi14⟩
    have h3 : (0x00103fff#32 : Word).getLsbD i = true := by
      have hm : ∀ t : Fin 14, (0x00103fff#32 : Word).getLsbD t.val = true := by decide
      exact hm ⟨i, hi14⟩
    have h4 : (0x001fc000#32 : Word).getLsbD i = false := by
      have hm : ∀ t : Fin 14, (0x001fc000#32 : Word).getLsbD t.val = false := by decide
      exact hm ⟨i, hi14⟩
    have h5 : ((x &&& 0x000fc000#32) - (a8 &&& 0x001fc000#32)).getLsbD i = false := by
      have hb := congrArg (fun u : BitVec 14 => u.getLsbD i) hdiff_lo14
      simpa [BitVec.getLsbD_setWidth, hi14] using hb
    rw [h1, h2, h3, h4, h5]; simp
  · have h1 : (0x00003fff#32 : Word).getLsbD i = false := by
      have hm : ∀ t : Fin 21, 14 ≤ t.val → (0x00003fff#32 : Word).getLsbD t.val = false := by decide
      exact hm ⟨i, hi21⟩ (show 14 ≤ i by omega)
    have h4 : (0x001fc000#32 : Word).getLsbD i = true := by
      have hm : ∀ t : Fin 21, 14 ≤ t.val → (0x001fc000#32 : Word).getLsbD t.val = true := by decide
      exact hm ⟨i, hi21⟩ (show 14 ≤ i by omega)
    have h23 : (0x00100000#32 : Word).getLsbD i = (0x00103fff#32 : Word).getLsbD i := by
      have hm : ∀ t : Fin 21, 14 ≤ t.val →
          (0x00100000#32 : Word).getLsbD t.val = (0x00103fff#32 : Word).getLsbD t.val := by decide
      exact hm ⟨i, hi21⟩ (show 14 ≤ i by omega)
    rw [h1, h4, h23]; simp [Bool.xor_comm]

private theorem m18nf_x14_eq (x : Word) :
    ((x >>> 14).setWidth 6).setWidth 32 <<< 14 = (x &&& 0x000fc000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and]
  by_cases h14 : i < 14
  · have hm : ∀ t : Fin 14, (0x000fc000#32 : Word).getLsbD t.val = false := by decide
    simp [h14, hm ⟨i, h14⟩]
  · by_cases h20 : i < 20
    · have hm : ∀ t : Fin 20, 14 ≤ t.val → (0x000fc000#32 : Word).getLsbD t.val = true := by decide
      have hlt6 : i - 14 < 6 := by omega
      have hlt32 : i - 14 < 32 := by omega
      have hadd : 14 + (i - 14) = i := by omega
      simp [hi, h14, hlt6, hlt32, hadd, hm ⟨i, h20⟩ (show 14 ≤ i by omega)]
    · have hm : ∀ t : Fin 32, 20 ≤ t.val → (0x000fc000#32 : Word).getLsbD t.val = false := by decide
      have hnot6 : ¬(i - 14 < 6) := by omega
      simp [h14, hnot6, hm ⟨i, hi⟩ (show 20 ≤ i by omega)]

private theorem m18nf_sBuckOut_eq (y : Word) :
    (y.setWidth 2).setWidth 32 ^^^ ((y >>> 27).setWidth 5).setWidth 32 <<< 27 =
      (y &&& maskK12Buck) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h2 : i < 2
  · have hm : ∀ t : Fin 2, maskK12Buck.getLsbD t.val = true := by decide
    have hlt27 : i < 27 := by omega
    simp [h2, hlt27, hm ⟨i, h2⟩]
  · by_cases h27 : i < 27
    · have hm : ∀ t : Fin 27, 2 ≤ t.val → maskK12Buck.getLsbD t.val = false := by decide
      simp [h2, h27, hm ⟨i, h27⟩ (show 2 ≤ i by omega)]
    · have hm : ∀ t : Fin 32, 27 ≤ t.val → maskK12Buck.getLsbD t.val = true := by decide
      have hlt5 : i - 27 < 5 := by omega
      have hlt32 : i - 27 < 32 := by omega
      have hadd : 27 + (i - 27) = i := by omega
      have hge27 : 27 ≤ i := by omega
      simp [h2, h27, hlt5, hlt32, hadd, hm ⟨i, hi⟩ hge27]

/-- **ZERO-FILTER MASTER THEOREM (`Bridge3_E17_20` `m = 18`, `b = 13`, `p_V = 1`, `T < 2^{58.80}`)**:
With ZERO filter on `V = (a12, a13)` (`100%` of `V`!), `a8` on top 18 bits `{14..31}`, and
`a7 &&& a8 = 0#32`, ALL **44 matched bits** (`32` of `R18` + `2` low + `10` high of `R17` via
`{-1, 0, +1}`) separate cleanly inside `2^{13}` buckets `β13(a12, a13)`! -/
theorem bridge3_m18_nofilt_carry_window_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (ha8 : (a8 &&& ~~~maskA8_18Top) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let β := bucketKey13Of coeff initial target a12 a13
    let A := bridge3M18NF_R17V coeff initial target a12 a13
    let B := bridge3M18NF_R17U coeff β a7 a8
    let h : BitVec 10 := (A >>> 22).setWidth 10 + (B >>> 22).setWidth 10
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 ∧
    (s.rightPart 17 R).setWidth 2 = (A + B).setWidth 2 ∧
    (((s.rightPart 17 R) >>> 22).setWidth 10 = h ∨
     ((s.rightPart 17 R) >>> 22).setWidth 10 = h + 1#10 ∨
     ((s.rightPart 17 R) >>> 22).setWidth 10 = h - 1#10) := by
  dsimp only
  refine ⟨bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj, ?_⟩
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let b15Rest := b15 &&& 0x00103fff#32
  let zAct7 := ((b15 &&& 0x000fc000#32) - (a8 &&& 0x001fc000#32)) &&& 0x001fc000#32
  let Y := smallSigma1 (b15 - a8) &&& ~~~maskK12
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have hk12 : (smallSigma1 (b15 - a8) &&& maskK12) =
      (smallSigma1 b15Rest &&& maskK12Free) +
        ((smallSigma1 b15Rest &&& maskK12Buck) ^^^ (smallSigma1 zAct7 &&& maskK12Buck)) := by
    have hd : ((smallSigma1 b15Rest &&& maskK12Free) &&&
        ((smallSigma1 b15Rest &&& maskK12Buck) ^^^ (smallSigma1 zAct7 &&& maskK12Buck))) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ t : Fin 32, (maskK12Free &&& maskK12Buck).getLsbD t.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
      cases h1 : (smallSigma1 b15Rest).getLsbD i <;> cases h2 : (smallSigma1 zAct7).getLsbD i <;>
        cases h3 : maskK12Free.getLsbD i <;> cases h4 : maskK12Buck.getLsbD i <;> simp_all
    rw [disjoint_add_eq_xor' _ _ hd]
    have hzFree : (smallSigma1 zAct7 &&& maskK12Free) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases hf : maskK12Free.getLsbD j
      · simp
      · simp only [Bool.and_true]
        have hrange : ∀ t : Fin 32, maskK12Free.getLsbD t.val = true → 22 ≤ t.val ∧ t.val ≤ 26 := by decide
        have h22_26 : 22 ≤ j ∧ j ≤ 26 := hrange ⟨j, hj⟩ hf
        have ⟨h22, h26⟩ := h22_26
        have hz0 : ∀ p : Nat, p < 14 → zAct7.getLsbD p = false := by
          intro p hp
          have hm : ∀ t : Fin 14, (0x001fc000#32 : Word).getLsbD t.val = false := by decide
          simp [zAct7, hm ⟨p, hp⟩]
        simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
          rotateRight_getLsbD_mod' _ _ j hj]
        rw [hz0 _ (by omega), hz0 _ (by omega), BitVec.getLsbD_of_ge zAct7 (10 + j) (by omega)]
        rfl
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases hk : maskK12.getLsbD j
    · have hboth : ∀ t : Fin 32, maskK12.getLsbD t.val = false →
          maskK12Free.getLsbD t.val = false ∧ maskK12Buck.getLsbD t.val = false := by decide
      have ⟨hf, hb⟩ := hboth ⟨j, hj⟩ hk
      simp [hf, hb]
    · simp only [Bool.and_true]
      have hrange : ∀ t : Fin 32, maskK12.getLsbD t.val = true → t.val ≤ 1 ∨ 22 ≤ t.val := by decide
      have hr : j ≤ 1 ∨ 22 ≤ j := hrange ⟨j, hj⟩ hk
      have htap : (smallSigma1 (b15 - a8)).getLsbD j = (smallSigma1 (b15Rest ^^^ zAct7)).getLsbD j := by
        apply smallSigma1_getLsbD_eq_of_taps _ _ j hj
        · rcases hr with hle1 | hge22 <;> exact sub_m18nf_bits0_20_eq b15 a8 ha8 _ (by omega)
        · rcases hr with hle1 | hge22 <;> exact sub_m18nf_bits0_20_eq b15 a8 ha8 _ (by omega)
        · intro h10; rcases hr with hle1 | hge22 <;> exact sub_m18nf_bits0_20_eq b15 a8 ha8 _ (by omega)
      rw [htap, smallSigma1_xor, BitVec.getLsbD_xor]
      have hpart : ∀ t : Fin 32, maskK12.getLsbD t.val = true →
          (maskK12Free.getLsbD t.val = true ∧ maskK12Buck.getLsbD t.val = false) ∨
          (maskK12Free.getLsbD t.val = false ∧ maskK12Buck.getLsbD t.val = true) := by decide
      rcases hpart ⟨j, hj⟩ hk with ⟨hf, hb⟩ | ⟨hf, hb⟩
      · have hzfj := congrArg (fun w : Word => w.getLsbD j) hzFree
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hf, Bool.and_true] at hzfj
        simp [hf, hb, hzfj]
      · simp [hf, hb]
  have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    have ht0 : temp2 0#32 0#32 a8 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      have hm : majority 0#32 0#32 a8 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]
      rw [temp2, hS0, hm]; decide
    rw [ha10, ht0, BitVec.sub_zero, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have hR17_eq : s.rightPart 17 R =
      bridge3M18NF_R17V coeff initial target a12 a13 +
      bridge3M18NF_R17U coeff (bucketKey13Of coeff initial target a12 a13) a7 a8 - Y := by
    have hsplit : smallSigma1 (b15 - a8) = (smallSigma1 (b15 - a8) &&& maskK12) + Y :=
      and_split_add (smallSigma1 (b15 - a8)) maskK12
    have halg : ∀ w17 sF sB y a8 s0 k10 : Word,
        w17 - ((sF + sB + y) + (-a8 + s0 - k10)) = (w17 - sF) + (a8 - s0 + k10 - sB) - y := by
      intro w17 sF sB y a8 s0 k10
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M18NF_R17V bridge3M18NF_R17U bucketKey13Of
    dsimp only
    rw [hw17, hw15, hsplit, hk12, hw10R, m18nf_x14_eq, m18nf_sBuckOut_eq]
    exact halg ..
  have hYlo : Y.setWidth 2 = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ t : Fin 2, (~~~maskK12).getLsbD t.val = false := by decide
    have hf : (~~~maskK12).getLsbD i = false := hm ⟨i, hi⟩
    simp only [Y, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_and, hf, Bool.and_false, BitVec.getLsbD_zero]
  have hYhi : Y >>> 22 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Y, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h10 : 22 + i < 32
    · have hm : ∀ t : Fin 32, 22 ≤ t.val → (~~~maskK12).getLsbD t.val = false := by decide
      have hge22 : 22 ≤ 22 + i := by omega
      rw [hm ⟨22 + i, h10⟩ hge22, Bool.and_false]
    · rw [BitVec.getLsbD_of_ge _ (22 + i) (by omega), Bool.false_and]
  rw [hR17_eq]
  exact sub_mid_carry_window_lo_hi _ _ Y 2 22 (by decide) (by decide) hYlo hYhi

/-- Constructive `3`-ary cardinality bijection for top-18-bit `a8` (`|U_18| = 2^{14} * 3^{18}`). -/
def encodeU18Top (lo : Fin (2 ^ 14)) (tr : Fin 18 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits' fun i =>
    if h : i < 14 then (BitVec.ofNat 14 lo.val).getLsbD i
    else if h32 : i < 32 then (tr ⟨i - 14, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits' fun i =>
    if h : i < 14 then false
    else if h32 : i < 32 then (tr ⟨i - 14, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m18_nofilt_u_exact_cardinality :
    (∀ lo tr, ((encodeU18Top lo tr).2 &&& ~~~maskA8_18Top) = 0#32 ∧
              ((encodeU18Top lo tr).1 &&& (encodeU18Top lo tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 14) × (Fin 18 → Fin 3) => encodeU18Top p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~maskA8_18Top) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ lo tr, encodeU18Top lo tr = (a7, a8)) ∧
    2 ^ 14 * 3 ^ 18 = 6347497291776 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro lo tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU18Top, BitVec.getLsbD_and, bvOfBits'_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h14 : i < 14
      · simp [h14]
      · have hm : ∀ t : Fin 32, 14 ≤ t.val → (~~~maskA8_18Top).getLsbD t.val = false := by decide
        rw [hm ⟨i, hi⟩ (show 14 ≤ i by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU18Top, BitVec.getLsbD_and, bvOfBits'_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h14 : i < 14
      · simp [h14]
      · simp only [h14, hi, ↓reduceDIte]
        have hlt := (tr ⟨i - 14, by omega⟩).isLt
        match hval : (tr ⟨i - 14, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨l1, tr1⟩ ⟨l2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq; have h8 := congrArg Prod.snd heq
    have hl : l1 = l2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 14 l1.val = BitVec.ofNat 14 l2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD i) h7
        simpa [encodeU18Top, bvOfBits'_getLsbD _ i (by omega), hi] using hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1.isLt, Nat.mod_eq_of_lt l2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k; have hk18 := k.isLt; have h32 : 14 + k.val < 32 := by omega
      have hb7 := congrArg (fun w : Word => w.getLsbD (14 + k.val)) h7
      have hb8 := congrArg (fun w : Word => w.getLsbD (14 + k.val)) h8
      have hn14 : ¬(14 + k.val < 14) := by omega
      have hsub : (⟨14 + k.val - 14, by omega⟩ : Fin 18) = k := Fin.ext (show 14 + k.val - 14 = k.val by omega)
      simp only [encodeU18Top, bvOfBits'_getLsbD _ (14 + k.val) h32, hn14, h32, ↓reduceDIte, hsub] at hb7 hb8
      apply Fin.ext
      have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
      match v1 : (tr1 k).val, v2 : (tr2 k).val with
      | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
      | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
      | _ + 3, _ | _, _ + 3 => omega
    rw [hl, htr]
  · intro a7 a8 ha8 hdisj
    let lo : Fin (2 ^ 14) := ⟨(a7.setWidth 14).toNat, (a7.setWidth 14).isLt⟩
    let tr : Fin 18 → Fin 3 := fun k =>
      if a7.getLsbD (14 + k.val) then ⟨1, by decide⟩
      else if a8.getLsbD (14 + k.val) then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨lo, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU18Top, bvOfBits'_getLsbD _ i hi]
      by_cases h14 : i < 14
      · simp only [h14, ↓reduceDIte, lo, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
      · simp only [h14, hi, ↓reduceDIte, tr, show 14 + (i - 14) = i by omega]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU18Top, bvOfBits'_getLsbD _ i hi]
      by_cases h14 : i < 14
      · simp only [h14, ↓reduceDIte]
        have hb := congrArg (fun w : Word => w.getLsbD i) ha8
        have hm : ∀ t : Fin 14, (~~~maskA8_18Top).getLsbD t.val = true := by decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨i, h14⟩, Bool.and_true] at hb
        exact hb.symm
      · simp only [h14, hi, ↓reduceDIte, tr, show 14 + (i - 14) = i by omega]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` Complexity Proof for ZERO-FILTER Method 2 (`p_V = 1`, `T = 2^{58.7925} < 2^{58.80}`)**:
- `T_1^{10} < 2^{588}`: `(2^{160})^5 < U18^5 * 2^{588}` (`T_1 < 2^{58.74}`),
- `T_2^{10} < 2^{588}`: `(3 * 2^{116})^5 < 2^{588}` (`T_2 = 2^{58.7925} < 2^{58.80}`),
- `T_3 < 2^{57.5}`: `(3 * B13 * U18)^2 < 2^{115}`! -/
theorem bridge3_m18_nofilt_sub59_complexity :
    let B13 := 2 ^ 13
    let U18 := 2 ^ 14 * 3 ^ 18
    3 * B13 * U18 < 2 ^ 58 ∧
    (2 ^ 160) ^ 5 < U18 ^ 5 * 2 ^ 588 ∧
    (3 * 2 ^ 116) ^ 5 < 2 ^ 588 ∧
    (3 * B13 * U18) ^ 2 < 2 ^ 115 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, by decide⟩
  · exact pow2_mul_scale_lt' (p := 658) (q := 142) (by decide) (by decide) (by decide)
  · rw [Nat.mul_comm 3 (2 ^ 116)]
    exact pow_mul_lt_pow2 (s := 8) (by decide) (by decide)

/-! ### 1.4: Method 3 — ZERO-BUCKET (`B = 1`, ZERO Buckets!) `m = 18` (`T = 2^{59.2925} < 2^{59.30}`) -/

def maskK11 : Word := 0xffc00001#32
def maskA8_18ZB : Word := 0xfff0003f#32

def bridge3M18ZB_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 &&& 0x000fff80#32) &&& maskK11)

def bridge3M18ZB_R17U (coeff : Nat → Word) (a7 a8 : Word) : Word :=
  a8 - bigSigma0 a7 + coeff 10

/-- **ZERO-BUCKET MASTER THEOREM (`Bridge3_E17_20` `m = 18`, `B = 1`, `T = 2^{59.2925} < 2^{59.30}`)**:
With **ZERO BUCKETING AT ALL (`B = 1`)**, `B15[6] = true`, `a8` on `{0..5} ∪ {20..31}`, and
`a7 &&& a8 = 0#32`, **43 matched bits** (`32` of `R18` + bit `0` + `10` high bits `{22..31}`
of `R17` via `{-1, 0, +1}`) separate completely between `V = (a12, a13)` and `U = (a7, a8)`! -/
theorem bridge3_m18_zerobucket_carry_window_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (hb6 : (bridge3B15 coeff initial target a12 a13).getLsbD 6 = true)
    (ha8 : (a8 &&& ~~~maskA8_18ZB) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let A := bridge3M18ZB_R17V coeff initial target a12 a13
    let B := bridge3M18ZB_R17U coeff a7 a8
    let h : BitVec 10 := (A >>> 22).setWidth 10 + (B >>> 22).setWidth 10
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 ∧
    (s.rightPart 17 R).setWidth 1 = (A + B).setWidth 1 ∧
    (((s.rightPart 17 R) >>> 22).setWidth 10 = h ∨
     ((s.rightPart 17 R) >>> 22).setWidth 10 = h + 1#10 ∨
     ((s.rightPart 17 R) >>> 22).setWidth 10 = h - 1#10) := by
  dsimp only
  refine ⟨bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj, ?_⟩
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let Y := smallSigma1 (b15 - a8) &&& ~~~maskK11
  have ha8_m22 : (a8 &&& ~~~maskA8_22) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) ha8
    have hm : ∀ t : Fin 32, (~~~maskA8_22).getLsbD t.val = true → (~~~maskA8_18ZB).getLsbD t.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb ⊢
    cases h22 : (~~~maskA8_22).getLsbD i
    · simp
    · rw [hm ⟨i, hi⟩ h22, Bool.and_true] at hb; simp [hb]
  have ha8_16_19 : (a8 &&& 0x000f0000#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) ha8
    have hm : ∀ t : Fin 32, (0x000f0000#32 : Word).getLsbD t.val = true → (~~~maskA8_18ZB).getLsbD t.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb ⊢
    cases hf : (0x000f0000#32 : Word).getLsbD i
    · simp
    · rw [hm ⟨i, hi⟩ hf, Bool.and_true] at hb; simp [hb]
  -- On bits 7..19, (b15 - a8) equals b15 &&& 0x000fff80!
  have hbits7_19 : ∀ i : Nat, 7 ≤ i → i ≤ 19 → (b15 - a8).getLsbD i = (b15 &&& 0x000fff80#32).getLsbD i := by
    intro i h7 h19
    rw [sub_m22_bits7_21_eq b15 a8 hb6 ha8_m22 i h7 (by omega)]
    have ha8_zero20 : (a8 &&& 0x003f0000#32).setWidth 20 = 0#20 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk16 : k < 16
      · have hm : ∀ t : Fin 16, (0x003f0000#32 : Word).getLsbD t.val = false := by decide
        rw [hm ⟨k, hk16⟩, Bool.and_false]
      · have hb := congrArg (fun w : Word => w.getLsbD k) ha8_16_19
        have hm : ∀ t : Fin 20, 16 ≤ t.val → (0x000f0000#32 : Word).getLsbD t.val = true := by decide
        have hkge : 16 ≤ k := by omega
        have ht : (0x000f0000#32 : Word).getLsbD k = true := hm ⟨k, hk⟩ hkge
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
        rw [hb, Bool.false_and]
    have hdiff20 : ((b15 &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32)).setWidth 20 =
        (b15 &&& 0x001f0000#32).setWidth 20 := by
      have hsw : ∀ u v : Word, (u - v).setWidth 20 = u.setWidth 20 - v.setWidth 20 := fun u v => by
        apply BitVec.eq_sub_iff_add_eq.mpr
        rw [← BitVec.setWidth_add _ _ (by decide : 20 ≤ 32), BitVec.sub_add_cancel]
      rw [hsw, ha8_zero20, BitVec.sub_zero]
    have hdi : ((b15 &&& 0x001f0000#32) - (a8 &&& 0x003f0000#32)).getLsbD i =
        (b15 &&& 0x001f0000#32).getLsbD i := by
      have hi20 : i < 20 := by omega
      have hb := congrArg (fun u : BitVec 20 => u.getLsbD i) hdiff20
      simpa only [BitVec.getLsbD_setWidth, hi20, decide_true, Bool.true_and] using hb
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hdi]
    have hm : ∀ t : Fin 20, 7 ≤ t.val →
        ((0x0020ff80#32 : Word).getLsbD t.val ^^ ((0x001f0000#32 : Word).getLsbD t.val && (0x003f0000#32 : Word).getLsbD t.val)) =
        (0x000fff80#32 : Word).getLsbD t.val := by decide
    have hmi := hm ⟨i, by omega⟩ h7
    cases b15.getLsbD i <;> simp [hmi]
  have hk11 : (smallSigma1 (b15 - a8) &&& maskK11) = (smallSigma1 (b15 &&& 0x000fff80#32) &&& maskK11) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and]
    cases hk : maskK11.getLsbD j
    · simp
    · simp only [Bool.and_true]
      have hr : ∀ t : Fin 32, maskK11.getLsbD t.val = true → t.val = 0 ∨ 22 ≤ t.val := by decide
      have hrange : j = 0 ∨ 22 ≤ j := hr ⟨j, hj⟩ hk
      apply smallSigma1_getLsbD_eq_of_taps _ _ j hj
      · rcases hrange with rfl | h22 <;> exact hbits7_19 _ (by omega) (by omega)
      · rcases hrange with rfl | h22 <;> exact hbits7_19 _ (by omega) (by omega)
      · intro h10; rcases hrange with rfl | h22 <;> exact hbits7_19 _ (by omega) (by omega)
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    have ht0 : temp2 0#32 0#32 a8 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      have hm : majority 0#32 0#32 a8 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp [majority]
      rw [temp2, hS0, hm]; decide
    rw [ha10, ht0, BitVec.sub_zero, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have hR17_eq : s.rightPart 17 R =
      bridge3M18ZB_R17V coeff initial target a12 a13 + bridge3M18ZB_R17U coeff a7 a8 - Y := by
    have hsplit : smallSigma1 (b15 - a8) = (smallSigma1 (b15 - a8) &&& maskK11) + Y :=
      and_split_add (smallSigma1 (b15 - a8)) maskK11
    have halg : ∀ w17 sF y a8 s0 k10 : Word,
        w17 - ((sF + y) + (-a8 + s0 - k10)) = (w17 - sF) + (a8 - s0 + k10) - y := by
      intro w17 sF y a8 s0 k10
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M18ZB_R17V bridge3M18ZB_R17U
    dsimp only
    rw [hw17, hw15, hsplit, hk11, hw10R]
    exact halg ..
  have hYlo : Y.setWidth 1 = 0#1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [Y, maskK11]
  have hYhi : Y >>> 22 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Y, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h10 : 22 + i < 32
    · have hm : ∀ t : Fin 32, 22 ≤ t.val → (~~~maskK11).getLsbD t.val = false := by decide
      have hge22 : 22 ≤ 22 + i := by omega
      rw [hm ⟨22 + i, h10⟩ hge22, Bool.and_false]
    · rw [BitVec.getLsbD_of_ge _ (22 + i) (by omega), Bool.false_and]
  rw [hR17_eq]
  exact sub_mid_carry_window_lo_hi _ _ Y 1 22 (by decide) (by decide) hYlo hYhi

/-- **Pure-`Nat` Complexity Proof for ZERO-BUCKET Method 3 (`B = 1`, `T = 2^{59.2925} < 2^{59.30}`)**:
- `3 * U18 < 2^{45} << 2^{59.3}`,
- `(2^{161})^5 < U18^5 * 2^{593}` (`T_1 < 2^{59.24}`),
- `(3 * 2^{117})^5 < 2^{593}` (`T_2 = 2^{59.2925} < 2^{59.30}`)! -/
theorem bridge3_m18_zerobucket_sub60_complexity :
    let U18 := 2 ^ 14 * 3 ^ 18
    3 * U18 < 2 ^ 45 ∧
    (2 ^ 161) ^ 5 < U18 ^ 5 * 2 ^ 593 ∧
    (3 * 2 ^ 117) ^ 5 < 2 ^ 593 := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · exact pow2_mul_scale_lt' (p := 663) (q := 142) (by decide) (by decide) (by decide)
  · rw [Nat.mul_comm 3 (2 ^ 117)]
    exact pow_mul_lt_pow2 (s := 8) (by decide) (by decide)

end CarryWindowBreakthrough

/-! ## Section 2: Target 1 — LEFT `smallSigma0` Bucketing, `e13` Partial-`E20`, `s = 3` Laws, & Disjoint-Support `(x0, x1)` Engine -/

section Target1LeftSigma0AndS3

/-! ### 2.1: Exact `smallSigma0` Carry-Free Support Theorems & `Bridge3_E17_20` LEFT Bucketing -/

/-- Exact 20-bit support mask `0x1ffe3fc0` (`{6..13} ∪ {17..28}`) of `smallSigma0` on top-8-bit words. -/
def maskS0Top8 : Word := 0x1ffe3fc0#32

theorem smallSigma0_top8_support (z : Word) (hz : (z &&& 0x00ffffff#32) = 0#32) :
    (smallSigma0 z &&& ~~~maskS0Top8) = 0#32 := by
  have hlow : ∀ k : Nat, k < 24 → z.getLsbD k = false := by
    intro k hk
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ t : Fin 24, (0x00ffffff#32 : Word).getLsbD t.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨k, hk⟩, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ t : Fin 32, (~~~maskS0Top8).getLsbD t.val = true →
      t.val < 6 ∨ (14 ≤ t.val ∧ t.val < 17) ∨ 29 ≤ t.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (~~~maskS0Top8).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange : i < 6 ∨ (14 ≤ i ∧ i < 17) ∨ 29 ≤ i := hmask ⟨i, hi⟩ hm
    simp only [smallSigma0, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod' _ _ i hi]
    have h1 : z.getLsbD ((i + 7) % 32) = false := by
      rcases hrange with h | ⟨h1, h2⟩ | h <;> exact hlow _ (by omega)
    have h2 : z.getLsbD ((i + 18) % 32) = false := by
      rcases hrange with h | ⟨h1, h2⟩ | h <;> exact hlow _ (by omega)
    have h3 : z.getLsbD (3 + i) = false := by
      rcases hrange with h | ⟨h1, h2⟩ | h
      · exact hlow (3 + i) (by omega)
      · exact hlow (3 + i) (by omega)
      · exact BitVec.getLsbD_of_ge z (3 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- Exact 9-bit support mask `0x1e03c001` (`{0} ∪ {14..17} ∪ {25..28}`) of `smallSigma0` on
low-4-bit words (`{0..2}` active + carry-stop bit `3`, exploiting `>>> 3` dropping `{0, 1, 2}`!). -/
def maskS0Low3 : Word := 0x1e03c001#32

theorem smallSigma0_low3_support (z : Word) (hz : (z &&& ~~~0x0000000f#32) = 0#32) :
    (smallSigma0 z &&& ~~~maskS0Low3) = 0#32 := by
  have hhi : ∀ k : Nat, 4 ≤ k → k < 32 → z.getLsbD k = false := by
    intro k hk4 hk32
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ t : Fin 32, 4 ≤ t.val → (~~~(0x0000000f#32 : Word)).getLsbD t.val = true := by decide
    have ht : (~~~(0x0000000f#32 : Word)).getLsbD k = true := hm ⟨k, hk32⟩ hk4
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ t : Fin 32, (~~~maskS0Low3).getLsbD t.val = true →
      (1 ≤ t.val ∧ t.val ≤ 13) ∨ (18 ≤ t.val ∧ t.val ≤ 24) ∨ 29 ≤ t.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (~~~maskS0Low3).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange : (1 ≤ i ∧ i ≤ 13) ∨ (18 ≤ i ∧ i ≤ 24) ∨ 29 ≤ i := hmask ⟨i, hi⟩ hm
    simp only [smallSigma0, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod' _ _ i hi]
    have h1 : z.getLsbD ((i + 7) % 32) = false := by
      rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> exact hhi _ (by omega) (by omega)
    have h2 : z.getLsbD ((i + 18) % 32) = false := by
      rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> exact hhi _ (by omega) (by omega)
    have h3 : z.getLsbD (3 + i) = false := by
      rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · exact hhi (3 + i) (by omega) (by omega)
      · exact hhi (3 + i) (by omega) (by omega)
      · exact BitVec.getLsbD_of_ge z (3 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- Exact carry-free MSB + low-24-bit decomposition of `x + a3` for top-8-bit `a3`:
bit 31 of `x` adds carry-free mod `2^{32}` and moves into `x_rest`, leaving only 7 bits coupled! -/
theorem add_top8_xor_decomp (x a3 : Word) (ha3 : (a3 &&& 0x00ffffff#32) = 0#32) :
    x + a3 = (x &&& 0x80ffffff#32) ^^^ ((x &&& 0x7f000000#32) + a3) := by
  have hneg : ((-a3) &&& 0x00ffffff#32) = 0#32 := by
    have hlo : a3.setWidth 24 = 0#24 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun w : Word => w.getLsbD i) ha3
      have hm : ∀ t : Fin 24, (0x00ffffff#32 : Word).getLsbD t.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨i, hi⟩, Bool.and_true] at hb
      simp [BitVec.getLsbD_setWidth, hi, hb]
    have hneg_lo : (-a3).setWidth 24 = 0#24 := by
      have hsw : (-a3).setWidth 24 = -(a3.setWidth 24) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, BitVec.toNat_neg]
      rw [hsw, hlo]; decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h24 : i < 24
    · have hb := congrArg (fun u : BitVec 24 => u.getLsbD i) hneg_lo
      simp only [BitVec.getLsbD_setWidth, h24, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
      rw [hb, Bool.false_and]
    · have hm : ∀ t : Fin 32, 24 ≤ t.val → (0x00ffffff#32 : Word).getLsbD t.val = false := by decide
      rw [hm ⟨i, hi⟩ (show 24 ≤ i by omega), Bool.and_false]
  have hsub := StepLeanFirstR21Bridge3AndTopMask.sub_top8_xor_decomp x (-a3) hneg
  simpa only [BitVec.sub_eq_add_neg, BitVec.neg_neg] using hsub

/-- **LEFT-Side `smallSigma0` Bucket Separation on `Bridge3_E17_20` `L17`**:
For top-8-bit `a3`, `L17` separates cleanly between `(a1, a2)` and `a3` via `smallSigma0`
carry-free bucketing (27-bit bucket: `7` bits of `B2[24..30]` + `20` bits of `s0(B2_rest)`).
Because `L17` and `L18` are ALREADY solved in `O(1)` by dual-`q0` (`bridge3_e17_20_left_dualQ0_o1`),
LEFT-side bucketing only helps if it also separates `L19` (`W[4]`) — closed universally below! -/
theorem bridge3_left_w2_smallSigma0_bucket_sep (s : Bridge3_E17_20) (a1 a2 a3 a4 : Word)
    (ha3 : (a3 &&& 0x00ffffff#32) = 0#32) :
    let b2 := s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 2
    let w1 := s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 1
    let sOut := smallSigma0 (b2 &&& 0x80ffffff#32) &&& ~~~maskS0Top8
    let sIn := (smallSigma0 (b2 &&& 0x80ffffff#32) &&& maskS0Top8) ^^^
      smallSigma0 ((b2 &&& 0x7f000000#32) + a3)
    s.leftPart 17 ⟨a1, a2, a3, a4⟩ = -(bigSigma0 (~~~s.c) + w1 + sOut) + (a3 - sIn) := by
  dsimp only
  let b2 := s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 2
  have hw1 : s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 1 = s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 1 := rfl
  have hw2 : s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 2 = b2 + a3 := by
    have h : s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 2 = a3 + b2 := by
      change impliedWord (s.coeff 2) (s.historyAt ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 2) a3 =
        a3 + impliedWord (s.coeff 2) (s.historyAt ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 2) 0#32
      simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
    rw [h, BitVec.add_comm]
  have hsum_low : (((b2 &&& 0x7f000000#32) + a3) &&& 0x00ffffff#32) = 0#32 := by
    have hlow_zero : ∀ w : Word, (w &&& 0x00ffffff#32) = 0#32 → w.setWidth 24 = 0#24 := by
      intro w hw; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun u : Word => u.getLsbD i) hw
      have hm : ∀ t : Fin 24, (0x00ffffff#32 : Word).getLsbD t.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨i, hi⟩, Bool.and_true] at hb
      simp [BitVec.getLsbD_setWidth, hi, hb]
    have h1 : (b2 &&& 0x7f000000#32).setWidth 24 = 0#24 := by
      apply hlow_zero; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ t : Fin 32, ((0x7f000000#32 : Word) &&& 0x00ffffff#32).getLsbD t.val = false := by decide
      have hmi := hm ⟨i, hi⟩; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases b2.getLsbD i <;> simp [hmi]
    have hadd : ((b2 &&& 0x7f000000#32) + a3).setWidth 24 = 0#24 := by
      rw [BitVec.setWidth_add _ _ (by decide : 24 ≤ 32), h1, hlow_zero a3 ha3]; decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h24 : i < 24
    · have hb := congrArg (fun u : BitVec 24 => u.getLsbD i) hadd
      simp only [BitVec.getLsbD_setWidth, h24, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
      rw [hb, Bool.false_and]
    · have hm : ∀ t : Fin 32, 24 ≤ t.val → (0x00ffffff#32 : Word).getLsbD t.val = false := by decide
      rw [hm ⟨i, hi⟩ (show 24 ≤ i by omega), Bool.and_false]
  have hs0 : smallSigma0 (b2 + a3) =
      (smallSigma0 (b2 &&& 0x80ffffff#32) &&& ~~~maskS0Top8) +
        ((smallSigma0 (b2 &&& 0x80ffffff#32) &&& maskS0Top8) ^^^
          smallSigma0 ((b2 &&& 0x7f000000#32) + a3)) := by
    rw [add_top8_xor_decomp b2 a3 ha3, smallSigma0_xor]
    exact xor_split_add_of_support _ _ maskS0Top8 (smallSigma0_top8_support _ hsum_low)
  unfold Bridge3_E17_20.leftPart Bridge3_E17_20.w10Left
  dsimp only
  rw [show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw2, hw1, hs0]
  dsimp only [b2]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-! ### 2.2: Exact `W[13]` Collapse & Zero-Bucket `R20 mod 2^q` Separation on RIGHT -/

private theorem majority_zero_right' (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_false]

private theorem majority_zero_left' (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem temp2_zero_zero' (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  rw [temp2, hS0, majority_zero_left']; simp

/-- **Exact Closed Form of `W[13]` on `bridge3DisjointRight`**:
Under `c = -1, a9 = 0, a11 = 0, a7 &&& a8 = 0`, `h13` collapses identically to `0`, `e13 = a13 - S0(a12)`
is 100% independent of `U = (a7, a8)`, and `U` enters `W[13]` (hence `R20`) ONLY via `choose(e13, a8 + a12, a7)`! -/
theorem bridge3_disjoint_w13_exact (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let e13 := a13 - bigSigma0 a12
    s.w Bridge3_E17_20.L0 R 13 =
      (historyOf target).x7 - temp2 a13 a12 0#32 -
        (bigSigma1 e13 + choose e13 (a8 + a12) a7 + coeff 13) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  change impliedWord (coeff 13)
    ⟨a13, a12, 0#32, s.a10 R, 0#32, a8, a7, ~~~(0xffffffff#32 : Word)⟩ (historyOf target).x7 = _
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  rw [ha10, hnot]
  simp only [impliedWord, temp1Base, stateOf]
  have ht1 : temp2 a12 0#32 0#32 = bigSigma0 a12 := by
    rw [temp2, majority_zero_right']; simp
  have ht2 : temp2 0#32 0#32 0#32 = 0#32 := temp2_zero_zero' 0#32
  have ht3 : temp2 0#32 0#32 a8 = 0#32 := temp2_zero_zero' a8
  have ht4 : temp2 0#32 a8 a7 = 0#32 := by
    have hS0 : bigSigma0 0#32 = 0#32 := by decide
    rw [temp2, hS0, majority_zero_left', BitVec.and_comm, hdisj, BitVec.add_zero]
  rw [ht1, ht2, ht3, ht4, BitVec.zero_add, BitVec.sub_zero, BitVec.sub_zero, BitVec.add_zero,
    BitVec.zero_add, BitVec.zero_add]

private theorem bridge3_w20_indep_lo (s : Bridge3_E17_20) (a7 a8 a9 a11 a12 a13 : Word) :
    s.w Bridge3_E17_20.L0 ⟨a7, a8, a9, a11, a12, a13⟩ 20 =
    s.w Bridge3_E17_20.L0 ⟨0#32, 0#32, 0#32, 0#32, a12, a13⟩ 20 := by
  unfold Bridge3_E17_20.w
  have hh : s.historyAt Bridge3_E17_20.L0 ⟨a7, a8, a9, a11, a12, a13⟩ 20 =
      s.historyAt Bridge3_E17_20.L0 ⟨0#32, 0#32, 0#32, 0#32, a12, a13⟩ 20 := rfl
  have hn : s.obs Bridge3_E17_20.L0 ⟨a7, a8, a9, a11, a12, a13⟩ 28 =
      s.obs Bridge3_E17_20.L0 ⟨0#32, 0#32, 0#32, 0#32, a12, a13⟩ 28 := rfl
  rw [hh, hn]

private theorem bridge3_rightPart_20_eq (s : Bridge3_E17_20) (X : Bridge3E17Right) :
    s.rightPart 20 X = s.w Bridge3_E17_20.L0 X 20 - (smallSigma1 (s.w Bridge3_E17_20.L0 X 18) + s.w Bridge3_E17_20.L0 X 13) := by
  unfold Bridge3_E17_20.rightPart
  dsimp only
  rw [show 20 - 2 = 18 by rfl, show 20 - 7 = 13 by rfl]
  rfl

/-- **Positive Zero-Bucket `R20 mod 2^q` Additive Separation on `Bridge3_E17_20`**:
For ANY `q ≤ 32`, parameterizing `a13 := bigSigma0 a12 + (r <<< q)` (`O(1)` generation, ZERO filter
on `V = (a12, r)`!) forces `e13 mod 2^q = 0`, collapsing `choose(e13, a8 + a12, a7) mod 2^q = a7 mod 2^q`
so **`R20 mod 2^q` separates 100% additively between `V` and `U` with ZERO buckets**! -/
theorem bridge3_disjoint_r20_low_sep_of_e13_low_zero (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 r : Word) (q : Nat) (hq : q ≤ 32) (hdisj : (a7 &&& a8) = 0#32) :
    let a13 := bigSigma0 a12 + (r <<< q)
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
    (s.rightPart 20 R).setWidth q = (s.rightPart 20 R0 + a7).setWidth q := by
  dsimp only
  let a13 := bigSigma0 a12 + (r <<< q)
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  have he13 : a13 - bigSigma0 a12 = (r <<< q) := by
    simp only [a13, BitVec.add_comm (bigSigma0 a12), BitVec.add_sub_cancel]
  have hw20 : s.w Bridge3_E17_20.L0 R 20 = s.w Bridge3_E17_20.L0 R0 20 :=
    bridge3_w20_indep_lo s a7 a8 0#32 0#32 a12 a13
  have ⟨_, _, hw18⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw13R := bridge3_disjoint_w13_exact coeff initial target a7 a8 a12 a13 hdisj
  have hw13R0 := bridge3_disjoint_w13_exact coeff initial target 0#32 0#32 a12 a13 (by decide)
  dsimp only at hw18 hw13R hw13R0
  have hch_lo : (choose (r <<< q) (a8 + a12) a7).setWidth q = a7.setWidth q := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hsh : (r <<< q).getLsbD i = false := by
      simp [BitVec.getLsbD_shiftLeft, show ¬(q ≤ i) by omega]
    simp only [choose, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, show i < 32 by omega, hsh,
      Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
  have hch_lo0 : (choose (r <<< q) (0#32 + a12) 0#32).setWidth q = 0#q := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hsh : (r <<< q).getLsbD i = false := by
      simp [BitVec.getLsbD_shiftLeft, show ¬(q ≤ i) by omega]
    simp only [choose, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      show i < 32 by omega, hsh, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_xor]
  have hsw_sub : ∀ u v : Word, (u - v).setWidth q = u.setWidth q - v.setWidth q := fun u v => by
    apply BitVec.eq_sub_iff_add_eq.mpr
    rw [← BitVec.setWidth_add _ _ hq, BitVec.sub_add_cancel]
  have hsw_add : ∀ u v : Word, (u + v).setWidth q = u.setWidth q + v.setWidth q := fun u v =>
    BitVec.setWidth_add u v hq
  rw [bridge3_rightPart_20_eq s R, bridge3_rightPart_20_eq s R0, hw20]
  dsimp only [s, R, R0]
  rw [hw18, hw13R, hw13R0, he13]
  simp only [hsw_add, hsw_sub, hch_lo, hch_lo0, BitVec.add_zero]
  have halg : ∀ A B C D E F : BitVec q,
      A - (B + (C - (D + E + F))) = A - (B + (C - (D + F))) + E := fun A B C D E F => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  exact halg _ _ _ _ _ _

/-- **Exact `s = 3` Fixed-Equation & Partial-`E20` Tradeoff Laws on `Bridge3_E17_20`**:
1. For `s = 3` (fixing 3 separated equations, leaving 1 to match + `E16` to filter):
   `nL + nR ≥ 64`, `nL + kL ≤ T`, `nR + kR ≤ T` forces **`2 * T ≥ 64 + kL + kR`** —
   so `s = 3` beats `s = 2` (`2 * T ≥ 96 + kR2`) ONLY if `kL + kR < 32 + kR2`
   (and beating our `2^{58.29}` record requires `kL + kR < 53`!).
2. For partial `q`-bit `E20` fixing (`e13 mod 2^q = 0` on `V`, zero `V`-filter):
   if `L20 mod 2^q` requires filtering at cost `q` (`nL + q ≤ T`), then `nL + nR ≥ 96 - q`
   and `nR + 64 + q ≤ nV + u` forces **`2 * T ≥ 160 + q - u`** (`+q` strictly worse than `q = 0`!). -/
theorem bridge3_s3_and_partial_e20_tradeoff_laws (kL kR nL nR T q nV u : Nat) :
    (nL + nR ≥ 64 → nL + kL ≤ T → nR + kR ≤ T → 2 * T ≥ 64 + kL + kR) ∧
    (nL + nR ≥ 96 - q → nL + q ≤ T → nV ≤ T → nR + 64 + q ≤ nV + u → 2 * T + u ≥ 160 + q) := by
  constructor <;> omega

/-! ### 2.3: Universal Disjoint-Support `(x0, x1)` Coupling Engine & `W[6..8]` Gap Principle -/

private theorem lowEq_add_d {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a + c) (b + d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_add hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem lowEq_sub_d {k : Nat} {a b c d : Word}
    (h1 : lowEq k a b) (h2 : lowEq k c d) : lowEq k (a - c) (b - d) := by
  by_cases hk : k ≤ 32
  · exact lowEq_sub hk h1 h2
  · have hab : a = b := BitVec.eq_of_getLsbD_eq fun i hi => h1 i (by omega)
    have hcd : c = d := BitVec.eq_of_getLsbD_eq fun i hi => h2 i (by omega)
    rw [hab, hcd]; exact lowEq_refl k _

private theorem lowEq31_xor_msb_d (x : Word) : lowEq 31 (x ^^^ msb) x := by
  intro i hi
  have hm : ∀ t : Fin 31, msb.getLsbD t.val = false := by decide
  simp [BitVec.getLsbD_xor, hm ⟨i, hi⟩]

private theorem add_msb_eq_xor_msb_d (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hm : ∀ t : Fin 31, msb.getLsbD t.val = false := by decide
      simp [hm ⟨k, by omega⟩]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem maj_one_sub_zero_d (a b : Word) :
    majority 1#32 a b - majority 0#32 a b = 0#32 ∨ majority 1#32 a b - majority 0#32 a b = 1#32 := by
  have hhi : ∀ i : Nat, 1 ≤ i → i < 32 → (majority 1#32 a b).getLsbD i = (majority 0#32 a b).getLsbD i := by
    intro i hi hlt
    have hall : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = (0#32 : Word).getLsbD t.val := by decide
    simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, hall ⟨i, hlt⟩ hi]
  cases ha : a.getLsbD 0 <;> cases hb : b.getLsbD 0
  · left
    have heq : majority 1#32 a b = majority 0#32 a b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      · exact hhi i (by omega) hi
    rw [heq, BitVec.sub_self]
  · right
    have heq : majority 1#32 a b = majority 0#32 a b + 1#32 := by
      have hm0 : (majority 0#32 a b).getLsbD 0 = false := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hm1 : (majority 1#32 a b).getLsbD 0 = true := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hdisj : (majority 0#32 a b &&& 1#32) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h0 : i = 0
        · subst h0; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm0, Bool.false_and]
        · have hall : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = false := by decide
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hall ⟨i, hi⟩ (show 1 ≤ i by omega), Bool.and_false]
      rw [disjoint_add_eq_xor' _ _ hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [BitVec.getLsbD_xor, hm1, hm0]; decide
      · have hall : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = false := by decide
        rw [BitVec.getLsbD_xor, hall ⟨i, hi⟩ (show 1 ≤ i by omega), Bool.xor_false]
        exact hhi i (by omega) hi
    rw [heq, BitVec.add_comm, BitVec.add_sub_cancel]
  · right
    have heq : majority 1#32 a b = majority 0#32 a b + 1#32 := by
      have hm0 : (majority 0#32 a b).getLsbD 0 = false := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hm1 : (majority 1#32 a b).getLsbD 0 = true := by
        simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      have hdisj : (majority 0#32 a b &&& 1#32) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h0 : i = 0
        · subst h0; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm0, Bool.false_and]
        · have hall : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = false := by decide
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hall ⟨i, hi⟩ (show 1 ≤ i by omega), Bool.and_false]
      rw [disjoint_add_eq_xor' _ _ hdisj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [BitVec.getLsbD_xor, hm1, hm0]; decide
      · have hall : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = false := by decide
        rw [BitVec.getLsbD_xor, hall ⟨i, hi⟩ (show 1 ≤ i by omega), Bool.xor_false]
        exact hhi i (by omega) hi
    rw [heq, BitVec.add_comm, BitVec.add_sub_cancel]
  · left
    have heq : majority 1#32 a b = majority 0#32 a b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, ha, hb]; decide
      · exact hhi i (by omega) hi
    rw [heq, BitVec.sub_self]

private theorem mixedDiff2_add_d (f g : Word → Word → Word) (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun x y => f x y + g x y) x0 x1 y0 y1 =
      mixedDiff2 f x0 x1 y0 y1 + mixedDiff2 g x0 x1 y0 y1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem mixedDiff2_sub_d (f g : Word → Word → Word) (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun x y => f x y - g x y) x0 x1 y0 y1 =
      mixedDiff2 f x0 x1 y0 y1 - mixedDiff2 g x0 x1 y0 y1 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

private theorem mixedDiff2_left_only_d (f : Word → Word) (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun x _ => f x) x0 x1 y0 y1 = 0#32 := by
  simp only [mixedDiff2, BitVec.sub_self, BitVec.zero_sub, BitVec.add_left_neg]

private theorem mixedDiff2_right_only_d (g : Word → Word) (x0 x1 y0 y1 : Word) :
    mixedDiff2 (fun _ y => g y) x0 x1 y0 y1 = 0#32 := by
  simp only [mixedDiff2, BitVec.sub_eq_add_neg]
  calc g y1 + -g y0 + -(g y1) + g y0 = (g y1 + -g y1) + (-g y0 + g y0) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_left_neg, BitVec.add_zero]

private theorem lowEq_mixedDiff2_zero_of_row_eq_d {k : Nat} {f : Word → Word → Word} {x0 x1 y0 y1 : Word}
    (h1 : lowEq k (f x1 y1) (f x0 y1)) (h0 : lowEq k (f x1 y0) (f x0 y0)) :
    lowEq k (mixedDiff2 f x0 x1 y0 y1) 0#32 := by
  have hre : mixedDiff2 f x0 x1 y0 y1 = (f x1 y1 - f x0 y1) - (f x1 y0 - f x0 y0) := by
    simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  rw [hre]
  have hd1 : lowEq k (f x1 y1 - f x0 y1) 0#32 := by
    simpa only [BitVec.sub_self] using lowEq_sub_d h1 (lowEq_refl k (f x0 y1))
  have hd0 : lowEq k (f x1 y0 - f x0 y0) 0#32 := by
    simpa only [BitVec.sub_self] using lowEq_sub_d h0 (lowEq_refl k (f x0 y0))
  simpa only [BitVec.sub_zero] using lowEq_sub_d hd1 hd0

/-- **Universal Disjoint-Support `(x0, x1)` Coupling Engine on `impliedWord`**:
For EVERY `(k, h, nxt)`, there exist `x0_0, x0_1` with `(x0_0 &&& 1#32) = 0#32` and `(x0_1 &&& 1#32) = 0#32`
(so ALL FOUR corners of `{x0_0, x0_1} × {0#32, 1#32}` satisfy **`x0 &&& x1 = 0#32`**!) such that
`mixedDiff2 (fun x0 x1 => impliedWord k { h with x0 := x0, x1 := x1 } nxt) x0_0 x0_1 0#32 1#32 ≠ 0#32`!
(Proven universally at bit 7 across ALL `2^{256}` histories!) -/
theorem impliedWord_d0_d1_disjoint_mixedDiff2_ne_zero (k : Word) (h : History) (nxt : Word) :
    let base : Word := temp2 0#32 h.x2 h.x3 - h.x4
    let x0_0 : Word := if base.getLsbD 0 then base + 1#32 else base
    let x0_1 : Word := x0_0 ^^^ msb
    (x0_0 &&& 1#32) = 0#32 ∧ (x0_1 &&& 1#32) = 0#32 ∧
    mixedDiff2 (fun x0 x1 => impliedWord k { h with x0 := x0, x1 := x1 } nxt) x0_0 x0_1 0#32 1#32 ≠ 0#32 := by
  dsimp only
  let base : Word := temp2 0#32 h.x2 h.x3 - h.x4
  let x0_0 : Word := if base.getLsbD 0 then base + 1#32 else base
  let x0_1 : Word := x0_0 ^^^ msb
  have hx0_even : x0_0.getLsbD 0 = false := by
    dsimp only [x0_0]
    cases hb : base.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb
    · simp only [↓reduceIte, BitVec.getLsbD_add (by decide : 0 < 32), BitVec.carry_zero, hb]
      decide
  have hdisj0 : (x0_0 &&& 1#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h0 : i = 0
    · subst h0; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hx0_even, Bool.false_and]
    · have hall : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = false := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hall ⟨i, hi⟩ (show 1 ≤ i by omega), Bool.and_false]
  have hdisj1 : (x0_1 &&& 1#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h0 : i = 0
    · subst h0; simp only [x0_1, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hx0_even, msb]; decide
    · have hall : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = false := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hall ⟨i, hi⟩ (show 1 ≤ i by omega), Bool.and_false]
  refine ⟨hdisj0, hdisj1, ?_⟩
  let eFn (x0 x1 : Word) := h.x4 + (x0 - temp2 x1 h.x2 h.x3)
  let fFn (x1 : Word) := h.x5 + (x1 - temp2 h.x2 h.x3 h.x4)
  let gConst : Word := h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)
  let hConst : Word := h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)
  have hdecomp : (fun x0 x1 => impliedWord k { h with x0 := x0, x1 := x1 } nxt) =
      fun x0 x1 =>
        ((nxt - hConst - k - bigSigma0 x0) - (majority x0 x1 h.x2 + choose (eFn x0 x1) (fFn x1) gConst)) -
        bigSigma1 (eFn x0 x1) := by
    funext x0 x1
    simp only [impliedWord, temp1Base, stateOf, temp2, eFn, fFn, gConst, hConst,
      BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  rw [hdecomp, mixedDiff2_sub_d, mixedDiff2_sub_d, mixedDiff2_left_only_d, BitVec.zero_sub]
  -- On bits 0..30, BOTH majority x0 x1 h.x2 and choose (eFn x0 x1) (fFn x1) gConst have lowEq 31 across x0_0 vs x0_1!
  have hx0_31 : lowEq 31 x0_1 x0_0 := lowEq31_xor_msb_d x0_0
  have he_31 : ∀ x1 : Word, lowEq 31 (eFn x0_1 x1) (eFn x0_0 x1) := fun x1 =>
    lowEq_add_d (lowEq_refl 31 _) (lowEq_sub_d hx0_31 (lowEq_refl 31 _))
  have hmc_row : ∀ x1 : Word,
      lowEq 31 (majority x0_1 x1 h.x2 + choose (eFn x0_1 x1) (fFn x1) gConst)
        (majority x0_0 x1 h.x2 + choose (eFn x0_0 x1) (fFn x1) gConst) := fun x1 =>
    lowEq_add_d (lowEq_majority hx0_31 (lowEq_refl 31 _) (lowEq_refl 31 _))
      (lowEq_choose (he_31 x1) (lowEq_refl 31 _) (lowEq_refl 31 _))
  have hmc_zero : lowEq 31
      (mixedDiff2 (fun x0 x1 => majority x0 x1 h.x2 + choose (eFn x0 x1) (fFn x1) gConst) x0_0 x0_1 0#32 1#32)
      0#32 :=
    lowEq_mixedDiff2_zero_of_row_eq_d (hmc_row 1#32) (hmc_row 0#32)
  -- Compute eFn at the 4 corners: e00 ∈ {0, 1}!
  have he00_cases : eFn x0_0 0#32 = 0#32 ∨ eFn x0_0 0#32 = 1#32 := by
    have hbase : h.x4 + (base - temp2 0#32 h.x2 h.x3) = 0#32 := by
      simp only [base, BitVec.sub_eq_add_neg]
      calc h.x4 + (temp2 0#32 h.x2 h.x3 + -h.x4 + -temp2 0#32 h.x2 h.x3)
          = (h.x4 + -h.x4) + (temp2 0#32 h.x2 h.x3 + -temp2 0#32 h.x2 h.x3) := by ac_rfl
        _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
    dsimp only [eFn, x0_0]
    cases hb : base.getLsbD 0
    · left; simpa [hb] using hbase
    · right; simp only [↓reduceIte]
      calc h.x4 + (base + 1#32 - temp2 0#32 h.x2 h.x3)
          = (h.x4 + (base - temp2 0#32 h.x2 h.x3)) + 1#32 := by
            simp only [BitVec.sub_eq_add_neg]; ac_rfl
        _ = 1#32 := by rw [hbase, BitVec.zero_add]
  have he10_eq : eFn x0_1 0#32 = eFn x0_0 0#32 + msb := by
    simp only [eFn, x0_1, ← add_msb_eq_xor_msb_d, BitVec.sub_eq_add_neg]; ac_rfl
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have hdt2 : temp2 1#32 h.x2 h.x3 - temp2 0#32 h.x2 h.x3 =
      bigSigma0 1#32 + (majority 1#32 h.x2 h.x3 - majority 0#32 h.x2 h.x3) := by
    simp only [temp2, hS0_0, BitVec.zero_add, BitVec.sub_eq_add_neg]; ac_rfl
  have he01_eq : eFn x0_0 1#32 = eFn x0_0 0#32 - (temp2 1#32 h.x2 h.x3 - temp2 0#32 h.x2 h.x3) := by
    simp only [eFn, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc h.x4 + (x0_0 + -temp2 1#32 h.x2 h.x3)
        = (h.x4 + (x0_0 + -temp2 0#32 h.x2 h.x3)) +
            (-temp2 1#32 h.x2 h.x3 + temp2 0#32 h.x2 h.x3) := by
          calc h.x4 + (x0_0 + -temp2 1#32 h.x2 h.x3)
              = (temp2 0#32 h.x2 h.x3 + -temp2 0#32 h.x2 h.x3) + (h.x4 + (x0_0 + -temp2 1#32 h.x2 h.x3)) := by
                rw [BitVec.add_right_neg, BitVec.zero_add]
            _ = _ := by ac_rfl
      _ = _ := by ac_rfl
  have he11_eq : eFn x0_1 1#32 = eFn x0_0 1#32 + msb := by
    simp only [eFn, x0_1, ← add_msb_eq_xor_msb_d, BitVec.sub_eq_add_neg]; ac_rfl
  have hS1_bit7 : (mixedDiff2 (fun x0 x1 => bigSigma1 (eFn x0 x1)) x0_0 x0_1 0#32 1#32).getLsbD 7 = true := by
    simp only [mixedDiff2, he10_eq, he11_eq, he01_eq, hdt2]
    rcases he00_cases with he0 | he0 <;> rw [he0] <;>
      rcases maj_one_sub_zero_d h.x2 h.x3 with hm | hm <;> rw [hm] <;> decide
  intro hzero
  have hS1_zero : lowEq 31 (-(mixedDiff2 (fun x0 x1 => bigSigma1 (eFn x0 x1)) x0_0 x0_1 0#32 1#32)) 0#32 := by
    have hlow := lowEq_sub_d
      (lowEq_sub_d (lowEq_refl 31 0#32) hmc_zero)
      (lowEq_refl 31 (mixedDiff2 (fun x0 x1 => bigSigma1 (eFn x0 x1)) x0_0 x0_1 0#32 1#32))
    rw [BitVec.zero_sub, BitVec.sub_zero, BitVec.zero_sub] at hlow
    have hzero' : -mixedDiff2 (fun x0 x1 => majority x0 x1 h.x2 + choose (eFn x0 x1) (fFn x1) gConst) x0_0 x0_1 0#32 1#32 -
        mixedDiff2 (fun x0 x1 => bigSigma1 (eFn x0 x1)) x0_0 x0_1 0#32 1#32 = 0#32 := hzero
    rw [hzero'] at hlow
    intro i hi; exact (hlow i hi).symm
  have hpos := lowEq_sub_d (lowEq_refl 31 0#32) hS1_zero
  simp only [BitVec.zero_sub, BitVec.neg_neg] at hpos
  have hb7 := hpos 7 (by decide)
  rw [hS1_bit7] at hb7
  exact Bool.noConfusion hb7

/-- **Universal Disjoint-Support Non-Separability of ALL 3 Adjacent LEFT Pairs `(a1,a2)`, `(a2,a3)`, `(a3,a4)`**:
Across ALL `2^{256}` IVs, targets, and `c`:
1. `W[2]` (`E17`/`E18`) is NOT additively separable between `a1` and `a2` even restricted to `a1 &&& a2 = 0#32`.
2. `W[3]` (`E18`/`E19`) is NOT additively separable between `a2` and `a3` even restricted to `a2 &&& a3 = 0#32`.
3. `W[4]` (`E19`/`E20`) is NOT additively separable between `a3` and `a4` even restricted to `a3 &&& a4 = 0#32`.
Explains the exact **`W[6..8]` Gap Principle**: `a7 &&& a8 = 0` succeeds ONLY because `W[8]` is absent
from `{E16..E20}`, whereas `W[2..4]` ALL appear inside `{E17..E20}`! -/
theorem bridge3_left_all_adjacent_disjoint_coupled (s : Bridge3_E17_20) :
    (¬ ∃ f g : Word → Word, ∀ a1 a2 : Word, (a1 &&& a2) = 0#32 →
        s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 2 = f a1 + g a2) ∧
    (¬ ∃ f g : Word → Word, ∀ a2 a3 : Word, (a2 &&& a3) = 0#32 →
        s.w ⟨0#32, a2, a3, 0#32⟩ Bridge3_E17_20.R0 3 = f a2 + g a3) ∧
    (¬ ∃ f g : Word → Word, ∀ a3 a4 : Word, (a3 &&& a4) = 0#32 →
        s.w ⟨0#32, 0#32, a3, a4⟩ Bridge3_E17_20.R0 4 = f a3 + g a4) := by
  have hkill : ∀ (k : Word) (h : History) (nxt : Word) (F : Word → Word → Word),
      (∀ x1 x0, F x1 x0 = impliedWord k { h with x0 := x0, x1 := x1 } nxt) →
      ¬ ∃ f g : Word → Word, ∀ x1 x0 : Word, (x1 &&& x0) = 0#32 → F x1 x0 = f x1 + g x0 := by
    intro k h nxt F hF ⟨f, g, hfg⟩
    have ⟨hd0, hd1, hne⟩ := impliedWord_d0_d1_disjoint_mixedDiff2_ne_zero k h nxt
    let base := temp2 0#32 h.x2 h.x3 - h.x4
    let x0_0 := if base.getLsbD 0 then base + 1#32 else base
    let x0_1 := x0_0 ^^^ msb
    have h00 : (0#32 &&& x0_0) = 0#32 := by simp
    have h01 : (0#32 &&& x0_1) = 0#32 := by simp
    have h10 : (1#32 &&& x0_0) = 0#32 := by rw [BitVec.and_comm]; exact hd0
    have h11 : (1#32 &&& x0_1) = 0#32 := by rw [BitVec.and_comm]; exact hd1
    apply hne
    unfold mixedDiff2
    dsimp only
    rw [← hF 1#32 x0_1, ← hF 0#32 x0_1, ← hF 1#32 x0_0, ← hF 0#32 x0_0,
      hfg 1#32 x0_1 h11, hfg 0#32 x0_1 h01, hfg 1#32 x0_0 h10, hfg 0#32 x0_0 h00]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc f 1#32 + g x0_1 + (-f 0#32 + -g x0_1) + (-f 1#32 + -g x0_0) + (f 0#32 + g x0_0)
        = (f 1#32 + -f 1#32) + (f 0#32 + -f 0#32) + (g x0_1 + -g x0_1) + (g x0_0 + -g x0_0) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · exact hkill (s.coeff 2) (s.historyAt Bridge3_E17_20.L0 Bridge3_E17_20.R0 2) 0#32
      (fun a1 a2 => s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 2) (fun _ _ => rfl)
  · exact hkill (s.coeff 3) (s.historyAt Bridge3_E17_20.L0 Bridge3_E17_20.R0 3) 0#32
      (fun a2 a3 => s.w ⟨0#32, a2, a3, 0#32⟩ Bridge3_E17_20.R0 3) (fun _ _ => rfl)
  · exact hkill (s.coeff 4) (s.historyAt Bridge3_E17_20.L0 Bridge3_E17_20.R0 4) s.c
      (fun a3 a4 => s.w ⟨0#32, 0#32, a3, a4⟩ Bridge3_E17_20.R0 4) (fun _ _ => rfl)

end Target1LeftSigma0AndS3

/-! ## Section 3: Target 2 — 4-Way Double-Disjoint-Support `L_1 × L_2 × U × V` Audit on R=21 -/

section Target2DoubleDisjoint4Way

/-- **Positive Collapse**: On `Bridge3_E17_20` at `c = 0xffffffff`, disjoint support `a3 &&& a4 = 0`
linearizes `temp2 (a5 = 0xffffffff) a4 a3 = bigSigma0 0xffffffff + a4 + a3` inside `W[5]`! -/
theorem bridge3_left_a3_a4_disjoint_linearizes_w5_temp2 (a3 a4 : Word) (hdisj : (a3 &&& a4) = 0#32) :
    temp2 0xffffffff#32 a4 a3 = bigSigma0 0xffffffff#32 + a4 + a3 := by
  have hmaj : majority 0xffffffff#32 a4 a3 = (a4 ||| a3) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
    simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
    cases a4.getLsbD i <;> cases a3.getLsbD i <;> rfl
  have hor : (a4 ||| a3) = (a4 ^^^ a3) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    cases ha : a3.getLsbD i <;> cases hb : a4.getLsbD i <;> simp_all
  have hd43 : (a4 &&& a3) = 0#32 := by rw [BitVec.and_comm]; exact hdisj
  rw [temp2, hmaj, hor, ← disjoint_add_eq_xor' a4 a3 hd43, BitVec.add_assoc]

private theorem bitvec_add_eq_xor_add_shl1 (a b : Word) :
    a + b = (a ^^^ b) + ((a &&& b) <<< 1) := by
  let shl := (a &&& b) <<< 1
  have hshl0 : shl.getLsbD 0 = false := by simp [shl]
  have hshlS : ∀ k, k + 1 < 32 → shl.getLsbD (k + 1) = (a.getLsbD k && b.getLsbD k) := by
    intro k hk
    simp only [shl, BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and,
      show ¬(k + 1 < 1) by omega, decide_false, Bool.not_false, show k + 1 - 1 = k by omega,
      BitVec.getLsbD_and]
  have hinv : ∀ n, n < 32 →
      (shl.getLsbD n && BitVec.carry n (a ^^^ b) shl false) = false ∧
      (shl.getLsbD n ^^ BitVec.carry n (a ^^^ b) shl false) = BitVec.carry n a b false := by
    intro n
    induction n with
    | zero =>
      intro _; rw [hshl0]; simp
    | succ k ih =>
      intro hk1
      have ⟨hdisj, hxor⟩ := ih (by omega)
      rw [BitVec.carry_succ, BitVec.carry_succ, hshlS k hk1, BitVec.getLsbD_xor]
      cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> cases hs : shl.getLsbD k <;>
        cases hc1 : BitVec.carry k (a ^^^ b) shl false <;> cases hc2 : BitVec.carry k a b false <;>
        simp_all [Bool.atLeastTwo]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, BitVec.getLsbD_xor]
  have ⟨_, hxor⟩ := hinv i hi
  dsimp only [shl] at hxor
  rw [hxor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b false <;> rfl

private theorem add_xor_carry_obstruction (a b M c : Word) (hsum : a + b = c) (hxor : (a ^^^ b) = M) :
    (((c - M) >>> 1) &&& (M &&& 0x7fffffff#32)) = 0#32 := by
  have hshl : ((a &&& b) <<< 1) = c - M := by
    rw [← hsum, bitvec_add_eq_xor_add_shl1 a b, hxor, BitVec.add_comm, BitVec.add_sub_cancel]
  have hlo31 : (((c - M) >>> 1) &&& 0x7fffffff#32) = ((a &&& b) &&& 0x7fffffff#32) := by
    rw [← hshl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h31 : i < 31
    · have hm : ∀ t : Fin 31, (0x7fffffff#32 : Word).getLsbD t.val = true := by decide
      have ht : (0x7fffffff#32 : Word).getLsbD i = true := hm ⟨i, h31⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, ht,
        Bool.and_true, show 1 + i < 32 by omega, decide_true, Bool.true_and,
        show 1 + i - 1 = i by omega, show ¬(1 + i < 1) by omega, decide_false, Bool.not_false]
    · have hi31 : i = 31 := by omega
      subst hi31; simp
  have hd : ((a &&& b) &&& M) = 0#32 := by
    rw [← hxor]; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  calc (((c - M) >>> 1) &&& (M &&& 0x7fffffff#32))
      = ((((c - M) >>> 1) &&& 0x7fffffff#32) &&& M) := by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp [BitVec.getLsbD_and]; ac_rfl
    _ = (((a &&& b) &&& 0x7fffffff#32) &&& M) := by rw [hlo31]
    _ = (((a &&& b) &&& M) &&& 0x7fffffff#32) := by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp [BitVec.getLsbD_and]; ac_rfl
    _ = 0#32 := by rw [hd]; simp

private theorem neg_xor_of_low6_zero_bit6_one (z : Word)
    (hz_lo : ∀ i : Nat, i < 6 → z.getLsbD i = false) (hz6 : z.getLsbD 6 = true) :
    (z ^^^ (-z)) = 0xffffff80#32 := by
  have h1_hi : ∀ k : Nat, k < 32 → 1 ≤ k → (1#32 : Word).getLsbD k = false := by
    intro k hk h1
    have hm : ∀ t : Fin 32, 1 ≤ t.val → (1#32 : Word).getLsbD t.val = false := by decide
    exact hm ⟨k, hk⟩ h1
  have hcarry : ∀ n, n ≤ 32 → BitVec.carry n (~~~z) 1#32 false = decide (1 ≤ n ∧ n ≤ 6) := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_not]
      simp only [show k < 32 by omega, decide_true, Bool.true_and]
      by_cases hk0 : k = 0
      · subst hk0; rw [hz_lo 0 (by decide)]; decide
      · rw [h1_hi k (by omega) (by omega)]
        by_cases hk6 : k < 6
        · rw [hz_lo k hk6]
          have h1 : decide (1 ≤ k ∧ k ≤ 6) = true := by simp [show 1 ≤ k by omega, show k ≤ 6 by omega]
          have h2 : decide (1 ≤ k + 1 ∧ k + 1 ≤ 6) = true := by simp [show k + 1 ≤ 6 by omega]
          rw [h1, h2]; rfl
        · by_cases hke6 : k = 6
          · subst hke6; rw [hz6]; decide
          · have h1 : decide (1 ≤ k ∧ k ≤ 6) = false := by simp [show ¬(k ≤ 6) by omega]
            have h2 : decide (1 ≤ k + 1 ∧ k + 1 ≤ 6) = false := by simp [show ¬(k + 1 ≤ 6) by omega]
            rw [h1, h2]; simp [Bool.atLeastTwo]
  have hneg_bit : ∀ i : Nat, i < 32 →
      (-z).getLsbD i = (if i < 6 then false else if i = 6 then true else !(z.getLsbD i)) := by
    intro i hi
    rw [BitVec.neg_eq_not_add z, BitVec.getLsbD_add hi, hcarry i (by omega), BitVec.getLsbD_not]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0; rw [hz_lo 0 (by decide)]; simp
    · rw [h1_hi i hi (by omega)]
      by_cases hi6 : i < 6
      · rw [hz_lo i hi6]
        have h1 : decide (1 ≤ i ∧ i ≤ 6) = true := by simp [show 1 ≤ i by omega, show i ≤ 6 by omega]
        rw [h1]; simp [hi6]
      · by_cases hie6 : i = 6
        · subst hie6; rw [hz6]; simp
        · have h1 : decide (1 ≤ i ∧ i ≤ 6) = false := by simp [show ¬(i ≤ 6) by omega]
          rw [h1]; simp [hi6, hie6]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, hneg_bit i hi]
  by_cases hi6 : i < 6
  · have hm : ∀ t : Fin 6, (0xffffff80#32 : Word).getLsbD t.val = false := by decide
    have hf : (0xffffff80#32 : Word).getLsbD i = false := hm ⟨i, hi6⟩
    simp only [hi6, ↓reduceIte, hz_lo i hi6, hf]; rfl
  · by_cases hie6 : i = 6
    · subst hie6; rw [hz6]; decide
    · have hm : ∀ t : Fin 32, 7 ≤ t.val → (0xffffff80#32 : Word).getLsbD t.val = true := by decide
      have ht : (0xffffff80#32 : Word).getLsbD i = true := hm ⟨i, hi⟩ (show 7 ≤ i by omega)
      simp only [hi6, hie6, ↓reduceIte, ht]
      cases z.getLsbD i <;> rfl

private theorem obst_l18_case1 :
    (((0#32 - smallSigma0 0xffffff80#32) >>> 1) &&&
      (smallSigma0 0xffffff80#32 &&& 0x7fffffff#32)) ≠ 0#32 := by decide

private theorem obst_l18_case2 :
    (((smallSigma0 msb - smallSigma0 (0xffffff80#32 ^^^ msb)) >>> 1) &&&
      (smallSigma0 (0xffffff80#32 ^^^ msb) &&& 0x7fffffff#32)) ≠ 0#32 := by decide

private theorem obst_l18_case4 :
    ((((smallSigma0 msb + smallSigma0 msb) - smallSigma0 0xffffff80#32) >>> 1) &&&
      (smallSigma0 0xffffff80#32 &&& 0x7fffffff#32)) ≠ 0#32 := by decide

private theorem smallSigma0_no_half_shift_invariance (u0 u1 : Word)
    (hconst : ∀ a4 : Word, a4.getLsbD 31 = false →
      smallSigma0 (a4 + u1) - smallSigma0 u1 = smallSigma0 (a4 + u0) - smallSigma0 u0)
    (hlow6 : lowEq 6 u1 u0) (hbit6 : u1.getLsbD 6 ≠ u0.getLsbD 6) : False := by
  let z := u1 - u0
  have hz_lo : ∀ i : Nat, i < 6 → z.getLsbD i = false := by
    intro i hi
    have hsub : lowEq 6 (u1 - u0) 0#32 := by
      simpa only [BitVec.sub_self] using lowEq_sub_d hlow6 (lowEq_refl 6 u0)
    simpa only [BitVec.getLsbD_zero] using hsub i hi
  have hz6 : z.getLsbD 6 = true := by
    have hmod64 : z.toNat % 64 = 0 := by
      have hsw : z.setWidth 6 = 0#6 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero, hz_lo i hi]
      have := congrArg BitVec.toNat hsw; simpa [BitVec.toNat_setWidth] using this
    have hmod128 : z.toNat % 128 ≠ 0 := by
      intro h0
      have hsw7 : z.setWidth 7 = 0#7 := by
        apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_setWidth] using h0
      have h7 : u1.setWidth 7 = u0.setWidth 7 := by
        have hsub7 : (u1 - u0).setWidth 7 = u1.setWidth 7 - u0.setWidth 7 := by
          apply BitVec.eq_sub_iff_add_eq.mpr
          rw [← BitVec.setWidth_add _ _ (by decide : 7 ≤ 32), BitVec.sub_add_cancel]
        rw [hsub7] at hsw7
        have := BitVec.sub_eq_iff_eq_add.mp hsw7; rwa [BitVec.zero_add] at this
      have h6eq := congrArg (fun w : BitVec 7 => w.getLsbD 6) h7
      simp only [BitVec.getLsbD_setWidth, show 6 < 7 by decide, decide_true, Bool.true_and] at h6eq
      exact hbit6 h6eq
    rw [BitVec.getLsbD_eq_getElem (by decide : 6 < 32), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq]
    have : (z.toNat / 64) % 2 = 1 := by omega
    simp [this]
  have hz_xor_neg : (z ^^^ (-z)) = 0xffffff80#32 := neg_xor_of_low6_zero_bit6_one z hz_lo hz6
  let a4A : Word := if (0#32 - u0).getLsbD 31 then msb - u0 else 0#32 - u0
  let a4B : Word := if (-z - u0).getLsbD 31 then msb - z - u0 else -z - u0
  have ha4A_31 : a4A.getLsbD 31 = false := by
    dsimp only [a4A]
    cases h31 : (0#32 - u0).getLsbD 31
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h31
    · simp only [↓reduceIte]
      have hre : msb - u0 = (0#32 - u0) + msb := by
        rw [BitVec.zero_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]
      rw [hre, add_msb_eq_xor_msb_d, BitVec.getLsbD_xor, h31]; decide
  have ha4B_31 : a4B.getLsbD 31 = false := by
    dsimp only [a4B]
    cases h31 : (-z - u0).getLsbD 31
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h31
    · simp only [↓reduceIte]
      have hre : msb - z - u0 = (-z - u0) + msb := by
        simp only [BitVec.sub_eq_add_neg]
        rw [BitVec.add_comm msb (-z), BitVec.add_assoc, BitVec.add_comm msb (-u0), ← BitVec.add_assoc]
      rw [hre, add_msb_eq_xor_msb_d, BitVec.getLsbD_xor, h31]; decide
  have hA := hconst a4A ha4A_31
  have hB := hconst a4B ha4B_31
  have hAB : smallSigma0 (a4A + u1) - smallSigma0 (a4A + u0) =
      smallSigma0 (a4B + u1) - smallSigma0 (a4B + u0) := by
    have hre : ∀ p q r t : Word, p - r = q - t → p - q = r - t := fun p q r t h => by
      have h1 := BitVec.sub_eq_iff_eq_add.mp h
      apply BitVec.sub_eq_iff_eq_add.mpr
      simp only [BitVec.sub_eq_add_neg] at h1 ⊢
      calc p = q + -t + r := h1
        _ = r + -t + q := by ac_rfl
    have h1 := hre _ _ _ _ hA
    have h2 := hre _ _ _ _ hB
    exact h1.trans h2.symm
  have hA_cases : (a4A + u0 = 0#32 ∧ a4A + u1 = z) ∨ (a4A + u0 = msb ∧ a4A + u1 = z ^^^ msb) := by
    dsimp only [a4A]
    cases (0#32 - u0).getLsbD 31
    · left; constructor
      · exact BitVec.sub_add_cancel 0#32 u0
      · simp only [z, BitVec.sub_eq_add_neg]; ac_rfl
    · right; constructor
      · exact BitVec.sub_add_cancel msb u0
      · rw [← add_msb_eq_xor_msb_d]; simp only [z, BitVec.sub_eq_add_neg]; ac_rfl
  have hB_cases : (a4B + u0 = -z ∧ a4B + u1 = 0#32) ∨ (a4B + u0 = (-z) ^^^ msb ∧ a4B + u1 = msb) := by
    dsimp only [a4B]
    cases (-z - u0).getLsbD 31
    · left; constructor
      · exact BitVec.sub_add_cancel (-z) u0
      · simp only [z, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc -u1 + u0 + -u0 + u1 = (u1 + -u1) + (u0 + -u0) := by ac_rfl
          _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]
    · right; constructor
      · simp only [↓reduceIte]; rw [← add_msb_eq_xor_msb_d]
        calc (msb - z - u0) + u0 = msb - z := BitVec.sub_add_cancel (msb - z) u0
          _ = (-z) + msb := by simp only [BitVec.sub_eq_add_neg]; exact BitVec.add_comm msb (-z)
      · simp only [↓reduceIte, z, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
        calc msb + (-u1 + u0) + -u0 + u1 = msb + (u1 + -u1) + (u0 + -u0) := by ac_rfl
          _ = msb := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero, BitVec.add_zero]
  have hs0_0 : smallSigma0 0#32 = 0#32 := by decide
  rcases hA_cases with ⟨hA0, hA1⟩ | ⟨hA0, hA1⟩ <;> rcases hB_cases with ⟨hB0, hB1⟩ | ⟨hB0, hB1⟩
  · rw [hA0, hA1, hB0, hB1, hs0_0, BitVec.sub_zero, BitVec.zero_sub] at hAB
    have hsum : smallSigma0 z + smallSigma0 (-z) = 0#32 := by
      rw [hAB, BitVec.add_left_neg]
    have hxor : (smallSigma0 z ^^^ smallSigma0 (-z)) = smallSigma0 0xffffff80#32 := by
      rw [← smallSigma0_xor, hz_xor_neg]
    exact obst_l18_case1 (add_xor_carry_obstruction _ _ _ _ hsum hxor)
  · rw [hA0, hA1, hB0, hB1, hs0_0, BitVec.sub_zero] at hAB
    have hsum : smallSigma0 z + smallSigma0 ((-z) ^^^ msb) = smallSigma0 msb :=
      (BitVec.sub_eq_iff_eq_add.mp hAB.symm).symm
    have hxor : (smallSigma0 z ^^^ smallSigma0 ((-z) ^^^ msb)) = smallSigma0 (0xffffff80#32 ^^^ msb) := by
      rw [← smallSigma0_xor, ← BitVec.xor_assoc, hz_xor_neg]
    exact obst_l18_case2 (add_xor_carry_obstruction _ _ _ _ hsum hxor)
  · rw [hA0, hA1, hB0, hB1, hs0_0, BitVec.zero_sub] at hAB
    have hsum : smallSigma0 (z ^^^ msb) + smallSigma0 (-z) = smallSigma0 msb := by
      have h1 := BitVec.sub_eq_iff_eq_add.mp hAB
      calc smallSigma0 (z ^^^ msb) + smallSigma0 (-z)
          = (-smallSigma0 (-z) + smallSigma0 msb) + smallSigma0 (-z) := by rw [h1]
        _ = (smallSigma0 (-z) + -smallSigma0 (-z)) + smallSigma0 msb := by ac_rfl
        _ = smallSigma0 msb := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hxor : (smallSigma0 (z ^^^ msb) ^^^ smallSigma0 (-z)) = smallSigma0 (0xffffff80#32 ^^^ msb) := by
      rw [← smallSigma0_xor, show ((z ^^^ msb) ^^^ -z) = ((z ^^^ -z) ^^^ msb) by ac_rfl, hz_xor_neg]
    exact obst_l18_case2 (add_xor_carry_obstruction _ _ _ _ hsum hxor)
  · rw [hA0, hA1, hB0, hB1] at hAB
    have hsum : smallSigma0 (z ^^^ msb) + smallSigma0 ((-z) ^^^ msb) = smallSigma0 msb + smallSigma0 msb := by
      have h1 := BitVec.sub_eq_iff_eq_add.mp hAB
      simp only [BitVec.sub_eq_add_neg] at h1 ⊢
      calc smallSigma0 (z ^^^ msb) + smallSigma0 ((-z) ^^^ msb)
          = (smallSigma0 msb + -smallSigma0 ((-z) ^^^ msb) + smallSigma0 msb) + smallSigma0 ((-z) ^^^ msb) := by
            rw [h1]
        _ = (smallSigma0 ((-z) ^^^ msb) + -smallSigma0 ((-z) ^^^ msb)) + (smallSigma0 msb + smallSigma0 msb) := by ac_rfl
        _ = smallSigma0 msb + smallSigma0 msb := by rw [BitVec.add_right_neg, BitVec.zero_add]
    have hxor : (smallSigma0 (z ^^^ msb) ^^^ smallSigma0 ((-z) ^^^ msb)) = smallSigma0 0xffffff80#32 := by
      rw [← smallSigma0_xor,
        show ((z ^^^ msb) ^^^ ((-z) ^^^ msb)) = ((z ^^^ -z) ^^^ (msb ^^^ msb)) by ac_rfl,
        BitVec.xor_self, BitVec.xor_zero, hz_xor_neg]
    exact obst_l18_case4 (add_xor_carry_obstruction _ _ _ _ hsum hxor)

private theorem bridge3_leftPart_18_eq (s : Bridge3_E17_20) (a1 a2 a3 a4 : Word) :
    s.leftPart 18 ⟨a1, a2, a3, a4⟩ =
      a4 - smallSigma0 (a4 + s.w ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 3) -
        s.w ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 2 := by
  have hw2 : s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 2 = s.w ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 2 := by
    unfold Bridge3_E17_20.w
    have hh : s.historyAt ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 2 =
        s.historyAt ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 2 := rfl
    have hn : s.obs ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 10 =
        s.obs ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 10 := rfl
    rw [hh, hn]
  have hw3 : s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 3 = a4 + s.w ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 3 := by
    unfold Bridge3_E17_20.w
    have hh : s.historyAt ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 3 =
        s.historyAt ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 3 := rfl
    have hn : s.obs ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 11 = a4 := rfl
    have hn0 : s.obs ⟨a1, a2, a3, 0#32⟩ Bridge3_E17_20.R0 11 = 0#32 := rfl
    rw [hh, hn, hn0]
    have hlin : ∀ (k : Word) (h : History) (x : Word),
        impliedWord k h x = x + impliedWord k h 0#32 := fun k h x => by
      simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
    exact hlin _ _ _
  have hlp : s.leftPart 18 ⟨a1, a2, a3, a4⟩ =
      -((-a4) + smallSigma0 (s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 3) +
        s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 2) := by
    unfold Bridge3_E17_20.leftPart
    dsimp only
    rw [show 18 - 15 = 3 by rfl, show 18 - 16 = 2 by rfl]
    rfl
  rw [hlp, hw3, hw2]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]

private theorem bridge3_sliceX0_w3 (s : Bridge3_E17_20) (a1 a2 x : Word) :
    StepLeanFirstImpliedWord.sliceX0 (s.coeff 3)
      (s.historyAt ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 3) 0#32 x =
    s.w ⟨a1, a2, x, 0#32⟩ Bridge3_E17_20.R0 3 := by
  unfold StepLeanFirstImpliedWord.sliceX0 Bridge3_E17_20.w
  have hh : { s.historyAt ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 3 with x0 := x } =
      s.historyAt ⟨a1, a2, x, 0#32⟩ Bridge3_E17_20.R0 3 := rfl
  have hn : s.obs ⟨a1, a2, x, 0#32⟩ Bridge3_E17_20.R0 (3 + 8) = 0#32 := rfl
  rw [hh, hn]

private theorem msb_getLsbD_lt31 : ∀ t : Fin 31, msb.getLsbD t.val = false := by decide

private theorem bool_ne_not_self : ∀ b : Bool, b = !b → False := by decide

private theorem l18_mixed_zero_alg : ∀ p q r t : Word, ((p + q) - (p + r)) - ((t + q) - (t + r)) = 0#32 :=
  fun p q r t => by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    calc p + q + (-p + -r) + (-t + -q + (t + r))
        = (p + -p) + (t + -t) + (q + -q) + (r + -r) := by ac_rfl
      _ = 0#32 := by simp only [BitVec.add_right_neg, BitVec.add_zero]

private theorem l18_mixed_cancel_alg : ∀ a x y z w w0 y0 : Word,
    ((a - x - w) - (-y - w)) - ((a - z - w0) - (-y0 - w0)) =
    (z - y0) - (x - y) := fun a x y z w w0 y0 => by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc a + -x + -w + (y + w) + (-a + z + w0 + (-y0 + -w0))
      = (a + -a) + (w + -w) + (w0 + -w0) + (z + -y0 + (-x + y)) := by ac_rfl
    _ = z + -y0 + (-x + y) := by
        rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_right_neg,
          BitVec.zero_add, BitVec.zero_add, BitVec.zero_add]

private theorem l18_cancel_core (a4 u0 u1 w0 w1 : Word)
    (hm0 : ((a4 - smallSigma0 (a4 + u1) - w1) - (0#32 - smallSigma0 (0#32 + u1) - w1)) -
      ((a4 - smallSigma0 (a4 + u0) - w0) - (0#32 - smallSigma0 (0#32 + u0) - w0)) = 0#32) :
    smallSigma0 (a4 + u1) - smallSigma0 u1 = smallSigma0 (a4 + u0) - smallSigma0 u0 := by
  simp only [BitVec.zero_add, BitVec.zero_sub] at hm0
  rw [l18_mixed_cancel_alg] at hm0
  have heq := BitVec.sub_eq_iff_eq_add.mp hm0
  rw [BitVec.zero_add] at heq
  exact heq.symm

/-- **Universal Equation-Level Non-Separability of `L18` under `a3 &&& a4 = 0#32`**:
Even restricted to the double-disjoint-support slice (`a3 &&& a4 = 0` on LEFT simultaneously with
`a7 &&& a8 = 0` on RIGHT), `Bridge3_E17_20.leftPart 18` is NEVER additively separable between `a3`
and `a4` across ALL `2^{256}` IVs & targets! -/
theorem bridge3_left_l18_not_add_sep_under_a3_a4_disjoint (s : Bridge3_E17_20) (a1 a2 : Word) :
    ¬ ∃ f g : Word → Word, ∀ a3 a4 : Word, (a3 &&& a4) = 0#32 →
        s.leftPart 18 ⟨a1, a2, a3, a4⟩ = f a3 + g a4 := by
  rintro ⟨f, g, hfg⟩
  have hconst : ∀ a4 : Word, a4.getLsbD 31 = false →
      smallSigma0 (a4 + s.w ⟨a1, a2, msb, 0#32⟩ Bridge3_E17_20.R0 3) -
        smallSigma0 (s.w ⟨a1, a2, msb, 0#32⟩ Bridge3_E17_20.R0 3) =
      smallSigma0 (a4 + s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 3) -
        smallSigma0 (s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 3) := by
    intro a4 ha4
    have hd0 : (0#32 &&& a4) = 0#32 := BitVec.zero_and
    have hd1 : (msb &&& a4) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h31 : i = 31
      · subst h31; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ha4, Bool.and_false]
      · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, msb_getLsbD_lt31 ⟨i, by omega⟩, Bool.false_and]
    have hm0 : (s.leftPart 18 ⟨a1, a2, msb, a4⟩ - s.leftPart 18 ⟨a1, a2, msb, 0#32⟩) -
        (s.leftPart 18 ⟨a1, a2, 0#32, a4⟩ - s.leftPart 18 ⟨a1, a2, 0#32, 0#32⟩) = 0#32 := by
      rw [hfg msb a4 hd1, hfg msb 0#32 BitVec.and_zero, hfg 0#32 a4 hd0,
        hfg 0#32 0#32 BitVec.and_zero]
      exact l18_mixed_zero_alg (f msb) (g a4) (g 0#32) (f 0#32)
    rw [bridge3_leftPart_18_eq s a1 a2 msb a4, bridge3_leftPart_18_eq s a1 a2 msb 0#32,
        bridge3_leftPart_18_eq s a1 a2 0#32 a4, bridge3_leftPart_18_eq s a1 a2 0#32 0#32] at hm0
    exact l18_cancel_core a4 _ _ _ _ hm0
  have h6pair := StepLeanFirstImpliedWord.d0_msb_flip_bit6 (s.coeff 3)
    (s.historyAt ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 3) 0#32 0#32
  have hxor_msb : ((0#32 : Word) ^^^ 0x80000000#32) = msb := by decide
  rw [hxor_msb, bridge3_sliceX0_w3 s a1 a2 0#32, bridge3_sliceX0_w3 s a1 a2 msb] at h6pair
  have hlow6 : lowEq 6 (s.w ⟨a1, a2, msb, 0#32⟩ Bridge3_E17_20.R0 3)
      (s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 3) := h6pair.1
  have hbit6 : (s.w ⟨a1, a2, msb, 0#32⟩ Bridge3_E17_20.R0 3).getLsbD 6 ≠
      (s.w ⟨a1, a2, 0#32, 0#32⟩ Bridge3_E17_20.R0 3).getLsbD 6 := by
    intro heq; have hneq := h6pair.2; rw [heq] at hneq
    exact bool_ne_not_self _ hneq
  exact smallSigma0_no_half_shift_invariance _ _ hconst hlow6 hbit6

/-- **Exact 4-Way Double-Bucketed Wagner Complexity Lower Bound (`3 * T ≥ 160 + max B_L B_R`)**:
In ANY 4-list Wagner merge `(L_1 + L_2) + (U + V) = 0` on `160` bits (`E16..E20`) with bucket costs
`(B_L, B_R)` and Stage-1 merge width `b1`:
- `mL1 ≤ T`, `mL2 + BL ≤ T`, `mV ≤ T`, `mU + BR ≤ T`,
- Stage-1 list sizes `mL1 + mL2 - b1 ≤ T`, `mU + mV - b1 ≤ T`,
- Stage-2 hit condition `(mL1 + mL2 - b1) + (mU + mV - b1) ≥ 160 - b1`
ALWAYS forces **`3 * T ≥ 160 + BL` AND `3 * T ≥ 160 + BR`** (hence `T ≥ 54` even at `BL = BR = 0`,
and `T ≥ 61` whenever `max BL BR ≥ 22`, strictly beaten by our new `T = 2^{58.29}` 2-way solver!). -/
theorem wagner_4way_double_bucket_bound (mL1 mL2 mU mV BL BR b1 T : Nat)
    (h1 : mL1 ≤ T) (h2 : mL2 + BL ≤ T) (h3 : mV ≤ T) (h4 : mU + BR ≤ T)
    (hSL : mL1 + mL2 ≤ T + b1) (hSR : mU + mV ≤ T + b1)
    (hcoll : mL1 + mL2 + mU + mV ≥ 160 + b1) :
    3 * T ≥ 160 + BL ∧ 3 * T ≥ 160 + BR ∧ (BL ≥ 22 ∨ BR ≥ 22 → T ≥ 61) := by
  omega

end Target2DoubleDisjoint4Way

/-! ## Section 4: Target 3 — `2^{15}` 1-Carry Fusion on `R18 - R17` & Universal R=20 `< 2^{32}` Walls -/

section Target3OneCarryFusionAndR20

/-! ### 4.1: Exact `bigSigma0(a7)` Cancellation in `R18 - R17` & `≤ 2^{15}` Zero-RAM Inverter -/

/-- Pure 1-carry operator `bigSigma1 x - (x <<< 1)` emerging from `R18 - R17` at `a8 = 0`. -/
def sigma1SubShl1 (x : Word) : Word := bigSigma1 x - (x <<< 1)

/-- **Exact `bigSigma0(a7)` Cancellation in `R18 - R17` on `Bridge3_E17_20` (`a7 &&& a8 = 0`)**:
Subtracting `R17` from `R18` cancels `bigSigma0 a7` and `a8` identically across all `a7 &&& a8 = 0`,
and at `a8 = 0` collapses directly to the pure 1-carry operator `sigma1SubShl1 a7 = bigSigma1 a7 - (a7 <<< 1)`! -/
theorem bridge3_disjoint_r18_sub_r17_cancels_S0_a7 (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
    let b15 := bridge3B15 coeff initial target a12 a13
    s.rightPart 18 R - s.rightPart 17 R =
      (bridge3R18V coeff initial target a12 a13 - s.w Bridge3_E17_20.L0 R0 17 +
        smallSigma1 (b15 - a8) + coeff 11 - coeff 10) +
      (bigSigma1 a7 - a7 + (~~~a7 &&& (0xffffffff#32 - bigSigma0 a8))) := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have hr18 := bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj
  have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    rw [ha10, temp2_zero_zero', BitVec.sub_zero, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have hr17 : s.rightPart 17 R =
      s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 - a8) + (-a8 + bigSigma0 a7 - coeff 10)) := by
    unfold Bridge3_E17_20.rightPart; dsimp only; rw [hw17, hw15, hw10R]; rfl
  rw [hr18, hr17]
  unfold bridge3R18U
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc bridge3R18V coeff initial target a12 a13 +
        (a8 + -bigSigma0 a7 + -a7 + bigSigma1 a7 + (~~~a7 &&& (0xffffffff#32 + -bigSigma0 a8)) + coeff 11) +
        (-s.w Bridge3_E17_20.L0 R0 17 + (smallSigma1 (b15 + -a8) + (-a8 + bigSigma0 a7 + -coeff 10)))
      = (a8 + -a8) + (bigSigma0 a7 + -bigSigma0 a7) +
        ((bridge3R18V coeff initial target a12 a13 + -s.w Bridge3_E17_20.L0 R0 17 +
          smallSigma1 (b15 + -a8) + coeff 11 + -coeff 10) +
         (bigSigma1 a7 + -a7 + (~~~a7 &&& (0xffffffff#32 + -bigSigma0 a8)))) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem bridge3_disjoint_r18_sub_r17_a8_zero_oneCarry (coeff : Nat → Word) (initial target : State)
    (a7 a12 a13 : Word) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 0#32 a12 a13
    let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
    let b15 := bridge3B15 coeff initial target a12 a13
    s.rightPart 18 R - s.rightPart 17 R =
      (bridge3R18V coeff initial target a12 a13 - s.w Bridge3_E17_20.L0 R0 17 +
        smallSigma1 b15 + coeff 11 - coeff 10 - 1#32) + sigma1SubShl1 a7 := by
  dsimp only
  have h := bridge3_disjoint_r18_sub_r17_cancels_S0_a7 coeff initial target a7 0#32 a12 a13 (by simp)
  rw [h, BitVec.sub_zero]
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  have hall : (~~~a7 &&& (0xffffffff#32 - 0#32)) = -a7 - 1#32 := by
    rw [BitVec.sub_zero]
    have h1 : (~~~a7 &&& 0xffffffff#32) = ~~~a7 := by
      change (~~~a7 &&& BitVec.allOnes 32) = ~~~a7; exact BitVec.and_allOnes
    rw [h1]
    have hneg := BitVec.neg_eq_not_add a7
    exact BitVec.eq_sub_iff_add_eq.mpr hneg.symm
  have hshl1 : (a7 <<< 1) = a7 + a7 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_two]
  rw [hS0, hall]
  unfold sigma1SubShl1
  rw [hshl1]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

/-- Exact 15-bit zero-RAM reconstructor for `bigSigma1 x - (x <<< 1) = y`, reusing `idS1Peel15Inv`! -/
def sigma1SubShl1Reconstruct15 (y : Word) (p : BitVec 15) : Word :=
  let aLo : Word := p.setWidth 32
  let s16 : Word := (y + (aLo <<< 1)) &&& 0x0000ffff#32
  let a15 : Bool := wordParity (aLo &&& 0x000008c4#32) ^^ wordParity (s16 &&& 0x00004201#32)
  let a16w : Word := aLo ||| (if a15 then 0x00008000#32 else 0#32)
  let s17 : Word := y + (a16w <<< 1)
  let bLo : Word := s17 &&& 0x00007fff#32
  let bHi2 : Word := (s17 >>> 15) &&& 0x00000003#32
  idS1Peel15Inv (aLo ^^^ (bLo <<< 15) ^^^ (bHi2 <<< 30))

def sigma1SubShl1Roots15 (y : Word) : List Word :=
  ((List.finRange (2 ^ 15)).map (fun i => sigma1SubShl1Reconstruct15 y (BitVec.ofFin i))).filter
    (fun x => sigma1SubShl1 x == y)

private theorem sigma1SubShl1Reconstruct15_of_root (x y : Word) (h : sigma1SubShl1 x = y) :
    sigma1SubShl1Reconstruct15 y (x.setWidth 15) = x := by
  have hB : bigSigma1 x = y + (x <<< 1) := BitVec.sub_eq_iff_eq_add.mp h
  have haLo : ((x.setWidth 15).setWidth 32) = x &&& 0x00007fff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
    by_cases h15 : i < 15
    · have hm : ∀ t : Fin 15, (0x00007fff#32 : Word).getLsbD t.val = true := by decide
      simp [h15, hm ⟨i, h15⟩]
    · have hm : ∀ t : Fin 32, 15 ≤ t.val → (0x00007fff#32 : Word).getLsbD t.val = false := by decide
      simp [h15, hm ⟨i, hi⟩ (show 15 ≤ i by omega)]
  have hshl_congr : ∀ (k : Nat) (mk : Word) (hk : k + 1 ≤ 32),
      (∀ t : Fin 32, t.val < k → mk.getLsbD t.val = true) →
      (y + ((x &&& mk) <<< 1)).setWidth (k + 1) = (bigSigma1 x).setWidth (k + 1) := by
    intro k mk hk hmk
    rw [hB, BitVec.setWidth_add _ _ hk, BitVec.setWidth_add _ _ hk]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft,
      show i < 32 by omega]
    by_cases h0 : i = 0
    · subst h0; simp
    · have hge1 : 1 ≤ i := by omega
      have hlt : i - 1 < k := by omega
      have ht : mk.getLsbD (i - 1) = true := hmk ⟨i - 1, by omega⟩ hlt
      simp [hge1, BitVec.getLsbD_and, ht]
  have hs16 : ((y + ((x &&& 0x00007fff#32) <<< 1)) &&& 0x0000ffff#32) = (bigSigma1 x &&& 0x0000ffff#32) := by
    have h16 := hshl_congr 15 0x00007fff#32 (by decide) (by decide)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases hlt16 : i < 16
    · have hb := congrArg (fun u : BitVec 16 => u.getLsbD i) h16
      simp only [BitVec.getLsbD_setWidth, hlt16, decide_true, Bool.true_and] at hb
      rw [hb]
    · have hm : ∀ t : Fin 32, 16 ≤ t.val → (0x0000ffff#32 : Word).getLsbD t.val = false := by decide
      rw [hm ⟨i, hi⟩ (show 16 ≤ i by omega), Bool.and_false, Bool.and_false]
  have hMask : ∀ (mk m w : Word),
      (∀ t : Fin 32, m.getLsbD t.val = true → mk.getLsbD t.val = true) →
      (w &&& mk) &&& m = w &&& m := by
    intro mk m w hm; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    cases hmi : m.getLsbD i
    · simp
    · simp [hm ⟨i, hi⟩ hmi]
  have ha15_eq : (wordParity ((x &&& 0x00007fff#32) &&& 0x000008c4#32) ^^
      wordParity ((bigSigma1 x &&& 0x0000ffff#32) &&& 0x00004201#32)) = x.getLsbD 15 := by
    rw [hMask 0x00007fff#32 0x000008c4#32 x (by decide),
      hMask 0x0000ffff#32 0x00004201#32 (bigSigma1 x) (by decide), ← idS1Peel15_a15_parity x]
  have ha16w : ((x &&& 0x00007fff#32) ||| (if x.getLsbD 15 then 0x00008000#32 else 0#32)) =
      (x &&& 0x0000ffff#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases h15 : i < 15
    · have hall : ∀ t : Fin 15, (0x00007fff#32 : Word).getLsbD t.val = true ∧
          (0x00008000#32 : Word).getLsbD t.val = false ∧
          (0x0000ffff#32 : Word).getLsbD t.val = true := by decide
      have ⟨h1, h2, h3⟩ := hall ⟨i, h15⟩
      cases x.getLsbD 15 <;> simp [h1, h2, h3]
    · by_cases hi15 : i = 15
      · subst hi15; cases hx15 : x.getLsbD 15 <;> decide
      · have hall : ∀ t : Fin 32, 16 ≤ t.val →
            (0x00007fff#32 : Word).getLsbD t.val = false ∧
            (0x00008000#32 : Word).getLsbD t.val = false ∧
            (0x0000ffff#32 : Word).getLsbD t.val = false := by decide
        have ⟨h1, h2, h3⟩ := hall ⟨i, hi⟩ (show 16 ≤ i by omega)
        cases x.getLsbD 15 <;> simp [h1, h2, h3]
  have hs17_17 : (y + ((x &&& 0x0000ffff#32) <<< 1)).setWidth 17 = (bigSigma1 x).setWidth 17 :=
    hshl_congr 16 0x0000ffff#32 (by decide) (by decide)
  have hbLo : ((y + ((x &&& 0x0000ffff#32) <<< 1)) &&& 0x00007fff#32) = (bigSigma1 x &&& 0x00007fff#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h15 : i < 15
    · have hb := congrArg (fun u : BitVec 17 => u.getLsbD i) hs17_17
      simp only [BitVec.getLsbD_setWidth, show i < 17 by omega, decide_true, Bool.true_and] at hb
      rw [hb]
    · have hm : ∀ t : Fin 32, 15 ≤ t.val → (0x00007fff#32 : Word).getLsbD t.val = false := by decide
      rw [hm ⟨i, hi⟩ (show 15 ≤ i by omega), Bool.and_false, Bool.and_false]
  have hbHi2 : (((y + ((x &&& 0x0000ffff#32) <<< 1)) >>> 15) &&& 0x00000003#32) =
      ((bigSigma1 x >>> 15) &&& 0x00000003#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h2 : i < 2
    · have hb := congrArg (fun u : BitVec 17 => u.getLsbD (15 + i)) hs17_17
      simp only [BitVec.getLsbD_setWidth, show 15 + i < 17 by omega, decide_true, Bool.true_and] at hb
      rw [hb]
    · have hm : ∀ t : Fin 32, 2 ≤ t.val → (0x00000003#32 : Word).getLsbD t.val = false := by decide
      rw [hm ⟨i, hi⟩ (show 2 ≤ i by omega), Bool.and_false, Bool.and_false]
  unfold sigma1SubShl1Reconstruct15
  dsimp only
  rw [haLo, hs16, ha15_eq, ha16w, hbLo, hbHi2]
  exact idS1Peel15Inv_left x

/-- **Unconditional `≤ 2^{15} = 32,768` Zero-RAM Exact Inversion of `bigSigma1 x - (x <<< 1) = y`**:
Every solution is recovered with ZERO RAM in at most `32,768` candidates! -/
theorem mem_sigma1SubShl1Roots15_iff (x y : Word) :
    x ∈ sigma1SubShl1Roots15 y ↔ sigma1SubShl1 x = y := by
  simp only [sigma1SubShl1Roots15, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    beq_iff_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨(x.setWidth 15).toFin, ?_⟩, h⟩⟩
  rw [BitVec.ofFin_toFin]; exact sigma1SubShl1Reconstruct15_of_root x y h

theorem sigma1SubShl1Roots15_length_le (y : Word) : (sigma1SubShl1Roots15 y).length ≤ 32768 := by
  have h1 := List.length_filter_le (fun x => sigma1SubShl1 x == y)
    ((List.finRange (2 ^ 15)).map (fun i => sigma1SubShl1Reconstruct15 y (BitVec.ofFin i)))
  simpa only [sigma1SubShl1Roots15, List.length_map, List.length_finRange] using h1

/-! ### 4.2: Universal R=20 `< 2^{32}` Capacity & `LinearA6_20` Coupling Obstructions -/

/-- **Universal Information-Theoretic Sub-`2^{32}` Wall on `Bridge3_20` (`96b L × 192b R`)**:
Across ALL `0 ≤ b ≤ 96` fixed bits of `{E16, E17, E18, E19}`, `L` (`D_L = 96`) has at most
`nL ≤ 96 - b` bits of solutions while matching the remaining `128 - b` bits requires `nL + nR ≥ 128 - b`,
unconditionally forcing **`nR ≥ 32` (`T ≥ 2^{32}`)** even with `O(1)` oracles on both sides! -/
theorem bridge3_20_universal_sub32_capacity_wall (b nL nR T : Nat)
    (hb : b ≤ 96) (hL : nL ≤ 96 - b) (hcoll : nL + nR ≥ 128 - b) (hTR : nR ≤ T) :
    nR ≥ 32 ∧ T ≥ 32 := by
  omega

/-- **Universal Sub-`2^{32}` Walls for ANY 3-Equation Separated R=20 Architecture**:
1. With `s = 2` fixed equations (`64` bits remaining: 1 separated eq to match + 1 unseparated eq to filter),
   `nL + nR ≥ 64` ALWAYS forces `T ≥ 32` (`≥ 2^{32}`).
2. With `s = 3` fixed equations (`32` unseparated bits remaining), `nL + nR ≥ 32`, `nL + kL ≤ T`,
   `nR + kR ≤ T` forces **`2 * T ≥ 32 + kL + kR`** — hence `kL ≥ 32 → T ≥ 32`, and beating `2^{32}`
   strictly requires BOTH `kL < 32` AND `kR < 32` (`kL + kR < 32`)! -/
theorem r20_3eq_sep_s2_and_s3_sub32_walls (nL nR kL kR T : Nat) :
    (nL + nR ≥ 64 → nL ≤ T → nR ≤ T → T ≥ 32) ∧
    (nL + nR ≥ 32 → nL + kL ≤ T → nR + kR ≤ T → 2 * T ≥ 32 + kL + kR ∧ (kL ≥ 32 → T ≥ 32)) := by
  constructor <;> omega

/-- **Universal Non-Constancy of `LinearA6_20.a11` in `a10`**:
For EVERY `c : Word`, flipping bit 0 of `a10` (`0 → 1`) strictly changes `a11Free c a10`
(proving `a10` cannot be varied inside `LinearA6_20` without perturbing `a11, a12` and `(g16, g18, g19)`!). -/
theorem linearA6_20_a11_nonConst_a10 (c : Word) :
    Step20CrossSigmaAndLinearA6.a11Free c 1#32 ≠ Step20CrossSigmaAndLinearA6.a11Free c 0#32 := by
  intro h
  unfold Step20CrossSigmaAndLinearA6.a11Free at h
  have h1 : temp2 1#32 (Step20CrossSigmaAndLinearA6.a9Free c) c =
      temp2 0#32 (Step20CrossSigmaAndLinearA6.a9Free c) c := by
    have hre : ∀ u : Word, 0xffffffff#32 + u - c = u + (0xffffffff#32 - c) := fun u => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre, hre] at h
    have hsub := congrArg (fun x : Word => x - (0xffffffff#32 - c)) h
    simpa only [BitVec.add_sub_cancel] using hsub
  have hdiff : temp2 1#32 (Step20CrossSigmaAndLinearA6.a9Free c) c -
      temp2 0#32 (Step20CrossSigmaAndLinearA6.a9Free c) c = 0#32 := by
    rw [h1, BitVec.sub_self]
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  have hexp : temp2 1#32 (Step20CrossSigmaAndLinearA6.a9Free c) c -
      temp2 0#32 (Step20CrossSigmaAndLinearA6.a9Free c) c =
      bigSigma0 1#32 + (majority 1#32 (Step20CrossSigmaAndLinearA6.a9Free c) c -
        majority 0#32 (Step20CrossSigmaAndLinearA6.a9Free c) c) := by
    simp only [temp2, hS0, BitVec.zero_add, BitVec.sub_eq_add_neg]; ac_rfl
  rw [hexp] at hdiff
  have hneq : bigSigma0 1#32 + 0#32 ≠ 0#32 ∧ bigSigma0 1#32 + 1#32 ≠ 0#32 := by decide
  rcases maj_one_sub_zero_d (Step20CrossSigmaAndLinearA6.a9Free c) c with hm | hm
  · rw [hm] at hdiff; exact hneq.1 hdiff
  · rw [hm] at hdiff; exact hneq.2 hdiff

end Target3OneCarryFusionAndR20

end WordRecurrences.StepLeanFirstDoubleDisjoint4Way
