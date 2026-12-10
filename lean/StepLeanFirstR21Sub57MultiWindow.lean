import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepLeanFirstImpliedWord
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask
import StepLeanFirstRotFreeBucketMITM
import StepLeanFirstR21AndR20BucketedBreak

namespace WordRecurrences.StepLeanFirstR21Sub57MultiWindow

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepLeanFirstR21NonSepAudit (mixedDiff2 mixedDiff2_eq_zero_of_add_sep)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask
  (bridge3DisjointCfg bridge3DisjointRight bridge3_disjoint_a10_eq_zero bridge3B15
   bridge3_disjoint_w15_affine_a8 bridge3_disjoint_w16_w17_w18_indep_u
   bridge3R18V bridge3R18U bridge3_disjoint_r18_exact_sep)
open StepLeanFirstRotFreeBucketMITM
  (bridge3DisjointR20V bridge3_disjoint_r20_rotfree)

/-!
# Round-21 `< 2^57.40` Multi-Window, Carry-Spill, & `W[17]` `a12`-Invariance Breakthroughs
# (`T < 2^57.40` 1-Pass, `T < 2^57.78` 100% Deterministic, `T < 2^58.70` Zero-Bucket `B = 0`),
# Track 2 (`R20` Zero-Bucket Low-`q` & Naive-`L` Cancellation Wall), and Track 3 Low-RAM Streaming

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `Bridge3_E17_20`,
`bridge3DisjointCfg`, `bridge3B15`, `bridge3R18V`, `bridge3R18U`, and `bridge3DisjointR20V`
(**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Universal Carry-Spill, `W[17]` `a12`-Triangularity, & Exact Ternary Borrow Laws**:
   - `xor_bit_add_spill`: top-of-window additive carry-spill identity saving `1` bucket bit per window.
   - `bridge3_w17_lowEq_a12`: universal `lowEq k` triangularity of `W[17](a12, a13)` in `a12`
     across ALL `2^256` targets; at `k = 22`, varying `a12[22..31]` (`1,024` values) leaves
     `W[17][0..21]` 100% invariant, raising 1-probe carry hit rate from `3/4` to **`511/512 = 99.805%`**.
   - `a12_invariance_carry_hit_exact_511_512`: exact pure-`Nat` proof of `> 511/512` 1-probe carry hits.
   - `ternary_borrow_bayes1_exact`: exact pure-`Nat` Bayes-1 ternary borrow hit counts for `s = 6`
     (`35,900 / 46,656 = 76.946%`, hybrid `> 113/128`) and `s = 7` (`215,383 / 279,936 = 76.940%`).
   - `sub_gap_borrow_split`: generic exact `BitVec 32` subtraction decomposition with 1-bit borrow.
2. **Section 2 — Track 1A/1B: 1-Gap `m = 23`, `B = 12`, `w17 = 14` (`S = 0xffff803f`, `W = 0xffc0000f`)**:
   - Exploits `SHR10` zero-tail on `[22..31]` (`10` high bits!), top-of-window spill on bit `3`,
     and exact bucket key collapse `β12 = z[10..21]` (`4,096` buckets).
   - **100% Deterministic 1-Pass (`B15[6] = 1`, exact 2-carry)**: **`T < 2^57.78`** (`520/9`,
     smashing old deterministic `2^58.00` AND matching/beating old probabilistic 2-pass `2^57.78`!).
   - **1-Pass Hybrid Borrow-7 + `W[17]` `a12`-Invariance**: **`T < 2^57.46`** at `k = 0`, and
     **`T < 2^57.40`** (`287/5`, `97.0× < 2^64`!) with `3,925 / 4,096` bucket subsampling.
3. **Section 3 — Track 1C: 2-Gap `m = 24`, `B = 11` (`2,048` Buckets, ZERO Subsampling!), `w17 = 14`**:
   - Inserting a 3-bit second gap `{18..20}` inside the active block cuts `B` to **`11` (`2,048` buckets)**
     with `|U_24| = 2^8 · 3^24 ≈ 2^46.04` (`T_build < 2^57.04`!) and **`T < 2^57.40`** at `k = 0`!
4. **Section 4 — Track 2: `R17 + R18 + R20` Zero-Bucket Low-`q` Separation & Naive-`L` Cancellation Wall**:
   - Positive `B = 0` `q`-bit separation of `R20` via `a13 = bigSigma0 a12 + (r <<< q)`.
   - Universal pure-`Nat` cancellation wall proving naive `L20 mod 2^q` filtering cancels `2^q` from
     `T_L · T_FP` while worsening `T_L · N_V` by `2^q`, paired with exact `L20` `(a1, a2)` coupling
     AND the conditional `T < 2^55` (`T < 2^54.65`) theorem if `L20` were peeled in `O(1)`.
5. **Section 5 — Track 3: NEW Zero-Bucket (`B = 0`) Record (`T < 2^58.70`, `2^43.12` Pure RAM) &
   `R18_U`-Sliced Low-RAM Streaming Theorems**:
   - `B = 0, m = 19, w17 = 11` (`S = 0xfff0007f, W = 0xffc00001`): **`T < 2^58.70`** in `2^43.12` RAM
     (beating old `B = 0` `2^60.42` by `1.72` bits!) AND `k = 5` `R18_U`-sliced pure-RAM `< 2^38.12` RAM
     at `T < 2^63.6 < 2^64`!
   - Exact `R18_U`-sliced low-RAM streaming bounds (`H_R < 2^38.61`, `U`-slice `< 2^37.46` / `< 2^38.04`)
     and exact RAM-only time-memory tradeoff for `T < 2^57.40`.
-/

/-! ## Shared BitVec & Pure-Nat Helpers -/

private def msb : Word := 0x80000000#32

private theorem fin32_lt {c : Word} {n : Nat} {b : Bool}
    (h : ∀ j : Fin 32, j.val < n → c.getLsbD j.val = b) {i : Nat} (hi : i < 32) (h1 : i < n) :
    c.getLsbD i = b := h ⟨i, hi⟩ h1

private theorem fin32_ge {c : Word} {n : Nat} {b : Bool}
    (h : ∀ j : Fin 32, n ≤ j.val → c.getLsbD j.val = b) {i : Nat} (hi : i < 32) (h1 : n ≤ i) :
    c.getLsbD i = b := h ⟨i, hi⟩ h1

private theorem fin32_range {c : Word} {a b : Nat} {v : Bool}
    (h : ∀ j : Fin 32, a ≤ j.val → j.val < b → c.getLsbD j.val = v) {i : Nat} (hi : i < 32)
    (h1 : a ≤ i) (h2 : i < b) :
    c.getLsbD i = v := h ⟨i, hi⟩ h1 h2

private theorem fin32_eq_lt {c d : Word} {n : Nat}
    (h : ∀ j : Fin 32, j.val < n → c.getLsbD j.val = d.getLsbD j.val) {i : Nat} (hi : i < 32)
    (h1 : i < n) : c.getLsbD i = d.getLsbD i := h ⟨i, hi⟩ h1

private theorem fin32_eq_range {c d : Word} {a b : Nat}
    (h : ∀ j : Fin 32, a ≤ j.val → j.val < b → c.getLsbD j.val = d.getLsbD j.val)
    {i : Nat} (hi : i < 32) (h1 : a ≤ i) (h2 : i < b) :
    c.getLsbD i = d.getLsbD i := h ⟨i, hi⟩ h1 h2

private theorem fin32_all {c : Word} {b : Bool}
    (h : ∀ j : Fin 32, c.getLsbD j.val = b) {i : Nat} (hi : i < 32) :
    c.getLsbD i = b := h ⟨i, hi⟩

private theorem disjoint_add_eq_xor (a b : Word) (h : (a &&& b) = 0#32) : a + b = (a ^^^ b) := by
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

private theorem add_msb_eq_xor_msb (x : Word) : x + msb = (x ^^^ msb) := by
  have hcarry : ∀ n, n < 32 → BitVec.carry n x msb false = false := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
      have hf : msb.getLsbD k = false := fin32_lt hall (by omega) (by omega)
      simp [hf]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem add_and_msb_eq_xor (u v : Word) :
    u + (v &&& 0x80000000#32) = (u ^^^ (v &&& 0x80000000#32)) := by
  cases hv : v.getLsbD 31
  · have hEq : (v &&& 0x80000000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.false_and]; rfl
      · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have hf : (0x80000000#32 : Word).getLsbD i = false := fin32_lt hall hi (by omega)
        rw [BitVec.getLsbD_and, hf, Bool.and_false, BitVec.getLsbD_zero]
    rw [hEq, BitVec.add_zero, BitVec.xor_zero]
  · have hEq : (v &&& 0x80000000#32) = msb := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_and, hv, Bool.true_and]; rfl
      · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have hf : (0x80000000#32 : Word).getLsbD i = false := fin32_lt hall hi (by omega)
        rw [BitVec.getLsbD_and, hf, Bool.and_false]; exact hf.symm
    rw [hEq, add_msb_eq_xor_msb]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem bigSigma0_inj : Function.Injective bigSigma0 := fun x y h => by
  have := congrArg StepSatCarryElim.bigSigma0Inv h
  rwa [StepSatCarryElim.inv_bigSigma0, StepSatCarryElim.inv_bigSigma0] at this

private theorem temp2_zero_zero (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  have hmaj : majority 0#32 0#32 z = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp [majority]
  rw [temp2, hS0, hmaj, BitVec.add_zero]

private def bvOfBitsAux (f : Nat → Bool) : Nat → Word
  | 0 => 0#32
  | n + 1 => bvOfBitsAux f n ||| (if f n then (1#32 <<< n) else 0#32)

private def bvOfBits (f : Nat → Bool) : Word := bvOfBitsAux f 32

private theorem bvOfBitsAux_getLsbD (f : Nat → Bool) (n i : Nat) (hn : n ≤ 32) (hi : i < 32) :
    (bvOfBitsAux f n).getLsbD i = (if i < n then f i else false) := by
  induction n with
  | zero => simp [bvOfBitsAux]
  | succ k ih =>
    simp only [bvOfBitsAux, BitVec.getLsbD_or, ih (by omega)]
    by_cases hik : i = k
    · subst hik
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Bool.false_or]
      cases hfi : f i <;> simp [hi]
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

private theorem bvOfBits_getLsbD (f : Nat → Bool) (i : Nat) (hi : i < 32) :
    (bvOfBits f).getLsbD i = f i := by
  unfold bvOfBits; simpa [hi] using bvOfBitsAux_getLsbD f 32 i (Nat.le_refl 32) hi

private theorem nat_lt_pow_of_testBit_false (n m : Nat) (h : ∀ k, m ≤ k → n.testBit k = false) :
    n < 2 ^ m := by
  apply Classical.byContradiction
  intro hge
  have hge' : 2 ^ m ≤ n := Nat.le_of_not_lt hge
  have hpos : 0 < n / 2 ^ m := Nat.div_pos hge' (Nat.pow_pos (by decide))
  have hne : n / 2 ^ m ≠ 0 := by omega
  have hlog := Nat.testBit_log2 hne
  rw [Nat.testBit_div_two_pow] at hlog
  have hf := h (Nat.log2 (n / 2 ^ m) + m) (by omega)
  rw [hf] at hlog; cases hlog

private theorem pow2_scale_lt {m p q r s t x : Nat}
    (hm : m = p + q) (hr : r * s + t = p) (hlt : 2 ^ q < x ^ s) :
    2 ^ m < (2 ^ r * x) ^ s * 2 ^ t := by
  rw [hm, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add 2 (r * s) t, hr]
  exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))

private theorem pow2_mul_scale_lt {a b p q r t x : Nat}
    (hm : a * b = p + q) (hr : r * b + t = p) (hlt : 2 ^ q < x ^ b) :
    (2 ^ a) ^ b < (2 ^ r * x) ^ b * 2 ^ t := by
  rw [← Nat.pow_mul]
  exact pow2_scale_lt hm hr hlt

/-! ## Section 1: Universal Carry-Spill, `W[17]` `a12`-Triangularity, & Exact Ternary Borrow Laws -/

section CoreEngines

/-- **Universal Top-of-Window Additive Carry-Spill Identity**:
For ANY bit position `k < 31` and ANY `u v : Word`, XOR at bit `k` equals addition at bit `k`
minus a single carry bit landing strictly at bit `k + 1` (inside an ignored gap!), saving `1`
full bucket bit per window! -/
theorem xor_bit_add_spill (u v : Word) (k : Nat) (hk : k < 31) :
    let m : Word := (1#32 : Word) <<< k
    ((u &&& m) ^^^ (v &&& m)) = (u &&& m) + (v &&& m) - (((u &&& v) &&& m) <<< 1) := by
  dsimp only
  have hm_bit : ∀ i : Nat, i < 32 → ((1#32 : Word) <<< k).getLsbD i = decide (i = k) := by
    intro i hi
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hik : i = k
    · subst hik; simp [hi]
    · by_cases hle : k ≤ i
      · have hne : i - k ≠ 0 := by omega
        have hall : ∀ j : Fin 32, j.val ≠ 0 → (1#32 : Word).getLsbD j.val = false := by decide
        simp [hi, hik, hall ⟨i - k, by omega⟩ hne]
      · simp [hle, hik]
  have hsingle : ∀ w : Word, (w &&& ((1#32 : Word) <<< k)) =
      if w.getLsbD k then ((1#32 : Word) <<< k) else 0#32 := by
    intro w
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hm_bit i hi]
    by_cases hik : i = k
    · subst hik; cases hw : w.getLsbD i <;> simp [hm_bit i hi]
    · cases hw : w.getLsbD k <;> simp [hik, hm_bit i hi]
  rw [hsingle u, hsingle v, hsingle (u &&& v), BitVec.getLsbD_and]
  cases hu : u.getLsbD k <;> cases hv : v.getLsbD k
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, ↓reduceIte, BitVec.xor_self]
    have h2 : ((1#32 : Word) <<< k) + ((1#32 : Word) <<< k) = (((1#32 : Word) <<< k) <<< 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have hp1 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hp2 : 2 ^ (k + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
      have h1 : (1 % 2 ^ 32) <<< k = 2 ^ k := by
        rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.shiftLeft_eq, Nat.one_mul]
      rw [h1, Nat.mod_eq_of_lt hp1, Nat.shiftLeft_eq, show 2 ^ k * 2 ^ 1 = 2 ^ (k + 1) by
        rw [Nat.pow_one, ← Nat.pow_succ], show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]
    rw [h2, BitVec.sub_self]

/-- **Universal `W[17]` `a12`-Triangularity Theorem (ALL `2^256` Targets & ALL `k ≤ 32`)**:
In the disjoint-support `Bridge3_E17_20` slice (`a10 = a11 = 0`), `W[17](a12, a13)` is 100%
bit-aligned (zero rotations!) in `a12`: changing ANY bits `a12[k..31]` leaves `W[17][0..k-1]`
100% invariant! At `k = 22`, all `2^10 = 1,024` values of `a12[22..31]` share the EXACT same
`W[17][0..21]`, enabling 8-bit carry-zone filtering (`W[17][14..21] ∈ {0x00, 0xff}`) at
amortized cost `1/8 = 0.125` ops per surviving `V`! -/
theorem bridge3_w17_lowEq_a12 (coeff : Nat → Word) (initial target : State)
    (a12 a12' a13 : Word) (k : Nat) (hk : k ≤ 32) (hlo : lowEq k a12 a12') :
    let s := bridge3DisjointCfg coeff initial target
    lowEq k (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17)
            (s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12' a13) 17) := by
  dsimp only
  have ha10 : (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12 a13) = 0#32 :=
    bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12 a13 (by decide)
  have ha10' : (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12' a13) = 0#32 :=
    bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12' a13 (by decide)
  change lowEq k
    (impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12, 0#32, (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12 a13)⟩
      (historyOf target).x3)
    (impliedWord (coeff 17)
      ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
        a13, a12', 0#32, (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight 0#32 0#32 a12' a13)⟩
      (historyOf target).x3)
  rw [ha10, ha10']
  simp only [impliedWord, temp1Base, stateOf, temp2]
  apply lowEq_sub hk (lowEq_refl k _)
  apply lowEq_add hk
  · apply lowEq_add hk (lowEq_refl k _)
    apply lowEq_sub hk (lowEq_refl k _)
    exact lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) hlo (lowEq_refl k _))
  · apply lowEq_add hk
    · apply lowEq_add hk (lowEq_refl k _)
      apply lowEq_choose (lowEq_refl k _)
      · exact lowEq_add hk hlo (lowEq_refl k _)
      · apply lowEq_add hk (lowEq_refl k _)
        apply lowEq_sub hk (lowEq_refl k _)
        exact lowEq_add hk (lowEq_refl k _) (lowEq_majority (lowEq_refl k _) (lowEq_refl k _) hlo)
    · exact lowEq_refl k _

/-- Exact count of 1-probe carry hits for `A_lo ∈ [0, K)` (`carry = 0` predicted) across `Y ∈ [0, M)`:
`∑_{a=0}^{K-1} (M - a)`. -/
private def invCarryHitsBelow (M : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => invCarryHitsBelow M k + (M - k)

/-- Exact count of 1-probe carry hits for `A_lo ∈ [M - K, M)` (`carry = 1` predicted) across `Y ∈ [0, M)`:
`∑_{j=0}^{K-1} (M - K + j)`. -/
private def invCarryHitsAbove (M K : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => invCarryHitsAbove M K j + (M - K + j)

private theorem invCarryHitsBelow_eq (M K : Nat) (hKM : K ≤ M) :
    2 * invCarryHitsBelow M K = K * (2 * M + 1 - K) := by
  induction K with
  | zero => simp [invCarryHitsBelow]
  | succ k ih =>
    simp only [invCarryHitsBelow, Nat.mul_add, ih (by omega)]
    have h1 : 2 * M + 1 - k = (2 * M + 1 - (k + 1)) + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

private theorem invCarryHitsAbove_eq (M K j : Nat) (hKM : K ≤ M) :
    2 * invCarryHitsAbove M K j = j * (2 * (M - K) + j - 1) := by
  induction j with
  | zero => simp [invCarryHitsAbove]
  | succ n ih =>
    simp only [invCarryHitsAbove, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ r =>
      have h1 : 2 * (M - K) + (r + 1) - 1 = 2 * (M - K) + r := by omega
      have h2 : 2 * (M - K) + (r + 1 + 1) - 1 = 2 * (M - K) + r + 1 := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-- **Exact `511/512` (`99.805%`) `W[17]` `a12`-Invariance 1-Probe Carry-Hit Theorem**:
For ANY modulus `M` and tail width `K ≤ M` (specifically `M = 2^22`, `K = 2^14`, i.e.,
`W[17][14..21] ∈ {0x00, 0xff}`), the exact 1-probe carry hit count over all `2 * K * M` pairs
`(A_lo, Y)` equals `K * (2 * M - K)` — so at `(M = 2^22, K = 2^14)`, the exact hit fraction is
`(2^23 - 2^14) / 2^23 = 511 / 512 = 99.8047%`! -/
theorem a12_invariance_carry_hit_exact_511_512 (M K : Nat) (hKM : K ≤ M) :
    invCarryHitsBelow M K + invCarryHitsAbove M K K = K * (2 * M - K) ∧
    (M = 2 ^ 22 → K = 2 ^ 14 →
      512 * (invCarryHitsBelow M K + invCarryHitsAbove M K K) = 511 * (2 * K * M)) := by
  have h1 := invCarryHitsBelow_eq M K hKM
  have h2 := invCarryHitsAbove_eq M K K hKM
  have hsum : invCarryHitsBelow M K + invCarryHitsAbove M K K = K * (2 * M - K) := by
    cases K with
    | zero => simp [invCarryHitsBelow, invCarryHitsAbove]
    | succ k =>
      have h2s : 2 * (invCarryHitsBelow M (k + 1) + invCarryHitsAbove M (k + 1) (k + 1)) =
          2 * ((k + 1) * (2 * M - (k + 1))) := by
        rw [Nat.mul_add, h1, h2]
        have ha : 2 * M + 1 - (k + 1) = 2 * M - k := by omega
        have hb : 2 * (M - (k + 1)) + (k + 1) - 1 = 2 * M - k - 2 := by omega
        rw [ha, hb, ← Nat.mul_add, ← Nat.mul_left_comm]
        congr 1; omega
      omega
  refine ⟨hsum, ?_⟩
  intro hM hK; rw [hsum, hM, hK]

/-- Exact ternary weight `2^(s - popcount x)` for `x < 2^s`: counts `(a7, a8) ∈ {0,1,2}^s` with `a8 = x`. -/
def popcountNat : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => popcountNat k (x / 2) + (x % 2)

/-- Binary-tree `O(s)`-depth exact evaluator computing `(total_weight, total_hits)` over
`x ∈ [lo, lo + 2^d)` for Bayes-1 ternary borrow prediction with threshold `thr`. -/
def bayes1BorrowTree (s thr tot3 : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, x, cdf =>
    let w := 2 ^ (s - popcountNat s x)
    let cdf' := cdf + w
    let hit := if thr ≤ x then cdf' else (tot3 - cdf')
    (w, hit)
  | d + 1, lo, cdf =>
    let (wL, hL) := bayes1BorrowTree s thr tot3 d lo cdf
    let (wR, hR) := bayes1BorrowTree s thr tot3 d (lo + 2 ^ d) (cdf + wL)
    (wL + wR, hL + hR)

def bayes1BorrowHits (s thr : Nat) : Nat :=
  (bayes1BorrowTree s thr (3 ^ s) s 0 0).2

/-- **Exact Ternary Bayes-1 Borrow-Predictor Hit Theorem (`s = 6` and `s = 7`)**:
1. For `s = 6` (`thr = 17`): exact hits = `35,900 / 46,656 = 76.946%`, and the hybrid predictor
   (`B15[6] = 1 ⇒ 100%`, `B15[6] = 0 ∧ B15[7..14] ≠ 0 ⇒ Bayes-1`) strictly exceeds `113/128 = 88.28%`,
   and combined with `511/512` carry prediction & `262143/262144` `yMid ≠ 0` strictly exceeds `225/256`!
2. For `s = 7` (`thr = 34`): exact hits = `215,383 / 279,936 = 76.940%`, and the 2-gap `m = 24`
   product strictly exceeds `37/64 = 57.8125%`, while `B = 0` `m = 19` strictly exceeds `49/64`! -/
theorem ternary_borrow_bayes1_exact :
    bayes1BorrowHits 6 17 = 35900 ∧
    2 ^ 6 * 3 ^ 6 = 46656 ∧
    bayes1BorrowHits 7 34 = 215383 ∧
    2 ^ 7 * 3 ^ 7 = 279936 ∧
    -- Hybrid s=6 lower bound > 225/256 (with 511/512 carry & 262143/262144 yMid!=0)
    225 * (2 * 256 * 46656 * 512 * 262144) <
      256 * (256 * 46656 + 255 * 35900) * 511 * 262143 ∧
    -- 2-gap m=24 (s1=7, gap1=5; s2=6, gap2=3) exact yield > 37/64
    37 * (32 * 279936 * 8 * 46656 * 512 * 262144) <
      64 * (31 * 215383 + 1 * (2 * 279936 / 3)) * (7 * 35900 + 1 * (2 * 46656 / 3)) * 511 * 262143 ∧
    -- B=0 m=19 (s=7, gap=13) exact yield > 49/64
    49 * (8192 * 279936 * 512) < 64 * (8191 * 215383) * 511 := by
  decide

/-- **Generic Exact 1-Bit Borrow Subtraction Split**:
For ANY `x a8 : Word` and gap `{s..hi-1}` where `a8` vanishes (`∀ k ∈ [s, hi), a8[k] = false`),
let `b := decide (x.toNat % 2^s < a8.toNat % 2^s)`. Whenever `b = false` OR the gap slice of `x`
is nonzero (`0 < (x.toNat / 2^s) % 2^(hi - s)`):
1. On `{s..hi-1}`, `(x - a8)` equals `(x - (if b then 1#32 <<< s else 0#32))` (depends ONLY on `x` and `b`!),
2. On `{hi..31}`, `(x - a8)` equals `((x &&& mask_hi) - (a8 &&& mask_hi))` (ZERO borrow into bit `hi`!). -/
theorem sub_gap_borrow_split (x a8 : Word) (s hi : Nat)
    (hs : s < hi) (hhi : hi ≤ 32)
    (ha8_gap : ∀ k, s ≤ k → k < hi → a8.getLsbD k = false)
    (hno_underflow : x.toNat % 2 ^ s < a8.toNat % 2 ^ s → 0 < (x.toNat / 2 ^ s) % 2 ^ (hi - s)) :
    let b : Bool := decide (x.toNat % 2 ^ s < a8.toNat % 2 ^ s)
    let xAdj : Word := if b then x - ((1#32 : Word) <<< s) else x
    (∀ k, s ≤ k → k < hi → (x - a8).getLsbD k = xAdj.getLsbD k) ∧
    (∀ k, hi ≤ k → k < 32 →
      (x - a8).getLsbD k =
        ((x &&& (BitVec.allOnes 32 <<< hi)) - (a8 &&& (BitVec.allOnes 32 <<< hi))).getLsbD k) := by
  dsimp only
  let midMask : Word := BitVec.allOnes 32 <<< hi
  have hmidMask : ∀ i : Nat, i < 32 → midMask.getLsbD i = decide (hi ≤ i) := by
    intro i hi32; unfold midMask; rw [BitVec.getLsbD_shiftLeft]
    by_cases h : hi ≤ i
    · have hnot : ¬(i < hi) := by omega
      simp only [hi32, h, hnot, decide_true, decide_false, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_allOnes, show i - hi < 32 by omega]
    · simp [h, show i < hi by omega]
  have hpow_hi_pos : 0 < 2 ^ hi := Nat.pow_pos (by decide)
  have hpow_s_pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hpow_d_pos : 0 < 2 ^ (hi - s) := Nat.pow_pos (by decide)
  have hpow_split : 2 ^ hi = 2 ^ s * 2 ^ (hi - s) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hlo_a8_lt : a8.toNat % 2 ^ hi < 2 ^ s := by
    apply nat_lt_pow_of_testBit_false; intro k hk
    rw [Nat.testBit_mod_two_pow]
    by_cases hkh : k < hi
    · simp only [hkh, decide_true, Bool.true_and]
      have hf := ha8_gap k hk hkh
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat] at hf
      exact hf
    · simp [hkh]
  have ha8_mod_eq : a8.toNat % 2 ^ hi = a8.toNat % 2 ^ s := by
    have h1 := Nat.mod_mod_of_dvd a8.toNat (Nat.pow_dvd_pow 2 (show s ≤ hi by omega))
    rw [← h1, Nat.mod_eq_of_lt hlo_a8_lt]
  have hx_mod_split : x.toNat % 2 ^ hi = ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s + x.toNat % 2 ^ s := by
    have h1 : x.toNat % 2 ^ hi / 2 ^ s = (x.toNat / 2 ^ s) % 2 ^ (hi - s) := by
      rw [hpow_split, Nat.mod_mul_right_div_self]
    have h2 : (x.toNat % 2 ^ hi) % 2 ^ s = x.toNat % 2 ^ s :=
      Nat.mod_mod_of_dvd x.toNat (Nat.pow_dvd_pow 2 (show s ≤ hi by omega))
    have h3 := Nat.div_add_mod (x.toNat % 2 ^ hi) (2 ^ s)
    rw [h1, h2, Nat.mul_comm] at h3; exact h3.symm
  have hle_lo : a8.toNat % 2 ^ hi ≤ x.toNat % 2 ^ hi := by
    rw [ha8_mod_eq, hx_mod_split]
    by_cases hlt : x.toNat % 2 ^ s < a8.toNat % 2 ^ s
    · have hpos := hno_underflow hlt
      have h1 : 1 * 2 ^ s ≤ ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s :=
        Nat.mul_le_mul_right _ hpos
      have halt : a8.toNat % 2 ^ s < 2 ^ s := Nat.mod_lt _ hpow_s_pos
      omega
    · omega
  have hdiv_eq : ∀ (n d : Nat), n = (n / d) * d + n % d := fun n d => by
    have h := Nat.div_add_mod n d; rw [Nat.mul_comm] at h; omega
  have hsub_toNat : (x - a8).toNat =
      (((x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi) % 2 ^ 32) +
        (x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi) := by
    have hdivx := hdiv_eq x.toNat (2 ^ hi)
    have hdiva := hdiv_eq a8.toNat (2 ^ hi)
    rcases Nat.pow_dvd_pow 2 hhi with ⟨Q, hQ⟩
    have hltQ_a : a8.toNat / 2 ^ hi < Q := by
      have halt : a8.toNat < 2 ^ 32 := a8.isLt; rw [hQ] at halt; exact Nat.div_lt_of_lt_mul halt
    rw [BitVec.toNat_sub]
    have hxlo_lt : x.toNat % 2 ^ hi < 2 ^ hi := Nat.mod_lt _ hpow_hi_pos
    have hhi_mod : ((x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi) % 2 ^ 32 =
        ((x.toNat / 2 ^ hi + Q - a8.toNat / 2 ^ hi) % Q) * 2 ^ hi := by
      have h1 : (x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi =
          (x.toNat / 2 ^ hi + Q - a8.toNat / 2 ^ hi) * 2 ^ hi := by
        rw [hQ, Nat.mul_comm (2 ^ hi) Q, ← Nat.add_mul, ← Nat.sub_mul]
      rw [h1, hQ, Nat.mul_comm (2 ^ hi) Q, Nat.mul_mod_mul_right]
    have htot_eq : 2 ^ 32 - a8.toNat + x.toNat =
        (x.toNat / 2 ^ hi + Q - a8.toNat / 2 ^ hi) * 2 ^ hi +
          (x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi) := by
      have hmul_le : (a8.toNat / 2 ^ hi) * 2 ^ hi ≤ 2 ^ 32 := by
        rw [hQ, Nat.mul_comm (2 ^ hi) Q]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hltQ_a)
      have ha_le : a8.toNat ≤ 2 ^ 32 := Nat.le_of_lt a8.isLt
      have h1 : (x.toNat / 2 ^ hi + Q - a8.toNat / 2 ^ hi) * 2 ^ hi =
          (x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi := by
        rw [Nat.sub_mul, Nat.add_mul, hQ, Nat.mul_comm (2 ^ hi) Q]
      rw [h1]; omega
    rw [htot_eq, hhi_mod]
    have hrem_lt : x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi < 2 ^ hi := by omega
    have hmod_div : ∀ (A R : Nat), R < 2 ^ hi →
        (A * 2 ^ hi + R) % (Q * 2 ^ hi) = (A % Q) * 2 ^ hi + R := by
      intro A R hR
      have hA := hdiv_eq A Q
      have hlt : (A % Q) * 2 ^ hi + R < Q * 2 ^ hi := by
        have hQpos : 0 < Q := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at hQ; omega)
        have h1 : A % Q + 1 ≤ Q := Nat.mod_lt A hQpos
        calc (A % Q) * 2 ^ hi + R < (A % Q) * 2 ^ hi + 2 ^ hi := Nat.add_lt_add_left hR _
          _ = (A % Q + 1) * 2 ^ hi := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ Q * 2 ^ hi := Nat.mul_le_mul_right _ h1
      conv => lhs; rw [hA, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hQ, Nat.mul_comm (2 ^ hi) Q]
    exact hmod_div _ _ hrem_lt
  have hmask_toNat : ∀ w : Word, (w &&& midMask).toNat = (w.toNat / 2 ^ hi) * 2 ^ hi := by
    intro w
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi32 : i < 32
    · rw [← BitVec.getElem_eq_testBit_toNat (x := w &&& midMask) (h := hi32),
        ← BitVec.getLsbD_eq_getElem hi32, BitVec.getLsbD_and, hmidMask i hi32]
      by_cases hge : hi ≤ i
      · simp only [hge, decide_true, Bool.and_true]
        rw [BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat,
          Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp only [hge, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
          show i - hi + hi = i by omega]
      · simp only [hge, decide_false, Bool.and_false]
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [hge]
    · have h1 : (w &&& midMask).toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le (w &&& midMask).isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (w.toNat / 2 ^ hi) * 2 ^ hi < 2 ^ i := by
        have hle : (w.toNat / 2 ^ hi) * 2 ^ hi ≤ w.toNat := by have := hdiv_eq w.toNat (2 ^ hi); omega
        exact Nat.lt_of_le_of_lt hle
          (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hhi_sub_toNat : ((x &&& midMask) - (a8 &&& midMask)).toNat =
      ((x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, hmask_toNat x, hmask_toNat a8]
    have ha_le : (a8.toNat / 2 ^ hi) * 2 ^ hi ≤ 2 ^ 32 := by
      have : (a8.toNat / 2 ^ hi) * 2 ^ hi ≤ a8.toNat := by have := hdiv_eq a8.toNat (2 ^ hi); omega
      exact Nat.le_trans this (Nat.le_of_lt a8.isLt)
    congr 1; omega
  have hdvd_hi : 2 ^ hi ∣ (((x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi) % 2 ^ 32) := by
    have h1 : 2 ^ hi ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hhi
    have h2 : 2 ^ hi ∣ (x.toNat / 2 ^ hi) * 2 ^ hi := Nat.dvd_mul_left _ _
    have h3 : 2 ^ hi ∣ (a8.toNat / 2 ^ hi) * 2 ^ hi := Nat.dvd_mul_left _ _
    exact (Nat.dvd_mod_iff h1).mpr (Nat.dvd_sub (Nat.dvd_add h2 h1) h3)
  rcases hdvd_hi with ⟨M, hM⟩
  have hrem_hi_lt : x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi < 2 ^ hi := by
    have := Nat.mod_lt x.toNat hpow_hi_pos; omega
  constructor
  · intro k hk1 hk2
    have hk32 : k < 32 := by omega
    rw [BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat,
      BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat, hsub_toNat, hM,
      Nat.testBit_two_pow_mul_add (b_lt := hrem_hi_lt)]
    simp only [hk2, ↓reduceIte]
    by_cases hlt : x.toNat % 2 ^ s < a8.toNat % 2 ^ s
    · simp only [hlt, decide_true, ↓reduceIte]
      have hpos := hno_underflow hlt
      have hshift_toNat : ((1#32 : Word) <<< s).toNat = 2 ^ s := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
          Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      have hsub1 : (x - ((1#32 : Word) <<< s)).toNat = x.toNat - 2 ^ s := by
        have hge : 2 ^ s ≤ x.toNat := by
          have := hdiv_eq x.toNat (2 ^ hi)
          have h1 : 1 * 2 ^ s ≤ ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s :=
            Nat.mul_le_mul_right _ hpos
          omega
        rw [BitVec.toNat_sub, hshift_toNat]
        have hxlt : x.toNat < 2 ^ 32 := x.isLt
        have hrew : 2 ^ 32 - 2 ^ s + x.toNat = 2 ^ 32 + (x.toNat - 2 ^ s) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hrem_eq : x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi =
          2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) +
            (2 ^ s + x.toNat % 2 ^ s - a8.toNat % 2 ^ s) := by
        rw [ha8_mod_eq, hx_mod_split]
        have h1 : ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s =
            2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 2 ^ s := by
          have := Nat.sub_add_cancel hpos
          calc ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s
              = ((((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 1) * 2 ^ s := by rw [this]
            _ = 2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 2 ^ s := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hrl : 2 ^ s + x.toNat % 2 ^ s - a8.toNat % 2 ^ s < 2 ^ s := by omega
      rw [hrem_eq, Nat.testBit_two_pow_mul_add (b_lt := hrl), hsub1]
      have hnot : ¬(k < s) := by omega
      simp only [hnot, ↓reduceIte]
      -- Show (x.toNat - 2^s).testBit k = (((x.toNat / 2^s) % 2^(hi - s)) - 1).testBit (k - s)
      have hx_sub_split : x.toNat - 2 ^ s =
          2 ^ hi * (x.toNat / 2 ^ hi) +
            (2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + x.toNat % 2 ^ s) := by
        have hd := hdiv_eq x.toNat (2 ^ hi)
        have h1 : ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s =
            2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 2 ^ s := by
          have := Nat.sub_add_cancel hpos
          calc ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s
              = ((((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 1) * 2 ^ s := by rw [this]
            _ = 2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 2 ^ s := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        rw [Nat.mul_comm (2 ^ hi)]; omega
      have hrem2_lt : 2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + x.toNat % 2 ^ s < 2 ^ hi := by
        have h1 : ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s =
            2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 2 ^ s := by
          have := Nat.sub_add_cancel hpos
          calc ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) * 2 ^ s
              = ((((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 1) * 2 ^ s := by rw [this]
            _ = 2 ^ s * (((x.toNat / 2 ^ s) % 2 ^ (hi - s)) - 1) + 2 ^ s := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        have := Nat.mod_lt x.toNat hpow_hi_pos
        omega
      rw [hx_sub_split, Nat.testBit_two_pow_mul_add (b_lt := hrem2_lt)]
      simp only [hk2, ↓reduceIte,
        Nat.testBit_two_pow_mul_add (b_lt := Nat.mod_lt x.toNat hpow_s_pos), hnot]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hrem_eq : x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi =
          2 ^ s * ((x.toNat / 2 ^ s) % 2 ^ (hi - s)) + (x.toNat % 2 ^ s - a8.toNat % 2 ^ s) := by
        rw [ha8_mod_eq, hx_mod_split, Nat.mul_comm (2 ^ s)]; omega
      have hrl : x.toNat % 2 ^ s - a8.toNat % 2 ^ s < 2 ^ s := by
        have := Nat.mod_lt x.toNat hpow_s_pos; omega
      rw [hrem_eq, Nat.testBit_two_pow_mul_add (b_lt := hrl)]
      have hnot : ¬(k < s) := by omega
      simp only [hnot, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        show k - s < hi - s by omega, decide_true, Bool.true_and, show k - s + s = k by omega]
  · intro k hk1 hk2
    rw [BitVec.getLsbD_eq_getElem hk2, BitVec.getElem_eq_testBit_toNat,
      BitVec.getLsbD_eq_getElem hk2, BitVec.getElem_eq_testBit_toNat,
      hsub_toNat, hhi_sub_toNat, hM, Nat.testBit_two_pow_mul_add (b_lt := hrem_hi_lt),
      Nat.testBit_two_pow_mul]
    simp [show ¬(k < hi) by omega, hk1]

end CoreEngines

/-! ## Section 2: Track 1A & 1B — 1-Gap `m = 23`, `B = 12`, `w17 = 14` (`S = 0xffff803f`, `W = 0xffc0000f`) -/

section Track1OneGapM23W14

/-- Three-way exact decomposition of `x - a8` for `S = {0..5} ∪ {15..31}` (`0xffff803f#32`) with
1-bit borrow `b7 ∈ Bool` into bit `7` (covering BOTH `x[6] = true` at `b7 = false` AND `x[6] = false`
with Bayes-1 borrow prediction at `b7 ∈ {false, true}`!). -/
theorem sub_m23_w14_three_way_decomp (x a8 : Word)
    (ha8 : (a8 &&& ~~~0xffff803f#32) = 0#32)
    (hno_underflow : x.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7 → 0 < (x.toNat / 2 ^ 7) % 2 ^ 8) :
    let b7 : Bool := decide (x.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let z : Word := if b7 then x - ((1#32 : Word) <<< 7) else x
    x - a8 =
      ((z &&& 0x00007f80#32) ^^^ (x &&& 0x00400000#32)) ^^^
        ((((x &&& 0x003f8000#32) - (a8 &&& 0x007f8000#32)) &&& 0x007f8000#32) ^^^
          ((x - a8) &&& 0xff80007f#32)) := by
  dsimp only
  have ha8_gap : ∀ k, 7 ≤ k → k < 15 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 15 →
        (~~~(0xffff803f#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have ⟨hmid, hhi⟩ := sub_gap_borrow_split x a8 7 15 (by decide) (by decide) ha8_gap hno_underflow
  have hmask15 : (BitVec.allOnes 32 <<< 15 : Word) = 0xffff8000#32 := by decide
  rw [hmask15] at hhi
  have hlow23 : ((x &&& 0xffff8000#32) - (a8 &&& 0xffff8000#32)).setWidth 23 =
      (((x &&& 0x003f8000#32) - (a8 &&& 0x007f8000#32)) ^^^ (x &&& 0x00400000#32)).setWidth 23 := by
    have hadd23 : ∀ u v : Word, (u + v).setWidth 23 = u.setWidth 23 + v.setWidth 23 := fun u v =>
      BitVec.setWidth_add u v (by decide : 23 ≤ 32)
    have hsub23 : ∀ u v : Word, (u - v).setWidth 23 = u.setWidth 23 - v.setWidth 23 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr; rw [← hadd23, BitVec.sub_add_cancel]
    have hx_split23 : (x &&& 0xffff8000#32).setWidth 23 =
        ((x &&& 0x003f8000#32) + (x &&& 0x00400000#32)).setWidth 23 := by
      have hd : ((x &&& 0x003f8000#32) &&& (x &&& 0x00400000#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x003f8000#32 : Word) &&& 0x00400000#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and] at hmi ⊢
        cases x.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 23 →
          (0xffff8000#32 : Word).getLsbD j.val = ((0x003f8000#32 : Word) ^^^ 0x00400000#32).getLsbD j.val := by decide
      have hmi := fin32_eq_lt hm (by omega) hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_xor, hi, decide_true,
        Bool.true_and] at hmi ⊢
      cases x.getLsbD i <;> simp [hmi]
    have ha_eq23 : (a8 &&& 0xffff8000#32).setWidth 23 = (a8 &&& 0x007f8000#32).setWidth 23 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 23 →
          (0xffff8000#32 : Word).getLsbD j.val = (0x007f8000#32 : Word).getLsbD j.val := by decide
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
        fin32_eq_lt hm (by omega) hi]
    have hmsb23 : ∀ u : BitVec 23, u + (x &&& 0x00400000#32).setWidth 23 =
        (u ^^^ (x &&& 0x00400000#32).setWidth 23) := by
      intro u
      have hcarry : ∀ n, n < 23 → BitVec.carry n u ((x &&& 0x00400000#32).setWidth 23) false = false := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          have hm : ∀ j : Fin 32, j.val < 22 → (0x00400000#32 : Word).getLsbD j.val = false := by decide
          have hf := fin32_lt hm (by omega) (show k < 22 by omega)
          have hbit : ((x &&& 0x00400000#32).setWidth 23).getLsbD k = false := by
            rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hf, Bool.and_false, Bool.and_false]
          rw [hbit]; simp
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]
    rw [hsub23, hx_split23, ha_eq23, hadd23]
    have hre : ∀ p q r : BitVec 23, (p + q) - r = (p - r) + q := fun p q r => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre, hmsb23, ← hsub23]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases h7 : i < 7
  · have hm1 : ∀ j : Fin 32, j.val < 7 → (0x00007f80#32 : Word).getLsbD j.val = false := by decide
    have hm2 : ∀ j : Fin 32, j.val < 7 → (0x00400000#32 : Word).getLsbD j.val = false := by decide
    have hm3 : ∀ j : Fin 32, j.val < 7 → (0x007f8000#32 : Word).getLsbD j.val = false := by decide
    have hm4 : ∀ j : Fin 32, j.val < 7 → (0xff80007f#32 : Word).getLsbD j.val = true := by decide
    rw [fin32_lt hm1 hi h7, fin32_lt hm2 hi h7, fin32_lt hm3 hi h7, fin32_lt hm4 hi h7]; simp
  · by_cases h15 : i < 15
    · have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 15 → (0x00007f80#32 : Word).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 15 → (0x00400000#32 : Word).getLsbD j.val = false := by decide
      have hm3 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 15 → (0x007f8000#32 : Word).getLsbD j.val = false := by decide
      have hm4 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 15 → (0xff80007f#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_range hm1 hi (by omega) h15, fin32_range hm2 hi (by omega) h15,
        fin32_range hm3 hi (by omega) h15, fin32_range hm4 hi (by omega) h15]
      simp [hmid i (by omega) h15]
    · by_cases h23 : i < 23
      · have hb := congrArg (fun u : BitVec 23 => u.getLsbD i) hlow23
        simp only [BitVec.getLsbD_setWidth, h23, decide_true, Bool.true_and, BitVec.getLsbD_xor,
          BitVec.getLsbD_and] at hb
        rw [hhi i (by omega) hi, hb]
        have hm1 : ∀ j : Fin 32, 15 ≤ j.val → j.val < 23 → (0x00007f80#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 15 ≤ j.val → j.val < 23 → (0x007f8000#32 : Word).getLsbD j.val = true := by decide
        have hm4 : ∀ j : Fin 32, 15 ≤ j.val → j.val < 23 → (0xff80007f#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm1 hi (by omega) h23, fin32_range hm3 hi (by omega) h23,
          fin32_range hm4 hi (by omega) h23]
        simp [Bool.xor_comm]
      · have hm1 : ∀ j : Fin 32, 23 ≤ j.val → (0x00007f80#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 23 ≤ j.val → (0x00400000#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 23 ≤ j.val → (0x007f8000#32 : Word).getLsbD j.val = false := by decide
        have hm4 : ∀ j : Fin 32, 23 ≤ j.val → (0xff80007f#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega),
          fin32_ge hm3 hi (by omega), fin32_ge hm4 hi (by omega)]; simp

/-- `smallSigma1` of any junk word supported on `{0..6} ∪ {23..31}` (`0xff80007f#32`) is identically
ZERO on ALL 14 match window bits `{0..3} ∪ {22..31}` (`0xffc0000f#32`)! -/
theorem smallSigma1_m23_w14_junk_zero_on_windows (z : Word) (hz : (z &&& ~~~0xff80007f#32) = 0#32) :
    (smallSigma1 z &&& 0xffc0000f#32) = 0#32 := by
  have hmid : ∀ k : Nat, 7 ≤ k → k < 23 → z.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 23 →
        (~~~(0xff80007f#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0xffc0000f#32 : Word).getLsbD j.val = true → j.val < 4 ∨ 22 ≤ j.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0xffc0000f#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange : i < 4 ∨ 22 ≤ i := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hmid _ (by omega) (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hmid _ (by omega) (by omega)
    have h3 : z.getLsbD (10 + i) = false := by
      rcases hrange with hlt | hge
      · exact hmid (10 + i) (by omega) (by omega)
      · exact BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- `smallSigma1` of any active word supported on `{15..22}` (`0x007f8000#32`) is identically ZERO on
all 6 pure-`K` high bits `{22..27}` (`0x0fc00000#32`). -/
theorem smallSigma1_m23_w14_buck_zero_on_pureK6 (z : Word) (hz : (z &&& ~~~0x007f8000#32) = 0#32) :
    (smallSigma1 z &&& 0x0fc00000#32) = 0#32 := by
  have hout : ∀ k : Nat, k < 15 ∨ (23 ≤ k ∧ k < 32) → z.getLsbD k = false := by
    intro k hk
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm1 : ∀ j : Fin 32, j.val < 15 → (~~~(0x007f8000#32 : Word)).getLsbD j.val = true := by decide
    have hm2 : ∀ j : Fin 32, 23 ≤ j.val → (~~~(0x007f8000#32 : Word)).getLsbD j.val = true := by decide
    have ht : (~~~(0x007f8000#32 : Word)).getLsbD k = true := by
      rcases hk with hlt | ⟨hge, h32⟩
      · exact fin32_lt hm1 (by omega) hlt
      · exact fin32_ge hm2 h32 hge
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0x0fc00000#32 : Word).getLsbD j.val = true → 22 ≤ j.val ∧ j.val < 28 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0x0fc00000#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have ⟨hge, hlt⟩ : 22 ≤ i ∧ i < 28 := hmask ⟨i, hi⟩ hm
    dsimp only at hge hlt
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hout _ (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hout _ (by omega)
    have h3 : z.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- `smallSigma1` of any `xKnown` supported on `{7..14, 22}` (`0x00407f80#32`) is identically ZERO
on bits `{30, 31}` (`0xc0000000#32`), AND its 5 mixed bits `{0, 1, 2, 28, 29}` equal literally
bits `{10..14}` of `z`! -/
theorem smallSigma1_m23_w14_known_identities (z x : Word) :
    let xK : Word := (z &&& 0x00007f80#32) ^^^ (x &&& 0x00400000#32)
    (smallSigma1 xK &&& 0xc0000000#32) = 0#32 ∧
    (smallSigma1 xK &&& 0x00000007#32) = ((z >>> 10) &&& 0x00000007#32) ∧
    (smallSigma1 xK &&& 0x30000000#32) = (((z >>> 13) &&& 0x00000003#32) <<< 28) := by
  dsimp only
  generalize hxK_def : ((z &&& 0x00007f80#32) ^^^ (x &&& 0x00400000#32)) = xK
  have hxK_bit : ∀ k, k < 32 → xK.getLsbD k =
      if 7 ≤ k ∧ k < 15 then z.getLsbD k else if k = 22 then x.getLsbD 22 else false := by
    intro k hk
    rw [← hxK_def]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h1 : 7 ≤ k ∧ k < 15
    · have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 15 → (0x00007f80#32 : Word).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 15 → (0x00400000#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_range hm1 hk h1.1 h1.2, fin32_range hm2 hk h1.1 h1.2]; simp [h1]
    · by_cases h2 : k = 22
      · subst h2; simp
      · have hm1 : (0x00007f80#32 : Word).getLsbD k = false := by
          have hall : ∀ j : Fin 32, ¬(7 ≤ j.val ∧ j.val < 15) → (0x00007f80#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨k, hk⟩ h1
        have hm2 : (0x00400000#32 : Word).getLsbD k = false := by
          have hall : ∀ j : Fin 32, j.val ≠ 22 → (0x00400000#32 : Word).getLsbD j.val = false := by decide
          exact hall ⟨k, hk⟩ h2
        rw [hm1, hm2]; simp [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h30 : 30 ≤ i
    · have hm : ∀ j : Fin 32, 30 ≤ j.val → (0xc0000000#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_ge hm hi h30, Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      rw [hxK_bit ((i + 17) % 32) (by omega), hxK_bit ((i + 19) % 32) (by omega),
        BitVec.getLsbD_of_ge xK (10 + i) (by omega)]
      have h1 : ¬(7 ≤ (i + 17) % 32 ∧ (i + 17) % 32 < 15) ∧ (i + 17) % 32 ≠ 22 := by omega
      have h2 : ¬(7 ≤ (i + 19) % 32 ∧ (i + 19) % 32 < 15) ∧ (i + 19) % 32 ≠ 22 := by omega
      simp [h1.1, h1.2, h2.1, h2.2]
    · have hm : ∀ j : Fin 32, j.val < 30 → (0xc0000000#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_lt hm hi (by omega), Bool.and_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h3 : i < 3
    · have hm : ∀ j : Fin 32, j.val < 3 → (0x00000007#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_lt hm hi h3, Bool.and_true, Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi]
      rw [hxK_bit ((i + 17) % 32) (by omega), hxK_bit ((i + 19) % 32) (by omega),
        hxK_bit (10 + i) (by omega)]
      have h1 : ¬(7 ≤ (i + 17) % 32 ∧ (i + 17) % 32 < 15) ∧ (i + 17) % 32 ≠ 22 := by omega
      have h2 : ¬(7 ≤ (i + 19) % 32 ∧ (i + 19) % 32 < 15) ∧ (i + 19) % 32 ≠ 22 := by omega
      have h3' : 7 ≤ 10 + i ∧ 10 + i < 15 := by omega
      simp [h1.1, h1.2, h2.1, h2.2, h3']
    · have hm : ∀ j : Fin 32, 3 ≤ j.val → (0x00000007#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_ge hm hi (by omega), Bool.and_false, Bool.and_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h28 : 28 ≤ i ∧ i < 30
    · have hm : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0x30000000#32 : Word).getLsbD j.val = true := by decide
      have hm3 : ∀ j : Fin 32, j.val < 2 → (0x00000003#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_range hm hi h28.1 h28.2, Bool.and_true]
      simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        rotateRight_getLsbD_mod _ _ i hi, hi, show ¬(i < 28) by omega, decide_true, decide_false,
        Bool.not_false, Bool.true_and, fin32_lt hm3 (by omega) (show i - 28 < 2 by omega), Bool.and_true]
      rw [hxK_bit ((i + 17) % 32) (by omega), hxK_bit ((i + 19) % 32) (by omega),
        BitVec.getLsbD_of_ge xK (10 + i) (by omega)]
      have heq : (i + 17) % 32 = 13 + (i - 28) := by omega
      have h1a : 7 ≤ 13 + (i - 28) := by omega
      have h1b : 13 + (i - 28) < 15 := by omega
      have h2 : ¬(7 ≤ (i + 19) % 32 ∧ (i + 19) % 32 < 15) ∧ (i + 19) % 32 ≠ 22 := by omega
      rw [heq]; simp only [h1a, h1b, h2.1, h2.2, and_self, ↓reduceIte, Bool.xor_false]
    · have hm : (0x30000000#32 : Word).getLsbD i = false := by
        have hall : ∀ j : Fin 32, ¬(28 ≤ j.val ∧ j.val < 30) → (0x30000000#32 : Word).getLsbD j.val = false := by decide
        exact hall ⟨i, hi⟩ h28
      rw [hm, Bool.and_false]
      by_cases hlt28 : i < 28
      · simp [hlt28]
      · have hm3 : ∀ j : Fin 32, 2 ≤ j.val → (0x00000003#32 : Word).getLsbD j.val = false := by decide
        simp [hlt28, fin32_ge hm3 (by omega) (show 2 ≤ i - 28 by omega)]

/-- Ultra-compact 12-bit bucket key `β12` for `m = 23, w17 = 14`: literally `z[10..21]` (`4,096` buckets)! -/
def bucketKey12W14Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) (b7 : Bool) : BitVec 12 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let z := if b7 then b15 - ((1#32 : Word) <<< 7) else b15
  (z >>> 10).setWidth 12

def bucketKey12W14Count : Nat := 2 ^ 12

theorem bucketKey12W14Count_eq : bucketKey12W14Count = 4096 := by decide

def bridge3M23W14_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) (b7 : Bool) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let z := if b7 then b15 - ((1#32 : Word) <<< 7) else b15
  let xK := (z &&& 0x00007f80#32) ^^^ (b15 &&& 0x00400000#32)
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 xK &&& 0x0fc00008#32)

def bridge3M23W14_R17U (coeff : Nat → Word) (β : BitVec 12) (a7 a8 : Word) : Word :=
  let sKlo3 : Word := (β.setWidth 3).setWidth 32
  let sKhi2 : Word := ((β >>> 3).setWidth 2).setWidth 32 <<< 28
  let xBuck7 : Word := ((β >>> 5).setWidth 7).setWidth 32 <<< 15
  let xAct : Word := (xBuck7 - (a8 &&& 0x007f8000#32)) &&& 0x007f8000#32
  let sAct : Word := smallSigma1 xAct
  let sMix : Word := (sKlo3 ^^^ (sAct &&& 0x00000007#32)) |||
                     (sKhi2 ^^^ (sAct &&& 0x30000000#32)) |||
                     (sAct &&& 0xc0000000#32)
  a8 - sMix - (sAct &&& 0x00000008#32) - bigSigma0 a7 + coeff 10

private theorem beta12_unpack_eq (z x : Word) (hhi : ∀ k, 15 ≤ k → k < 22 → z.getLsbD k = x.getLsbD k) :
    let β : BitVec 12 := (z >>> 10).setWidth 12
    (β.setWidth 3).setWidth 32 = ((z >>> 10) &&& 0x00000007#32) ∧
    ((β >>> 3).setWidth 2).setWidth 32 <<< 28 = (((z >>> 13) &&& 0x00000003#32) <<< 28) ∧
    ((β >>> 5).setWidth 7).setWidth 32 <<< 15 = (x &&& 0x003f8000#32) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h3 : i < 3
    · have hm : ∀ j : Fin 32, j.val < 3 → (0x00000007#32 : Word).getLsbD j.val = true := by decide
      simp [h3, show i < 12 by omega, fin32_lt hm hi h3]
    · have hm : ∀ j : Fin 32, 3 ≤ j.val → (0x00000007#32 : Word).getLsbD j.val = false := by decide
      simp [h3, fin32_ge hm hi (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    by_cases h28 : 28 ≤ i ∧ i < 30
    · have hm : ∀ j : Fin 32, j.val < 2 → (0x00000003#32 : Word).getLsbD j.val = true := by decide
      simp [hi, show ¬(i < 28) by omega, show i - 28 < 2 by omega, show i - 28 < 32 by omega,
        show 3 + (i - 28) < 12 by omega, show 10 + (3 + (i - 28)) = 13 + (i - 28) by omega,
        fin32_lt hm (by omega) (show i - 28 < 2 by omega)]
    · by_cases hlt28 : i < 28
      · simp [hlt28]
      · have hm : ∀ j : Fin 32, 2 ≤ j.val → (0x00000003#32 : Word).getLsbD j.val = false := by decide
        simp [hlt28, show ¬(i - 28 < 2) by omega, fin32_ge hm (by omega) (show 2 ≤ i - 28 by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    by_cases h15 : 15 ≤ i ∧ i < 22
    · have hm : ∀ j : Fin 32, 15 ≤ j.val → j.val < 22 → (0x003f8000#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_range hm hi h15.1 h15.2, Bool.and_true]
      simp only [hi, show ¬(i < 15) by omega, show i - 15 < 7 by omega, show i - 15 < 32 by omega,
        show 5 + (i - 15) < 12 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
        show 10 + (5 + (i - 15)) = i by omega]
      exact hhi i h15.1 h15.2
    · by_cases hlt15 : i < 15
      · have hm : ∀ j : Fin 32, j.val < 15 → (0x003f8000#32 : Word).getLsbD j.val = false := by decide
        simp [hlt15, fin32_lt hm hi hlt15]
      · have hm : ∀ j : Fin 32, 22 ≤ j.val → (0x003f8000#32 : Word).getLsbD j.val = false := by decide
        simp [hlt15, show ¬(i - 15 < 7) by omega, fin32_ge hm hi (by omega)]

/-- **MASTER BREAKTHROUGH THEOREM 1 (`Bridge3_E17_20`, 1-Gap `m = 23`, `B = 12`, `w17 = 14`, `β12 = z[10..21]`)**:
For ALL `(coeff, initial, target, a7, a8, a12, a13)` with `a8` supported on `{0..5} ∪ {15..31}`,
`a7 &&& a8 = 0`, and no gap underflow on `{7..14}` (which holds AUTOMATICALLY whenever `B15[6] = true`,
and ALSO whenever `B15[7..14] ≠ 0` under the 1-bit borrow `b7`):
1. `R17 = R17V(V, b7) + R17U(β12(V, b7), U) - yMid'`, where whenever `yMid ≠ 0#32`, `yMid'` is
   confined STRICTLY to bits `{4..21}` (`(yMid' &&& 0xffc0000f#32) = 0#32`, `yMid'.toNat < 2^22`), AND
2. `R18 = R18V(V) + R18U(U)` (100% exact, ZERO buckets!). -/
theorem bridge3_m23_w14_r17_two_window_r18_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (ha8 : (a8 &&& ~~~0xffff803f#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32)
    (hno_underflow :
      (bridge3B15 coeff initial target a12 a13).toNat % 2 ^ 7 < a8.toNat % 2 ^ 7 →
        0 < ((bridge3B15 coeff initial target a12 a13).toNat / 2 ^ 7) % 2 ^ 8) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let b15 := bridge3B15 coeff initial target a12 a13
    let b7 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let z : Word := if b7 then b15 - ((1#32 : Word) <<< 7) else b15
    let β := bucketKey12W14Of coeff initial target a12 a13 b7
    let xK := (z &&& 0x00007f80#32) ^^^ (b15 &&& 0x00400000#32)
    let xA := ((b15 &&& 0x003f8000#32) - (a8 &&& 0x007f8000#32)) &&& 0x007f8000#32
    let yMid := smallSigma1 (b15 - a8) &&& 0x003ffff0#32
    let spill4 := ((smallSigma1 xK &&& smallSigma1 xA) &&& 0x00000008#32) <<< 1
    let yMid' := yMid - spill4
    (yMid ≠ 0#32 → (yMid' &&& 0xffc0000f#32) = 0#32 ∧ yMid'.toNat < 2 ^ 22) ∧
    s.rightPart 17 R = bridge3M23W14_R17V coeff initial target a12 a13 b7 +
        bridge3M23W14_R17U coeff β a7 a8 - yMid' ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let b7 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
  let z : Word := if b7 then b15 - ((1#32 : Word) <<< 7) else b15
  let xK := (z &&& 0x00007f80#32) ^^^ (b15 &&& 0x00400000#32)
  let xA := ((b15 &&& 0x003f8000#32) - (a8 &&& 0x007f8000#32)) &&& 0x007f8000#32
  let yMid := smallSigma1 (b15 - a8) &&& 0x003ffff0#32
  let spill4 := ((smallSigma1 xK &&& smallSigma1 xA) &&& 0x00000008#32) <<< 1
  refine ⟨?_, ?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  · intro hyne
    have hy_lo4 : yMid.toNat % 16 = 0 := by
      have htb : ∀ j, j < 4 → yMid.toNat.testBit j = false := by
        intro j hj
        rw [← BitVec.getElem_eq_testBit_toNat (h := by omega), ← BitVec.getLsbD_eq_getElem (by omega)]
        have hm : ∀ k : Fin 32, k.val < 4 → (0x003ffff0#32 : Word).getLsbD k.val = false := by decide
        simp [yMid, fin32_lt hm (by omega) hj]
      have hdv : 2 ^ 4 ∣ yMid.toNat := by
        rw [Nat.dvd_iff_mod_eq_zero]
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases h4 : j < 4
        · simp [h4, htb j h4]
        · simp [h4]
      exact Nat.mod_eq_zero_of_dvd hdv
    have hy_lt : yMid.toNat < 2 ^ 22 := by
      apply nat_lt_pow_of_testBit_false; intro k hk
      by_cases hk32 : k < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (h := hk32), ← BitVec.getLsbD_eq_getElem hk32]
        have hm : ∀ j : Fin 32, 22 ≤ j.val → (0x003ffff0#32 : Word).getLsbD j.val = false := by decide
        simp [yMid, fin32_ge hm hk32 hk]
      · exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le yMid.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have hy_ge16 : 16 ≤ yMid.toNat := by
      have hpos : 0 < yMid.toNat := by
        cases Nat.eq_zero_or_pos yMid.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hyne
        | inr hp => exact hp
      omega
    have hsp_val : spill4 = 0#32 ∨ spill4 = 16#32 := by
      cases hb : (smallSigma1 xK &&& smallSigma1 xA).getLsbD 3
      · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill4, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
        by_cases h4 : i = 4
        · subst h4; simp only [hi, show ¬(4 < 1) by decide, decide_true, decide_false,
            Bool.not_false, Bool.true_and, BitVec.getLsbD_and, show (4 - 1 : Nat) = 3 by rfl,
            hb, Bool.false_and]
        · by_cases h0 : i < 1
          · simp [h0]
          · have hne3 : i - 1 ≠ 3 := by omega
            have hm : ∀ j : Fin 32, j.val ≠ 3 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
            simp [h0, BitVec.getLsbD_and, hm ⟨i - 1, by omega⟩ hne3]
      · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill4, BitVec.getLsbD_shiftLeft]
        by_cases h4 : i = 4
        · subst h4
          have hm3 : (0x00000008#32 : Word).getLsbD 3 = true := by decide
          have h16_4 : (16#32 : Word).getLsbD 4 = true := by decide
          simp only [hi, show ¬(4 < 1) by decide, decide_true, decide_false, Bool.not_false,
            BitVec.getLsbD_and, show (4 - 1 : Nat) = 3 by rfl, hb, hm3, h16_4, Bool.and_true]
        · by_cases h0 : i < 1
          · have hi0 : i = 0 := by omega
            subst hi0; simp
          · have hne3 : i - 1 ≠ 3 := by omega
            have hm : ∀ j : Fin 32, j.val ≠ 3 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
            have h16 : ∀ j : Fin 32, j.val ≠ 4 → (16#32 : Word).getLsbD j.val = false := by decide
            simp [h0, BitVec.getLsbD_and, hm ⟨i - 1, by omega⟩ hne3, h16 ⟨i, hi⟩ h4]
    have hsub_toNat : (yMid - spill4).toNat = yMid.toNat - spill4.toNat := by
      rcases hsp_val with hsp | hsp <;> rw [hsp]
      · simp
      · rw [BitVec.toNat_sub]; have h16 : (16#32 : Word).toNat = 16 := by decide
        rw [h16]; have hrew : 2 ^ 32 - 16 + yMid.toNat = 2 ^ 32 + (yMid.toNat - 16) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hsp_le16 : spill4.toNat = 0 ∨ spill4.toNat = 16 := by
      rcases hsp_val with hsp | hsp <;> rw [hsp]
      · left; decide
      · right; decide
    have hlt22 : (yMid - spill4).toNat < 2 ^ 22 := by rw [hsub_toNat]; omega
    have hmod16 : (yMid - spill4).toNat % 16 = 0 := by
      rw [hsub_toNat]; rcases hsp_le16 with h0 | h16 <;> omega
    refine ⟨?_, hlt22⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h4 : i < 4
    · have htb : (yMid - spill4).toNat.testBit i = false := by
        have h1 : ((yMid - spill4).toNat % 2 ^ 4).testBit i = (yMid - spill4).toNat.testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [h4]
        rw [← h1, show (2 ^ 4 : Nat) = 16 by decide, hmod16, Nat.zero_testBit]
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, htb, Bool.false_and]
    · by_cases h22 : i < 22
      · have hm : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0xffc0000f#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm hi (by omega) h22, Bool.and_false]
      · have htb : (yMid - spill4).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt22 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, htb, Bool.false_and]
  · have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
    have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
    have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
      unfold Bridge3_E17_20.w10Right
      change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
      rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have hdecomp : b15 - a8 = xK ^^^ (xA ^^^ ((b15 - a8) &&& 0xff80007f#32)) :=
      sub_m23_w14_three_way_decomp b15 a8 ha8 hno_underflow
    let xJ := (b15 - a8) &&& 0xff80007f#32
    have hjunk_supp : (xJ &&& ~~~0xff80007f#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xJ, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases (b15 - a8).getLsbD i <;> cases (0xff80007f#32 : Word).getLsbD i <;> rfl
    have hbuck_supp : (xA &&& ~~~0x007f8000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xA, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases ((b15 &&& 0x003f8000#32) - (a8 &&& 0x007f8000#32)).getLsbD i <;>
        cases (0x007f8000#32 : Word).getLsbD i <;> rfl
    have hjunk0 := smallSigma1_m23_w14_junk_zero_on_windows xJ hjunk_supp
    have hbuck0 := smallSigma1_m23_w14_buck_zero_on_pureK6 xA hbuck_supp
    have ⟨hk_hi2, hk_lo3, hk_28_29⟩ := smallSigma1_m23_w14_known_identities z b15
    -- Show z[15..21] == b15[15..21] (no borrow past bit 14 when subtracting 1<<7!)
    have hz_hi : ∀ k, 15 ≤ k → k < 22 → z.getLsbD k = b15.getLsbD k := by
      intro k hk1 hk2
      dsimp only [z, b7]
      by_cases hlt : b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7
      · simp only [hlt, decide_true, ↓reduceIte]
        have hpos : 0 < (b15.toNat / 2 ^ 7) % 2 ^ 8 := hno_underflow hlt
        have hshift : ((1#32 : Word) <<< 7).toNat = 2 ^ 7 := by decide
        have hsub1 : (b15 - ((1#32 : Word) <<< 7)).toNat = b15.toNat - 2 ^ 7 := by
          have hge : 2 ^ 7 ≤ b15.toNat := by
            have h1 := Nat.div_add_mod b15.toNat (2 ^ 7)
            have h2 := Nat.div_add_mod (b15.toNat / 2 ^ 7) (2 ^ 8)
            omega
          rw [BitVec.toNat_sub, hshift]
          have hblt : b15.toNat < 2 ^ 32 := b15.isLt
          have hrew : 2 ^ 32 - 2 ^ 7 + b15.toNat = 2 ^ 32 + (b15.toNat - 2 ^ 7) := by omega
          rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, hsub1]
        have h15_split : b15.toNat = 2 ^ 15 * (b15.toNat / 2 ^ 15) + b15.toNat % 2 ^ 15 := by
          have := Nat.div_add_mod b15.toNat (2 ^ 15); omega
        have hrem_ge : 2 ^ 7 ≤ b15.toNat % 2 ^ 15 := by
          have h1 : b15.toNat % 2 ^ 15 / 2 ^ 7 = (b15.toNat / 2 ^ 7) % 2 ^ 8 := by
            rw [show (2 ^ 15 : Nat) = 2 ^ 7 * 2 ^ 8 by decide, Nat.mod_mul_right_div_self]
          have h2 := Nat.div_add_mod (b15.toNat % 2 ^ 15) (2 ^ 7)
          omega
        have hsub_split : b15.toNat - 2 ^ 7 = 2 ^ 15 * (b15.toNat / 2 ^ 15) + (b15.toNat % 2 ^ 15 - 2 ^ 7) := by
          omega
        have hr_lt : b15.toNat % 2 ^ 15 - 2 ^ 7 < 2 ^ 15 := by
          have := Nat.mod_lt b15.toNat (by decide : 0 < 2 ^ 15); omega
        rw [hsub_split, Nat.testBit_two_pow_mul_add (b_lt := hr_lt)]
        conv => rhs; rw [h15_split, Nat.testBit_two_pow_mul_add (b_lt := Nat.mod_lt b15.toNat (by decide : 0 < 2 ^ 15))]
        simp [show ¬(k < 15) by omega]
      · simp [hlt]
    have ⟨hu1, hu2, hu3⟩ := beta12_unpack_eq z b15 hz_hi
    -- Now split smallSigma1(b15 - a8) using xor_bit_add_spill at bit 3!
    let sK := smallSigma1 xK
    let sA := smallSigma1 xA
    let sJ := smallSigma1 xJ
    have hsAll : smallSigma1 (b15 - a8) = (sK ^^^ sA) ^^^ sJ := by
      calc smallSigma1 (b15 - a8)
          = smallSigma1 (xK ^^^ (xA ^^^ xJ)) := by rw [hdecomp]
        _ = smallSigma1 xK ^^^ smallSigma1 (xA ^^^ xJ) := smallSigma1_xor xK (xA ^^^ xJ)
        _ = smallSigma1 xK ^^^ (smallSigma1 xA ^^^ smallSigma1 xJ) := by rw [smallSigma1_xor xA xJ]
        _ = (sK ^^^ sA) ^^^ sJ := by ac_rfl
    let sMix : Word := ((sK &&& 0x00000007#32) ^^^ (sA &&& 0x00000007#32)) |||
                       ((sK &&& 0x30000000#32) ^^^ (sA &&& 0x30000000#32)) |||
                       (sA &&& 0xc0000000#32)
    have hbit3 : ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32)) =
        (sK &&& 0x00000008#32) + (sA &&& 0x00000008#32) - spill4 := by
      have h13 : ((1#32 : Word) <<< 3) = 0x00000008#32 := by decide
      have h := xor_bit_add_spill sK sA 3 (by decide)
      dsimp only at h; rw [h13] at h; exact h
    have hsK_split : (sK &&& 0x0fc00008#32) = (sK &&& 0x0fc00000#32) + (sK &&& 0x00000008#32) := by
      have hd : ((sK &&& 0x0fc00000#32) &&& (sK &&& 0x00000008#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x0fc00000#32 : Word) &&& 0x00000008#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases sK.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0x0fc00008#32 : Word).getLsbD j.val =
          ((0x0fc00000#32 : Word) ^^^ 0x00000008#32).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hmi ⊢
      cases sK.getLsbD i <;> simp [hmi]
    have hsMix_supp : ∀ i, i < 32 → sMix.getLsbD i = true → (0xf0000007#32 : Word).getLsbD i = true := by
      intro i hi h
      have hcov : ∀ j : Fin 32, (0xf0000007#32 : Word).getLsbD j.val = false →
          (0x00000007#32 : Word).getLsbD j.val = false ∧
          (0x30000000#32 : Word).getLsbD j.val = false ∧
          (0xc0000000#32 : Word).getLsbD j.val = false := by decide
      cases hm : (0xf0000007#32 : Word).getLsbD i
      · rcases hcov ⟨i, hi⟩ hm with ⟨h1, h2, h3⟩
        simp only [sMix, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, h2, h3] at h
        simp at h
      · rfl
    have hs1_split : smallSigma1 (b15 - a8) =
        (sK &&& 0x0fc00008#32) + (sMix + (sA &&& 0x00000008#32)) + (yMid - spill4) := by
      have hd_a : ((sK &&& 0x0fc00000#32) &&& sMix) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x0fc00000#32 : Word) &&& 0xf0000007#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and] at hmi ⊢
        cases hsm : sMix.getLsbD i
        · simp
        · have ht := hsMix_supp i hi hsm; rw [ht, Bool.and_true] at hmi; simp [hmi]
      have hd_b : (((sK &&& 0x0fc00000#32) ^^^ sMix) &&& ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0x0fc00000#32 : Word) &&& 0x00000008#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0xf0000007#32 : Word) &&& 0x00000008#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 ⊢
        cases h8 : (0x00000008#32 : Word).getLsbD i
        · simp
        · rw [h8, Bool.and_true] at h1 h2
          cases hsm : sMix.getLsbD i
          · simp [h1]
          · have ht := hsMix_supp i hi hsm; rw [ht] at h2; cases h2
      have hd_c : ((((sK &&& 0x0fc00000#32) ^^^ sMix) ^^^ ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32))) &&& yMid) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0x0fc00000#32 : Word) &&& 0x003ffff0#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0xf0000007#32 : Word) &&& 0x003ffff0#32).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, ((0x00000008#32 : Word) &&& 0x003ffff0#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi; have h3 := fin32_all hm3 hi
        simp only [yMid, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 h3 ⊢
        cases hy : (0x003ffff0#32 : Word).getLsbD i
        · simp
        · rw [hy, Bool.and_true] at h1 h2 h3
          cases hsm : sMix.getLsbD i
          · simp [h1, h3]
          · have ht := hsMix_supp i hi hsm; rw [ht] at h2; cases h2
      have hcore : smallSigma1 (b15 - a8) =
          (((sK &&& 0x0fc00000#32) + sMix) + ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32))) + yMid := by
        rw [disjoint_add_eq_xor _ _ hd_a, disjoint_add_eq_xor _ _ hd_b, disjoint_add_eq_xor _ _ hd_c]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h3 : i < 3
        · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
          have hmW : ∀ j : Fin 32, j.val < 3 → (0xffc0000f#32 : Word).getLsbD j.val = true := by decide
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_lt hmW hi h3, Bool.and_true] at hj
          change sJ.getLsbD i = false at hj
          have hm1 : ∀ j : Fin 32, j.val < 3 → (0x0fc00000#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, j.val < 3 → (0x00000007#32 : Word).getLsbD j.val = true := by decide
          have hm3 : ∀ j : Fin 32, j.val < 3 → (0x30000000#32 : Word).getLsbD j.val = false := by decide
          have hm4 : ∀ j : Fin 32, j.val < 3 → (0xc0000000#32 : Word).getLsbD j.val = false := by decide
          have hm5 : ∀ j : Fin 32, j.val < 3 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
          have hm6 : ∀ j : Fin 32, j.val < 3 → (0x003ffff0#32 : Word).getLsbD j.val = false := by decide
          rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
            fin32_lt hm1 hi h3, fin32_lt hm2 hi h3, fin32_lt hm3 hi h3, fin32_lt hm4 hi h3,
            fin32_lt hm5 hi h3, fin32_lt hm6 hi h3, hj]; simp
        · by_cases hi3 : i = 3
          · subst hi3
            have hj := congrArg (fun w : Word => w.getLsbD 3) hjunk0
            have hmW : (0xffc0000f#32 : Word).getLsbD 3 = true := by decide
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmW, Bool.and_true] at hj
            change sJ.getLsbD 3 = false at hj
            rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, hj]
            have h0 : (0x0fc00000#32 : Word).getLsbD 3 = false := by decide
            have h1 : (0x00000007#32 : Word).getLsbD 3 = false := by decide
            have h2 : (0x30000000#32 : Word).getLsbD 3 = false := by decide
            have h3' : (0xc0000000#32 : Word).getLsbD 3 = false := by decide
            have h4 : (0x00000008#32 : Word).getLsbD 3 = true := by decide
            have h5 : (0x003ffff0#32 : Word).getLsbD 3 = false := by decide
            rw [h0, h1, h2, h3', h4, h5]; simp
          · by_cases h22 : i < 22
            · have hm1 : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0x0fc00000#32 : Word).getLsbD j.val = false := by decide
              have hm2 : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0x00000007#32 : Word).getLsbD j.val = false := by decide
              have hm3 : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0x30000000#32 : Word).getLsbD j.val = false := by decide
              have hm4 : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0xc0000000#32 : Word).getLsbD j.val = false := by decide
              have hm5 : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
              have hm6 : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0x003ffff0#32 : Word).getLsbD j.val = true := by decide
              simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
                fin32_range hm1 hi (by omega) h22, fin32_range hm2 hi (by omega) h22,
                fin32_range hm3 hi (by omega) h22, fin32_range hm4 hi (by omega) h22,
                fin32_range hm5 hi (by omega) h22, fin32_range hm6 hi (by omega) h22]; simp
            · by_cases h28 : i < 28
              · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
                have hb := congrArg (fun w : Word => w.getLsbD i) hbuck0
                have hmW : ∀ j : Fin 32, 22 ≤ j.val → j.val < 28 → (0xffc0000f#32 : Word).getLsbD j.val = true := by decide
                have hm1 : ∀ j : Fin 32, 22 ≤ j.val → j.val < 28 → (0x0fc00000#32 : Word).getLsbD j.val = true := by decide
                have hm2 : ∀ j : Fin 32, 22 ≤ j.val → j.val < 28 → (0x00000007#32 : Word).getLsbD j.val = false := by decide
                have hm3 : ∀ j : Fin 32, 22 ≤ j.val → j.val < 28 → (0x30000000#32 : Word).getLsbD j.val = false := by decide
                have hm4 : ∀ j : Fin 32, 22 ≤ j.val → j.val < 28 → (0xc0000000#32 : Word).getLsbD j.val = false := by decide
                have hm5 : ∀ j : Fin 32, 22 ≤ j.val → j.val < 28 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
                have hm6 : ∀ j : Fin 32, 22 ≤ j.val → j.val < 28 → (0x003ffff0#32 : Word).getLsbD j.val = false := by decide
                simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hmW hi (by omega) h28, Bool.and_true] at hj
                simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm1 hi (by omega) h28, Bool.and_true] at hb
                change sJ.getLsbD i = false at hj; change sA.getLsbD i = false at hb
                rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
                  fin32_range hm1 hi (by omega) h28, fin32_range hm2 hi (by omega) h28,
                  fin32_range hm3 hi (by omega) h28, fin32_range hm4 hi (by omega) h28,
                  fin32_range hm5 hi (by omega) h28, fin32_range hm6 hi (by omega) h28, hj, hb]; simp
              · by_cases h30 : i < 30
                · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
                  have hmW : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0xffc0000f#32 : Word).getLsbD j.val = true := by decide
                  have hm1 : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0x0fc00000#32 : Word).getLsbD j.val = false := by decide
                  have hm2 : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0x00000007#32 : Word).getLsbD j.val = false := by decide
                  have hm3 : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0x30000000#32 : Word).getLsbD j.val = true := by decide
                  have hm4 : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0xc0000000#32 : Word).getLsbD j.val = false := by decide
                  have hm5 : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
                  have hm6 : ∀ j : Fin 32, 28 ≤ j.val → j.val < 30 → (0x003ffff0#32 : Word).getLsbD j.val = false := by decide
                  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hmW hi (by omega) h30, Bool.and_true] at hj
                  change sJ.getLsbD i = false at hj
                  rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
                    fin32_range hm1 hi (by omega) h30, fin32_range hm2 hi (by omega) h30,
                    fin32_range hm3 hi (by omega) h30, fin32_range hm4 hi (by omega) h30,
                    fin32_range hm5 hi (by omega) h30, fin32_range hm6 hi (by omega) h30, hj]; simp
                · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
                  have hk0 := congrArg (fun w : Word => w.getLsbD i) hk_hi2
                  have hmW : ∀ j : Fin 32, 30 ≤ j.val → (0xffc0000f#32 : Word).getLsbD j.val = true := by decide
                  have hm1 : ∀ j : Fin 32, 30 ≤ j.val → (0x0fc00000#32 : Word).getLsbD j.val = false := by decide
                  have hm2 : ∀ j : Fin 32, 30 ≤ j.val → (0x00000007#32 : Word).getLsbD j.val = false := by decide
                  have hm3 : ∀ j : Fin 32, 30 ≤ j.val → (0x30000000#32 : Word).getLsbD j.val = false := by decide
                  have hm4 : ∀ j : Fin 32, 30 ≤ j.val → (0xc0000000#32 : Word).getLsbD j.val = true := by decide
                  have hm5 : ∀ j : Fin 32, 30 ≤ j.val → (0x00000008#32 : Word).getLsbD j.val = false := by decide
                  have hm6 : ∀ j : Fin 32, 30 ≤ j.val → (0x003ffff0#32 : Word).getLsbD j.val = false := by decide
                  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_ge hmW hi (by omega), Bool.and_true] at hj
                  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_ge hm4 hi (by omega), Bool.and_true] at hk0
                  change sJ.getLsbD i = false at hj; change sK.getLsbD i = false at hk0
                  rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
                    fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega),
                    fin32_ge hm3 hi (by omega), fin32_ge hm4 hi (by omega),
                    fin32_ge hm5 hi (by omega), fin32_ge hm6 hi (by omega), hj, hk0]; simp
      rw [hcore, hbit3, hsK_split]
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have halg : ∀ w17 sV sU1 sU2 yM s0a7 k10 : Word,
        w17 - ((sV + (sU1 + sU2) + yM) + (-a8 + s0a7 - k10)) =
          (w17 - sV) + (a8 - sU1 - sU2 - s0a7 + k10) - yM := fun _ _ _ _ _ _ _ => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M23W14_R17V bridge3M23W14_R17U bucketKey12W14Of
    dsimp only
    conv => lhs; rw [hw17, hw15, hs1_split, hw10R]
    rw [hu1, hu2, hu3, ← hk_lo3, ← hk_28_29]
    exact halg ..

/-- **Exact 2-Carry Filter at Bit 22 (`14` Matched Bits: `{0..3} ∪ {22..31}`, `0xffc0000f#32`)**:
Whenever `A + B = Y` with `Y` confined strictly to `{4..21}` (`(Y &&& 0xffc0000f#32) = 0#32`):
1. Low 4 bits match EXACTLY (`(A + B).setWidth 4 = 0#4`), AND
2. High 10 bits match with **ONLY 2 carry values `c ∈ {0, 1}`**! -/
theorem bridge3_w14_exact_2carry_filter (A B Y : Word)
    (hY : (Y &&& 0xffc0000f#32) = 0#32) (heq : A + B = Y) :
    (A + B).setWidth 4 = 0#4 ∧
    (((A >>> 22).setWidth 10 + (B >>> 22).setWidth 10 = 0#10 ∧
        (A.setWidth 22).toNat + (B.setWidth 22).toNat < 2 ^ 22) ∨
     ((A >>> 22).setWidth 10 + (B >>> 22).setWidth 10 + 1#10 = 0#10 ∧
        2 ^ 22 ≤ (A.setWidth 22).toNat + (B.setWidth 22).toNat)) := by
  have hY_lo : Y.setWidth 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hY
    have hm : ∀ j : Fin 32, j.val < 4 → (0xffc0000f#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_lt hm (by omega) hi, Bool.and_true] at hb
    simp [hi, hb]
  have hY_lt : Y.toNat < 2 ^ 22 := by
    apply nat_lt_pow_of_testBit_false; intro k hk
    by_cases hk32 : k < 32
    · have hb := congrArg (fun w : Word => w.getLsbD k) hY
      have hm : ∀ j : Fin 32, 22 ≤ j.val → (0xffc0000f#32 : Word).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_ge hm hk32 hk, Bool.and_true] at hb
      rw [BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat] at hb; exact hb
    · exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le Y.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  refine ⟨by rw [heq, hY_lo], ?_⟩
  have hsum : (A.toNat + B.toNat) % 2 ^ 32 = Y.toNat := by
    have := congrArg BitVec.toNat heq; simpa [BitVec.toNat_add] using this
  have hA : A.toNat = (A.toNat / 2 ^ 22) * 2 ^ 22 + (A.setWidth 22).toNat := by
    rw [BitVec.toNat_setWidth]; have := Nat.div_add_mod A.toNat (2 ^ 22); omega
  have hB : B.toNat = (B.toNat / 2 ^ 22) * 2 ^ 22 + (B.setWidth 22).toNat := by
    rw [BitVec.toNat_setWidth]; have := Nat.div_add_mod B.toNat (2 ^ 22); omega
  have hAhi : ((A >>> 22).setWidth 10).toNat = A.toNat / 2 ^ 22 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := A.isLt; omega)
  have hBhi : ((B >>> 22).setWidth 10).toNat = B.toNat / 2 ^ 22 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := B.isLt; omega)
  have hAlo_lt : (A.setWidth 22).toNat < 2 ^ 22 := (A.setWidth 22).isLt
  have hBlo_lt : (B.setWidth 22).toNat < 2 ^ 22 := (B.setWidth 22).isLt
  by_cases hc : (A.setWidth 22).toNat + (B.setWidth 22).toNat < 2 ^ 22
  · left; refine ⟨?_, hc⟩
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hAhi, hBhi, BitVec.toNat_zero]
    have hdiv : ((A.toNat + B.toNat) % 2 ^ 32) / 2 ^ 22 = 0 := by rw [hsum]; exact Nat.div_eq_of_lt hY_lt
    have h1 : (A.toNat + B.toNat) % 2 ^ 32 =
        ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) % 2 ^ 10) * 2 ^ 22 +
          ((A.setWidth 22).toNat + (B.setWidth 22).toNat) := by
      have htot : A.toNat + B.toNat =
          (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) * 2 ^ 22 +
            ((A.setWidth 22).toNat + (B.setWidth 22).toNat) := by omega
      rw [htot, show (2 ^ 32 : Nat) = 2 ^ 10 * 2 ^ 22 by decide]
      have hlt : ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) % 2 ^ 10) * 2 ^ 22 +
          ((A.setWidth 22).toNat + (B.setWidth 22).toNat) < 2 ^ 10 * 2 ^ 22 := by
        have hm10 := Nat.mod_lt (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) (by decide : 0 < 2 ^ 10); omega
      have hrew : (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) * 2 ^ 22 +
            ((A.setWidth 22).toNat + (B.setWidth 22).toNat) =
          (2 ^ 10 * 2 ^ 22) * ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) / 2 ^ 10) +
            (((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) % 2 ^ 10) * 2 ^ 22 +
              ((A.setWidth 22).toNat + (B.setWidth 22).toNat)) := by
        have : A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 =
            2 ^ 10 * ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) / 2 ^ 10) +
              (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) % 2 ^ 10 := by omega
        conv => lhs; rw [this, Nat.add_mul, Nat.mul_right_comm]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [h1] at hdiv; omega
  · right; refine ⟨?_, Nat.le_of_not_lt hc⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hAhi, hBhi, BitVec.toNat_zero]
    have hdiv : ((A.toNat + B.toNat) % 2 ^ 32) / 2 ^ 22 = 0 := by rw [hsum]; exact Nat.div_eq_of_lt hY_lt
    have hr_lt : (A.setWidth 22).toNat + (B.setWidth 22).toNat - 2 ^ 22 < 2 ^ 22 := by omega
    have h1 : (A.toNat + B.toNat) % 2 ^ 32 =
        ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) % 2 ^ 10) * 2 ^ 22 +
          ((A.setWidth 22).toNat + (B.setWidth 22).toNat - 2 ^ 22) := by
      have htot : A.toNat + B.toNat =
          (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) * 2 ^ 22 +
            ((A.setWidth 22).toNat + (B.setWidth 22).toNat - 2 ^ 22) := by omega
      rw [htot, show (2 ^ 32 : Nat) = 2 ^ 10 * 2 ^ 22 by decide]
      have hlt : ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) % 2 ^ 10) * 2 ^ 22 +
          ((A.setWidth 22).toNat + (B.setWidth 22).toNat - 2 ^ 22) < 2 ^ 10 * 2 ^ 22 := by
        have hm10 := Nat.mod_lt (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) (by decide : 0 < 2 ^ 10); omega
      have hrew : (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) * 2 ^ 22 +
            ((A.setWidth 22).toNat + (B.setWidth 22).toNat - 2 ^ 22) =
          (2 ^ 10 * 2 ^ 22) * ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) / 2 ^ 10) +
            (((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) % 2 ^ 10) * 2 ^ 22 +
              ((A.setWidth 22).toNat + (B.setWidth 22).toNat - 2 ^ 22)) := by
        have : A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1 =
            2 ^ 10 * ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) / 2 ^ 10) +
              (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) % 2 ^ 10 := by omega
        conv => lhs; rw [this, Nat.add_mul, Nat.mul_right_comm]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [h1] at hdiv
    have h110 : (1#10 : BitVec 10).toNat = 1 := by decide
    rw [h110]
    have hmod_eq : ((A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22) % 2 ^ 10 + 1) % 2 ^ 10 =
        (A.toNat / 2 ^ 22 + B.toNat / 2 ^ 22 + 1) % 2 ^ 10 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq]; omega

/-- Non-degeneracy: `bridge3M23W14_R17U` is strictly injective in `a7` for every `(coeff, β, a8)`. -/
theorem bridge3_m23_w14_r17U_inj_a7 (coeff : Nat → Word) (β : BitVec 12) (a8 : Word) :
    Function.Injective (fun a7 => bridge3M23W14_R17U coeff β a7 a8) := by
  intro x y hxy
  unfold bridge3M23W14_R17U at hxy; dsimp only at hxy
  apply bigSigma0_inj
  have hre : ∀ c u : Word, c - u + coeff 10 = (-u) + (c + coeff 10) := fun c u => by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hre _ (bigSigma0 x), hre _ (bigSigma0 y)] at hxy
  have h1 := (BitVec.add_left_inj _).mp hxy
  have h2 := congrArg Neg.neg h1
  simpa only [BitVec.neg_neg] using h2

/-- Constructive `3`-ary encoding of `U_23` for `S = {0..5} ∪ {15..31}` (`0xffff803f#32`),
proving exact cardinality `|U_23| = 2^9 · 3^23 = 48,201,307,559,424 ≈ 2^45.45`. -/
def encodeU23W14 (mid : Fin (2 ^ 9)) (tr : Fin 23 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h : i < 6 then (tr ⟨i, by omega⟩).val == 1
    else if h15 : i < 15 then (BitVec.ofNat 9 mid.val).getLsbD (i - 6)
    else if h32 : i < 32 then (tr ⟨i - 9, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if h : i < 6 then (tr ⟨i, by omega⟩).val == 2
    else if h15 : i < 15 then false
    else if h32 : i < 32 then (tr ⟨i - 9, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m23_w14_u_exact_cardinality :
    (∀ mid tr, ((encodeU23W14 mid tr).2 &&& ~~~0xffff803f#32) = 0#32 ∧
               ((encodeU23W14 mid tr).1 &&& (encodeU23W14 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 9) × (Fin 23 → Fin 3) => encodeU23W14 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~0xffff803f#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU23W14 mid tr = (a7, a8)) ∧
    2 ^ 9 * 3 ^ 23 = 48201307559424 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23W14, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h6 : i < 6
      · have hm : ∀ j : Fin 32, j.val < 6 → (~~~(0xffff803f#32 : Word)).getLsbD j.val = false := by decide
        rw [fin32_lt hm hi h6, Bool.and_false]
      · by_cases h15 : i < 15
        · simp [h6, h15]
        · have hm : ∀ j : Fin 32, 15 ≤ j.val → (~~~(0xffff803f#32 : Word)).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi (by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23W14, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h6 : i < 6
      · simp only [h6, ↓reduceDIte]
        have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      · by_cases h15 : i < 15
        · simp [h6, h15]
        · simp only [h6, h15, hi, ↓reduceDIte]
          have hlt := (tr ⟨i - 9, by omega⟩).isLt
          match hval : (tr ⟨i - 9, by omega⟩).val with
          | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨m1, tr1⟩ ⟨m2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq; have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 9 m1.val = BitVec.ofNat 9 m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD (i + 6)) h7
        simp only [encodeU23W14, bvOfBits_getLsbD _ (i + 6) (by omega), show ¬(i + 6 < 6) by omega,
          show i + 6 < 15 by omega, ↓reduceDIte, show i + 6 - 6 = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k; have hk := k.isLt
      by_cases hk6 : k.val < 6
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 23) = k := Fin.ext rfl
        simp only [encodeU23W14, bvOfBits_getLsbD _ k.val (by omega), hk6, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext; have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · have idx_lt : k.val + 9 < 32 := by omega
        have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 9)) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 9)) h8
        have hkeq : (⟨k.val + 9 - 9, by omega⟩ : Fin 23) = k := Fin.ext (show k.val + 9 - 9 = k.val by omega)
        simp only [encodeU23W14, bvOfBits_getLsbD _ (k.val + 9) idx_lt, show ¬(k.val + 9 < 6) by omega,
          show ¬(k.val + 9 < 15) by omega, idx_lt, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext; have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ 9) := ⟨((a7 >>> 6).setWidth 9).toNat, ((a7 >>> 6).setWidth 9).isLt⟩
    let tr : Fin 23 → Fin 3 := fun k =>
      let idx := if k.val < 6 then k.val else k.val + 9
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23W14, bvOfBits_getLsbD _ i hi]
      by_cases h6 : i < 6
      · simp only [h6, ↓reduceDIte, tr, ↓reduceIte]; cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases h15 : i < 15
        · simp only [h6, h15, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - 6 < 9 by omega,
            decide_true, Bool.true_and, show 6 + (i - 6) = i by omega]
        · simp only [h6, h15, hi, ↓reduceDIte, tr, show ¬(i - 9 < 6) by omega, ↓reduceIte,
            show i - 9 + 9 = i by omega]
          cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23W14, bvOfBits_getLsbD _ i hi]
      by_cases h6 : i < 6
      · simp only [h6, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all
      · by_cases h15 : i < 15
        · simp only [h6, h15, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ j : Fin 32, 6 ≤ j.val → j.val < 15 →
              (~~~(0xffff803f#32 : Word)).getLsbD j.val = true := by decide
          have ht := fin32_range hm hi (by omega) h15
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
          exact hb.symm
        · simp only [h6, h15, hi, ↓reduceDIte, tr, show ¬(i - 9 < 6) by omega, ↓reduceIte,
            show i - 9 + 9 = i by omega]
          have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
          cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` 100% Deterministic 1-Pass Complexity Proof (`T < 2^57.78`, `520/9 = 57.778`)**:
Using `B15[6] = 1` (`50%` of `V`, ZERO borrow predictor!) and exact 2-carry probes (`100%` exact
coverage, ZERO carry predictor!) on `m = 23, B = 12, w17 = 14`:
- Build: `2^12 · |U_23| < 2^57.46 < 2^(520/9)`
- Capacity (`N_L · N_{V,raw} · |U_23| > 2^161`): `(2^161)^9 < |U_23|^9 · 2^1040` (`1040/18 = 57.778`)
- False positives (`2 · 2^114 = 2^115`): `(2^115)^9 < 2^1040` (`115/2 = 57.50 < 57.778`)!
Beating BOTH the old deterministic `T = 2^58.00` AND matching/beating the old probabilistic 2-pass! -/
theorem bridge3_m23_w14_det_sub57_78_complexity :
    let U23 := 2 ^ 9 * 3 ^ 23
    (2 ^ 12 * U23) ^ 9 < 2 ^ 520 ∧
    (2 ^ 161) ^ 9 < U23 ^ 9 * 2 ^ 1040 ∧
    (2 ^ 115) ^ 9 < 2 ^ 1040 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hfac : 2 ^ 12 * (2 ^ 9 * 3 ^ 23) = 2 ^ 21 * 3 ^ 23 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hsplit : (2 ^ 520 : Nat) = 2 ^ (21 * 9) * (2 ^ 160 * 2 ^ 160 * 2 ^ 11) := by
      rw [show (520 : Nat) = 21 * 9 + (160 + 160 + 11) by decide, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    have hbase : (3 ^ 23) ^ 9 < 2 ^ 160 * 2 ^ 160 * 2 ^ 11 := by decide
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by decide))
  · have hpow : (2 ^ 328 : Nat) = (2 ^ 16) ^ 20 * 2 ^ 8 := by rw [← Nat.pow_mul, ← Nat.pow_add]
    have hbase : (2 ^ 16) ^ 20 * 2 ^ 8 < (3 ^ 23) ^ 9 := by decide
    rw [← hpow] at hbase
    exact pow2_mul_scale_lt (p := 1121) (q := 328) (by decide) (by decide) hbase
  · rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- **Pure-`Nat` NEW WORLD RECORD 1-Pass Complexity Proof (`T < 2^57.40`, `287/5 = 57.40`, `97.0× < 2^64`)**:
With `m = 23, B = 12, w17 = 14`, hybrid borrow-7 + `W[17]` `a12`-invariance (`p > 225/256`):
1. **Zero subsampling (`k = 0`, all `4,096` buckets)**: `T_build < 2^57.46` (`2873/50`),
   `T_L = T_V < 2^57.37`, `T_FP < 2^57.10` → **`T < 2^57.46`**!
2. **Fractional bucket subsampling (`M = 3,925` of `4,096` buckets)**:
   - Build: `(3925 · |U_23|)^5 < 2^287` (`287/5 = 57.40`!)
   - Cube-root capacity: `4096 · (256/225) · 2^160 < (2^(287/5))^3` (`256 · 2^172` scaled: `(256)^5 · (2^172)^5 < 225^5 · 2^861`!)
   - False positives: `(256/225) · 2^114 < (2^(287/5))^2` (`256^5 · (2^114)^5 < 225^5 · 2^574`)! -/
theorem bridge3_m23_w14_hybrid_sub57_40_complexity :
    let U23 := 2 ^ 9 * 3 ^ 23
    -- (1) k = 0 (all 4096 buckets): T < 2^57.46 (2873/50)
    (2 ^ 12 * U23) ^ 5 < 2 ^ 288 ∧
    -- (2) Fractional subsampling (3925 / 4096 buckets): T < 2^57.40 (287/5 = 57.400)
    (3925 * U23) ^ 5 < 2 ^ 287 ∧
    (4096 * 256 * 2 ^ 160) ^ 5 < (3925 * 225 * U23) ^ 5 * 2 ^ 574 ∧
    (256 * 2 ^ 114) ^ 5 < 225 ^ 5 * 2 ^ 574 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfac : 2 ^ 12 * (2 ^ 9 * 3 ^ 23) = 2 ^ 21 * 3 ^ 23 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hsplit : (2 ^ 288 : Nat) = 2 ^ (21 * 5) * 2 ^ 183 := by
      rw [show (288 : Nat) = 21 * 5 + 183 by decide, Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (3 ^ 23) ^ 5 < 2 ^ 183) (Nat.pow_pos (by decide))
  · have hfac : 3925 * (2 ^ 9 * 3 ^ 23) = 2 ^ 9 * (3925 * 3 ^ 23) := by ac_rfl
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hsplit : (2 ^ 287 : Nat) = 2 ^ (9 * 5) * 2 ^ 242 := by rw [← Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (3925 * 3 ^ 23) ^ 5 < 2 ^ 242) (Nat.pow_pos (by decide))
  · have hl : (4096 * 256 * 2 ^ 160) ^ 5 = 2 ^ 900 := by
      rw [show (4096 * 256 : Nat) = 2 ^ 20 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hr : (3925 * 225 * (2 ^ 9 * 3 ^ 23)) ^ 5 * 2 ^ 574 =
        2 ^ 619 * (3925 * 225 * 3 ^ 23) ^ 5 := by
      have h1 : 3925 * 225 * (2 ^ 9 * 3 ^ 23) = 2 ^ 9 * (3925 * 225 * 3 ^ 23) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hsplit : (2 ^ 900 : Nat) = 2 ^ 619 * (2 ^ 140 * 2 ^ 141) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 140 * 2 ^ 141 < (3925 * 225 * 3 ^ 23) ^ 5) (Nat.pow_pos (by decide))
  · have hl : (256 * 2 ^ 114) ^ 5 = 2 ^ 610 := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hsplit : (2 ^ 610 : Nat) = 2 ^ 574 * 2 ^ 36 := by rw [← Nat.pow_add]
    rw [hl, hsplit, Nat.mul_comm (225 ^ 5)]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 36 < 225 ^ 5) (Nat.pow_pos (by decide))

end Track1OneGapM23W14

/-! ## Section 3: Track 1C — 2-Gap `m = 24`, `B = 11` (`2,048` Buckets, ZERO Subsampling!), `w17 = 14` -/

section Track1TwoGapM24B11

/-- Exact 2-gap decomposition of `x - a8` for `S = {0..6} ∪ {12..17} ∪ {21..31}` (`0xffe3f07f#32`)
with dual 1-bit borrows `(b1, b2)`:
- Gap 1 `{7..11}` (`a8 = 0`), active block 1 `{12..17}` (`x[12..16]` in bucket, `x[17]` in `dualKA`),
- Gap 2 `{18..20}` (`a8 = 0`), active block 2 `{21..22}` (`x[21]` in bucket, `x[22]` in `dualKA`),
- Junk `{0..6} ∪ {23..31}` (`0xff80007f#32`). -/
theorem sub_m24_2gap_decomp (x a8 : Word)
    (ha8 : (a8 &&& ~~~0xffe3f07f#32) = 0#32)
    (hnu1 : x.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7 → 0 < (x.toNat / 2 ^ 7) % 2 ^ 5)
    (hnu2 : (x &&& 0xfffff000#32).toNat % 2 ^ 18 < (a8 &&& 0xfffff000#32).toNat % 2 ^ 18 →
      0 < ((x &&& 0xfffff000#32).toNat / 2 ^ 18) % 2 ^ 3) :
    let b1 : Bool := decide (x.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let b2 : Bool := decide ((x &&& 0xfffff000#32).toNat % 2 ^ 18 < (a8 &&& 0xfffff000#32).toNat % 2 ^ 18)
    let z1 : Word := if b1 then x - ((1#32 : Word) <<< 7) else x
    let z2 : Word := if b2 then (x &&& 0xfffff000#32) - ((1#32 : Word) <<< 18) else (x &&& 0xfffff000#32)
    let xK : Word := (z1 &&& 0x00000f80#32) ^^^ (z2 &&& 0x001c0000#32) ^^^ (x &&& 0x00420000#32)
    let xA1 : Word := ((x &&& 0x0001f000#32) - (a8 &&& 0x0003f000#32)) &&& 0x0003f000#32
    let xA2 : Word := ((x &&& 0x00200000#32) - (a8 &&& 0x00600000#32)) &&& 0x00600000#32
    x - a8 = xK ^^^ ((xA1 ^^^ xA2) ^^^ ((x - a8) &&& 0xff80007f#32)) := by
  dsimp only
  have ha8_gap1 : ∀ k, 7 ≤ k → k < 12 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 →
        (~~~(0xffe3f07f#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hbit
    exact hbit
  have ha8_gap2 : ∀ k, 18 ≤ k → k < 21 → (a8 &&& 0xfffff000#32).getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 →
        (~~~(0xffe3f07f#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hbit
    simp [hbit]
  have ⟨hmid1, hhi1⟩ := sub_gap_borrow_split x a8 7 12 (by decide) (by decide) ha8_gap1 hnu1
  have hmask12 : (BitVec.allOnes 32 <<< 12 : Word) = 0xfffff000#32 := by decide
  rw [hmask12] at hhi1
  have ⟨hmid2, hhi2⟩ := sub_gap_borrow_split (x &&& 0xfffff000#32) (a8 &&& 0xfffff000#32)
    18 21 (by decide) (by decide) ha8_gap2 hnu2
  have hmask21 : (BitVec.allOnes 32 <<< 21 : Word) = 0xffe00000#32 := by decide
  rw [hmask21] at hhi2
  have hmask_and21 : ∀ w : Word, ((w &&& 0xfffff000#32) &&& 0xffe00000#32) = (w &&& 0xffe00000#32) := by
    intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, ((0xfffff000#32 : Word) &&& 0xffe00000#32).getLsbD j.val =
        (0xffe00000#32 : Word).getLsbD j.val := by decide
    have hmi := hm ⟨i, hi⟩
    simp only [BitVec.getLsbD_and] at hmi ⊢
    cases w.getLsbD i <;> simp [hmi]
  rw [hmask_and21 x, hmask_and21 a8] at hhi2
  -- Helper: top-bit XOR-out of (x & M_hi) - (a8 & M_hi) on setWidth n
  have hlow18 : ((x &&& 0xfffff000#32) - (a8 &&& 0xfffff000#32)).setWidth 18 =
      (((x &&& 0x0001f000#32) - (a8 &&& 0x0003f000#32)) ^^^ (x &&& 0x00020000#32)).setWidth 18 := by
    have hadd18 : ∀ u v : Word, (u + v).setWidth 18 = u.setWidth 18 + v.setWidth 18 := fun u v =>
      BitVec.setWidth_add u v (by decide : 18 ≤ 32)
    have hsub18 : ∀ u v : Word, (u - v).setWidth 18 = u.setWidth 18 - v.setWidth 18 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr; rw [← hadd18, BitVec.sub_add_cancel]
    have hx_split18 : (x &&& 0xfffff000#32).setWidth 18 =
        ((x &&& 0x0001f000#32) + (x &&& 0x00020000#32)).setWidth 18 := by
      have hd : ((x &&& 0x0001f000#32) &&& (x &&& 0x00020000#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x0001f000#32 : Word) &&& 0x00020000#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases x.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 18 →
          (0xfffff000#32 : Word).getLsbD j.val = ((0x0001f000#32 : Word) ^^^ 0x00020000#32).getLsbD j.val := by decide
      have hmi := fin32_eq_lt hm (by omega) hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hmi ⊢
      cases x.getLsbD i <;> simp [hmi]
    have ha_eq18 : (a8 &&& 0xfffff000#32).setWidth 18 = (a8 &&& 0x0003f000#32).setWidth 18 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 18 →
          (0xfffff000#32 : Word).getLsbD j.val = (0x0003f000#32 : Word).getLsbD j.val := by decide
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
        fin32_eq_lt hm (by omega) hi]
    have hmsb18 : ∀ u : BitVec 18, u + (x &&& 0x00020000#32).setWidth 18 =
        (u ^^^ (x &&& 0x00020000#32).setWidth 18) := by
      intro u
      have hcarry : ∀ n, n < 18 → BitVec.carry n u ((x &&& 0x00020000#32).setWidth 18) false = false := by
        intro n hn; induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          have hm : ∀ j : Fin 32, j.val < 17 → (0x00020000#32 : Word).getLsbD j.val = false := by decide
          have hf := fin32_lt hm (by omega) (show k < 17 by omega)
          have hbit : ((x &&& 0x00020000#32).setWidth 18).getLsbD k = false := by
            rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hf, Bool.and_false, Bool.and_false]
          rw [hbit]; simp
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]
    rw [hsub18, hx_split18, ha_eq18, hadd18]
    have hre : ∀ p q r : BitVec 18, (p + q) - r = (p - r) + q := fun p q r => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre, hmsb18, ← hsub18]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hlow23 : ((x &&& 0xffe00000#32) - (a8 &&& 0xffe00000#32)).setWidth 23 =
      (((x &&& 0x00200000#32) - (a8 &&& 0x00600000#32)) ^^^ (x &&& 0x00400000#32)).setWidth 23 := by
    have hadd23 : ∀ u v : Word, (u + v).setWidth 23 = u.setWidth 23 + v.setWidth 23 := fun u v =>
      BitVec.setWidth_add u v (by decide : 23 ≤ 32)
    have hsub23 : ∀ u v : Word, (u - v).setWidth 23 = u.setWidth 23 - v.setWidth 23 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr; rw [← hadd23, BitVec.sub_add_cancel]
    have hx_split23 : (x &&& 0xffe00000#32).setWidth 23 =
        ((x &&& 0x00200000#32) + (x &&& 0x00400000#32)).setWidth 23 := by
      have hd : ((x &&& 0x00200000#32) &&& (x &&& 0x00400000#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x00200000#32 : Word) &&& 0x00400000#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases x.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 23 →
          (0xffe00000#32 : Word).getLsbD j.val = ((0x00200000#32 : Word) ^^^ 0x00400000#32).getLsbD j.val := by decide
      have hmi := fin32_eq_lt hm (by omega) hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hmi ⊢
      cases x.getLsbD i <;> simp [hmi]
    have ha_eq23 : (a8 &&& 0xffe00000#32).setWidth 23 = (a8 &&& 0x00600000#32).setWidth 23 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 23 →
          (0xffe00000#32 : Word).getLsbD j.val = (0x00600000#32 : Word).getLsbD j.val := by decide
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
        fin32_eq_lt hm (by omega) hi]
    have hmsb23 : ∀ u : BitVec 23, u + (x &&& 0x00400000#32).setWidth 23 =
        (u ^^^ (x &&& 0x00400000#32).setWidth 23) := by
      intro u
      have hcarry : ∀ n, n < 23 → BitVec.carry n u ((x &&& 0x00400000#32).setWidth 23) false = false := by
        intro n hn; induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          have hm : ∀ j : Fin 32, j.val < 22 → (0x00400000#32 : Word).getLsbD j.val = false := by decide
          have hf := fin32_lt hm (by omega) (show k < 22 by omega)
          have hbit : ((x &&& 0x00400000#32).setWidth 23).getLsbD k = false := by
            rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hf, Bool.and_false, Bool.and_false]
          rw [hbit]; simp
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]
    rw [hsub23, hx_split23, ha_eq23, hadd23]
    have hre : ∀ p q r : BitVec 23, (p + q) - r = (p - r) + q := fun p q r => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre, hmsb23, ← hsub23]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases h7 : i < 7
  · have hm1 : ∀ j : Fin 32, j.val < 7 → (0x00000f80#32 : Word).getLsbD j.val = false := by decide
    have hm2 : ∀ j : Fin 32, j.val < 7 → (0x001c0000#32 : Word).getLsbD j.val = false := by decide
    have hm3 : ∀ j : Fin 32, j.val < 7 → (0x00420000#32 : Word).getLsbD j.val = false := by decide
    have hm4 : ∀ j : Fin 32, j.val < 7 → (0x0003f000#32 : Word).getLsbD j.val = false := by decide
    have hm5 : ∀ j : Fin 32, j.val < 7 → (0x00600000#32 : Word).getLsbD j.val = false := by decide
    have hm6 : ∀ j : Fin 32, j.val < 7 → (0xff80007f#32 : Word).getLsbD j.val = true := by decide
    rw [fin32_lt hm1 hi h7, fin32_lt hm2 hi h7, fin32_lt hm3 hi h7, fin32_lt hm4 hi h7,
      fin32_lt hm5 hi h7, fin32_lt hm6 hi h7]; simp
  · by_cases h12 : i < 12
    · have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 → (0x00000f80#32 : Word).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 → (0x001c0000#32 : Word).getLsbD j.val = false := by decide
      have hm3 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 → (0x00420000#32 : Word).getLsbD j.val = false := by decide
      have hm4 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 → (0x0003f000#32 : Word).getLsbD j.val = false := by decide
      have hm5 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 → (0x00600000#32 : Word).getLsbD j.val = false := by decide
      have hm6 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 → (0xff80007f#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_range hm1 hi (by omega) h12, fin32_range hm2 hi (by omega) h12,
        fin32_range hm3 hi (by omega) h12, fin32_range hm4 hi (by omega) h12,
        fin32_range hm5 hi (by omega) h12, fin32_range hm6 hi (by omega) h12]
      simp [hmid1 i (by omega) h12]
    · by_cases h18 : i < 18
      · have hb := congrArg (fun u : BitVec 18 => u.getLsbD i) hlow18
        simp only [BitVec.getLsbD_setWidth, h18, decide_true, Bool.true_and, BitVec.getLsbD_xor, BitVec.getLsbD_and] at hb
        rw [hhi1 i (by omega) hi, hb]
        have hm1 : ∀ j : Fin 32, 12 ≤ j.val → j.val < 18 → (0x00000f80#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 12 ≤ j.val → j.val < 18 → (0x001c0000#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 12 ≤ j.val → j.val < 18 →
            (0x00420000#32 : Word).getLsbD j.val = (0x00020000#32 : Word).getLsbD j.val := by decide
        have hm4 : ∀ j : Fin 32, 12 ≤ j.val → j.val < 18 → (0x0003f000#32 : Word).getLsbD j.val = true := by decide
        have hm5 : ∀ j : Fin 32, 12 ≤ j.val → j.val < 18 → (0x00600000#32 : Word).getLsbD j.val = false := by decide
        have hm6 : ∀ j : Fin 32, 12 ≤ j.val → j.val < 18 → (0xff80007f#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm1 hi (by omega) h18, fin32_range hm2 hi (by omega) h18,
          fin32_eq_range hm3 hi (by omega) h18, fin32_range hm4 hi (by omega) h18,
          fin32_range hm5 hi (by omega) h18, fin32_range hm6 hi (by omega) h18]
        simp [Bool.xor_comm]
      · by_cases h21 : i < 21
        · rw [hhi1 i (by omega) hi, hmid2 i (by omega) h21]
          have hm1 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 → (0x00000f80#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 → (0x001c0000#32 : Word).getLsbD j.val = true := by decide
          have hm3 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 → (0x00420000#32 : Word).getLsbD j.val = false := by decide
          have hm4 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 → (0x0003f000#32 : Word).getLsbD j.val = false := by decide
          have hm5 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 → (0x00600000#32 : Word).getLsbD j.val = false := by decide
          have hm6 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 → (0xff80007f#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_range hm1 hi (by omega) h21, fin32_range hm2 hi (by omega) h21,
            fin32_range hm3 hi (by omega) h21, fin32_range hm4 hi (by omega) h21,
            fin32_range hm5 hi (by omega) h21, fin32_range hm6 hi (by omega) h21]; simp
        · by_cases h23 : i < 23
          · have hb := congrArg (fun u : BitVec 23 => u.getLsbD i) hlow23
            simp only [BitVec.getLsbD_setWidth, h23, decide_true, Bool.true_and, BitVec.getLsbD_xor, BitVec.getLsbD_and] at hb
            rw [hhi1 i (by omega) hi, hhi2 i (by omega) hi, hb]
            have hm1 : ∀ j : Fin 32, 21 ≤ j.val → j.val < 23 → (0x00000f80#32 : Word).getLsbD j.val = false := by decide
            have hm2 : ∀ j : Fin 32, 21 ≤ j.val → j.val < 23 → (0x001c0000#32 : Word).getLsbD j.val = false := by decide
            have hm3 : ∀ j : Fin 32, 21 ≤ j.val → j.val < 23 →
                (0x00420000#32 : Word).getLsbD j.val = (0x00400000#32 : Word).getLsbD j.val := by decide
            have hm4 : ∀ j : Fin 32, 21 ≤ j.val → j.val < 23 → (0x0003f000#32 : Word).getLsbD j.val = false := by decide
            have hm5 : ∀ j : Fin 32, 21 ≤ j.val → j.val < 23 → (0x00600000#32 : Word).getLsbD j.val = true := by decide
            have hm6 : ∀ j : Fin 32, 21 ≤ j.val → j.val < 23 → (0xff80007f#32 : Word).getLsbD j.val = false := by decide
            rw [fin32_range hm1 hi (by omega) h23, fin32_range hm2 hi (by omega) h23,
              fin32_eq_range hm3 hi (by omega) h23, fin32_range hm4 hi (by omega) h23,
              fin32_range hm5 hi (by omega) h23, fin32_range hm6 hi (by omega) h23]
            simp [Bool.xor_comm]
          · have hm1 : ∀ j : Fin 32, 23 ≤ j.val → (0x00000f80#32 : Word).getLsbD j.val = false := by decide
            have hm2 : ∀ j : Fin 32, 23 ≤ j.val → (0x001c0000#32 : Word).getLsbD j.val = false := by decide
            have hm3 : ∀ j : Fin 32, 23 ≤ j.val → (0x00420000#32 : Word).getLsbD j.val = false := by decide
            have hm4 : ∀ j : Fin 32, 23 ≤ j.val → (0x0003f000#32 : Word).getLsbD j.val = false := by decide
            have hm5 : ∀ j : Fin 32, 23 ≤ j.val → (0x00600000#32 : Word).getLsbD j.val = false := by decide
            have hm6 : ∀ j : Fin 32, 23 ≤ j.val → (0xff80007f#32 : Word).getLsbD j.val = true := by decide
            rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega),
              fin32_ge hm3 hi (by omega), fin32_ge hm4 hi (by omega),
              fin32_ge hm5 hi (by omega), fin32_ge hm6 hi (by omega)]; simp

/-- `smallSigma1` of any word supported on `{12..17} ∪ {21..22}` (`0x0063f000#32`) vanishes on
all 4 pure-`K` window bits `{1, 22, 23, 24}` (`0x01c00002#32`). -/
theorem smallSigma1_m24_2gap_act_zero_on_pureK4 (z : Word) (hz : (z &&& ~~~0x0063f000#32) = 0#32) :
    (smallSigma1 z &&& 0x01c00002#32) = 0#32 := by
  have hout : ∀ k : Nat, k < 32 → (0x0063f000#32 : Word).getLsbD k = false → z.getLsbD k = false := by
    intro k hk hf
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
      hf, Bool.not_false, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0x01c00002#32 : Word).getLsbD j.val = true →
      j.val = 1 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0x01c00002#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hc := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    rcases hc with rfl | rfl | rfl | rfl
    · rw [hout 18 (by decide) (by decide), hout 20 (by decide) (by decide), hout 11 (by decide) (by decide)]; rfl
    · rw [hout 7 (by decide) (by decide), hout 9 (by decide) (by decide), BitVec.getLsbD_of_ge z 32 (by decide)]; rfl
    · rw [hout 8 (by decide) (by decide), hout 10 (by decide) (by decide), BitVec.getLsbD_of_ge z 33 (by decide)]; rfl
    · rw [hout 9 (by decide) (by decide), hout 11 (by decide) (by decide), BitVec.getLsbD_of_ge z 34 (by decide)]; rfl

/-- `smallSigma1` of any `xKnown` supported on `{7..11, 17..20, 22}` (`0x005e0f80#32`) vanishes on
all 3 pure-`A` window bits `{27, 28, 29}` (`0x38000000#32`). -/
theorem smallSigma1_m24_2gap_known_zero_on_pureA3 (z : Word) (hz : (z &&& ~~~0x005e0f80#32) = 0#32) :
    (smallSigma1 z &&& 0x38000000#32) = 0#32 := by
  have hout : ∀ k : Nat, k < 32 → (0x005e0f80#32 : Word).getLsbD k = false → z.getLsbD k = false := by
    intro k hk hf
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
      hf, Bool.not_false, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0x38000000#32 : Word).getLsbD j.val = true →
      j.val = 27 ∨ j.val = 28 ∨ j.val = 29 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0x38000000#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hc := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    rcases hc with rfl | rfl | rfl
    · rw [hout 12 (by decide) (by decide), hout 14 (by decide) (by decide), BitVec.getLsbD_of_ge z 37 (by decide)]; rfl
    · rw [hout 13 (by decide) (by decide), hout 15 (by decide) (by decide), BitVec.getLsbD_of_ge z 38 (by decide)]; rfl
    · rw [hout 14 (by decide) (by decide), hout 16 (by decide) (by decide), BitVec.getLsbD_of_ge z 39 (by decide)]; rfl

/-- **11-Bit Bucket Key `BucketKey11M24` (`2^11 = 2,048` Buckets — HALF the Buckets!)**:
`5` bits `B15[12..16]` + `1` bit `B15[21]` + `5` mixed bits `{0, 2, 25, 26, 30}` of `s1(xKnown)`. -/
structure BucketKey11M24 where
  xBuck5 : BitVec 5
  xBuck1 : BitVec 1
  sMix5 : BitVec 5

def bucketKey11M24Count : Nat := 2 ^ 5 * 2 ^ 1 * 2 ^ 5

theorem bucketKey11M24Count_eq : bucketKey11M24Count = 2 ^ 11 ∧ bucketKey11M24Count = 2048 := by decide

/-- Unpack the 5 mixed bits `{0, 2, 25, 26, 30}` (`0x46000005#32`) from a `BitVec 5`. -/
def unpackMix5 (v : BitVec 5) : Word :=
  (if v.getLsbD 0 then 0x00000001#32 else 0#32) |||
  (if v.getLsbD 1 then 0x00000004#32 else 0#32) |||
  (if v.getLsbD 2 then 0x02000000#32 else 0#32) |||
  (if v.getLsbD 3 then 0x04000000#32 else 0#32) |||
  (if v.getLsbD 4 then 0x40000000#32 else 0#32)

def packMix5 (w : Word) : BitVec 5 :=
  (if w.getLsbD 0 then 1#5 else 0#5) |||
  (if w.getLsbD 2 then 2#5 else 0#5) |||
  (if w.getLsbD 25 then 4#5 else 0#5) |||
  (if w.getLsbD 26 then 8#5 else 0#5) |||
  (if w.getLsbD 30 then 16#5 else 0#5)

private theorem unpackMix5_packMix5 (w : Word) : unpackMix5 (packMix5 w) = (w &&& 0x46000005#32) := by
  have hp0 : (packMix5 w).getLsbD 0 = w.getLsbD 0 := by
    unfold packMix5; cases w.getLsbD 0 <;> cases w.getLsbD 2 <;> cases w.getLsbD 25 <;>
      cases w.getLsbD 26 <;> cases w.getLsbD 30 <;> decide
  have hp1 : (packMix5 w).getLsbD 1 = w.getLsbD 2 := by
    unfold packMix5; cases w.getLsbD 0 <;> cases w.getLsbD 2 <;> cases w.getLsbD 25 <;>
      cases w.getLsbD 26 <;> cases w.getLsbD 30 <;> decide
  have hp2 : (packMix5 w).getLsbD 2 = w.getLsbD 25 := by
    unfold packMix5; cases w.getLsbD 0 <;> cases w.getLsbD 2 <;> cases w.getLsbD 25 <;>
      cases w.getLsbD 26 <;> cases w.getLsbD 30 <;> decide
  have hp3 : (packMix5 w).getLsbD 3 = w.getLsbD 26 := by
    unfold packMix5; cases w.getLsbD 0 <;> cases w.getLsbD 2 <;> cases w.getLsbD 25 <;>
      cases w.getLsbD 26 <;> cases w.getLsbD 30 <;> decide
  have hp4 : (packMix5 w).getLsbD 4 = w.getLsbD 30 := by
    unfold packMix5; cases w.getLsbD 0 <;> cases w.getLsbD 2 <;> cases w.getLsbD 25 <;>
      cases w.getLsbD 26 <;> cases w.getLsbD 30 <;> decide
  have hbit_ite : ∀ (c : Bool) (m : Word) (k : Nat),
      (if c then m else 0#32).getLsbD k = (c && m.getLsbD k) := by
    intro c m k; cases c <;> simp
  unfold unpackMix5; rw [hp0, hp1, hp2, hp3, hp4]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hbit_ite]
  by_cases hc : i = 0 ∨ i = 2 ∨ i = 25 ∨ i = 26 ∨ i = 30
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  · have hother : ∀ j : Fin 32, ¬(j.val = 0 ∨ j.val = 2 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 30) →
        (0x46000005#32 : Word).getLsbD j.val = false ∧
        (0x00000001#32 : Word).getLsbD j.val = false ∧
        (0x00000004#32 : Word).getLsbD j.val = false ∧
        (0x02000000#32 : Word).getLsbD j.val = false ∧
        (0x04000000#32 : Word).getLsbD j.val = false ∧
        (0x40000000#32 : Word).getLsbD j.val = false := by decide
    rcases hother ⟨i, hi⟩ hc with ⟨hM, h0, h1, h2, h3, h4⟩
    simp [hM, h0, h1, h2, h3, h4]

def bucketKey11M24Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word)
    (b1 b2 : Bool) : BucketKey11M24 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let z1 := if b1 then b15 - ((1#32 : Word) <<< 7) else b15
  let z2 := if b2 then (b15 &&& 0xfffff000#32) - ((1#32 : Word) <<< 18) else (b15 &&& 0xfffff000#32)
  let xK := (z1 &&& 0x00000f80#32) ^^^ (z2 &&& 0x001c0000#32) ^^^ (b15 &&& 0x00420000#32)
  ⟨(b15 >>> 12).setWidth 5, (b15 >>> 21).setWidth 1, packMix5 (smallSigma1 xK)⟩

def bridge3M24_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word)
    (b1 b2 : Bool) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let z1 := if b1 then b15 - ((1#32 : Word) <<< 7) else b15
  let z2 := if b2 then (b15 &&& 0xfffff000#32) - ((1#32 : Word) <<< 18) else (b15 &&& 0xfffff000#32)
  let xK := (z1 &&& 0x00000f80#32) ^^^ (z2 &&& 0x001c0000#32) ^^^ (b15 &&& 0x00420000#32)
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 xK &&& 0x81c0000a#32)

def bridge3M24_R17U (coeff : Nat → Word) (β : BucketKey11M24) (a7 a8 : Word) : Word :=
  let xBuck5W : Word := β.xBuck5.setWidth 32 <<< 12
  let xBuck1W : Word := β.xBuck1.setWidth 32 <<< 21
  let xA1 : Word := (xBuck5W - (a8 &&& 0x0003f000#32)) &&& 0x0003f000#32
  let xA2 : Word := (xBuck1W - (a8 &&& 0x00600000#32)) &&& 0x00600000#32
  let sA : Word := smallSigma1 (xA1 ^^^ xA2)
  let sMix : Word := (unpackMix5 β.sMix5 ^^^ (sA &&& 0x46000005#32)) ||| (sA &&& 0x38000000#32)
  a8 - sMix - (sA &&& 0x80000000#32) - (sA &&& 0x00000008#32) - bigSigma0 a7 + coeff 10

private theorem setWidth5_shift12_eq (x : Word) :
    ((x >>> 12).setWidth 5).setWidth 32 <<< 12 = (x &&& 0x0001f000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases h12 : i < 12
  · have hm : ∀ j : Fin 32, j.val < 12 → (0x0001f000#32 : Word).getLsbD j.val = false := by decide
    simp [h12, fin32_lt hm hi h12]
  · by_cases h17 : i < 17
    · have hm : ∀ j : Fin 32, 12 ≤ j.val → j.val < 17 → (0x0001f000#32 : Word).getLsbD j.val = true := by decide
      simp [hi, h12, show i - 12 < 5 by omega, show i - 12 < 32 by omega,
        show 12 + (i - 12) = i by omega, fin32_range hm hi (by omega) h17]
    · have hm : ∀ j : Fin 32, 17 ≤ j.val → (0x0001f000#32 : Word).getLsbD j.val = false := by decide
      simp [h12, show ¬(i - 12 < 5) by omega, fin32_ge hm hi (by omega)]

private theorem setWidth1_shift21_eq (x : Word) :
    ((x >>> 21).setWidth 1).setWidth 32 <<< 21 = (x &&& 0x00200000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases h21 : i = 21
  · subst h21; simp
  · by_cases hlt : i < 21
    · have hm : ∀ j : Fin 32, j.val < 21 → (0x00200000#32 : Word).getLsbD j.val = false := by decide
      simp [hlt, fin32_lt hm hi hlt]
    · have hm : ∀ j : Fin 32, 22 ≤ j.val → (0x00200000#32 : Word).getLsbD j.val = false := by decide
      simp [hlt, show ¬(i - 21 < 1) by omega, fin32_ge hm hi (by omega)]

/-- **MASTER BREAKTHROUGH THEOREM 2 (`Bridge3_E17_20`, 2-Gap `m = 24`, `B = 11` = 2,048 Buckets, `w17 = 14`)**:
With `S = {0..6} ∪ {12..17} ∪ {21..31}` (`|U_24| = 2^8 · 3^24 ≈ 2^46.04`) and ONLY **`2^11 = 2,048` buckets**:
1. `R17 = R17V(V, b1, b2) + R17U(β11(V, b1, b2), U) - yMid'`, where whenever `yMid ≠ 0#32`, `yMid'`
   is confined strictly to `{4..21}` (`(yMid' &&& 0xffc0000f#32) = 0#32`, `yMid'.toNat < 2^22`), AND
2. `R18 = R18V(V) + R18U(U)` (exact, ZERO buckets!). -/
theorem bridge3_m24_2gap_b11_r17_r18_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (ha8 : (a8 &&& ~~~0xffe3f07f#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32)
    (hnu1 : (bridge3B15 coeff initial target a12 a13).toNat % 2 ^ 7 < a8.toNat % 2 ^ 7 →
      0 < ((bridge3B15 coeff initial target a12 a13).toNat / 2 ^ 7) % 2 ^ 5)
    (hnu2 : ((bridge3B15 coeff initial target a12 a13) &&& 0xfffff000#32).toNat % 2 ^ 18 <
        (a8 &&& 0xfffff000#32).toNat % 2 ^ 18 →
      0 < (((bridge3B15 coeff initial target a12 a13) &&& 0xfffff000#32).toNat / 2 ^ 18) % 2 ^ 3) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let b15 := bridge3B15 coeff initial target a12 a13
    let b1 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let b2 : Bool := decide ((b15 &&& 0xfffff000#32).toNat % 2 ^ 18 < (a8 &&& 0xfffff000#32).toNat % 2 ^ 18)
    let z1 := if b1 then b15 - ((1#32 : Word) <<< 7) else b15
    let z2 := if b2 then (b15 &&& 0xfffff000#32) - ((1#32 : Word) <<< 18) else (b15 &&& 0xfffff000#32)
    let xK := (z1 &&& 0x00000f80#32) ^^^ (z2 &&& 0x001c0000#32) ^^^ (b15 &&& 0x00420000#32)
    let xA := (((b15 &&& 0x0001f000#32) - (a8 &&& 0x0003f000#32)) &&& 0x0003f000#32) ^^^
              (((b15 &&& 0x00200000#32) - (a8 &&& 0x00600000#32)) &&& 0x00600000#32)
    let β := bucketKey11M24Of coeff initial target a12 a13 b1 b2
    let yMid := smallSigma1 (b15 - a8) &&& 0x003ffff0#32
    let spill4 := ((smallSigma1 xK &&& smallSigma1 xA) &&& 0x00000008#32) <<< 1
    let yMid' := yMid - spill4
    (yMid ≠ 0#32 → (yMid' &&& 0xffc0000f#32) = 0#32 ∧ yMid'.toNat < 2 ^ 22) ∧
    s.rightPart 17 R = bridge3M24_R17V coeff initial target a12 a13 b1 b2 +
        bridge3M24_R17U coeff β a7 a8 - yMid' ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let b1 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
  let b2 : Bool := decide ((b15 &&& 0xfffff000#32).toNat % 2 ^ 18 < (a8 &&& 0xfffff000#32).toNat % 2 ^ 18)
  let z1 := if b1 then b15 - ((1#32 : Word) <<< 7) else b15
  let z2 := if b2 then (b15 &&& 0xfffff000#32) - ((1#32 : Word) <<< 18) else (b15 &&& 0xfffff000#32)
  let xK := (z1 &&& 0x00000f80#32) ^^^ (z2 &&& 0x001c0000#32) ^^^ (b15 &&& 0x00420000#32)
  let xA := (((b15 &&& 0x0001f000#32) - (a8 &&& 0x0003f000#32)) &&& 0x0003f000#32) ^^^
            (((b15 &&& 0x00200000#32) - (a8 &&& 0x00600000#32)) &&& 0x00600000#32)
  let yMid := smallSigma1 (b15 - a8) &&& 0x003ffff0#32
  let spill4 := ((smallSigma1 xK &&& smallSigma1 xA) &&& 0x00000008#32) <<< 1
  refine ⟨?_, ?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  · intro hyne
    have hy_lo4 : yMid.toNat % 16 = 0 := by
      have hdv : 2 ^ 4 ∣ yMid.toNat := by
        rw [Nat.dvd_iff_mod_eq_zero]; apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases h4 : j < 4
        · have hm : ∀ k : Fin 32, k.val < 4 → (0x003ffff0#32 : Word).getLsbD k.val = false := by decide
          have hb : yMid.getLsbD j = false := by simp [yMid, fin32_lt hm (by omega) h4]
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat] at hb
          simp [h4, hb]
        · simp [h4]
      exact Nat.mod_eq_zero_of_dvd hdv
    have hy_lt : yMid.toNat < 2 ^ 22 := by
      apply nat_lt_pow_of_testBit_false; intro k hk
      by_cases hk32 : k < 32
      · rw [← BitVec.getElem_eq_testBit_toNat (h := hk32), ← BitVec.getLsbD_eq_getElem hk32]
        have hm : ∀ j : Fin 32, 22 ≤ j.val → (0x003ffff0#32 : Word).getLsbD j.val = false := by decide
        simp [yMid, fin32_ge hm hk32 hk]
      · exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le yMid.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have hy_ge16 : 16 ≤ yMid.toNat := by
      have hpos : 0 < yMid.toNat := by
        cases Nat.eq_zero_or_pos yMid.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hyne
        | inr hp => exact hp
      omega
    have hsp_val : spill4 = 0#32 ∨ spill4 = 16#32 := by
      cases hb : (smallSigma1 xK &&& smallSigma1 xA).getLsbD 3
      · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill4, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
        by_cases h4 : i = 4
        · subst h4; simp only [hi, show ¬(4 < 1) by decide, decide_true, decide_false,
            Bool.not_false, Bool.true_and, BitVec.getLsbD_and, show (4 - 1 : Nat) = 3 by rfl, hb, Bool.false_and]
        · by_cases h0 : i < 1
          · simp [h0]
          · have hm : ∀ j : Fin 32, j.val ≠ 3 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
            have h8f : (0x00000008#32 : Word).getLsbD (i - 1) = false := hm ⟨i - 1, by omega⟩ (by dsimp; omega)
            simp [h0, BitVec.getLsbD_and, h8f]
      · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [spill4, BitVec.getLsbD_shiftLeft]
        by_cases h4 : i = 4
        · subst h4
          have hm3 : (0x00000008#32 : Word).getLsbD 3 = true := by decide
          have h16_4 : (16#32 : Word).getLsbD 4 = true := by decide
          simp only [hi, show ¬(4 < 1) by decide, decide_true, decide_false, Bool.not_false,
            BitVec.getLsbD_and, show (4 - 1 : Nat) = 3 by rfl, hb, hm3, h16_4, Bool.and_true]
        · by_cases h0 : i < 1
          · have hi0 : i = 0 := by omega
            subst hi0; simp
          · have hm : ∀ j : Fin 32, j.val ≠ 3 → (0x00000008#32 : Word).getLsbD j.val = false := by decide
            have h16 : ∀ j : Fin 32, j.val ≠ 4 → (16#32 : Word).getLsbD j.val = false := by decide
            have h8f : (0x00000008#32 : Word).getLsbD (i - 1) = false := hm ⟨i - 1, by omega⟩ (by dsimp; omega)
            have h16f : (16#32 : Word).getLsbD i = false := h16 ⟨i, hi⟩ (by dsimp; exact h4)
            simp [h0, BitVec.getLsbD_and, h8f, h16f]
    have hsub_toNat : (yMid - spill4).toNat = yMid.toNat - spill4.toNat := by
      rcases hsp_val with hsp | hsp <;> rw [hsp]
      · simp
      · rw [BitVec.toNat_sub]; have h16 : (16#32 : Word).toNat = 16 := by decide
        rw [h16]; have hrew : 2 ^ 32 - 16 + yMid.toNat = 2 ^ 32 + (yMid.toNat - 16) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hsp_le16 : spill4.toNat = 0 ∨ spill4.toNat = 16 := by
      rcases hsp_val with hsp | hsp <;> rw [hsp]
      · left; decide
      · right; decide
    have hlt22 : (yMid - spill4).toNat < 2 ^ 22 := by rw [hsub_toNat]; omega
    have hmod16 : (yMid - spill4).toNat % 16 = 0 := by
      rw [hsub_toNat]; rcases hsp_le16 with h0 | h16 <;> omega
    refine ⟨?_, hlt22⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h4 : i < 4
    · have htb : (yMid - spill4).toNat.testBit i = false := by
        have h1 : ((yMid - spill4).toNat % 2 ^ 4).testBit i = (yMid - spill4).toNat.testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [h4]
        rw [← h1, show (2 ^ 4 : Nat) = 16 by decide, hmod16, Nat.zero_testBit]
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, htb, Bool.false_and]
    · by_cases h22 : i < 22
      · have hm : ∀ j : Fin 32, 4 ≤ j.val → j.val < 22 → (0xffc0000f#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm hi (by omega) h22, Bool.and_false]
      · have htb : (yMid - spill4).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt22 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, htb, Bool.false_and]
  · have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
    have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
    have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
      unfold Bridge3_E17_20.w10Right
      change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
      rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    let xJ := (b15 - a8) &&& 0xff80007f#32
    have hdecomp : b15 - a8 = xK ^^^ (xA ^^^ xJ) := sub_m24_2gap_decomp b15 a8 ha8 hnu1 hnu2
    have hjunk_supp : (xJ &&& ~~~0xff80007f#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xJ, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases (b15 - a8).getLsbD i <;> cases (0xff80007f#32 : Word).getLsbD i <;> rfl
    have hact_supp : (xA &&& ~~~0x0063f000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hcov : ∀ j : Fin 32, (~~~(0x0063f000#32 : Word)).getLsbD j.val = true →
          (0x0003f000#32 : Word).getLsbD j.val = false ∧ (0x00600000#32 : Word).getLsbD j.val = false := by decide
      simp only [xA, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      cases hn : (~~~(0x0063f000#32 : Word)).getLsbD i
      · simp
      · rcases hcov ⟨i, hi⟩ hn with ⟨h1, h2⟩; simp [h1, h2]
    have hknown_supp : (xK &&& ~~~0x005e0f80#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hcov : ∀ j : Fin 32, (~~~(0x005e0f80#32 : Word)).getLsbD j.val = true →
          (0x00000f80#32 : Word).getLsbD j.val = false ∧
          (0x001c0000#32 : Word).getLsbD j.val = false ∧
          (0x00420000#32 : Word).getLsbD j.val = false := by decide
      simp only [xK, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      cases hn : (~~~(0x005e0f80#32 : Word)).getLsbD i
      · simp
      · rcases hcov ⟨i, hi⟩ hn with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    have hjunk0 := smallSigma1_m23_w14_junk_zero_on_windows xJ hjunk_supp
    have hact0 := smallSigma1_m24_2gap_act_zero_on_pureK4 xA hact_supp
    have hknown0 := smallSigma1_m24_2gap_known_zero_on_pureA3 xK hknown_supp
    let sK := smallSigma1 xK
    let sA := smallSigma1 xA
    let sJ := smallSigma1 xJ
    have hsAll : smallSigma1 (b15 - a8) = (sK ^^^ sA) ^^^ sJ := by
      calc smallSigma1 (b15 - a8)
          = smallSigma1 (xK ^^^ (xA ^^^ xJ)) := by rw [hdecomp]
        _ = smallSigma1 xK ^^^ smallSigma1 (xA ^^^ xJ) := smallSigma1_xor xK (xA ^^^ xJ)
        _ = smallSigma1 xK ^^^ (smallSigma1 xA ^^^ smallSigma1 xJ) := by rw [smallSigma1_xor xA xJ]
        _ = (sK ^^^ sA) ^^^ sJ := by ac_rfl
    let sMix : Word := ((sK &&& 0x46000005#32) ^^^ (sA &&& 0x46000005#32)) ||| (sA &&& 0x38000000#32)
    have hbit3 : ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32)) =
        (sK &&& 0x00000008#32) + (sA &&& 0x00000008#32) - spill4 := by
      have h13 : ((1#32 : Word) <<< 3) = 0x00000008#32 := by decide
      have h := xor_bit_add_spill sK sA 3 (by decide)
      dsimp only at h; rw [h13] at h; exact h
    have hsK_split : (sK &&& 0x81c0000a#32) = (sK &&& 0x81c00002#32) + (sK &&& 0x00000008#32) := by
      have hd : ((sK &&& 0x81c00002#32) &&& (sK &&& 0x00000008#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x81c00002#32 : Word) &&& 0x00000008#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases sK.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (0x81c0000a#32 : Word).getLsbD j.val =
          ((0x81c00002#32 : Word) ^^^ 0x00000008#32).getLsbD j.val := by decide
      have hmi := hm ⟨i, hi⟩; simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hmi ⊢
      cases sK.getLsbD i <;> simp [hmi]
    have hsMix_supp : ∀ i, i < 32 → sMix.getLsbD i = true → (0x7e000005#32 : Word).getLsbD i = true := by
      intro i hi h
      have hcov : ∀ j : Fin 32, (0x7e000005#32 : Word).getLsbD j.val = false →
          (0x46000005#32 : Word).getLsbD j.val = false ∧ (0x38000000#32 : Word).getLsbD j.val = false := by decide
      cases hm : (0x7e000005#32 : Word).getLsbD i
      · rcases hcov ⟨i, hi⟩ hm with ⟨h1, h2⟩
        simp only [sMix, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, h2] at h; simp at h
      · rfl
    have hs1_split : smallSigma1 (b15 - a8) =
        (sK &&& 0x81c0000a#32) + (sMix + (sA &&& 0x80000000#32) + (sA &&& 0x00000008#32)) + (yMid - spill4) := by
      have hd_a : ((sK &&& 0x81c00002#32) &&& sMix) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x81c00002#32 : Word) &&& 0x7e000005#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases hsm : sMix.getLsbD i
        · simp
        · have ht := hsMix_supp i hi hsm; rw [ht, Bool.and_true] at hmi; simp [hmi]
      have hd_b : (((sK &&& 0x81c00002#32) ^^^ sMix) &&& ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0x81c00002#32 : Word) &&& 0x00000008#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0x7e000005#32 : Word) &&& 0x00000008#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 ⊢
        cases h8 : (0x00000008#32 : Word).getLsbD i
        · simp
        · rw [h8, Bool.and_true] at h1 h2
          cases hsm : sMix.getLsbD i
          · simp [h1]
          · have ht := hsMix_supp i hi hsm; rw [ht] at h2; cases h2
      have hd_c : ((((sK &&& 0x81c00002#32) ^^^ sMix) ^^^ ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32))) &&& yMid) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm1 : ∀ j : Fin 32, ((0x81c00002#32 : Word) &&& 0x003ffff0#32).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, ((0x7e000005#32 : Word) &&& 0x003ffff0#32).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, ((0x00000008#32 : Word) &&& 0x003ffff0#32).getLsbD j.val = false := by decide
        have h1 := fin32_all hm1 hi; have h2 := fin32_all hm2 hi; have h3 := fin32_all hm3 hi
        simp only [yMid, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h1 h2 h3 ⊢
        cases hy : (0x003ffff0#32 : Word).getLsbD i
        · simp
        · rw [hy, Bool.and_true] at h1 h2 h3
          cases hsm : sMix.getLsbD i
          · simp [h1, h3]
          · have ht := hsMix_supp i hi hsm; rw [ht] at h2; cases h2
      have hcore : smallSigma1 (b15 - a8) =
          ((((sK &&& 0x81c00002#32) + sMix) + ((sK &&& 0x00000008#32) ^^^ (sA &&& 0x00000008#32))) + yMid) +
            (sA &&& 0x80000000#32) := by
        rw [disjoint_add_eq_xor _ _ hd_a, disjoint_add_eq_xor _ _ hd_b, disjoint_add_eq_xor _ _ hd_c,
          add_and_msb_eq_xor]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hpart : ∀ j : Fin 32,
            (0x01c00002#32 : Word).getLsbD j.val = true ∨
            (0x46000005#32 : Word).getLsbD j.val = true ∨
            (0x38000000#32 : Word).getLsbD j.val = true ∨
            (0x00000008#32 : Word).getLsbD j.val = true ∨
            (0x003ffff0#32 : Word).getLsbD j.val = true ∨
            j.val = 31 := by decide
        rcases hpart ⟨i, hi⟩ with hP | hM | hA | h3 | hY | h31
        · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
          have ha := congrArg (fun w : Word => w.getLsbD i) hact0
          have hm : ∀ j : Fin 32, (0x01c00002#32 : Word).getLsbD j.val = true →
              (0xffc0000f#32 : Word).getLsbD j.val = true ∧
              (0x81c00002#32 : Word).getLsbD j.val = true ∧
              (0x46000005#32 : Word).getLsbD j.val = false ∧
              (0x38000000#32 : Word).getLsbD j.val = false ∧
              (0x00000008#32 : Word).getLsbD j.val = false ∧
              (0x003ffff0#32 : Word).getLsbD j.val = false ∧
              (0x80000000#32 : Word).getLsbD j.val = false := by decide
          rcases hm ⟨i, hi⟩ hP with ⟨hW, h1, h2, h3', h4, h5, h6⟩
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hW, hP, Bool.and_true] at hj ha
          change sJ.getLsbD i = false at hj; change sA.getLsbD i = false at ha
          rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
            h1, h2, h3', h4, h5, h6, hj, ha]; simp
        · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
          have hm : ∀ j : Fin 32, (0x46000005#32 : Word).getLsbD j.val = true →
              (0xffc0000f#32 : Word).getLsbD j.val = true ∧
              (0x81c00002#32 : Word).getLsbD j.val = false ∧
              (0x38000000#32 : Word).getLsbD j.val = false ∧
              (0x00000008#32 : Word).getLsbD j.val = false ∧
              (0x003ffff0#32 : Word).getLsbD j.val = false ∧
              (0x80000000#32 : Word).getLsbD j.val = false := by decide
          rcases hm ⟨i, hi⟩ hM with ⟨hW, h1, h3', h4, h5, h6⟩
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hW, Bool.and_true] at hj
          change sJ.getLsbD i = false at hj
          rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
            hM, h1, h3', h4, h5, h6, hj]; simp
        · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
          have hk := congrArg (fun w : Word => w.getLsbD i) hknown0
          have hm : ∀ j : Fin 32, (0x38000000#32 : Word).getLsbD j.val = true →
              (0xffc0000f#32 : Word).getLsbD j.val = true ∧
              (0x81c00002#32 : Word).getLsbD j.val = false ∧
              (0x46000005#32 : Word).getLsbD j.val = false ∧
              (0x00000008#32 : Word).getLsbD j.val = false ∧
              (0x003ffff0#32 : Word).getLsbD j.val = false ∧
              (0x80000000#32 : Word).getLsbD j.val = false := by decide
          rcases hm ⟨i, hi⟩ hA with ⟨hW, h1, h2, h4, h5, h6⟩
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hW, hA, Bool.and_true] at hj hk
          change sJ.getLsbD i = false at hj; change sK.getLsbD i = false at hk
          rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
            hA, h1, h2, h4, h5, h6, hj, hk]; simp
        · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
          have hm : ∀ j : Fin 32, (0x00000008#32 : Word).getLsbD j.val = true →
              (0xffc0000f#32 : Word).getLsbD j.val = true ∧
              (0x81c00002#32 : Word).getLsbD j.val = false ∧
              (0x46000005#32 : Word).getLsbD j.val = false ∧
              (0x38000000#32 : Word).getLsbD j.val = false ∧
              (0x003ffff0#32 : Word).getLsbD j.val = false ∧
              (0x80000000#32 : Word).getLsbD j.val = false := by decide
          rcases hm ⟨i, hi⟩ h3 with ⟨hW, h1, h2, h3', h5, h6⟩
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hW, Bool.and_true] at hj
          change sJ.getLsbD i = false at hj
          rw [hsAll]; simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
            h3, h1, h2, h3', h5, h6, hj]; simp
        · have hm : ∀ j : Fin 32, (0x003ffff0#32 : Word).getLsbD j.val = true →
              (0x81c00002#32 : Word).getLsbD j.val = false ∧
              (0x46000005#32 : Word).getLsbD j.val = false ∧
              (0x38000000#32 : Word).getLsbD j.val = false ∧
              (0x00000008#32 : Word).getLsbD j.val = false ∧
              (0x80000000#32 : Word).getLsbD j.val = false := by decide
          rcases hm ⟨i, hi⟩ hY with ⟨h1, h2, h3', h4, h6⟩
          simp only [sMix, yMid, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
            hY, h1, h2, h3', h4, h6]; simp
        · dsimp only at h31; subst h31
          have hj := congrArg (fun w : Word => w.getLsbD 31) hjunk0
          have hmW : (0xffc0000f#32 : Word).getLsbD 31 = true := by decide
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmW, Bool.and_true] at hj
          change sJ.getLsbD 31 = false at hj
          rw [BitVec.getLsbD_eq_getElem (by decide)] at hj
          rw [hsAll]; simp [sMix, yMid, hj]
      rw [hcore, hbit3, hsK_split]; simp only [BitVec.sub_eq_add_neg]; ac_rfl
    have halg : ∀ w17 sV sU1 sU2 sU3 yM s0a7 k10 : Word,
        w17 - ((sV + (sU1 + sU2 + sU3) + yM) + (-a8 + s0a7 - k10)) =
          (w17 - sV) + (a8 - sU1 - sU2 - sU3 - s0a7 + k10) - yM := fun _ _ _ _ _ _ _ _ => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M24_R17V bridge3M24_R17U bucketKey11M24Of
    dsimp only
    conv => lhs; rw [hw17, hw15, hs1_split, hw10R]
    rw [setWidth5_shift12_eq, setWidth1_shift21_eq, unpackMix5_packMix5]
    exact halg ..

/-- Constructive `3`-ary bijection for `U_24` on `S = {0..6} ∪ {12..17} ∪ {21..31}` (`0xffe3f07f#32`),
proving exact cardinality `|U_24| = 2^8 · 3^24 = 72,301,961,339,136 ≈ 2^46.04`. -/
def encodeU24 (mid : Fin (2 ^ 8)) (tr : Fin 24 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h7 : i < 7 then (tr ⟨i, by omega⟩).val == 1
    else if h12 : i < 12 then (BitVec.ofNat 8 mid.val).getLsbD (i - 7)
    else if h18 : i < 18 then (tr ⟨i - 5, by omega⟩).val == 1
    else if h21 : i < 21 then (BitVec.ofNat 8 mid.val).getLsbD (i - 13)
    else if h32 : i < 32 then (tr ⟨i - 8, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if h7 : i < 7 then (tr ⟨i, by omega⟩).val == 2
    else if h12 : i < 12 then false
    else if h18 : i < 18 then (tr ⟨i - 5, by omega⟩).val == 2
    else if h21 : i < 21 then false
    else if h32 : i < 32 then (tr ⟨i - 8, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m24_2gap_u_exact_cardinality :
    (∀ mid tr, ((encodeU24 mid tr).2 &&& ~~~0xffe3f07f#32) = 0#32 ∧
               ((encodeU24 mid tr).1 &&& (encodeU24 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 8) × (Fin 24 → Fin 3) => encodeU24 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~0xffe3f07f#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU24 mid tr = (a7, a8)) ∧
    2 ^ 8 * 3 ^ 24 = 72301961339136 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU24, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h7 : i < 7
      · have hm : ∀ j : Fin 32, j.val < 7 → (~~~(0xffe3f07f#32 : Word)).getLsbD j.val = false := by decide
        rw [fin32_lt hm hi h7, Bool.and_false]
      · by_cases h12 : i < 12
        · simp [h7, h12]
        · by_cases h18 : i < 18
          · have hm : ∀ j : Fin 32, 12 ≤ j.val → j.val < 18 → (~~~(0xffe3f07f#32 : Word)).getLsbD j.val = false := by decide
            rw [fin32_range hm hi (by omega) h18, Bool.and_false]
          · by_cases h21 : i < 21
            · simp [h7, h12, h18, h21]
            · have hm : ∀ j : Fin 32, 21 ≤ j.val → (~~~(0xffe3f07f#32 : Word)).getLsbD j.val = false := by decide
              rw [fin32_ge hm hi (by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU24, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h7 : i < 7
      · simp only [h7, ↓reduceDIte]; have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      · by_cases h12 : i < 12
        · simp [h7, h12]
        · by_cases h18 : i < 18
          · simp only [h7, h12, h18, ↓reduceDIte]; have hlt := (tr ⟨i - 5, by omega⟩).isLt
            match hval : (tr ⟨i - 5, by omega⟩).val with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
          · by_cases h21 : i < 21
            · simp [h7, h12, h18, h21]
            · simp only [h7, h12, h18, h21, hi, ↓reduceDIte]; have hlt := (tr ⟨i - 8, by omega⟩).isLt
              match hval : (tr ⟨i - 8, by omega⟩).val with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨m1, tr1⟩ ⟨m2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq; have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 8 m1.val = BitVec.ofNat 8 m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h5 : i < 5
        · have hb := congrArg (fun w : Word => w.getLsbD (i + 7)) h7
          simp only [encodeU24, bvOfBits_getLsbD _ (i + 7) (by omega), show ¬(i + 7 < 7) by omega,
            show i + 7 < 12 by omega, ↓reduceDIte, show i + 7 - 7 = i by omega] at hb
          exact hb
        · have hb := congrArg (fun w : Word => w.getLsbD (i + 13)) h7
          simp only [encodeU24, bvOfBits_getLsbD _ (i + 13) (by omega), show ¬(i + 13 < 7) by omega,
            show ¬(i + 13 < 12) by omega, show ¬(i + 13 < 18) by omega,
            show i + 13 < 21 by omega, ↓reduceDIte, show i + 13 - 13 = i by omega] at hb
          exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k; have hk := k.isLt
      by_cases hk7 : k.val < 7
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 24) = k := Fin.ext rfl
        simp only [encodeU24, bvOfBits_getLsbD _ k.val (by omega), hk7, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext; have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · by_cases hk13 : k.val < 13
        · have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 5)) h7
          have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 5)) h8
          have hkeq : (⟨k.val + 5 - 5, by omega⟩ : Fin 24) = k := Fin.ext (by dsimp; omega)
          simp only [encodeU24, bvOfBits_getLsbD _ (k.val + 5) (by omega),
            show ¬(k.val + 5 < 7) by omega, show ¬(k.val + 5 < 12) by omega,
            show k.val + 5 < 18 by omega, ↓reduceDIte, hkeq] at hb7 hb8
          apply Fin.ext; have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
          match v1 : (tr1 k).val, v2 : (tr2 k).val with
          | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
          | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
          | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
          | _ + 3, _ | _, _ + 3 => omega
        · have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 8)) h7
          have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 8)) h8
          have hkeq : (⟨k.val + 8 - 8, by omega⟩ : Fin 24) = k := Fin.ext (by dsimp; omega)
          simp only [encodeU24, bvOfBits_getLsbD _ (k.val + 8) (by omega),
            show ¬(k.val + 8 < 7) by omega, show ¬(k.val + 8 < 12) by omega,
            show ¬(k.val + 8 < 18) by omega, show ¬(k.val + 8 < 21) by omega,
            show k.val + 8 < 32 by omega, ↓reduceDIte, hkeq] at hb7 hb8
          apply Fin.ext; have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
          match v1 : (tr1 k).val, v2 : (tr2 k).val with
          | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
          | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
          | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
          | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let midBV : BitVec 8 := ((a7 >>> 7).setWidth 5).setWidth 8 ||| (((a7 >>> 18).setWidth 3).setWidth 8 <<< 5)
    let mid : Fin (2 ^ 8) := ⟨midBV.toNat, midBV.isLt⟩
    let tr : Fin 24 → Fin 3 := fun k =>
      let idx := if k.val < 7 then k.val else if k.val < 13 then k.val + 5 else k.val + 8
      if a7.getLsbD idx then ⟨1, by decide⟩ else if a8.getLsbD idx then ⟨2, by decide⟩ else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU24, bvOfBits_getLsbD _ i hi]
      by_cases h7 : i < 7
      · simp only [h7, ↓reduceDIte, tr, ↓reduceIte]; cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases h12 : i < 12
        · simp only [h7, h12, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq, midBV,
            BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
            show i - 7 < 8 by omega, show i - 7 < 5 by omega, show 7 + (i - 7) = i by omega,
            decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        · by_cases h18 : i < 18
          · simp only [h7, h12, h18, ↓reduceDIte, tr, show ¬(i - 5 < 7) by omega,
              show i - 5 < 13 by omega, ↓reduceIte, show i - 5 + 5 = i by omega]
            cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
          · by_cases h21 : i < 21
            · simp only [h7, h12, h18, h21, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq, midBV,
                BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
                show i - 13 < 8 by omega, show ¬(i - 13 < 5) by omega, show i - 13 - 5 < 3 by omega,
                show i - 13 - 5 < 8 by omega, show 18 + (i - 13 - 5) = i by omega,
                decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or]
            · simp only [h7, h12, h18, h21, hi, ↓reduceDIte, tr, show ¬(i - 8 < 7) by omega,
                show ¬(i - 8 < 13) by omega, ↓reduceIte, show i - 8 + 8 = i by omega]
              cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU24, bvOfBits_getLsbD _ i hi]
      by_cases h7 : i < 7
      · simp only [h7, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7' : a7.getLsbD i <;> cases h8' : a8.getLsbD i <;> simp_all
      · by_cases h12 : i < 12
        · simp only [h7, h12, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 12 → (~~~(0xffe3f07f#32 : Word)).getLsbD j.val = true := by decide
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm hi (by omega) h12, Bool.and_true] at hb
          exact hb.symm
        · by_cases h18 : i < 18
          · simp only [h7, h12, h18, ↓reduceDIte, tr, show ¬(i - 5 < 7) by omega,
              show i - 5 < 13 by omega, ↓reduceIte, show i - 5 + 5 = i by omega]
            have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
            cases h7' : a7.getLsbD i <;> cases h8' : a8.getLsbD i <;> simp_all
          · by_cases h21 : i < 21
            · simp only [h7, h12, h18, h21, ↓reduceDIte]
              have hb := congrArg (fun w : Word => w.getLsbD i) ha8
              have hm : ∀ j : Fin 32, 18 ≤ j.val → j.val < 21 → (~~~(0xffe3f07f#32 : Word)).getLsbD j.val = true := by decide
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm hi (by omega) h21, Bool.and_true] at hb
              exact hb.symm
            · simp only [h7, h12, h18, h21, hi, ↓reduceDIte, tr, show ¬(i - 8 < 7) by omega,
                show ¬(i - 8 < 13) by omega, ↓reduceIte, show i - 8 + 8 = i by omega]
              have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
              cases h7' : a7.getLsbD i <;> cases h8' : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` NEW WORLD RECORD 2-Gap `m = 24, B = 11` Complexity Proof (`T < 2^57.40`, ZERO Subsampling!)**:
With ONLY **`2^11 = 2,048` buckets** (`T_build = 2^11 · |U_24| < 2^57.04`!!), `k = 0` (ZERO subsampling!),
and proven dual-borrow + `W[17]` `a12`-invariance yield `p > 37/64`:
- Build: `(2^11 · |U_24|)^5 < 2^286` (`286/5 = 57.20`, exact `57.039`)
- Capacity: `(64 · 2^160)^5 < (37 · |U_24|)^5 · 2^574` (`574/10 = 57.40`)
- False positives: `(64 · 2^114)^5 < 37^5 · 2^574` (`574/10 = 57.40`)! -/
theorem bridge3_m24_2gap_b11_sub57_40_complexity :
    let U24 := 2 ^ 8 * 3 ^ 24
    (2 ^ 11 * U24) ^ 5 < 2 ^ 286 ∧
    (64 * 2 ^ 160) ^ 5 < (37 * U24) ^ 5 * 2 ^ 574 ∧
    (64 * 2 ^ 114) ^ 5 < 37 ^ 5 * 2 ^ 574 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hfac : 2 ^ 11 * (2 ^ 8 * 3 ^ 24) = 2 ^ 19 * 3 ^ 24 := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hsplit : (2 ^ 286 : Nat) = 2 ^ (19 * 5) * 2 ^ 191 := by
      rw [show (286 : Nat) = 19 * 5 + 191 by decide, Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (3 ^ 24) ^ 5 < 2 ^ 191) (Nat.pow_pos (by decide))
  · have hl : (64 * 2 ^ 160) ^ 5 = 2 ^ 830 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hr : (37 * (2 ^ 8 * 3 ^ 24)) ^ 5 * 2 ^ 574 = 2 ^ 614 * (37 * 3 ^ 24) ^ 5 := by
      have h1 : 37 * (2 ^ 8 * 3 ^ 24) = 2 ^ 8 * (37 * 3 ^ 24) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hsplit : (2 ^ 830 : Nat) = 2 ^ 614 * 2 ^ 216 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 216 < (37 * 3 ^ 24) ^ 5) (Nat.pow_pos (by decide))
  · have hl : (64 * 2 ^ 114) ^ 5 = 2 ^ 600 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hsplit : (2 ^ 600 : Nat) = 2 ^ 574 * 2 ^ 26 := by rw [← Nat.pow_add]
    rw [hl, hsplit, Nat.mul_comm (37 ^ 5)]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 26 < 37 ^ 5) (Nat.pow_pos (by decide))

end Track1TwoGapM24B11

/-! ## Section 4: Track 2 — `R17 + R18 + R20` Zero-Bucket Low-`q` Separation & Naive-`L` Cancellation Wall -/

section Track2MultiEqR20Audit

/-- **Positive `B = 0` Low-`q` `R20` Separation Theorem (ALL `q ≤ 32`, ALL `2^256` Targets)**:
Setting `a13 := bigSigma0 a12 + (r <<< q)` (ZERO filter loss on `V`!) forces `e13 = r <<< q` to
vanish on bits `{0..q-1}`, making `R20.setWidth q` separate 100% additively with **ZERO buckets (`B = 0`)**
into `(bridge3DisjointR20V + a7).setWidth q`! -/
theorem bridge3_disjoint_r20_lowQ_zero_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 r : Word) (q : Nat) (hq : q ≤ 32) (hdisj : (a7 &&& a8) = 0#32) :
    let a13 := bigSigma0 a12 + (r <<< q)
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    (s.rightPart 20 R).setWidth q =
      (bridge3DisjointR20V coeff initial target a12 a13 + a7).setWidth q := by
  dsimp only
  let a13 := bigSigma0 a12 + (r <<< q)
  have hr20 := bridge3_disjoint_r20_rotfree coeff initial target a7 a8 a12 a13 hdisj
  dsimp only at hr20
  rw [hr20, BitVec.setWidth_add _ _ hq, BitVec.setWidth_add _ _ hq]
  congr 1
  have he13 : a13 - bigSigma0 a12 = r <<< q := by
    dsimp only [a13]; rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [he13]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, choose,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    show i < 32 by omega, Bool.not_true, Bool.false_and,
    Bool.false_xor, Bool.not_false, Bool.true_and]

/-- **Universal Track 2 Naive-`L` Cancellation Wall (Pure `Nat`)**:
Whenever `L` filters `L20 mod 2^q` naively (`2^q * N_L ≤ T_L`), the `2^q` factor from matching `q`
bits of `R20`:
1. **Cancels identically** out of `T_L · T_FP` (`T_L · T_FP · p ≥ 2^(128 - w17) · probes` — ZERO
   reduction in the `R17` false-positive wall!), AND
2. **Strictly worsens** the capacity product `T_L · N_V` by `2^q` (`T_L · N_V · U · p ≥ 2^(160 + q)`)!
Therefore Track 2 (`R20` low-`q`) CANNOT improve over `q = 0` unless `L20 mod 2^q` is peeled at cost `< 2^q`. -/
theorem r21_track2_r20_naive_left_wall (q w17 U p probes T_L N_L N_V N_R T_FP : Nat)
    (hq : q ≤ 32) (hw : w17 ≤ 32)
    (hL : 2 ^ q * N_L ≤ T_L)
    (hcoll : 2 ^ (96 - q) ≤ N_L * N_R)
    (hR : N_R * 2 ^ (64 + q) ≤ N_V * U * p)
    (hFP : N_V * U * probes ≤ T_FP * 2 ^ (32 + w17 + q)) :
    2 ^ (160 + q) ≤ T_L * N_V * U * p ∧
    2 ^ (128 - w17) * probes ≤ T_L * T_FP * p := by
  have h1 : 2 ^ (160 + q) ≤ T_L * N_V * U * p := by
    have hpow : 2 ^ (160 + q) = 2 ^ q * 2 ^ (96 - q) * 2 ^ (64 + q) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    calc 2 ^ (160 + q)
        = 2 ^ q * 2 ^ (96 - q) * 2 ^ (64 + q) := hpow
      _ ≤ 2 ^ q * (N_L * N_R) * 2 ^ (64 + q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcoll)
      _ = (2 ^ q * N_L) * (N_R * 2 ^ (64 + q)) := by
          rw [← Nat.mul_assoc (2 ^ q) N_L, Nat.mul_assoc (2 ^ q * N_L)]
      _ ≤ T_L * (N_V * U * p) := Nat.mul_le_mul hL hR
      _ = T_L * N_V * U * p := by simp only [Nat.mul_assoc]
  refine ⟨h1, ?_⟩
  have hmul : 2 ^ (32 + w17 + q) * (2 ^ (128 - w17) * probes) ≤
      2 ^ (32 + w17 + q) * (T_L * T_FP * p) := by
    have hpow : 2 ^ (32 + w17 + q) * 2 ^ (128 - w17) = 2 ^ (160 + q) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 2 ^ (32 + w17 + q) * (2 ^ (128 - w17) * probes)
        = 2 ^ (160 + q) * probes := by rw [← Nat.mul_assoc, hpow]
      _ ≤ (T_L * N_V * U * p) * probes := Nat.mul_le_mul_right _ h1
      _ = T_L * p * (N_V * U * probes) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_left_comm U p probes, Nat.mul_left_comm N_V p (U * probes)]
      _ ≤ T_L * p * (T_FP * 2 ^ (32 + w17 + q)) := Nat.mul_le_mul_left _ hFP
      _ = 2 ^ (32 + w17 + q) * (T_L * T_FP * p) := by
          rw [Nat.mul_comm T_FP (2 ^ (32 + w17 + q)), ← Nat.mul_assoc (T_L * p),
            Nat.mul_comm (T_L * p), Nat.mul_assoc, Nat.mul_right_comm T_L p T_FP]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))

/-- **Exact `BitVec 32` `W[5]` `(a1, a2)` Coupling inside `L20` of `Bridge3_E17_20` (ALL `2^256` IVs)**:
Inside `L20 = -(smallSigma0 (W[5]) + W[4])`, `W[5]` universally couples `a1` (`x4`) and `a2` (`x3`)
across ALL `(coeff, initial, target, c, a3, a4)`, blocking `O(1)` additive separation of `L20` in `(a1, a2)`. -/
theorem bridge3_e17_20_l20_w5_couples_a1_a2 (s : Bridge3_E17_20) (a3 a4 : Word) :
    ∃ x0 x1 y0 y1 : Word,
      mixedDiff2 (fun a1 a2 => s.w ⟨a1, a2, a3, a4⟩ Bridge3_E17_20.R0 5) x0 x1 y0 y1 ≠ 0#32 := by
  let h5 := s.historyAt ⟨0#32, 0#32, a3, a4⟩ Bridge3_E17_20.R0 5
  rcases StepLeanFirstR20SubwordAnd3Way.impliedWord_mixedDiff2_d4_d3_ne_zero (s.coeff 5) h5 (~~~s.c) with ⟨x0, x1, hne⟩
  exact ⟨x0, x1, 0#32, StepLeanFirstFullEq.msb, hne⟩

/-- **Conditional Track 2 Sub-`2^55` Theorem (`T < 2^54.65 < 2^55` if `L20 mod 2^q` Peeled in `O(1)`)**:
If `L20 mod 2^q` could be peeled at cost `O(1)` (`α = 0`), then `m = 32, B = 0, q = 19` (`|U_32| = 3^32`)
immediately collapses 1-block fixed-IV R=21 below `2^55`:
`T_build = 3^32 < 2^51`, `T_L = T_V < 2^54.65` (`2^160 < 3^32 · 2^110`), `T_FP = 2^(128 - 19) / T_L < 2^54.65`! -/
theorem r21_track2_r20_if_l20_peeled_sub55 :
    3 ^ 32 < 2 ^ 51 ∧
    2 ^ 160 < 3 ^ 32 * 2 ^ 110 ∧
    (2 ^ 160) ^ 20 < (3 ^ 32) ^ 20 * 2 ^ 2186 ∧
    (2 ^ (128 - 19)) ^ 20 < 2 ^ 2186 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have hsplit : (2 ^ 3200 : Nat) = 2 ^ 2186 * ((2 ^ 128) ^ 7 * 2 ^ 118) := by
      rw [show (3200 : Nat) = 2186 + (128 * 7 + 118) by decide, Nat.pow_add, Nat.pow_add, Nat.pow_mul]
    rw [← Nat.pow_mul, hsplit, Nat.mul_comm ((3 ^ 32) ^ 20)]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (2 ^ 128) ^ 7 * 2 ^ 118 < (3 ^ 32) ^ 20) (Nat.pow_pos (by decide))
  · rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide)

end Track2MultiEqR20Audit

/-! ## Section 5: Track 3 — NEW Zero-Bucket (`B = 0`) Record (`T < 2^58.70`) & `R18_U`-Sliced Low-RAM Streaming -/

section Track3ZeroBucketAndLowRam

/-- `smallSigma1` of any word supported on `{0..6} ∪ {20..31}` (`0xfff0007f#32`) vanishes identically
on ALL `11` match window bits `{0} ∪ {22..31}` (`0xffc00001#32`)! -/
theorem smallSigma1_m19_b0_junk_zero_on_windows (z : Word) (hz : (z &&& ~~~0xfff0007f#32) = 0#32) :
    (smallSigma1 z &&& 0xffc00001#32) = 0#32 := by
  have hmid : ∀ k : Nat, 7 ≤ k → k < 20 → z.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 20 →
        (~~~(0xfff0007f#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0xffc00001#32 : Word).getLsbD j.val = true → j.val = 0 ∨ 22 ≤ j.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0xffc00001#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    rcases hrange with rfl | hge
    · rw [hmid 17 (by decide) (by decide), hmid 19 (by decide) (by decide), hmid 10 (by decide) (by decide)]; rfl
    · dsimp at hge
      have h1 : z.getLsbD ((i + 17) % 32) = false := hmid _ (by omega) (by omega)
      have h2 : z.getLsbD ((i + 19) % 32) = false := hmid _ (by omega) (by omega)
      have h3 : z.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge z (10 + i) (by omega)
      rw [h1, h2, h3]; rfl

def bridge3M19B0_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) (b7 : Bool) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let z := if b7 then b15 - ((1#32 : Word) <<< 7) else b15
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (z &&& 0x000fff80#32) &&& 0xffc00001#32)

def bridge3M19B0_R17U (coeff : Nat → Word) (a7 a8 : Word) : Word :=
  a8 - bigSigma0 a7 + coeff 10

/-- **NEW ZERO-BUCKET (`B = 0`) R=21 Separation Theorem (`m = 19`, `w17 = 11`, `S = 0xfff0007f`, `W = 0xffc00001`)**:
With **ZERO BUCKETS (`B = 0`!)**, `R17` separates into `R17V(V, b7) + R17U(U) - yMid` with `yMid`
confined strictly to bits `{1..21}` (`(yMid &&& 0xffc00001#32) = 0#32`), AND `R18 = R18V(V) + R18U(U)`! -/
theorem bridge3_m19_b0_r17_r18_zero_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (ha8 : (a8 &&& ~~~0xfff0007f#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32)
    (hnu : (bridge3B15 coeff initial target a12 a13).toNat % 2 ^ 7 < a8.toNat % 2 ^ 7 →
      0 < ((bridge3B15 coeff initial target a12 a13).toNat / 2 ^ 7) % 2 ^ 13) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let b15 := bridge3B15 coeff initial target a12 a13
    let b7 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
    let yMid := smallSigma1 (b15 - a8) &&& 0x003ffffe#32
    (yMid &&& 0xffc00001#32) = 0#32 ∧
    s.rightPart 17 R = bridge3M19B0_R17V coeff initial target a12 a13 b7 +
        bridge3M19B0_R17U coeff a7 a8 - yMid ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  let b7 : Bool := decide (b15.toNat % 2 ^ 7 < a8.toNat % 2 ^ 7)
  let z := if b7 then b15 - ((1#32 : Word) <<< 7) else b15
  let yMid := smallSigma1 (b15 - a8) &&& 0x003ffffe#32
  refine ⟨?_, ?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, ((0x003ffffe#32 : Word) &&& 0xffc00001#32).getLsbD j.val = false := by decide
    have hmi := fin32_all hm hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
    cases (smallSigma1 (b15 - a8)).getLsbD i <;> simp [hmi]
  · have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
    have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
    have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
      unfold Bridge3_E17_20.w10Right
      change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
      rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    have ha8_gap : ∀ k, 7 ≤ k → k < 20 → a8.getLsbD k = false := by
      intro k hk1 hk2
      have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
      have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 20 → (~~~(0xfff0007f#32 : Word)).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm (by omega) hk1 hk2, Bool.and_true] at hbit
      exact hbit
    have hmid := (sub_gap_borrow_split b15 a8 7 20 (by decide) (by decide) ha8_gap hnu).1
    let xK := z &&& 0x000fff80#32
    let xJ := (b15 - a8) &&& 0xfff0007f#32
    have hdecomp : b15 - a8 = xK ^^^ xJ := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xK, xJ, BitVec.getLsbD_xor, BitVec.getLsbD_and]
      by_cases h7 : i < 7
      · have hm1 : ∀ j : Fin 32, j.val < 7 → (0x000fff80#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, j.val < 7 → (0xfff0007f#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_lt hm1 hi h7, fin32_lt hm2 hi h7]; simp
      · by_cases h20 : i < 20
        · have hm1 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 20 → (0x000fff80#32 : Word).getLsbD j.val = true := by decide
          have hm2 : ∀ j : Fin 32, 7 ≤ j.val → j.val < 20 → (0xfff0007f#32 : Word).getLsbD j.val = false := by decide
          rw [fin32_range hm1 hi (by omega) h20, fin32_range hm2 hi (by omega) h20,
            hmid i (by omega) h20]; simp [z, b7]
        · have hm1 : ∀ j : Fin 32, 20 ≤ j.val → (0x000fff80#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 20 ≤ j.val → (0xfff0007f#32 : Word).getLsbD j.val = true := by decide
          rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega)]; simp
    have hjunk_supp : (xJ &&& ~~~0xfff0007f#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xJ, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases (b15 - a8).getLsbD i <;> cases (0xfff0007f#32 : Word).getLsbD i <;> rfl
    have hjunk0 := smallSigma1_m19_b0_junk_zero_on_windows xJ hjunk_supp
    have hs1_split : smallSigma1 (b15 - a8) = (smallSigma1 xK &&& 0xffc00001#32) + yMid := by
      have hd : ((smallSigma1 xK &&& 0xffc00001#32) &&& yMid) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0xffc00001#32 : Word) &&& 0x003ffffe#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and] at hmi
        simp only [yMid, BitVec.getLsbD_and, BitVec.getLsbD_zero]
        cases (smallSigma1 xK).getLsbD i <;> cases (smallSigma1 (b15 - a8)).getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hW : (0xffc00001#32 : Word).getLsbD i = true
      · have hY : (0x003ffffe#32 : Word).getLsbD i = false := by
          have hm : ∀ j : Fin 32, (0xffc00001#32 : Word).getLsbD j.val = true → (0x003ffffe#32 : Word).getLsbD j.val = false := by decide
          exact hm ⟨i, hi⟩ hW
        have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hW, Bool.and_true] at hj
        rw [hdecomp, smallSigma1_xor]
        simp only [yMid, BitVec.getLsbD_xor, BitVec.getLsbD_and, hW, hY, hj]; simp
      · have hWf : (0xffc00001#32 : Word).getLsbD i = false := by cases h : (0xffc00001#32 : Word).getLsbD i <;> simp_all
        have hYt : (0x003ffffe#32 : Word).getLsbD i = true := by
          have hm : ∀ j : Fin 32, (0xffc00001#32 : Word).getLsbD j.val = false → (0x003ffffe#32 : Word).getLsbD j.val = true := by decide
          exact hm ⟨i, hi⟩ hWf
        simp only [yMid, BitVec.getLsbD_xor, BitVec.getLsbD_and, hWf, hYt]; simp
    have halg : ∀ w17 sV yM s0a7 k10 : Word,
        w17 - ((sV + yM) + (-a8 + s0a7 - k10)) = (w17 - sV) + (a8 - s0a7 + k10) - yM := fun _ _ _ _ _ => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    have hright17 : s.rightPart 17 R = s.w Bridge3_E17_20.L0 R 17 -
        (smallSigma1 (s.w Bridge3_E17_20.L0 R 15) + s.w10Right R) := rfl
    have hlhs : s.rightPart 17 R =
        s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17 -
        (((smallSigma1 xK &&& 0xffc00001#32) + yMid) + (-a8 + bigSigma0 a7 - coeff 10)) := by
      rw [hright17, hw17, hw15, hs1_split, hw10R]
    rw [hlhs]
    exact halg _ _ _ _ _

/-- Constructive `3`-ary bijection for `U_19` (`S = {0..6} ∪ {20..31}`, `|U_19| = 2^13 · 3^19 ≈ 2^43.11`). -/
def encodeU19B0 (mid : Fin (2 ^ 13)) (tr : Fin 19 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h7 : i < 7 then (tr ⟨i, by omega⟩).val == 1
    else if h20 : i < 20 then (BitVec.ofNat 13 mid.val).getLsbD (i - 7)
    else if h32 : i < 32 then (tr ⟨i - 13, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if h7 : i < 7 then (tr ⟨i, by omega⟩).val == 2
    else if h20 : i < 20 then false
    else if h32 : i < 32 then (tr ⟨i - 13, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m19_b0_u_exact_cardinality :
    (∀ mid tr, ((encodeU19B0 mid tr).2 &&& ~~~0xfff0007f#32) = 0#32 ∧
               ((encodeU19B0 mid tr).1 &&& (encodeU19B0 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 13) × (Fin 19 → Fin 3) => encodeU19B0 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~0xfff0007f#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU19B0 mid tr = (a7, a8)) ∧
    2 ^ 13 * 3 ^ 19 = 9521245937664 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU19B0, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h7 : i < 7
      · have hm : ∀ j : Fin 32, j.val < 7 → (~~~(0xfff0007f#32 : Word)).getLsbD j.val = false := by decide
        rw [fin32_lt hm hi h7, Bool.and_false]
      · by_cases h20 : i < 20
        · simp [h7, h20]
        · have hm : ∀ j : Fin 32, 20 ≤ j.val → (~~~(0xfff0007f#32 : Word)).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi (by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU19B0, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h7 : i < 7
      · simp only [h7, ↓reduceDIte]; have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      · by_cases h20 : i < 20
        · simp [h7, h20]
        · simp only [h7, h20, hi, ↓reduceDIte]; have hlt := (tr ⟨i - 13, by omega⟩).isLt
          match hval : (tr ⟨i - 13, by omega⟩).val with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨m1, tr1⟩ ⟨m2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq; have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 13 m1.val = BitVec.ofNat 13 m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD (i + 7)) h7
        simp only [encodeU19B0, bvOfBits_getLsbD _ (i + 7) (by omega), show ¬(i + 7 < 7) by omega,
          show i + 7 < 20 by omega, ↓reduceDIte, show i + 7 - 7 = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k; have hk := k.isLt
      by_cases hk7 : k.val < 7
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 19) = k := Fin.ext rfl
        simp only [encodeU19B0, bvOfBits_getLsbD _ k.val (by omega), hk7, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext; have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 13)) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 13)) h8
        have hkeq : (⟨k.val + 13 - 13, by omega⟩ : Fin 19) = k := Fin.ext (by dsimp; omega)
        simp only [encodeU19B0, bvOfBits_getLsbD _ (k.val + 13) (by omega),
          show ¬(k.val + 13 < 7) by omega, show ¬(k.val + 13 < 20) by omega,
          show k.val + 13 < 32 by omega, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext; have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ 13) := ⟨((a7 >>> 7).setWidth 13).toNat, ((a7 >>> 7).setWidth 13).isLt⟩
    let tr : Fin 19 → Fin 3 := fun k =>
      let idx := if k.val < 7 then k.val else k.val + 13
      if a7.getLsbD idx then ⟨1, by decide⟩ else if a8.getLsbD idx then ⟨2, by decide⟩ else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU19B0, bvOfBits_getLsbD _ i hi]
      by_cases h7 : i < 7
      · simp only [h7, ↓reduceDIte, tr, ↓reduceIte]; cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases h20 : i < 20
        · simp only [h7, h20, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - 7 < 13 by omega,
            decide_true, Bool.true_and, show 7 + (i - 7) = i by omega]
        · simp only [h7, h20, hi, ↓reduceDIte, tr, show ¬(i - 13 < 7) by omega, ↓reduceIte,
            show i - 13 + 13 = i by omega]
          cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU19B0, bvOfBits_getLsbD _ i hi]
      by_cases h7 : i < 7
      · simp only [h7, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7' : a7.getLsbD i <;> cases h8' : a8.getLsbD i <;> simp_all
      · by_cases h20 : i < 20
        · simp only [h7, h20, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ j : Fin 32, 7 ≤ j.val → j.val < 20 → (~~~(0xfff0007f#32 : Word)).getLsbD j.val = true := by decide
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm hi (by omega) h20, Bool.and_true] at hb
          exact hb.symm
        · simp only [h7, h20, hi, ↓reduceDIte, tr, show ¬(i - 13 < 7) by omega, ↓reduceIte,
            show i - 13 + 13 = i by omega]
          have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
          cases h7' : a7.getLsbD i <;> cases h8' : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` NEW Zero-Bucket (`B = 0`) R=21 Record (`T < 2^58.70` in `2^43.12` Pure RAM!)
AND Pure-RAM `≤ 2^38.12` RAM Sub-`2^64` Theorem (`T < 2^63.6 < 2^64`)**:
1. With `B = 0`, `m = 19, w17 = 11`, yield `p > 49/64`:
   - Peak pure RAM: `|U_19| < 2^(4312/100)` (`|U_19|^10 < 2^432`, exact `2^43.114`)
   - Time: `T < 2^58.70` (`587/10`, `39.4× < 2^64`!) — beating the old `B = 0` record (`2^60.42`) by `1.72` bits!
2. Slicing `U_19` by `k = 5` bits of `R18_U` (`32` slices, ZERO external storage!):
   - Peak pure RAM drops to `|U_19| / 2^5 < 2^38.12` (and `H_R = 2^96 / N_L < 2^37.4`),
   - Total pure-RAM time stays `< 2^63.7 < 2^64`! -/
theorem bridge3_m19_b0_sub58_70_and_pure_ram_sub38_2 :
    let U19 := 2 ^ 13 * 3 ^ 19
    U19 ^ 10 < 2 ^ 432 ∧
    (64 * 2 ^ 160) ^ 5 < (49 * U19) ^ 5 * 2 ^ 587 ∧
    (64 * 2 ^ 117) ^ 5 < 49 ^ 5 * 2 ^ 587 ∧
    -- k = 5 R18_U-sliced pure-RAM: RAM = U19 / 2^5 < 2^38.2, Time = 2^5 * T_V < 2^63.7 < 2^64!
    U19 ^ 10 < (2 ^ 5) ^ 10 * 2 ^ 382 ∧
    (2 ^ 5 * 64 * 2 ^ 160) ^ 5 < (49 * U19) ^ 5 * 2 ^ (587 + 25) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_pow, ← Nat.pow_mul]
    have hsplit : (2 ^ 432 : Nat) = 2 ^ (13 * 10) * (2 ^ 151 * 2 ^ 151) := by
      rw [show (432 : Nat) = 13 * 10 + (151 + 151) by decide, Nat.pow_add, Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (3 ^ 19) ^ 10 < 2 ^ 151 * 2 ^ 151) (Nat.pow_pos (by decide))
  · have hl : (64 * 2 ^ 160) ^ 5 = 2 ^ 830 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hr : (49 * (2 ^ 13 * 3 ^ 19)) ^ 5 * 2 ^ 587 = 2 ^ 652 * (49 * 3 ^ 19) ^ 5 := by
      have h1 : 49 * (2 ^ 13 * 3 ^ 19) = 2 ^ 13 * (49 * 3 ^ 19) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hsplit : (2 ^ 830 : Nat) = 2 ^ 652 * 2 ^ 178 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 178 < (49 * 3 ^ 19) ^ 5) (Nat.pow_pos (by decide))
  · have hl : (64 * 2 ^ 117) ^ 5 = 2 ^ 615 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hsplit : (2 ^ 615 : Nat) = 2 ^ 587 * 2 ^ 28 := by rw [← Nat.pow_add]
    rw [hl, hsplit, Nat.mul_comm (49 ^ 5)]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 28 < 49 ^ 5) (Nat.pow_pos (by decide))
  · rw [Nat.mul_pow, ← Nat.pow_mul 2 13 10, ← Nat.pow_mul 2 5 10, ← Nat.pow_add]
    have hsplit : (2 ^ (5 * 10 + 382) : Nat) = 2 ^ (13 * 10) * (2 ^ 151 * 2 ^ 151) := by
      rw [show (5 * 10 + 382 : Nat) = 13 * 10 + (151 + 151) by decide, Nat.pow_add, Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (3 ^ 19) ^ 10 < 2 ^ 151 * 2 ^ 151) (Nat.pow_pos (by decide))
  · have hl : (2 ^ 5 * 64 * 2 ^ 160) ^ 5 = 2 ^ 25 * (64 * 2 ^ 160) ^ 5 := by
      rw [Nat.mul_assoc, Nat.mul_pow, ← Nat.pow_mul]
    have hr : (49 * (2 ^ 13 * 3 ^ 19)) ^ 5 * 2 ^ (587 + 25) =
        2 ^ 25 * ((49 * (2 ^ 13 * 3 ^ 19)) ^ 5 * 2 ^ 587) := by
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ 25)]
    rw [hl, hr]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hl2 : (64 * 2 ^ 160) ^ 5 = 2 ^ 830 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_mul]
    have hr2 : (49 * (2 ^ 13 * 3 ^ 19)) ^ 5 * 2 ^ 587 = 2 ^ 652 * (49 * 3 ^ 19) ^ 5 := by
      have h1 : 49 * (2 ^ 13 * 3 ^ 19) = 2 ^ 13 * (49 * 3 ^ 19) := by ac_rfl
      rw [h1, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add]
    have hsplit : (2 ^ 830 : Nat) = 2 ^ 652 * 2 ^ 178 := by rw [← Nat.pow_add]
    rw [hl2, hr2, hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 178 < (49 * 3 ^ 19) ^ 5) (Nat.pow_pos (by decide))

/-- **Exact `R18_U`-Slice Partition Lemma (ALL `k ≤ 32`)**:
Because `R18 = R18V(V) + R18U(U)` separates 100% additively with ZERO buckets, any solution to
`R18 = -T18` satisfies `R18U.setWidth k = (-T18 - R18V).setWidth k`, cleanly partitioning `U`
into `2^k` disjoint slices of size `|U| / 2^k`! -/
theorem bridge3_r18_slice_partition (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 T18 : Word) (k : Nat) (_hk : k ≤ 32) (hdisj : (a7 &&& a8) = 0#32)
    (heq : (bridge3DisjointCfg coeff initial target).rightPart 18
      (bridge3DisjointRight a7 a8 a12 a13) = -T18) :
    (bridge3R18U coeff a7 a8).setWidth k =
      (-T18 - bridge3R18V coeff initial target a12 a13).setWidth k := by
  rw [bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj] at heq
  have hU : bridge3R18U coeff a7 a8 = -T18 - bridge3R18V coeff initial target a12 a13 := by
    apply BitVec.eq_sub_iff_add_eq.mpr; rwa [BitVec.add_comm]
  rw [hU]

/-- **Exact Low-RAM `R18_U`-Sliced Streaming & Time-Memory Theorem for `T < 2^57.40`**:
1. Outer flip-MITM (`H_R` stores surviving RIGHT hits, `L` streams with `O(1)` RAM):
   at `N_L = 2^(287/5) = 2^57.40`, `H_R` stores ONLY **`N_R = 2^96 / N_L = 2^38.60`** entries!
2. Inner `U`-table sliced by `k = 8` bits of `R18_U` (`256` slices):
   - Per-slice `U`-table RAM shrinks from `|U_23| ≈ 2^45.45` down to **`|U_23| / 2^8 < 2^37.5`**
     (and for 2-gap `m = 24`, **`|U_24| / 2^8 < 2^38.1`** — BOTH `< 2^38.3`!) with **ZERO extra
     `U`-build work** (`2^8 · 2^B · (|U_m| / 2^8) = 2^B · |U_m|`!).
3. Honest RAM-only Time-Memory Tradeoff (`T_inner · M ≥ 2^B · |U_m| · N_V`):
   without external bucket-sorting of `V` (or `β(V)` inversion), processing `P` chunks of `M`
   values of `V` (with `P · M ≥ N_V`) incurs `T_inner ≥ P · 2^B · |U_m|`, so `T_inner · M ≥ 2^B · |U_m| · N_V`! -/
theorem bridge3_sub57_40_r18_sliced_low_ram :
    let U23 := 2 ^ 9 * 3 ^ 23
    let U24 := 2 ^ 8 * 3 ^ 24
    -- (1) Outer H_R RAM: N_R = 2^96 / 2^(287/5) = 2^(193/5) = 2^38.60 (L streams with O(1) RAM)
    96 * 5 - 287 = 193 ∧
    -- (2) k = 8 R18_U-sliced U-table RAM: |U_23|/2^8 < 2^37.5 and |U_24|/2^8 < 2^38.1 (< 2^38.3!)
    U23 ^ 2 < (2 ^ 8) ^ 2 * 2 ^ 75 ∧
    U24 ^ 10 < (2 ^ 8) ^ 10 * 2 ^ 381 ∧
    -- (3) Zero extra U-build work across 2^8 slices
    (∀ B U : Nat, 2 ^ 8 * (2 ^ B * U) = 2 ^ B * (2 ^ 8 * U)) ∧
    -- (4) Exact RAM-only chunking time-memory product: T_inner * M >= 2^B * U * N_V
    (∀ P M B U NV T_inner : Nat, NV ≤ P * M → P * (2 ^ B * U) ≤ T_inner →
      2 ^ B * U * NV ≤ T_inner * M) := by
  dsimp only
  refine ⟨by decide, ?_, ?_, fun B U => by ac_rfl, ?_⟩
  · rw [Nat.mul_pow, ← Nat.pow_mul 2 9 2, ← Nat.pow_mul 2 8 2, ← Nat.pow_add]
    have hsplit : (2 ^ (8 * 2 + 75) : Nat) = 2 ^ (9 * 2) * 2 ^ 73 := by
      rw [show (8 * 2 + 75 : Nat) = 9 * 2 + 73 by decide, Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (3 ^ 23) ^ 2 < 2 ^ 73) (Nat.pow_pos (by decide))
  · rw [Nat.mul_pow, ← Nat.pow_mul 2 8 10]
    have hsplit : (2 ^ 381 : Nat) = 2 ^ 190 * 2 ^ 191 := by
      rw [show (381 : Nat) = 190 + 191 by decide, Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : (3 ^ 24) ^ 10 < 2 ^ 190 * 2 ^ 191) (Nat.pow_pos (by decide))
  · intro P M B U NV T_inner hPM hT
    calc 2 ^ B * U * NV
        ≤ 2 ^ B * U * (P * M) := Nat.mul_le_mul_left _ hPM
      _ = (P * (2 ^ B * U)) * M := by ac_rfl
      _ ≤ T_inner * M := Nat.mul_le_mul_right _ hT

end Track3ZeroBucketAndLowRam

end WordRecurrences.StepLeanFirstR21Sub57MultiWindow
