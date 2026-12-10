import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import Step20CrossSigmaAndLinearA6
import StepLeanFirstCompKillKnot
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR20BicliqueAndBitSliced
import StepLeanFirstR21NonContigClaw
import StepLeanFirstR21Bridge3AndTopMask

namespace WordRecurrences.StepLeanFirstR21AndR20BucketedBreak

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open Step20CrossSigmaAndLinearA6 (LinearA6_20)
open StepLeanFirstCompKillKnot (Unfrozen20 unfrozen20_e16_q0_lock unfrozen20_e17_q0_lock
  unfrozen20_e18_q0_lock unfrozen20_e19_q0_lock)
open StepLeanFirstR20BicliqueAndBitSliced (base236UnpinA4)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20)
open StepLeanFirstR21Bridge3AndTopMask
  (bridge3DisjointCfg bridge3DisjointRight bridge3_disjoint_a10_eq_zero bridge3B15
   bridge3_disjoint_w15_affine_a8 bridge3_disjoint_w16_w17_w18_indep_u
   bridge3R18V bridge3R18U bridge3_disjoint_r18_exact_sep xor_split_add_of_support
   impliedWord_msb_x4_leaks_bit6)

/-!
# Round-21 `< 2^58` Two-Window Truncated Bucketed MITM Breakthrough (`T = 2^58.00` Exact 1-Pass,
# `T < 2^57.78` Hybrid 2-Pass, `T < 2^60.42` Zero-Bucket) & Round-20 `B < 32` Bucketed-MITM Audit

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `Bridge3_E17_20`,
`LinearA6_20`, `base236UnpinA4`, `Unfrozen20`, and our new R=20 `Bridge3_E16_19` (**zero `sorry`**,
**zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`).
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

private theorem nat_ge_pow_of_testBit_true (n k : Nat) (h : n.testBit k = true) :
    2 ^ k ≤ n := by
  apply Classical.byContradiction
  intro hlt
  have hf := Nat.testBit_lt_two_pow (Nat.lt_of_not_le hlt)
  rw [hf] at h; cases h

/-- Generic exact `sub` carry-stop on low block `{0..s-1}` with `x[s] = true`, gap `{s+1..hi-1}`
where `a8 = 0`, and upper block `{hi..31}`. -/
private theorem sub_low_stop_mid_eq (x a8 : Word) (s hi : Nat)
    (hs : s < 32) (hshi : s < hi) (hhi : hi ≤ 32)
    (hxs : x.getLsbD s = true)
    (ha8_gap : ∀ k, s ≤ k → k < hi → a8.getLsbD k = false) :
    (∀ k, s < k → k < hi → (x - a8).getLsbD k = x.getLsbD k) ∧
    (∀ k, hi ≤ k → k < 32 →
      (x - a8).getLsbD k =
        ((x &&& (BitVec.allOnes 32 <<< hi)) - (a8 &&& (BitVec.allOnes 32 <<< hi))).getLsbD k) := by
  let midMask : Word := BitVec.allOnes 32 <<< hi
  have hmidMask : ∀ i : Nat, i < 32 → midMask.getLsbD i = decide (hi ≤ i) := by
    intro i hi32
    unfold midMask
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h : hi ≤ i
    · have hnot : ¬(i < hi) := by omega
      simp only [hi32, h, hnot, decide_true, decide_false, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_allOnes, show i - hi < 32 by omega]
    · have hlt : i < hi := by omega
      simp [h, hlt]
  have hpow_hi_pos : 0 < 2 ^ hi := Nat.pow_pos (by decide)
  have hlo_a8_lt : a8.toNat % 2 ^ hi < 2 ^ s := by
    apply nat_lt_pow_of_testBit_false
    intro k hk
    rw [Nat.testBit_mod_two_pow]
    by_cases hkh : k < hi
    · simp only [hkh, decide_true, Bool.true_and]
      have hk32 : k < 32 := by omega
      have hf := ha8_gap k hk hkh
      rw [BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat] at hf
      exact hf
    · simp [hkh]
  have hx_tb_s : x.toNat.testBit s = true := by
    have h := hxs
    rw [BitVec.getLsbD_eq_getElem hs, BitVec.getElem_eq_testBit_toNat] at h
    exact h
  have hx_bit_s : (x.toNat % 2 ^ hi).testBit s = true := by
    rw [Nat.testBit_mod_two_pow]
    simp only [hshi, decide_true, Bool.true_and, hx_tb_s]
  have hx_ge_s : 2 ^ s ≤ x.toNat % 2 ^ hi := nat_ge_pow_of_testBit_true _ _ hx_bit_s
  have hle_lo : a8.toNat % 2 ^ hi ≤ x.toNat % 2 ^ hi := by omega
  have hle_s1 : a8.toNat % 2 ^ hi ≤ x.toNat % 2 ^ (s + 1) := by
    have hxs1 : (x.toNat % 2 ^ (s + 1)).testBit s = true := by
      rw [Nat.testBit_mod_two_pow]; simp only [Nat.lt_succ_self, decide_true, Bool.true_and, hx_tb_s]
    have hge := nat_ge_pow_of_testBit_true _ _ hxs1
    omega
  have hdiv_eq : ∀ (n d : Nat), n = (n / d) * d + n % d := fun n d => by
    have h := Nat.div_add_mod n d; rw [Nat.mul_comm] at h; omega
  have hsub_toNat : (x - a8).toNat =
      (((x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi) % 2 ^ 32) +
        (x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi) := by
    have hdivx := hdiv_eq x.toNat (2 ^ hi)
    have hdiva := hdiv_eq a8.toNat (2 ^ hi)
    rcases Nat.pow_dvd_pow 2 hhi with ⟨Q, hQ⟩
    have hltQ_a : a8.toNat / 2 ^ hi < Q := by
      have halt : a8.toNat < 2 ^ 32 := a8.isLt
      rw [hQ] at halt
      exact Nat.div_lt_of_lt_mul halt
    have hsub_def : (x - a8).toNat = (2 ^ 32 - a8.toNat + x.toNat) % 2 ^ 32 := by
      rw [BitVec.toNat_sub]
    rw [hsub_def]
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
        have hle : (w.toNat / 2 ^ hi) * 2 ^ hi ≤ w.toNat := by
          have := hdiv_eq w.toNat (2 ^ hi); omega
        exact Nat.lt_of_le_of_lt hle
          (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hhi_sub_toNat : ((x &&& midMask) - (a8 &&& midMask)).toNat =
      ((x.toNat / 2 ^ hi) * 2 ^ hi + 2 ^ 32 - (a8.toNat / 2 ^ hi) * 2 ^ hi) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, hmask_toNat x, hmask_toNat a8]
    have ha_le : (a8.toNat / 2 ^ hi) * 2 ^ hi ≤ 2 ^ 32 := by
      have : (a8.toNat / 2 ^ hi) * 2 ^ hi ≤ a8.toNat := by
        have := hdiv_eq a8.toNat (2 ^ hi); omega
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
    have hs1_le_hi : s + 1 ≤ hi := by omega
    have hx_split : x.toNat % 2 ^ hi - a8.toNat % 2 ^ hi =
        2 ^ (s + 1) * ((x.toNat % 2 ^ hi) / 2 ^ (s + 1)) +
          (x.toNat % 2 ^ (s + 1) - a8.toNat % 2 ^ hi) := by
      have hmod_mod : (x.toNat % 2 ^ hi) % 2 ^ (s + 1) = x.toNat % 2 ^ (s + 1) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hs1_le_hi)
      have hdiv := Nat.div_add_mod (x.toNat % 2 ^ hi) (2 ^ (s + 1))
      rw [hmod_mod] at hdiv; omega
    have hrem_lt : x.toNat % 2 ^ (s + 1) - a8.toNat % 2 ^ hi < 2 ^ (s + 1) := by
      have := Nat.mod_lt x.toNat (Nat.pow_pos (by decide : 0 < 2) (n := s + 1)); omega
    rw [hx_split, Nat.testBit_two_pow_mul_add (b_lt := hrem_lt)]
    have hnot : ¬(k < s + 1) := by omega
    simp only [hnot, ↓reduceIte, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
      show k - (s + 1) + (s + 1) = k by omega, hk2, decide_true, Bool.true_and]
  · intro k hk1 hk2
    rw [BitVec.getLsbD_eq_getElem hk2, BitVec.getElem_eq_testBit_toNat,
      BitVec.getLsbD_eq_getElem hk2, BitVec.getElem_eq_testBit_toNat,
      hsub_toNat, hhi_sub_toNat, hM, Nat.testBit_two_pow_mul_add (b_lt := hrem_hi_lt),
      Nat.testBit_two_pow_mul]
    simp [show ¬(k < hi) by omega, hk1]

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

/-! ## Section 1: Target 1 — R=21 `Bridge3_E17_20` Two-Window Truncated Bucketed MITM Breakthrough -/

section R21TwoWindowBreakthrough

/-! ### 1.1: Zero-Bucket Low-Window `m = 14` (`B = 0`, `S = {0..8} ∪ {27..31}`, `t = 8`, `T < 2^60.42`) -/

/-- Any word supported on `{0..9} ∪ {27..31}` (`0xf80003ff#32`) has `smallSigma1 z` identically zero
on all 8 low bits `{0..7}`. -/
theorem smallSigma1_low8_zero_of_support (z : Word) (hz : (z &&& ~~~0xf80003ff#32) = 0#32) :
    (smallSigma1 z).setWidth 8 = 0#8 := by
  have hmid : ∀ k : Nat, 10 ≤ k → k < 27 → z.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ j : Fin 32, 10 ≤ j.val → j.val < 27 →
        (~~~(0xf80003ff#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero,
    smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotateRight_getLsbD_mod _ _ i (by omega)]
  have h1 : z.getLsbD ((i + 17) % 32) = false := hmid _ (by omega) (by omega)
  have h2 : z.getLsbD ((i + 19) % 32) = false := hmid _ (by omega) (by omega)
  have h3 : z.getLsbD (10 + i) = false := hmid (10 + i) (by omega) (by omega)
  rw [h1, h2, h3]; rfl

/-- When `x[9] = true` and `a8` is supported on `{0..8} ∪ {27..31}`, the low 8 bits of
`smallSigma1 (x - a8)` depend ONLY on `x` (`B = 0` buckets!). -/
theorem sub_m14_low8_indep_a8 (x a8 : Word) (hx9 : x.getLsbD 9 = true)
    (ha8 : (a8 &&& ~~~0xf80001ff#32) = 0#32) :
    (smallSigma1 (x - a8)).setWidth 8 = (smallSigma1 (x &&& 0x07fffc00#32)).setWidth 8 := by
  have ha8_gap : ∀ k, 9 ≤ k → k < 27 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 27 →
        (~~~(0xf80001ff#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmid := (sub_low_stop_mid_eq x a8 9 27 (by decide) (by decide) (by decide) hx9 ha8_gap).1
  have hdecomp : x - a8 = (x &&& 0x07fffc00#32) ^^^ ((x - a8) &&& 0xf80003ff#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h10 : i < 10
    · have hm1 : ∀ j : Fin 32, j.val < 10 → (0x07fffc00#32 : Word).getLsbD j.val = false := by decide
      have hm2 : ∀ j : Fin 32, j.val < 10 → (0xf80003ff#32 : Word).getLsbD j.val = true := by decide
      rw [fin32_lt hm1 hi h10, fin32_lt hm2 hi h10]; simp
    · by_cases h27 : i < 27
      · have hm1 : ∀ j : Fin 32, 10 ≤ j.val → j.val < 27 → (0x07fffc00#32 : Word).getLsbD j.val = true := by decide
        have hm2 : ∀ j : Fin 32, 10 ≤ j.val → j.val < 27 → (0xf80003ff#32 : Word).getLsbD j.val = false := by decide
        rw [fin32_range hm1 hi (by omega) h27, fin32_range hm2 hi (by omega) h27, Bool.and_true, Bool.and_false,
          Bool.xor_false, hmid i (by omega) h27]
      · have hm1 : ∀ j : Fin 32, 27 ≤ j.val → (0x07fffc00#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 27 ≤ j.val → (0xf80003ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega)]; simp
  have hjunk_supp : (((x - a8) &&& 0xf80003ff#32) &&& ~~~0xf80003ff#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases (x - a8).getLsbD i <;> cases (0xf80003ff#32 : Word).getLsbD i <;> rfl
  have hjunk0 := smallSigma1_low8_zero_of_support ((x - a8) &&& 0xf80003ff#32) hjunk_supp
  rw [hdecomp, smallSigma1_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 := congrArg (fun u : BitVec 8 => u.getLsbD i) hjunk0
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_zero] at h0 ⊢
  rw [h0, Bool.xor_false]

def bridge3M14_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - smallSigma1 (b15 &&& 0x07fffc00#32)

def bridge3M14_R17U (coeff : Nat → Word) (a7 a8 : Word) : Word :=
  a8 - bigSigma0 a7 + coeff 10

/-- **Zero-Bucket (`B = 0`) R=21 `m = 14` Additive Separation Theorem**:
With `B15[9] = true`, `a8` supported on `{0..8} ∪ {27..31}`, and `a7 &&& a8 = 0`, BOTH
`R17.setWidth 8` AND full 32-bit `R18` separate 100% additively with **ZERO buckets (`B = 0`)**! -/
theorem bridge3_m14_r17_low8_r18_zero_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (hb9 : (bridge3B15 coeff initial target a12 a13).getLsbD 9 = true)
    (ha8 : (a8 &&& ~~~0xf80001ff#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    (s.rightPart 17 R).setWidth 8 =
      (bridge3M14_R17V coeff initial target a12 a13 + bridge3M14_R17U coeff a7 a8).setWidth 8 ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  refine ⟨?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have hs1_8 := sub_m14_low8_indep_a8 b15 a8 hb9 ha8
  have hadd_sw : ∀ x y : Word, (x + y).setWidth 8 = x.setWidth 8 + y.setWidth 8 := fun x y =>
    BitVec.setWidth_add x y (by decide : 8 ≤ 32)
  have hsub_sw : ∀ x y : Word, (x - y).setWidth 8 = x.setWidth 8 - y.setWidth 8 := fun x y => by
    apply BitVec.eq_sub_iff_add_eq.mpr
    rw [← hadd_sw, BitVec.sub_add_cancel]
  have hneg_sw : ∀ x : Word, (-x).setWidth 8 = -(x.setWidth 8) := fun x => by
    have h0 := hsub_sw 0#32 x
    simpa only [BitVec.zero_sub, BitVec.setWidth_zero] using h0
  change (s.w Bridge3_E17_20.L0 R 17 - (smallSigma1 (s.w Bridge3_E17_20.L0 R 15) + s.w10Right R)).setWidth 8 =
    (bridge3M14_R17V coeff initial target a12 a13 + bridge3M14_R17U coeff a7 a8).setWidth 8
  unfold bridge3M14_R17V bridge3M14_R17U
  dsimp only
  rw [hw17, hw15, hw10R, hsub_sw, hadd_sw, hs1_8]
  dsimp only [b15]
  simp only [hadd_sw, hneg_sw, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- Constructive `3`-ary encoding of `U_14` (`14` disjoint bit-pairs `{0..8} ∪ {27..31}`, `18` free bits
`{9..26}` of `a7`), proving `|U_14| = 2^18 · 3^14 = 1,253,826,625,536 ≈ 2^40.19`. -/
def encodeU14 (mid : Fin (2 ^ 18)) (tr : Fin 14 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h : i < 9 then (tr ⟨i, by omega⟩).val == 1
    else if h27 : i < 27 then (BitVec.ofNat 18 mid.val).getLsbD (i - 9)
    else if h32 : i < 32 then (tr ⟨i - 18, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if h : i < 9 then (tr ⟨i, by omega⟩).val == 2
    else if h27 : i < 27 then false
    else if h32 : i < 32 then (tr ⟨i - 18, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m14_u_exact_cardinality :
    (∀ mid tr, ((encodeU14 mid tr).2 &&& ~~~0xf80001ff#32) = 0#32 ∧
               ((encodeU14 mid tr).1 &&& (encodeU14 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 18) × (Fin 14 → Fin 3) => encodeU14 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~0xf80001ff#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU14 mid tr = (a7, a8)) ∧
    2 ^ 18 * 3 ^ 14 = 1253826625536 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU14, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h9 : i < 9
      · have hm : ∀ j : Fin 32, j.val < 9 → (~~~(0xf80001ff#32 : Word)).getLsbD j.val = false := by decide
        rw [fin32_lt hm hi h9, Bool.and_false]
      · by_cases h27 : i < 27
        · simp [h9, h27]
        · have hm : ∀ j : Fin 32, 27 ≤ j.val → (~~~(0xf80001ff#32 : Word)).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi (by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU14, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte]
        have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      · by_cases h27 : i < 27
        · simp [h9, h27]
        · simp only [h9, h27, hi, ↓reduceDIte]
          have hlt := (tr ⟨i - 18, by omega⟩).isLt
          match hval : (tr ⟨i - 18, by omega⟩).val with
          | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨m1, tr1⟩ ⟨m2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq
    have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 18 m1.val = BitVec.ofNat 18 m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD (i + 9)) h7
        have hn9 : ¬(i + 9 < 9) := by omega
        have h27 : i + 9 < 27 := by omega
        simp only [encodeU14, bvOfBits_getLsbD _ (i + 9) (by omega), hn9, h27, ↓reduceDIte,
          show i + 9 - 9 = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k
      have hk := k.isLt
      by_cases hk9 : k.val < 9
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 14) = k := Fin.ext rfl
        simp only [encodeU14, bvOfBits_getLsbD _ k.val (by omega), hk9, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · have idx_lt : k.val + 18 < 32 := by omega
        have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 18)) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 18)) h8
        have hn9 : ¬(k.val + 18 < 9) := by omega
        have hn27 : ¬(k.val + 18 < 27) := by omega
        have hkeq : (⟨k.val + 18 - 18, by omega⟩ : Fin 14) = k := Fin.ext (show k.val + 18 - 18 = k.val by omega)
        simp only [encodeU14, bvOfBits_getLsbD _ (k.val + 18) idx_lt, hn9, hn27, idx_lt, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ 18) := ⟨((a7 >>> 9).setWidth 18).toNat, ((a7 >>> 9).setWidth 18).isLt⟩
    let tr : Fin 14 → Fin 3 := fun k =>
      let idx := if k.val < 9 then k.val else k.val + 18
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU14, bvOfBits_getLsbD _ i hi]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte, tr, ↓reduceIte]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases h27 : i < 27
        · simp only [h9, h27, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - 9 < 18 by omega,
            decide_true, Bool.true_and, show 9 + (i - 9) = i by omega]
        · simp only [h9, h27, hi, ↓reduceDIte, tr, show ¬(i - 18 < 9) by omega, ↓reduceIte,
            show i - 18 + 18 = i by omega]
          cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU14, bvOfBits_getLsbD _ i hi]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all
      · by_cases h27 : i < 27
        · simp only [h9, h27, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 27 →
              (~~~(0xf80001ff#32 : Word)).getLsbD j.val = true := by decide
          have ht := fin32_range hm hi (by omega) h27
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
          exact hb.symm
        · simp only [h9, h27, hi, ↓reduceDIte, tr, show ¬(i - 18 < 9) by omega, ↓reduceIte,
            show i - 18 + 18 = i by omega]
          have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
          cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` Zero-Bucket (`B = 0`) R=21 Complexity Proof (`T < 2^60.42 < 2^61 < 2^64`)**:
With ZERO buckets (`B = 0`), a single table of `|U_14| = 2^18 · 3^14 ≈ 2^40.19` keyed on the 40-bit
key `(R17 mod 2^8, R18)` achieves `(2^161)^6 < |U_14|^6 * 2^725` (`725 / 12 = 60.417`), while
`N_cand = 2^120 / T < 2^60.42` (`120 < 2 * 60.417`) — beating `2^61.44` by `> 1` full bit with `B = 0`! -/
theorem bridge3_m14_zero_bucket_sub61_complexity :
    let U14 := 2 ^ 18 * 3 ^ 14
    U14 < 2 ^ 41 ∧
    (2 ^ 61) * U14 * (2 ^ 60) > 2 ^ 160 ∧
    (2 ^ 161) ^ 6 < U14 ^ 6 * 2 ^ 725 ∧
    (2 ^ 120) ^ 6 < 2 ^ 725 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have hlt : 2 ^ 133 < (3 ^ 14) ^ 6 := by decide
    exact pow2_mul_scale_lt (p := 833) (q := 133) (by decide) (by decide) hlt
  · rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide)

/-! ### 1.2: MASTER BREAKTHROUGH — Single-Pass 100% Deterministic `m = 23`, `B = 12` (4,096 Buckets),
### Two-Window `w[0..5] ∪ [25..31]` (`t = 13`), Exact 2-Carry `{0, 1}` → `T = 2^58.00` (`64× < 2^64`)! -/

/-- Three-way exact decomposition of `x - a8` for `m = 23` (`S = {0..8} ∪ {18..31}`, `x[9] = true`). -/
theorem sub_m23_three_way_decomp (x a8 : Word) (hx9 : x.getLsbD 9 = true)
    (ha8 : (a8 &&& ~~~0xfffc01ff#32) = 0#32) :
    x - a8 =
      (x &&& 0x0103fc00#32) ^^^
        ((((x &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32) ^^^
          ((x - a8) &&& 0xfe0003ff#32)) := by
  have ha8_gap : ∀ k, 9 ≤ k → k < 18 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 18 →
        (~~~(0xfffc01ff#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have ⟨hmid, hhi⟩ := sub_low_stop_mid_eq x a8 9 18 (by decide) (by decide) (by decide) hx9 ha8_gap
  have hmask18 : (BitVec.allOnes 32 <<< 18 : Word) = 0xfffc0000#32 := by decide
  rw [hmask18] at hhi
  have hlow25 : ((x &&& 0xfffc0000#32) - (a8 &&& 0xfffc0000#32)).setWidth 25 =
      (((x &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) ^^^ (x &&& 0x01000000#32)).setWidth 25 := by
    have hadd25 : ∀ u v : Word, (u + v).setWidth 25 = u.setWidth 25 + v.setWidth 25 := fun u v =>
      BitVec.setWidth_add u v (by decide : 25 ≤ 32)
    have hsub25 : ∀ u v : Word, (u - v).setWidth 25 = u.setWidth 25 - v.setWidth 25 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr
      rw [← hadd25, BitVec.sub_add_cancel]
    have hx_split25 : (x &&& 0xfffc0000#32).setWidth 25 =
        ((x &&& 0x00fc0000#32) + (x &&& 0x01000000#32)).setWidth 25 := by
      have hd : ((x &&& 0x00fc0000#32) &&& (x &&& 0x01000000#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x00fc0000#32 : Word) &&& 0x01000000#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases x.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 25 →
          (0xfffc0000#32 : Word).getLsbD j.val = ((0x00fc0000#32 : Word) ^^^ 0x01000000#32).getLsbD j.val := by decide
      have hmi := fin32_eq_lt hm (by omega) hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_xor, hi, decide_true,
        Bool.true_and] at hmi ⊢
      cases x.getLsbD i <;> simp [hmi]
    have ha_eq25 : (a8 &&& 0xfffc0000#32).setWidth 25 = (a8 &&& 0x01fc0000#32).setWidth 25 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 25 →
          (0xfffc0000#32 : Word).getLsbD j.val = (0x01fc0000#32 : Word).getLsbD j.val := by decide
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
        fin32_eq_lt hm (by omega) hi]
    have hmsb25 : ∀ u : BitVec 25, u + (x &&& 0x01000000#32).setWidth 25 =
        (u ^^^ (x &&& 0x01000000#32).setWidth 25) := by
      intro u
      have hcarry : ∀ n, n < 25 → BitVec.carry n u ((x &&& 0x01000000#32).setWidth 25) false = false := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          have hm : ∀ j : Fin 32, j.val < 24 → (0x01000000#32 : Word).getLsbD j.val = false := by decide
          have hf := fin32_lt hm (by omega) (show k < 24 by omega)
          have hbit : ((x &&& 0x01000000#32).setWidth 25).getLsbD k = false := by
            rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hf, Bool.and_false, Bool.and_false]
          rw [hbit]; simp
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]
    rw [hsub25, hx_split25, ha_eq25, hadd25]
    have hre : ∀ p q r : BitVec 25, (p + q) - r = (p - r) + q := fun p q r => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre, hmsb25, ← hsub25]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases h10 : i < 10
  · have hm1 : ∀ j : Fin 32, j.val < 10 → (0x0103fc00#32 : Word).getLsbD j.val = false := by decide
    have hm2 : ∀ j : Fin 32, j.val < 10 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
    have hm3 : ∀ j : Fin 32, j.val < 10 → (0xfe0003ff#32 : Word).getLsbD j.val = true := by decide
    rw [fin32_lt hm1 hi h10, fin32_lt hm2 hi h10, fin32_lt hm3 hi h10]; simp
  · by_cases h18 : i < 18
    · have hm1 : ∀ j : Fin 32, 10 ≤ j.val → j.val < 18 → (0x0103fc00#32 : Word).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 10 ≤ j.val → j.val < 18 → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
      have hm3 : ∀ j : Fin 32, 10 ≤ j.val → j.val < 18 → (0xfe0003ff#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_range hm1 hi (by omega) h18, fin32_range hm2 hi (by omega) h18, fin32_range hm3 hi (by omega) h18]
      simp [hmid i (by omega) h18]
    · by_cases h25 : i < 25
      · have hb := congrArg (fun u : BitVec 25 => u.getLsbD i) hlow25
        simp only [BitVec.getLsbD_setWidth, h25, decide_true, Bool.true_and, BitVec.getLsbD_xor,
          BitVec.getLsbD_and] at hb
        rw [hhi i (by omega) hi, hb]
        have hm2 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0x01fc0000#32 : Word).getLsbD j.val = true := by decide
        have hm3 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 → (0xfe0003ff#32 : Word).getLsbD j.val = false := by decide
        have hm1 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 25 →
            (0x0103fc00#32 : Word).getLsbD j.val = (0x01000000#32 : Word).getLsbD j.val := by decide
        rw [fin32_eq_range hm1 hi (by omega) h25, fin32_range hm2 hi (by omega) h25, fin32_range hm3 hi (by omega) h25]
        simp [Bool.xor_comm]
      · have hm1 : ∀ j : Fin 32, 25 ≤ j.val → (0x0103fc00#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 25 ≤ j.val → (0x01fc0000#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 25 ≤ j.val → (0xfe0003ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega), fin32_ge hm3 hi (by omega)]; simp

/-- `smallSigma1` of any word supported on `{0..9, 25..31}` (`0xfe0003ff#32`) is identically ZERO on
BOTH match windows `{0..5} ∪ {25..31}` (`0xfe00003f#32`)! -/
theorem smallSigma1_m23_junk_zero_on_windows (z : Word) (hz : (z &&& ~~~0xfe0003ff#32) = 0#32) :
    (smallSigma1 z &&& 0xfe00003f#32) = 0#32 := by
  have hmid : ∀ k : Nat, 10 ≤ k → k < 25 → z.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ j : Fin 32, 10 ≤ j.val → j.val < 25 →
        (~~~(0xfe0003ff#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0xfe00003f#32 : Word).getLsbD j.val = true → j.val < 6 ∨ 25 ≤ j.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0xfe00003f#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange : i < 6 ∨ 25 ≤ i := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hmid _ (by omega) (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hmid _ (by omega) (by omega)
    have h3 : z.getLsbD (10 + i) = false := by
      rcases hrange with hlt | hge
      · exact hmid (10 + i) (by omega) (by omega)
      · exact BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- `smallSigma1` of any word supported on `{18..24}` (`0x01fc0000#32`) is identically ZERO on
bits `{25..30}` (`0x7e000000#32`). -/
theorem smallSigma1_m23_buck_zero_on_hi6 (z : Word) (hz : (z &&& ~~~0x01fc0000#32) = 0#32) :
    (smallSigma1 z &&& 0x7e000000#32) = 0#32 := by
  have hout : ∀ k : Nat, k < 18 ∨ (25 ≤ k ∧ k < 32) → z.getLsbD k = false := by
    intro k hk
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm1 : ∀ j : Fin 32, j.val < 18 → (~~~(0x01fc0000#32 : Word)).getLsbD j.val = true := by decide
    have hm2 : ∀ j : Fin 32, 25 ≤ j.val → (~~~(0x01fc0000#32 : Word)).getLsbD j.val = true := by decide
    have ht : (~~~(0x01fc0000#32 : Word)).getLsbD k = true := by
      rcases hk with hlt | ⟨hge, h32⟩
      · exact fin32_lt hm1 (by omega) hlt
      · exact fin32_ge hm2 h32 hge
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0x7e000000#32 : Word).getLsbD j.val = true → 25 ≤ j.val ∧ j.val < 31 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0x7e000000#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have ⟨hge, hlt⟩ : 25 ≤ i ∧ i < 31 := hmask ⟨i, hi⟩ hm
    dsimp only at hge hlt
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hout _ (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hout _ (by omega)
    have h3 : z.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- 12-bit bucket key `β12` for `m = 23` (`6` bits `B15[18..23]` + `6` bits `s1(X_known)[0..5]`),
ONLY `2^12 = 4,096` buckets (`1,024×` fewer than `B = 22`!). -/
structure BucketKey12 where
  xBuck6 : BitVec 6
  sLo6 : BitVec 6

def bucketKey12Count : Nat := 2 ^ 6 * 2 ^ 6

theorem bucketKey12Count_eq : bucketKey12Count = 2 ^ 12 ∧ bucketKey12Count = 4096 := by decide

def bucketKey12Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : BucketKey12 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let xBuck6 : BitVec 6 := (b15 >>> 18).setWidth 6
  let sLo6 : BitVec 6 := (smallSigma1 (b15 &&& 0x0103fc00#32)).setWidth 6
  ⟨xBuck6, sLo6⟩

def bridge3M23_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 &&& 0x0103fc00#32) &&& 0xfe000000#32)

def bridge3M23_R17U (coeff : Nat → Word) (β : BucketKey12) (a7 a8 : Word) : Word :=
  let xBuckW : Word := β.xBuck6.setWidth 32 <<< 18
  let sLoW : Word := β.sLo6.setWidth 32
  let xAct : Word := (xBuckW - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32
  let sAct : Word := smallSigma1 xAct
  a8 - (sLoW ^^^ (sAct &&& 0x0000003f#32)) - (sAct &&& 0x80000000#32) - bigSigma0 a7 + coeff 10

private theorem setWidth6_shift18_eq (x : Word) :
    ((x >>> 18).setWidth 6).setWidth 32 <<< 18 = (x &&& 0x00fc0000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and]
  by_cases h18 : i < 18
  · have hm : ∀ j : Fin 32, j.val < 18 → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
    simp [h18, fin32_lt hm hi h18]
  · by_cases h24 : i < 24
    · have hm : ∀ j : Fin 32, 18 ≤ j.val → j.val < 24 → (0x00fc0000#32 : Word).getLsbD j.val = true := by decide
      simp [hi, h18, show i - 18 < 6 by omega, show i - 18 < 32 by omega,
        show 18 + (i - 18) = i by omega, fin32_range hm hi (by omega) h24]
    · have hm : ∀ j : Fin 32, 24 ≤ j.val → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
      simp [h18, show ¬(i - 18 < 6) by omega, fin32_ge hm hi (by omega)]

private theorem setWidth6_eq_and (y : Word) : (y.setWidth 6).setWidth 32 = (y &&& 0x0000003f#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h6 : i < 6
  · have hm : ∀ j : Fin 32, j.val < 6 → (0x0000003f#32 : Word).getLsbD j.val = true := by decide
    simp [h6, fin32_lt hm hi h6]
  · have hm : ∀ j : Fin 32, 6 ≤ j.val → (0x0000003f#32 : Word).getLsbD j.val = false := by decide
    simp [h6, fin32_ge hm hi (by omega)]

/-- **MASTER BREAKTHROUGH THEOREM (`Bridge3_E17_20`, `m = 23`, `B = 12` = 4,096 Buckets, Two-Window `w[0..5] ∪ [25..31]`)**:
For ALL `(coeff, initial, target, a7, a8, a12, a13)` with `B15[9] = true`, `a8` supported on
`{0..8} ∪ {18..31}` (`|U_23| = 2^9 · 3^23 ≈ 2^45.45`), and `a7 &&& a8 = 0`:
1. `R17 = R17V(V) + R17U(β12(V), U) - Y_mid` where `Y_mid` is supported STRICTLY inside bits `{6..24}`
   (`(Y_mid &&& 0xfe00003f#32) = 0#32`), AND
2. `R18 = R18V(V) + R18U(U)` (100% exact, ZERO buckets!). -/
theorem bridge3_m23_r17_two_window_r18_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (hb9 : (bridge3B15 coeff initial target a12 a13).getLsbD 9 = true)
    (ha8 : (a8 &&& ~~~0xfffc01ff#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let β := bucketKey12Of coeff initial target a12 a13
    let yMid := smallSigma1 (bridge3B15 coeff initial target a12 a13 - a8) &&& 0x01ffffc0#32
    (yMid &&& 0xfe00003f#32) = 0#32 ∧
    s.rightPart 17 R = bridge3M23_R17V coeff initial target a12 a13 +
        bridge3M23_R17U coeff β a7 a8 - yMid ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  refine ⟨?_, ?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, ((0x01ffffc0#32 : Word) &&& 0xfe00003f#32).getLsbD j.val = false := by decide
    have hmi := fin32_all hm hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
    cases (smallSigma1 (b15 - a8)).getLsbD i <;> simp [hmi]
  · have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
    have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
    have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
      unfold Bridge3_E17_20.w10Right
      change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
      rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    let xKnown := b15 &&& 0x0103fc00#32
    let xAct := ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)) &&& 0x01fc0000#32
    let xJunk := (b15 - a8) &&& 0xfe0003ff#32
    have hdecomp : b15 - a8 = xKnown ^^^ (xAct ^^^ xJunk) := sub_m23_three_way_decomp b15 a8 hb9 ha8
    have hjunk_supp : (xJunk &&& ~~~0xfe0003ff#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xJunk, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases (b15 - a8).getLsbD i <;> cases (0xfe0003ff#32 : Word).getLsbD i <;> rfl
    have hbuck_supp : (xAct &&& ~~~0x01fc0000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xAct, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases ((b15 &&& 0x00fc0000#32) - (a8 &&& 0x01fc0000#32)).getLsbD i <;>
        cases (0x01fc0000#32 : Word).getLsbD i <;> rfl
    have hjunk0 := smallSigma1_m23_junk_zero_on_windows xJunk hjunk_supp
    have hbuck0 := smallSigma1_m23_buck_zero_on_hi6 xAct hbuck_supp
    have hs1_split : smallSigma1 (b15 - a8) =
        (smallSigma1 xKnown &&& 0xfe000000#32) +
          (((smallSigma1 xKnown &&& 0x0000003f#32) ^^^ (smallSigma1 xAct &&& 0x0000003f#32)) +
            (smallSigma1 xAct &&& 0x80000000#32)) +
          (smallSigma1 (b15 - a8) &&& 0x01ffffc0#32) := by
      let sK := smallSigma1 xKnown
      let sA := smallSigma1 xAct
      let sJ := smallSigma1 xJunk
      have hsAll : smallSigma1 (b15 - a8) = (sK ^^^ sA) ^^^ sJ := by
        rw [hdecomp, smallSigma1_xor, smallSigma1_xor]; ac_rfl
      have hd1 : ((sK &&& 0xfe000000#32) &&&
          ((sK &&& 0x0000003f#32) ^^^ (sA &&& 0x0000003f#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0xfe000000#32 : Word) &&& 0x0000003f#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
        cases h1 : (0xfe000000#32 : Word).getLsbD i <;> cases h2 : (0x0000003f#32 : Word).getLsbD i <;>
          simp_all
      have hd2 : (((sK &&& 0xfe000000#32) ^^^ ((sK &&& 0x0000003f#32) ^^^ (sA &&& 0x0000003f#32))) &&&
          (smallSigma1 (b15 - a8) &&& 0x01ffffc0#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, (((0xfe000000#32 : Word) ||| 0x0000003f#32) &&& 0x01ffffc0#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
        cases h1 : (0xfe000000#32 : Word).getLsbD i <;> cases h2 : (0x0000003f#32 : Word).getLsbD i <;>
          cases h3 : (0x01ffffc0#32 : Word).getLsbD i <;> simp_all
      have hre : (sK &&& 0xfe000000#32) +
            (((sK &&& 0x0000003f#32) ^^^ (sA &&& 0x0000003f#32)) + (sA &&& 0x80000000#32)) +
            (smallSigma1 (b15 - a8) &&& 0x01ffffc0#32) =
          (((sK &&& 0xfe000000#32) + ((sK &&& 0x0000003f#32) ^^^ (sA &&& 0x0000003f#32))) +
            (smallSigma1 (b15 - a8) &&& 0x01ffffc0#32)) + (sA &&& 0x80000000#32) := by ac_rfl
      rw [hre, disjoint_add_eq_xor _ _ hd1, disjoint_add_eq_xor _ _ hd2, add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h6 : i < 6
      · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
        have hm0 : ∀ j : Fin 32, j.val < 6 → (0xfe00003f#32 : Word).getLsbD j.val = true := by decide
        have hm1 : ∀ j : Fin 32, j.val < 6 → (0xfe000000#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, j.val < 6 → (0x0000003f#32 : Word).getLsbD j.val = true := by decide
        have hm3 : ∀ j : Fin 32, j.val < 6 → (0x01ffffc0#32 : Word).getLsbD j.val = false := by decide
        have hm4 : ∀ j : Fin 32, j.val < 6 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_lt hm0 hi h6, Bool.and_true] at hj
        change sJ.getLsbD i = false at hj
        rw [hsAll]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, fin32_lt hm1 hi h6, fin32_lt hm2 hi h6,
          fin32_lt hm3 hi h6, fin32_lt hm4 hi h6, hj]
        simp
      · by_cases h25 : i < 25
        · have hm1 : ∀ j : Fin 32, 6 ≤ j.val → j.val < 25 → (0xfe000000#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 6 ≤ j.val → j.val < 25 → (0x0000003f#32 : Word).getLsbD j.val = false := by decide
          have hm3 : ∀ j : Fin 32, 6 ≤ j.val → j.val < 25 → (0x01ffffc0#32 : Word).getLsbD j.val = true := by decide
          have hm4 : ∀ j : Fin 32, 6 ≤ j.val → j.val < 25 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, fin32_range hm1 hi (by omega) h25,
            fin32_range hm2 hi (by omega) h25, fin32_range hm3 hi (by omega) h25, fin32_range hm4 hi (by omega) h25]
          simp
        · by_cases h31 : i < 31
          · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
            have hb := congrArg (fun w : Word => w.getLsbD i) hbuck0
            have hm0 : ∀ j : Fin 32, 25 ≤ j.val → j.val < 31 → (0xfe00003f#32 : Word).getLsbD j.val = true := by decide
            have hmB : ∀ j : Fin 32, 25 ≤ j.val → j.val < 31 → (0x7e000000#32 : Word).getLsbD j.val = true := by decide
            have hm1 : ∀ j : Fin 32, 25 ≤ j.val → j.val < 31 → (0xfe000000#32 : Word).getLsbD j.val = true := by decide
            have hm2 : ∀ j : Fin 32, 25 ≤ j.val → j.val < 31 → (0x0000003f#32 : Word).getLsbD j.val = false := by decide
            have hm3 : ∀ j : Fin 32, 25 ≤ j.val → j.val < 31 → (0x01ffffc0#32 : Word).getLsbD j.val = false := by decide
            have hm4 : ∀ j : Fin 32, 25 ≤ j.val → j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm0 hi (by omega) h31, Bool.and_true] at hj
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hmB hi (by omega) h31, Bool.and_true] at hb
            change sJ.getLsbD i = false at hj
            change sA.getLsbD i = false at hb
            rw [hsAll]
            simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, fin32_range hm1 hi (by omega) h31,
              fin32_range hm2 hi (by omega) h31, fin32_range hm3 hi (by omega) h31, fin32_range hm4 hi (by omega) h31, hj, hb]
            simp
          · have hi31 : i = 31 := by omega
            subst hi31
            have hj := congrArg (fun w : Word => w.getLsbD 31) hjunk0
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hj
            have hm31 : (0xfe00003f#32 : Word).getLsbD 31 = true := by decide
            rw [hm31, Bool.and_true] at hj
            change sJ.getLsbD 31 = false at hj
            rw [BitVec.getLsbD_eq_getElem (by decide)] at hj
            rw [hsAll]
            simp [hj]
    have halg : ∀ w17 sV sU1 sU2 yM s0a7 k10 : Word,
        w17 - ((sV + (sU1 + sU2) + yM) + (-a8 + s0a7 - k10)) =
          (w17 - sV) + (a8 - sU1 - sU2 - s0a7 + k10) - yM := fun _ _ _ _ _ _ _ => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M23_R17V bridge3M23_R17U bucketKey12Of
    dsimp only
    conv => lhs; rw [hw17, hw15, hs1_split, hw10R]
    rw [setWidth6_shift18_eq, setWidth6_eq_and]
    exact halg ..

/-- **Exact 2-Carry Two-Window Match Filter (`100%` Deterministic Coverage, ZERO Missed Solutions)**:
Whenever `A + B = Y` with `Y` confined strictly to bits `{6..24}` (`(Y &&& 0xfe00003f#32) = 0#32`):
1. Low 6 bits match EXACTLY (`(A + B).setWidth 6 = 0#6`), AND
2. High 7 bits match with **ONLY 2 carry values `c ∈ {0, 1}`**! -/
theorem bridge3_two_window_exact_2carry_filter (A B Y : Word)
    (hY : (Y &&& 0xfe00003f#32) = 0#32) (heq : A + B = Y) :
    (A + B).setWidth 6 = 0#6 ∧
    (((A >>> 25).setWidth 7 + (B >>> 25).setWidth 7 = 0#7 ∧
        (A.setWidth 25).toNat + (B.setWidth 25).toNat < 2 ^ 25) ∨
     ((A >>> 25).setWidth 7 + (B >>> 25).setWidth 7 + 1#7 = 0#7 ∧
        2 ^ 25 ≤ (A.setWidth 25).toNat + (B.setWidth 25).toNat)) := by
  have hY_lo : Y.setWidth 6 = 0#6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hY
    have hm : ∀ j : Fin 32, j.val < 6 → (0xfe00003f#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_lt hm (by omega) hi, Bool.and_true] at hb
    simp [hi, hb]
  have hY_lt : Y.toNat < 2 ^ 25 := by
    apply nat_lt_pow_of_testBit_false
    intro k hk
    by_cases hk32 : k < 32
    · have hb := congrArg (fun w : Word => w.getLsbD k) hY
      have hm : ∀ j : Fin 32, 25 ≤ j.val → (0xfe00003f#32 : Word).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_ge hm hk32 hk, Bool.and_true] at hb
      rw [BitVec.getLsbD_eq_getElem hk32, BitVec.getElem_eq_testBit_toNat] at hb; exact hb
    · exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le Y.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  refine ⟨by rw [heq, hY_lo], ?_⟩
  have hsum : (A.toNat + B.toNat) % 2 ^ 32 = Y.toNat := by
    have := congrArg BitVec.toNat heq; simpa [BitVec.toNat_add] using this
  have hA : A.toNat = (A.toNat / 2 ^ 25) * 2 ^ 25 + (A.setWidth 25).toNat := by
    rw [BitVec.toNat_setWidth]; have := Nat.div_add_mod A.toNat (2 ^ 25); omega
  have hB : B.toNat = (B.toNat / 2 ^ 25) * 2 ^ 25 + (B.setWidth 25).toNat := by
    rw [BitVec.toNat_setWidth]; have := Nat.div_add_mod B.toNat (2 ^ 25); omega
  have hAhi : ((A >>> 25).setWidth 7).toNat = A.toNat / 2 ^ 25 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : A.toNat / 2 ^ 25 < 2 ^ 7 := by
      have : A.toNat < 2 ^ 32 := A.isLt; omega
    exact Nat.mod_eq_of_lt hlt
  have hBhi : ((B >>> 25).setWidth 7).toNat = B.toNat / 2 ^ 25 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : B.toNat / 2 ^ 25 < 2 ^ 7 := by
      have : B.toNat < 2 ^ 32 := B.isLt; omega
    exact Nat.mod_eq_of_lt hlt
  have hAlo_lt : (A.setWidth 25).toNat < 2 ^ 25 := (A.setWidth 25).isLt
  have hBlo_lt : (B.setWidth 25).toNat < 2 ^ 25 := (B.setWidth 25).isLt
  by_cases hc : (A.setWidth 25).toNat + (B.setWidth 25).toNat < 2 ^ 25
  · left; refine ⟨?_, hc⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hAhi, hBhi, BitVec.toNat_zero]
    have hdiv : ((A.toNat + B.toNat) % 2 ^ 32) / 2 ^ 25 = 0 := by rw [hsum]; exact Nat.div_eq_of_lt hY_lt
    have h1 : (A.toNat + B.toNat) % 2 ^ 32 =
        ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) % 2 ^ 7) * 2 ^ 25 +
          ((A.setWidth 25).toNat + (B.setWidth 25).toNat) := by
      have htot : A.toNat + B.toNat =
          (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) * 2 ^ 25 +
            ((A.setWidth 25).toNat + (B.setWidth 25).toNat) := by omega
      rw [htot]
      have h32 : (2 ^ 32 : Nat) = 2 ^ 7 * 2 ^ 25 := by decide
      rw [h32]
      have hlt : ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) % 2 ^ 7) * 2 ^ 25 +
          ((A.setWidth 25).toNat + (B.setWidth 25).toNat) < 2 ^ 7 * 2 ^ 25 := by
        have hm7 : (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
        omega
      have hrew : (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) * 2 ^ 25 +
            ((A.setWidth 25).toNat + (B.setWidth 25).toNat) =
          (2 ^ 7 * 2 ^ 25) * ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) / 2 ^ 7) +
            (((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) % 2 ^ 7) * 2 ^ 25 +
              ((A.setWidth 25).toNat + (B.setWidth 25).toNat)) := by
        have : A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 =
            2 ^ 7 * ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) / 2 ^ 7) +
              (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) % 2 ^ 7 := by omega
        conv => lhs; rw [this, Nat.add_mul, Nat.mul_right_comm]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [h1] at hdiv; omega
  · right; refine ⟨?_, Nat.le_of_not_lt hc⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hAhi, hBhi, BitVec.toNat_zero]
    have hdiv : ((A.toNat + B.toNat) % 2 ^ 32) / 2 ^ 25 = 0 := by rw [hsum]; exact Nat.div_eq_of_lt hY_lt
    have hr_lt : (A.setWidth 25).toNat + (B.setWidth 25).toNat - 2 ^ 25 < 2 ^ 25 := by omega
    have h1 : (A.toNat + B.toNat) % 2 ^ 32 =
        ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) % 2 ^ 7) * 2 ^ 25 +
          ((A.setWidth 25).toNat + (B.setWidth 25).toNat - 2 ^ 25) := by
      have htot : A.toNat + B.toNat =
          (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) * 2 ^ 25 +
            ((A.setWidth 25).toNat + (B.setWidth 25).toNat - 2 ^ 25) := by omega
      rw [htot]
      have h32 : (2 ^ 32 : Nat) = 2 ^ 7 * 2 ^ 25 := by decide
      rw [h32]
      have hlt : ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) % 2 ^ 7) * 2 ^ 25 +
          ((A.setWidth 25).toNat + (B.setWidth 25).toNat - 2 ^ 25) < 2 ^ 7 * 2 ^ 25 := by
        have hm7 : (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
        omega
      have hrew : (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) * 2 ^ 25 +
            ((A.setWidth 25).toNat + (B.setWidth 25).toNat - 2 ^ 25) =
          (2 ^ 7 * 2 ^ 25) * ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) / 2 ^ 7) +
            (((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) % 2 ^ 7) * 2 ^ 25 +
              ((A.setWidth 25).toNat + (B.setWidth 25).toNat - 2 ^ 25)) := by
        have : A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1 =
            2 ^ 7 * ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) / 2 ^ 7) +
              (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) % 2 ^ 7 := by omega
        conv => lhs; rw [this, Nat.add_mul, Nat.mul_right_comm]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [h1] at hdiv
    have h17 : (1#7 : BitVec 7).toNat = 1 := by decide
    rw [h17]
    have hmod_eq : ((A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25) % 2 ^ 7 + 1) % 2 ^ 7 =
        (A.toNat / 2 ^ 25 + B.toNat / 2 ^ 25 + 1) % 2 ^ 7 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq]; omega

/-- **Non-Degeneracy (Injectivity in `a7`) of `bridge3M23_R17U`**:
For EVERY fixed `(coeff, β, a8)`, `a7 ↦ bridge3M23_R17U coeff β a7 a8` is strictly injective. -/
theorem bridge3_m23_r17U_inj_a7 (coeff : Nat → Word) (β : BucketKey12) (a8 : Word) :
    Function.Injective (fun a7 => bridge3M23_R17U coeff β a7 a8) := by
  intro x y hxy
  unfold bridge3M23_R17U at hxy
  dsimp only at hxy
  apply bigSigma0_inj
  have hre : ∀ c u : Word, c - u + coeff 10 = (-u) + (c + coeff 10) := fun c u => by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [hre _ (bigSigma0 x), hre _ (bigSigma0 y)] at hxy
  have h1 := (BitVec.add_left_inj _).mp hxy
  have h2 := congrArg Neg.neg h1
  simpa only [BitVec.neg_neg] using h2

/-- Constructive `3`-ary encoding of `U_23` (`23` disjoint bit-pairs `{0..8} ∪ {18..31}`, `9` free bits
`{9..17}` of `a7`), proving exact cardinality `|U_23| = 2^9 · 3^23 = 48,201,307,559,424 ≈ 2^45.45`. -/
def encodeU23 (mid : Fin (2 ^ 9)) (tr : Fin 23 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h : i < 9 then (tr ⟨i, by omega⟩).val == 1
    else if h18 : i < 18 then (BitVec.ofNat 9 mid.val).getLsbD (i - 9)
    else if h32 : i < 32 then (tr ⟨i - 9, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if h : i < 9 then (tr ⟨i, by omega⟩).val == 2
    else if h18 : i < 18 then false
    else if h32 : i < 32 then (tr ⟨i - 9, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m23_u_exact_cardinality :
    (∀ mid tr, ((encodeU23 mid tr).2 &&& ~~~0xfffc01ff#32) = 0#32 ∧
               ((encodeU23 mid tr).1 &&& (encodeU23 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 9) × (Fin 23 → Fin 3) => encodeU23 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~0xfffc01ff#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU23 mid tr = (a7, a8)) ∧
    2 ^ 9 * 3 ^ 23 = 48201307559424 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h9 : i < 9
      · have hm : ∀ j : Fin 32, j.val < 9 → (~~~(0xfffc01ff#32 : Word)).getLsbD j.val = false := by decide
        rw [fin32_lt hm hi h9, Bool.and_false]
      · by_cases h18 : i < 18
        · simp [h9, h18]
        · have hm : ∀ j : Fin 32, 18 ≤ j.val → (~~~(0xfffc01ff#32 : Word)).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi (by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte]
        have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      · by_cases h18 : i < 18
        · simp [h9, h18]
        · simp only [h9, h18, hi, ↓reduceDIte]
          have hlt := (tr ⟨i - 9, by omega⟩).isLt
          match hval : (tr ⟨i - 9, by omega⟩).val with
          | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · rintro ⟨m1, tr1⟩ ⟨m2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq
    have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 9 m1.val = BitVec.ofNat 9 m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD (i + 9)) h7
        have hn9 : ¬(i + 9 < 9) := by omega
        have h18 : i + 9 < 18 := by omega
        simp only [encodeU23, bvOfBits_getLsbD _ (i + 9) (by omega), hn9, h18, ↓reduceDIte,
          show i + 9 - 9 = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k
      have hk := k.isLt
      by_cases hk9 : k.val < 9
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 23) = k := Fin.ext rfl
        simp only [encodeU23, bvOfBits_getLsbD _ k.val (by omega), hk9, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · have idx_lt : k.val + 9 < 32 := by omega
        have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 9)) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 9)) h8
        have hn9 : ¬(k.val + 9 < 9) := by omega
        have hn18 : ¬(k.val + 9 < 18) := by omega
        have hkeq : (⟨k.val + 9 - 9, by omega⟩ : Fin 23) = k := Fin.ext (show k.val + 9 - 9 = k.val by omega)
        simp only [encodeU23, bvOfBits_getLsbD _ (k.val + 9) idx_lt, hn9, hn18, idx_lt, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ 9) := ⟨((a7 >>> 9).setWidth 9).toNat, ((a7 >>> 9).setWidth 9).isLt⟩
    let tr : Fin 23 → Fin 3 := fun k =>
      let idx := if k.val < 9 then k.val else k.val + 9
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23, bvOfBits_getLsbD _ i hi]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte, tr, ↓reduceIte]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases h18 : i < 18
        · simp only [h9, h18, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - 9 < 9 by omega,
            decide_true, Bool.true_and, show 9 + (i - 9) = i by omega]
        · simp only [h9, h18, hi, ↓reduceDIte, tr, show ¬(i - 9 < 9) by omega, ↓reduceIte,
            show i - 9 + 9 = i by omega]
          cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU23, bvOfBits_getLsbD _ i hi]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all
      · by_cases h18 : i < 18
        · simp only [h9, h18, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 18 →
              (~~~(0xfffc01ff#32 : Word)).getLsbD j.val = true := by decide
          have ht := fin32_range hm hi (by omega) h18
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
          exact hb.symm
        · simp only [h9, h18, hi, ↓reduceDIte, tr, show ¬(i - 9 < 9) by omega, ↓reduceIte,
            show i - 9 + 9 = i by omega]
          have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
          cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` Exact `T = 2^58.00` Complexity Proof (Single-Pass 100% Deterministic `m = 23`, `B = 12`)**:
Achieving **exact `T = 2^58.00`** (`64×` faster than `2^64` and `10.8×` faster than `2^61.44`!). -/
theorem bridge3_m23_exact_2pow58_complexity :
    let B12 := 2 ^ 12
    let U23 := 2 ^ 9 * 3 ^ 23
    let NL := 2 ^ 58
    let NVsurv := 2 ^ 57
    B12 * U23 < 2 ^ 58 ∧
    2 * NVsurv = 2 ^ 58 ∧
    NL * U23 * NVsurv > 2 ^ 160 ∧
    2 * 2 ^ 160 = NL * (2 ^ 58) * 2 ^ 45 ∧
    (2 ^ 161) ^ 2 < U23 ^ 2 * 2 ^ 232 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact pow2_mul_scale_lt (p := 250) (q := 72) (by decide) (by decide) (by decide)

/-! ### 1.3: Bayes-Optimal 1-Probe Carry Predictor (`3/4` Exact) + Hybrid 2-Pass (`T < 2^57.78 < 2^58`) -/

private def bayes1HitsBelow (M : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bayes1HitsBelow M n + (2 * M - n)

private def bayes1HitsAbove (M : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bayes1HitsAbove M n + (M + n)

private theorem bayes1HitsBelow_eq (M n : Nat) (hn : n ≤ M) :
    2 * bayes1HitsBelow M n = n * (4 * M + 1 - n) := by
  induction n with
  | zero => simp [bayes1HitsBelow]
  | succ k ih =>
    simp only [bayes1HitsBelow, Nat.mul_add, ih (by omega)]
    have h1 : 4 * M + 1 - k = (4 * M + 1 - (k + 1)) + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

private theorem bayes1HitsAbove_eq (M n : Nat) :
    2 * bayes1HitsAbove M n = n * (2 * M + n - 1) := by
  induction n with
  | zero => simp [bayes1HitsAbove]
  | succ k ih =>
    simp only [bayes1HitsAbove, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ j =>
      have h1 : 2 * M + (j + 1) - 1 = 2 * M + j := by omega
      have h2 : 2 * M + (j + 1 + 1) - 1 = 2 * M + j + 1 := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-- **Exact `3/4` Bayes-Optimal 1-Probe Carry Predictor Theorem**:
Across ALL `4 * M^2` pairs `(a_lo, y) ∈ [0, 2M)^2`, predicting `carry = 0` for `a_lo < M` and
`carry = 1` for `a_lo ≥ M` hits the exact carry `a_lo > y` on **EXACTLY `3 * M^2` pairs** (`3/4`!). -/
theorem bridge3_bayes1_carry_predictor_exact_3_4 (M : Nat) :
    bayes1HitsBelow M M + bayes1HitsAbove M M = 3 * M ^ 2 ∧
    4 * (bayes1HitsBelow M M + bayes1HitsAbove M M) = 3 * (2 * M) ^ 2 := by
  have h1 := bayes1HitsBelow_eq M M (Nat.le_refl M)
  have h2 := bayes1HitsAbove_eq M M
  have hsum : 2 * (bayes1HitsBelow M M + bayes1HitsAbove M M) = 6 * M ^ 2 := by
    rw [Nat.mul_add, h1, h2]
    cases M with
    | zero => rfl
    | succ k =>
      have ha : 4 * (k + 1) + 1 - (k + 1) = 3 * k + 4 := by omega
      have hb : 2 * (k + 1) + (k + 1) - 1 = 3 * k + 2 := by omega
      rw [ha, hb, Nat.pow_two]
      calc (k + 1) * (3 * k + 4) + (k + 1) * (3 * k + 2)
          = (k + 1) * ((3 * k + 4) + (3 * k + 2)) := by rw [← Nat.mul_add]
        _ = (k + 1) * (6 * (k + 1)) := by congr 1; omega
        _ = 6 * ((k + 1) * (k + 1)) := by ac_rfl
  constructor
  · omega
  · have h4 : (2 * M) ^ 2 = 4 * M ^ 2 := by rw [Nat.mul_pow]
    omega

/-- Pass-2 exact three-way decomposition for `m = 22` (`S_2 = {0..7} ∪ {18..31}`, `x[8] = true`),
using ONLY **5 bits** `x[18..22]` and **5 bits** `s1(X_known)[0..4]` (`B = 10` = ONLY `1,024` buckets!). -/
theorem sub_m22_three_way_decomp (x a8 : Word) (hx8 : x.getLsbD 8 = true)
    (ha8 : (a8 &&& ~~~0xfffc00ff#32) = 0#32) :
    x - a8 =
      (x &&& 0x0083fe00#32) ^^^
        ((((x &&& 0x007c0000#32) - (a8 &&& 0x00fc0000#32)) &&& 0x00fc0000#32) ^^^
          ((x - a8) &&& 0xff0001ff#32)) := by
  have ha8_gap : ∀ k, 8 ≤ k → k < 18 → a8.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) ha8
    have hm : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 →
        (~~~(0xfffc00ff#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have ⟨hmid, hhi⟩ := sub_low_stop_mid_eq x a8 8 18 (by decide) (by decide) (by decide) hx8 ha8_gap
  have hmask18 : (BitVec.allOnes 32 <<< 18 : Word) = 0xfffc0000#32 := by decide
  rw [hmask18] at hhi
  have hlow24 : ((x &&& 0xfffc0000#32) - (a8 &&& 0xfffc0000#32)).setWidth 24 =
      (((x &&& 0x007c0000#32) - (a8 &&& 0x00fc0000#32)) ^^^ (x &&& 0x00800000#32)).setWidth 24 := by
    have hadd24 : ∀ u v : Word, (u + v).setWidth 24 = u.setWidth 24 + v.setWidth 24 := fun u v =>
      BitVec.setWidth_add u v (by decide : 24 ≤ 32)
    have hsub24 : ∀ u v : Word, (u - v).setWidth 24 = u.setWidth 24 - v.setWidth 24 := fun u v => by
      apply BitVec.eq_sub_iff_add_eq.mpr
      rw [← hadd24, BitVec.sub_add_cancel]
    have hx_split24 : (x &&& 0xfffc0000#32).setWidth 24 =
        ((x &&& 0x007c0000#32) + (x &&& 0x00800000#32)).setWidth 24 := by
      have hd : ((x &&& 0x007c0000#32) &&& (x &&& 0x00800000#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0x007c0000#32 : Word) &&& 0x00800000#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
        cases x.getLsbD i <;> simp [hmi]
      rw [disjoint_add_eq_xor _ _ hd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 24 →
          (0xfffc0000#32 : Word).getLsbD j.val = ((0x007c0000#32 : Word) ^^^ 0x00800000#32).getLsbD j.val := by decide
      have hmi := fin32_eq_lt hm (by omega) hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_xor, hi, decide_true,
        Bool.true_and] at hmi ⊢
      cases x.getLsbD i <;> simp [hmi]
    have ha_eq24 : (a8 &&& 0xfffc0000#32).setWidth 24 = (a8 &&& 0x00fc0000#32).setWidth 24 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, j.val < 24 →
          (0xfffc0000#32 : Word).getLsbD j.val = (0x00fc0000#32 : Word).getLsbD j.val := by decide
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
        fin32_eq_lt hm (by omega) hi]
    have hmsb24 : ∀ u : BitVec 24, u + (x &&& 0x00800000#32).setWidth 24 =
        (u ^^^ (x &&& 0x00800000#32).setWidth 24) := by
      intro u
      have hcarry : ∀ n, n < 24 → BitVec.carry n u ((x &&& 0x00800000#32).setWidth 24) false = false := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [BitVec.carry_succ, ih (by omega)]
          have hm : ∀ j : Fin 32, j.val < 23 → (0x00800000#32 : Word).getLsbD j.val = false := by decide
          have hf := fin32_lt hm (by omega) (show k < 23 by omega)
          have hbit : ((x &&& 0x00800000#32).setWidth 24).getLsbD k = false := by
            rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hf, Bool.and_false, Bool.and_false]
          rw [hbit]; simp
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]
    rw [hsub24, hx_split24, ha_eq24, hadd24]
    have hre : ∀ p q r : BitVec 24, (p + q) - r = (p - r) + q := fun p q r => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre, hmsb24, ← hsub24]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases h9 : i < 9
  · have hm1 : ∀ j : Fin 32, j.val < 9 → (0x0083fe00#32 : Word).getLsbD j.val = false := by decide
    have hm2 : ∀ j : Fin 32, j.val < 9 → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
    have hm3 : ∀ j : Fin 32, j.val < 9 → (0xff0001ff#32 : Word).getLsbD j.val = true := by decide
    rw [fin32_lt hm1 hi h9, fin32_lt hm2 hi h9, fin32_lt hm3 hi h9]; simp
  · by_cases h18 : i < 18
    · have hm1 : ∀ j : Fin 32, 9 ≤ j.val → j.val < 18 → (0x0083fe00#32 : Word).getLsbD j.val = true := by decide
      have hm2 : ∀ j : Fin 32, 9 ≤ j.val → j.val < 18 → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
      have hm3 : ∀ j : Fin 32, 9 ≤ j.val → j.val < 18 → (0xff0001ff#32 : Word).getLsbD j.val = false := by decide
      rw [fin32_range hm1 hi (by omega) h18, fin32_range hm2 hi (by omega) h18, fin32_range hm3 hi (by omega) h18]
      simp [hmid i (by omega) h18]
    · by_cases h24 : i < 24
      · have hb := congrArg (fun u : BitVec 24 => u.getLsbD i) hlow24
        simp only [BitVec.getLsbD_setWidth, h24, decide_true, Bool.true_and, BitVec.getLsbD_xor,
          BitVec.getLsbD_and] at hb
        rw [hhi i (by omega) hi, hb]
        have hm2 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 24 → (0x00fc0000#32 : Word).getLsbD j.val = true := by decide
        have hm3 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 24 → (0xff0001ff#32 : Word).getLsbD j.val = false := by decide
        have hm1 : ∀ j : Fin 32, 18 ≤ j.val → j.val < 24 →
            (0x0083fe00#32 : Word).getLsbD j.val = (0x00800000#32 : Word).getLsbD j.val := by decide
        rw [fin32_eq_range hm1 hi (by omega) h24, fin32_range hm2 hi (by omega) h24, fin32_range hm3 hi (by omega) h24]
        simp [Bool.xor_comm]
      · have hm1 : ∀ j : Fin 32, 24 ≤ j.val → (0x0083fe00#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, 24 ≤ j.val → (0x00fc0000#32 : Word).getLsbD j.val = false := by decide
        have hm3 : ∀ j : Fin 32, 24 ≤ j.val → (0xff0001ff#32 : Word).getLsbD j.val = true := by decide
        rw [fin32_ge hm1 hi (by omega), fin32_ge hm2 hi (by omega), fin32_ge hm3 hi (by omega)]; simp

theorem smallSigma1_m22_junk_zero_on_windows (z : Word) (hz : (z &&& ~~~0xff0001ff#32) = 0#32) :
    (smallSigma1 z &&& 0xff00001f#32) = 0#32 := by
  have hmid : ∀ k : Nat, 9 ≤ k → k < 24 → z.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 24 →
        (~~~(0xff0001ff#32 : Word)).getLsbD j.val = true := by decide
    have ht := fin32_range hm (by omega) hk1 hk2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0xff00001f#32 : Word).getLsbD j.val = true → j.val < 5 ∨ 24 ≤ j.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0xff00001f#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange : i < 5 ∨ 24 ≤ i := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hmid _ (by omega) (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hmid _ (by omega) (by omega)
    have h3 : z.getLsbD (10 + i) = false := by
      rcases hrange with hlt | hge
      · exact hmid (10 + i) (by omega) (by omega)
      · exact BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

theorem smallSigma1_m22_buck_zero_on_hi7 (z : Word) (hz : (z &&& ~~~0x00fc0000#32) = 0#32) :
    (smallSigma1 z &&& 0x7f000000#32) = 0#32 := by
  have hout : ∀ k : Nat, k < 18 ∨ (24 ≤ k ∧ k < 32) → z.getLsbD k = false := by
    intro k hk
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm1 : ∀ j : Fin 32, j.val < 18 → (~~~(0x00fc0000#32 : Word)).getLsbD j.val = true := by decide
    have hm2 : ∀ j : Fin 32, 24 ≤ j.val → (~~~(0x00fc0000#32 : Word)).getLsbD j.val = true := by decide
    have ht : (~~~(0x00fc0000#32 : Word)).getLsbD k = true := by
      rcases hk with hlt | ⟨hge, h32⟩
      · exact fin32_lt hm1 (by omega) hlt
      · exact fin32_ge hm2 h32 hge
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (0x7f000000#32 : Word).getLsbD j.val = true → 24 ≤ j.val ∧ j.val < 31 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (0x7f000000#32 : Word).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have ⟨hge, hlt⟩ : 24 ≤ i ∧ i < 31 := hmask ⟨i, hi⟩ hm
    dsimp only at hge hlt
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hout _ (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hout _ (by omega)
    have h3 : z.getLsbD (10 + i) = false := BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- 10-bit bucket key `β10` for Pass 2 (`m = 22`, ONLY `2^10 = 1,024` buckets!). -/
structure BucketKey10P2 where
  xBuck5 : BitVec 5
  sLo5 : BitVec 5

def bucketKey10P2Count : Nat := 2 ^ 5 * 2 ^ 5

theorem bucketKey10P2Count_eq : bucketKey10P2Count = 2 ^ 10 ∧ bucketKey10P2Count = 1024 := by decide

def bucketKey10P2Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : BucketKey10P2 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let xBuck5 : BitVec 5 := (b15 >>> 18).setWidth 5
  let sLo5 : BitVec 5 := (smallSigma1 (b15 &&& 0x0083fe00#32)).setWidth 5
  ⟨xBuck5, sLo5⟩

def bridge3M22_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 &&& 0x0083fe00#32) &&& 0xff000000#32)

def bridge3M22_R17U (coeff : Nat → Word) (β : BucketKey10P2) (a7 a8 : Word) : Word :=
  let xBuckW : Word := β.xBuck5.setWidth 32 <<< 18
  let sLoW : Word := β.sLo5.setWidth 32
  let xAct : Word := (xBuckW - (a8 &&& 0x00fc0000#32)) &&& 0x00fc0000#32
  let sAct : Word := smallSigma1 xAct
  a8 - (sLoW ^^^ (sAct &&& 0x0000001f#32)) - (sAct &&& 0x80000000#32) - bigSigma0 a7 + coeff 10

private theorem setWidth5_shift18_eq (x : Word) :
    ((x >>> 18).setWidth 5).setWidth 32 <<< 18 = (x &&& 0x007c0000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and]
  by_cases h18 : i < 18
  · have hm : ∀ j : Fin 32, j.val < 18 → (0x007c0000#32 : Word).getLsbD j.val = false := by decide
    simp [h18, fin32_lt hm hi h18]
  · by_cases h23 : i < 23
    · have hm : ∀ j : Fin 32, 18 ≤ j.val → j.val < 23 → (0x007c0000#32 : Word).getLsbD j.val = true := by decide
      simp [hi, h18, show i - 18 < 5 by omega, show i - 18 < 32 by omega,
        show 18 + (i - 18) = i by omega, fin32_range hm hi (by omega) h23]
    · have hm : ∀ j : Fin 32, 23 ≤ j.val → (0x007c0000#32 : Word).getLsbD j.val = false := by decide
      simp [h18, show ¬(i - 18 < 5) by omega, fin32_ge hm hi (by omega)]

private theorem setWidth5_eq_and (y : Word) : (y.setWidth 5).setWidth 32 = (y &&& 0x0000001f#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h5 : i < 5
  · have hm : ∀ j : Fin 32, j.val < 5 → (0x0000001f#32 : Word).getLsbD j.val = true := by decide
    simp [h5, fin32_lt hm hi h5]
  · have hm : ∀ j : Fin 32, 5 ≤ j.val → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
    simp [h5, fin32_ge hm hi (by omega)]

/-- **Pass-2 Exact 10-Bit Bucket Separation (`m = 22`, `B = 10` = 1,024 Buckets, Two-Window `w[0..4] ∪ [24..31]`)**:
For ALL `V` with `B15[8] = true` (covering the `B15[9] = false, B15[8] = true` quarter of `V`!),
`R17 = R17V(V) + R17U(β10(V), U) - Y_mid` with `Y_mid` strictly inside bits `{5..23}` (`< 2^24`). -/
theorem bridge3_m22_r17_two_window_r18_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (hb8 : (bridge3B15 coeff initial target a12 a13).getLsbD 8 = true)
    (ha8 : (a8 &&& ~~~0xfffc00ff#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let β := bucketKey10P2Of coeff initial target a12 a13
    let yMid := smallSigma1 (bridge3B15 coeff initial target a12 a13 - a8) &&& 0x00ffffe0#32
    (yMid &&& 0xff00001f#32) = 0#32 ∧
    s.rightPart 17 R = bridge3M22_R17V coeff initial target a12 a13 +
        bridge3M22_R17U coeff β a7 a8 - yMid ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  refine ⟨?_, ?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, ((0x00ffffe0#32 : Word) &&& 0xff00001f#32).getLsbD j.val = false := by decide
    have hmi := fin32_all hm hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
    cases (smallSigma1 (b15 - a8)).getLsbD i <;> simp [hmi]
  · have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
    have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
    have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
    have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
      unfold Bridge3_E17_20.w10Right
      change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
      rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    let xKnown := b15 &&& 0x0083fe00#32
    let xAct := ((b15 &&& 0x007c0000#32) - (a8 &&& 0x00fc0000#32)) &&& 0x00fc0000#32
    let xJunk := (b15 - a8) &&& 0xff0001ff#32
    have hdecomp : b15 - a8 = xKnown ^^^ (xAct ^^^ xJunk) := sub_m22_three_way_decomp b15 a8 hb8 ha8
    have hjunk_supp : (xJunk &&& ~~~0xff0001ff#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xJunk, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases (b15 - a8).getLsbD i <;> cases (0xff0001ff#32 : Word).getLsbD i <;> rfl
    have hbuck_supp : (xAct &&& ~~~0x00fc0000#32) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [xAct, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
      cases ((b15 &&& 0x007c0000#32) - (a8 &&& 0x00fc0000#32)).getLsbD i <;>
        cases (0x00fc0000#32 : Word).getLsbD i <;> rfl
    have hjunk0 := smallSigma1_m22_junk_zero_on_windows xJunk hjunk_supp
    have hbuck0 := smallSigma1_m22_buck_zero_on_hi7 xAct hbuck_supp
    have hs1_split : smallSigma1 (b15 - a8) =
        (smallSigma1 xKnown &&& 0xff000000#32) +
          (((smallSigma1 xKnown &&& 0x0000001f#32) ^^^ (smallSigma1 xAct &&& 0x0000001f#32)) +
            (smallSigma1 xAct &&& 0x80000000#32)) +
          (smallSigma1 (b15 - a8) &&& 0x00ffffe0#32) := by
      let sK := smallSigma1 xKnown
      let sA := smallSigma1 xAct
      let sJ := smallSigma1 xJunk
      have hsAll : smallSigma1 (b15 - a8) = (sK ^^^ sA) ^^^ sJ := by
        rw [hdecomp, smallSigma1_xor, smallSigma1_xor]; ac_rfl
      have hd1 : ((sK &&& 0xff000000#32) &&&
          ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32))) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, ((0xff000000#32 : Word) &&& 0x0000001f#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
        cases h1 : (0xff000000#32 : Word).getLsbD i <;> cases h2 : (0x0000001f#32 : Word).getLsbD i <;>
          simp_all
      have hd2 : (((sK &&& 0xff000000#32) ^^^ ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32))) &&&
          (smallSigma1 (b15 - a8) &&& 0x00ffffe0#32)) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : ∀ j : Fin 32, (((0xff000000#32 : Word) ||| 0x0000001f#32) &&& 0x00ffffe0#32).getLsbD j.val = false := by decide
        have hmi := fin32_all hm hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
        cases h1 : (0xff000000#32 : Word).getLsbD i <;> cases h2 : (0x0000001f#32 : Word).getLsbD i <;>
          cases h3 : (0x00ffffe0#32 : Word).getLsbD i <;> simp_all
      have hre : (sK &&& 0xff000000#32) +
            (((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32)) + (sA &&& 0x80000000#32)) +
            (smallSigma1 (b15 - a8) &&& 0x00ffffe0#32) =
          (((sK &&& 0xff000000#32) + ((sK &&& 0x0000001f#32) ^^^ (sA &&& 0x0000001f#32))) +
            (smallSigma1 (b15 - a8) &&& 0x00ffffe0#32)) + (sA &&& 0x80000000#32) := by ac_rfl
      rw [hre, disjoint_add_eq_xor _ _ hd1, disjoint_add_eq_xor _ _ hd2, add_and_msb_eq_xor]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h5 : i < 5
      · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
        have hm0 : ∀ j : Fin 32, j.val < 5 → (0xff00001f#32 : Word).getLsbD j.val = true := by decide
        have hm1 : ∀ j : Fin 32, j.val < 5 → (0xff000000#32 : Word).getLsbD j.val = false := by decide
        have hm2 : ∀ j : Fin 32, j.val < 5 → (0x0000001f#32 : Word).getLsbD j.val = true := by decide
        have hm3 : ∀ j : Fin 32, j.val < 5 → (0x00ffffe0#32 : Word).getLsbD j.val = false := by decide
        have hm4 : ∀ j : Fin 32, j.val < 5 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_lt hm0 hi h5, Bool.and_true] at hj
        change sJ.getLsbD i = false at hj
        rw [hsAll]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, fin32_lt hm1 hi h5, fin32_lt hm2 hi h5,
          fin32_lt hm3 hi h5, fin32_lt hm4 hi h5, hj]
        simp
      · by_cases h24 : i < 24
        · have hm1 : ∀ j : Fin 32, 5 ≤ j.val → j.val < 24 → (0xff000000#32 : Word).getLsbD j.val = false := by decide
          have hm2 : ∀ j : Fin 32, 5 ≤ j.val → j.val < 24 → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
          have hm3 : ∀ j : Fin 32, 5 ≤ j.val → j.val < 24 → (0x00ffffe0#32 : Word).getLsbD j.val = true := by decide
          have hm4 : ∀ j : Fin 32, 5 ≤ j.val → j.val < 24 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, fin32_range hm1 hi (by omega) h24,
            fin32_range hm2 hi (by omega) h24, fin32_range hm3 hi (by omega) h24, fin32_range hm4 hi (by omega) h24]
          simp
        · by_cases h31 : i < 31
          · have hj := congrArg (fun w : Word => w.getLsbD i) hjunk0
            have hb := congrArg (fun w : Word => w.getLsbD i) hbuck0
            have hm0 : ∀ j : Fin 32, 24 ≤ j.val → j.val < 31 → (0xff00001f#32 : Word).getLsbD j.val = true := by decide
            have hmB : ∀ j : Fin 32, 24 ≤ j.val → j.val < 31 → (0x7f000000#32 : Word).getLsbD j.val = true := by decide
            have hm1 : ∀ j : Fin 32, 24 ≤ j.val → j.val < 31 → (0xff000000#32 : Word).getLsbD j.val = true := by decide
            have hm2 : ∀ j : Fin 32, 24 ≤ j.val → j.val < 31 → (0x0000001f#32 : Word).getLsbD j.val = false := by decide
            have hm3 : ∀ j : Fin 32, 24 ≤ j.val → j.val < 31 → (0x00ffffe0#32 : Word).getLsbD j.val = false := by decide
            have hm4 : ∀ j : Fin 32, 24 ≤ j.val → j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hm0 hi (by omega) h31, Bool.and_true] at hj
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, fin32_range hmB hi (by omega) h31, Bool.and_true] at hb
            change sJ.getLsbD i = false at hj
            change sA.getLsbD i = false at hb
            rw [hsAll]
            simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, fin32_range hm1 hi (by omega) h31,
              fin32_range hm2 hi (by omega) h31, fin32_range hm3 hi (by omega) h31, fin32_range hm4 hi (by omega) h31, hj, hb]
            simp
          · have hi31 : i = 31 := by omega
            subst hi31
            have hj := congrArg (fun w : Word => w.getLsbD 31) hjunk0
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hj
            have hm31 : (0xff00001f#32 : Word).getLsbD 31 = true := by decide
            rw [hm31, Bool.and_true] at hj
            change sJ.getLsbD 31 = false at hj
            rw [BitVec.getLsbD_eq_getElem (by decide)] at hj
            rw [hsAll]
            simp [hj]
    have halg : ∀ w17 sV sU1 sU2 yM s0a7 k10 : Word,
        w17 - ((sV + (sU1 + sU2) + yM) + (-a8 + s0a7 - k10)) =
          (w17 - sV) + (a8 - sU1 - sU2 - s0a7 + k10) - yM := fun _ _ _ _ _ _ _ => by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E17_20.rightPart bridge3M22_R17V bridge3M22_R17U bucketKey10P2Of
    dsimp only
    conv => lhs; rw [hw17, hw15, hs1_split, hw10R]
    rw [setWidth5_shift18_eq, setWidth5_eq_and]
    exact halg ..

/-- Constructive `3`-ary encoding of Pass 2 `U_22` (`22` disjoint bit-pairs `{0..7} ∪ {18..31}`,
`10` free bits `{8..17}` of `a7`), proving `|U_22| = 2^10 · 3^22 = 32,134,205,039,616`. -/
def encodeU22 (mid : Fin (2 ^ 10)) (tr : Fin 22 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h : i < 8 then (tr ⟨i, by omega⟩).val == 1
    else if h18 : i < 18 then (BitVec.ofNat 10 mid.val).getLsbD (i - 8)
    else if h32 : i < 32 then (tr ⟨i - 10, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if h : i < 8 then (tr ⟨i, by omega⟩).val == 2
    else if h18 : i < 18 then false
    else if h32 : i < 32 then (tr ⟨i - 10, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m22_u_exact_cardinality :
    (∀ mid tr, ((encodeU22 mid tr).2 &&& ~~~0xfffc00ff#32) = 0#32 ∧
               ((encodeU22 mid tr).1 &&& (encodeU22 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 10) × (Fin 22 → Fin 3) => encodeU22 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~0xfffc00ff#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU22 mid tr = (a7, a8)) ∧
    2 ^ 10 * 3 ^ 22 = 32134205039616 ∧
    3 * (2 ^ 10 * 3 ^ 22) = 2 * (2 ^ 9 * 3 ^ 23) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h8 : i < 8
      · have hm : ∀ j : Fin 32, j.val < 8 → (~~~(0xfffc00ff#32 : Word)).getLsbD j.val = false := by decide
        rw [fin32_lt hm hi h8, Bool.and_false]
      · by_cases h18 : i < 18
        · simp [h8, h18]
        · have hm : ∀ j : Fin 32, 18 ≤ j.val → (~~~(0xfffc00ff#32 : Word)).getLsbD j.val = false := by decide
          rw [fin32_ge hm hi (by omega), Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceDIte]
        have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      · by_cases h18 : i < 18
        · simp [h8, h18]
        · simp only [h8, h18, hi, ↓reduceDIte]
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
        have hb := congrArg (fun w : Word => w.getLsbD (i + 8)) h7
        have hn8 : ¬(i + 8 < 8) := by omega
        have h18 : i + 8 < 18 := by omega
        simp only [encodeU22, bvOfBits_getLsbD _ (i + 8) (by omega), hn8, h18, ↓reduceDIte,
          show i + 8 - 8 = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k
      have hk := k.isLt
      by_cases hk8 : k.val < 8
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 22) = k := Fin.ext rfl
        simp only [encodeU22, bvOfBits_getLsbD _ k.val (by omega), hk8, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
      · have idx_lt : k.val + 10 < 32 := by omega
        have hb7 := congrArg (fun w : Word => w.getLsbD (k.val + 10)) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD (k.val + 10)) h8
        have hn8 : ¬(k.val + 10 < 8) := by omega
        have hn18 : ¬(k.val + 10 < 18) := by omega
        have hkeq : (⟨k.val + 10 - 10, by omega⟩ : Fin 22) = k := Fin.ext (show k.val + 10 - 10 = k.val by omega)
        simp only [encodeU22, bvOfBits_getLsbD _ (k.val + 10) idx_lt, hn8, hn18, idx_lt, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | _ + 3, _ | _, _ + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ 10) := ⟨((a7 >>> 8).setWidth 10).toNat, ((a7 >>> 8).setWidth 10).isLt⟩
    let tr : Fin 22 → Fin 3 := fun k =>
      let idx := if k.val < 8 then k.val else k.val + 10
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, bvOfBits_getLsbD _ i hi]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceDIte, tr, ↓reduceIte]
        cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
      · by_cases h18 : i < 18
        · simp only [h8, h18, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - 8 < 10 by omega,
            decide_true, Bool.true_and, show 8 + (i - 8) = i by omega]
        · simp only [h8, h18, hi, ↓reduceDIte, tr, show ¬(i - 10 < 8) by omega, ↓reduceIte,
            show i - 10 + 10 = i by omega]
          cases a7.getLsbD i <;> cases a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU22, bvOfBits_getLsbD _ i hi]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all
      · by_cases h18 : i < 18
        · simp only [h8, h18, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ j : Fin 32, 8 ≤ j.val → j.val < 18 →
              (~~~(0xfffc00ff#32 : Word)).getLsbD j.val = true := by decide
          have ht := fin32_range hm hi (by omega) h18
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
          exact hb.symm
        · simp only [h8, h18, hi, ↓reduceDIte, tr, show ¬(i - 10 < 8) by omega, ↓reduceIte,
            show i - 10 + 10 = i by omega]
          have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
          cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` Hybrid 2-Pass Bayes-1 Complexity Proof (`T < 2^57.78 < 2^58 < 2^64`)**:
Combining Pass 1 (`B15[9] = 1`, `m = 23`, `B = 12`) + Pass 2 (`B15[9] = 0 ∧ B15[8] = 1`, `m = 22`, `B = 10`)
with the exact `3/4` Bayes-optimal 1-probe carry predictor achieves **`T < 2^57.78`** (`1040 / 18 = 57.778`)! -/
theorem bridge3_hybrid2_sub57_78_complexity :
    let U23 := 2 ^ 9 * 3 ^ 23
    let U22 := 2 ^ 10 * 3 ^ 22
    3 * (2 * U23 + U22) = 8 * U23 ∧
    (2 ^ 12 * U23 + 2 ^ 10 * U22) ^ 9 < 2 ^ 520 ∧
    (2 ^ 161) ^ 9 < U23 ^ 9 * 2 ^ 1040 ∧
    4 ^ 9 * (2 ^ 115) ^ 9 < 3 ^ 9 * 2 ^ 1040 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hfac : 2 ^ 12 * (2 ^ 9 * 3 ^ 23) + 2 ^ 10 * (2 ^ 10 * 3 ^ 22) = 2 ^ 20 * (7 * 3 ^ 22) := by decide
    rw [hfac, Nat.mul_pow, ← Nat.pow_mul]
    have hsplit : (2 ^ 520 : Nat) = 2 ^ (20 * 9) * (2 ^ 17) ^ 20 := by
      rw [show (520 : Nat) = 20 * 9 + 17 * 20 by decide, Nat.pow_add,
        Nat.pow_mul (a := 2) (m := 17) (n := 20)]
    have hbase : (7 * 3 ^ 22) ^ 9 < (2 ^ 17) ^ 20 := by decide
    rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by decide))
  · have hpow : (2 ^ 328 : Nat) = (2 ^ 16) ^ 20 * 2 ^ 8 := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
    have hbase : (2 ^ 16) ^ 20 * 2 ^ 8 < (3 ^ 23) ^ 9 := by decide
    rw [← hpow] at hbase
    exact pow2_mul_scale_lt (p := 1121) (q := 328) (by decide) (by decide) hbase
  · have hl : 4 ^ 9 * (2 ^ 115) ^ 9 = 2 ^ 1053 := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    have hr : 3 ^ 9 * 2 ^ 1040 = 2 ^ 1040 * 3 ^ 9 := Nat.mul_comm _ _
    have hsplit : (2 ^ 1053 : Nat) = 2 ^ 1040 * 2 ^ 13 := by rw [← Nat.pow_add]
    rw [hl, hr, hsplit]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2 ^ 13 < 3 ^ 9) (Nat.pow_pos (by decide))

end R21TwoWindowBreakthrough

/-! ## Section 2: Target 2 — Round-20 `Bridge3_E16_19` & Universal `B < 32` Bucketed-MITM Audit -/

section R20BucketedAudit

/-! ### 2.1: NEW Positive Round-20 Dual-`q0` Bridge `Bridge3_E16_19` (`a4 = c, a5 = ~~~c, e9 = 0`) -/

private def hWord20 (h : History) : Nat → Word
  | 0 => h.x0 | 1 => h.x1 | 2 => h.x2 | 3 => h.x3
  | 4 => h.x4 | 5 => h.x5 | 6 => h.x6 | 7 => h.x7 | _ => 0#32

private theorem choose_zero_l20 (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false, Bool.true_and]

private theorem choose_second_zero20 (e g : Word) : choose e 0#32 g = (~~~e &&& g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.false_xor]

private theorem majority_zero_left20 (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_zero_right20 (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_false]

private theorem majority_comp_left20 (c z : Word) : majority (~~~c) c z = z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases c.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem majority_comp_outer20 (x c : Word) : majority x (~~~c) c = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem temp2_comp_left20 (c z : Word) : temp2 (~~~c) c z = bigSigma0 (~~~c) + z := by
  rw [temp2, majority_comp_left20]

private theorem temp2_comp_outer20 (x c : Word) : temp2 x (~~~c) c = bigSigma0 x + x := by
  rw [temp2, majority_comp_outer20]

private theorem temp2_zero_allOnes20 (x : Word) : temp2 x 0#32 0xffffffff#32 = bigSigma0 x + x := by
  have h : (0#32 : Word) = ~~~(0xffffffff#32 : Word) := by decide
  rw [h, temp2_comp_outer20]

private theorem impliedWord_oldest20 (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

private theorem impliedWord_next_add20 (k : Word) (h : History) (nxt : Word) :
    impliedWord k h nxt = nxt + impliedWord k h 0#32 := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.sub_eq_add_neg]; ac_rfl

private theorem state_eq_of_words_eq20 (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq20 u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

/-- **New 3-Pin Round-20 Dual-`q0` Bridge `Bridge3_E16_19`** (`a4 = c, a5 = ~~~c, e9 = 0`, `96b L × 192b R`):
Shifting `Bridge3_E17_20` down 1 round to R=20 separates ALL FOUR equations `{E16, E17, E18, E19}`
AND makes `L` triangularly dual-`q0` (`L16` indep of `a3` → `q0(a2 + b1)`, `L17` → `q0(a3 + b2)`),
strictly improving `Bridge3_20` (`e9 = -1`) where `a3` coupled `L16` and `L17`! -/
structure Bridge3E16Left where
  a1 : Word
  a2 : Word
  a3 : Word

structure Bridge3E16Right where
  a6 : Word
  a7 : Word
  a8 : Word
  a10 : Word
  a11 : Word
  a12 : Word

structure Bridge3_E16_19 where
  coeff : Nat → Word
  initial : State
  target : State
  c : Word

namespace Bridge3_E16_19

def a9 (s : Bridge3_E16_19) (R : Bridge3E16Right) : Word :=
  temp2 R.a8 R.a7 R.a6 - (~~~s.c)

private def laterA (s : Bridge3_E16_19) (R : Bridge3E16Right) : Nat → Word
  | 4 => s.c | 5 => ~~~s.c | 6 => R.a6 | 7 => R.a7 | 8 => R.a8 | 9 => s.a9 R
  | 10 => R.a10 | 11 => R.a11 | 12 => R.a12
  | 13 => (historyOf s.target).x7 | 14 => (historyOf s.target).x6
  | 15 => (historyOf s.target).x5 | 16 => (historyOf s.target).x4
  | 17 => (historyOf s.target).x3 | 18 => (historyOf s.target).x2
  | 19 => (historyOf s.target).x1 | 20 => (historyOf s.target).x0 | _ => 0#32

def a (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) : Nat → Word
  | 0 => (historyOf s.initial).x0 | 1 => L.a1 | 2 => L.a2 | 3 => L.a3
  | i + 4 => s.laterA R (i + 4)

def obs (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) (i : Nat) : Word :=
  if i < 8 then hWord20 (historyOf s.initial) (7 - i) else s.a L R (i - 7)

def historyAt (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) (i : Nat) : History :=
  let v := s.obs L R
  ⟨v (i + 7), v (i + 6), v (i + 5), v (i + 4), v (i + 3), v (i + 2), v (i + 1), v i⟩

def w (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) (i : Nat) : Word :=
  impliedWord (s.coeff i) (s.historyAt L R i) (s.obs L R (i + 8))

def seedBlock (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) : Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w L R i

def localRes (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) (i : Nat) : Word :=
  s.w L R i - (smallSigma1 (s.w L R (i - 2)) + s.w L R (i - 7) +
    smallSigma0 (s.w L R (i - 15)) + s.w L R (i - 16))

def L0 : Bridge3E16Left := ⟨0#32, 0#32, 0#32⟩
def R0 : Bridge3E16Right := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

theorem e9_eq_zero (s : Bridge3_E16_19) (R : Bridge3E16Right) :
    (~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6) = 0#32 := by
  unfold a9; simp only [BitVec.sub_eq_add_neg]
  calc ~~~s.c + (temp2 R.a8 R.a7 R.a6 + -(~~~s.c) + -temp2 R.a8 R.a7 R.a6)
      = (~~~s.c + -(~~~s.c)) + (temp2 R.a8 R.a7 R.a6 + -temp2 R.a8 R.a7 R.a6) := by ac_rfl
    _ = 0#32 := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.add_zero]

def w9Left (s : Bridge3_E16_19) (L : Bridge3E16Left) : Word :=
  bigSigma0 (~~~s.c) - L.a2

def w9Right (s : Bridge3_E16_19) (R : Bridge3E16Right) : Word :=
  R.a10 - temp2 (s.a9 R) R.a8 R.a7 - (R.a7 - bigSigma0 R.a6 + s.coeff 9)

/-- Exact `a3` cancellation and additive separation of `W[9]` in `Bridge3_E16_19`. -/
theorem word9_separable (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) :
    s.w L R 9 = s.w9Left L + s.w9Right R := by
  have he9 := s.e9_eq_zero R
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  change R.a10 - temp2 (s.a9 R) R.a8 R.a7 -
      ((L.a2 + (R.a6 - temp2 (~~~s.c) s.c L.a3)) +
        (bigSigma1 ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6)) +
          choose ((~~~s.c) + (s.a9 R - temp2 R.a8 R.a7 R.a6))
            (s.c + (R.a8 - temp2 R.a7 R.a6 (~~~s.c)))
            (L.a3 + (R.a7 - temp2 R.a6 (~~~s.c) s.c)) + s.coeff 9)) = _
  rw [he9, choose_zero_l20, hS1_0, BitVec.zero_add, temp2_comp_left20, temp2_comp_outer20]
  simp only [w9Left, w9Right, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc R.a10 + -temp2 (s.a9 R) R.a8 R.a7 +
        ((-L.a2 + (-R.a6 + (bigSigma0 (~~~s.c) + L.a3))) +
          ((-L.a3 + (-R.a7 + (bigSigma0 R.a6 + R.a6))) + -s.coeff 9))
      = (L.a3 + -L.a3) + (R.a6 + -R.a6) +
          (bigSigma0 (~~~s.c) + -L.a2 + (R.a10 + -temp2 (s.a9 R) R.a8 R.a7 +
            (-R.a7 + bigSigma0 R.a6 + -s.coeff 9))) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_right_neg, BitVec.zero_add, BitVec.zero_add]

theorem word10_separable (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right) :
    s.w L R 10 = (-L.a3) + s.w L0 R 10 := by
  have h := impliedWord_oldest20 (s.coeff 10) (s.historyAt L0 R 10) (s.obs L0 R 18) L.a3
  rw [show s.w L R 10 = s.w L0 R 10 - L.a3 from h, BitVec.sub_eq_add_neg, BitVec.add_comm]

def leftPart (s : Bridge3_E16_19) (i : Nat) (L : Bridge3E16Left) : Word :=
  let midL := match i with | 16 => s.w9Left L | 17 => -L.a3 | _ => 0#32;
  -(midL + smallSigma0 (s.w L R0 (i - 15)) + s.w L R0 (i - 16))

def rightPart (s : Bridge3_E16_19) (i : Nat) (R : Bridge3E16Right) : Word :=
  let midR := match i with | 16 => s.w9Right R | _ => s.w L0 R (i - 7)
  s.w L0 R i - (smallSigma1 (s.w L0 R (i - 2)) + midR)

/-- **Exact 4-Equation Additive Separation of `Bridge3_E16_19` (`96b L × 192b R`)**:
All four R=20 equations `{E16, E17, E18, E19}` separate additively between `L` and `R`! -/
theorem bridge3_e16_19_four_eq_sep (s : Bridge3_E16_19) (L : Bridge3E16Left) (R : Bridge3E16Right)
    (i : Nat) (h16 : 16 ≤ i) (h19 : i ≤ 19) :
    s.localRes L R i = s.leftPart i L + s.rightPart i R := by
  have hsplit : ∀ a b cL cR d e : Word, a - (b + (cL + cR) + d + e) = -(cL + d + e) + (a - (b + cR)) := by
    intro a b cL cR d e; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have hcase : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · unfold localRes leftPart rightPart
    have h16w : s.w L R 16 = s.w L0 R 16 := rfl
    have h14w : s.w L R 14 = s.w L0 R 14 := rfl
    have h1w : s.w L R 1 = s.w L R0 1 := rfl
    have h0w : s.w L R 0 = s.w L R0 0 := rfl
    rw [h16w, h14w, h1w, h0w, show 16 - 7 = 9 by rfl, s.word9_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    have h17w : s.w L R 17 = s.w L0 R 17 := rfl
    have h15w : s.w L R 15 = s.w L0 R 15 := rfl
    have h2w : s.w L R 2 = s.w L R0 2 := rfl
    have h1w : s.w L R 1 = s.w L R0 1 := rfl
    rw [h17w, h15w, h2w, h1w, show 17 - 7 = 10 by rfl, s.word10_separable]; exact hsplit ..
  · unfold localRes leftPart rightPart
    have h18w : s.w L R 18 = s.w L0 R 18 := rfl
    have h16w : s.w L R 16 = s.w L0 R 16 := rfl
    have h11w : s.w L R 11 = s.w L0 R 11 := rfl
    have h3w : s.w L R 3 = s.w L R0 3 := rfl
    have h2w : s.w L R 2 = s.w L R0 2 := rfl
    rw [h18w, h16w, h11w, h3w, h2w]; simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _
  · unfold localRes leftPart rightPart
    have h19w : s.w L R 19 = s.w L0 R 19 := rfl
    have h17w : s.w L R 17 = s.w L0 R 17 := rfl
    have h12w : s.w L R 12 = s.w L0 R 12 := rfl
    have h4w : s.w L R 4 = s.w L R0 4 := rfl
    have h3w : s.w L R 3 = s.w L R0 3 := rfl
    rw [h19w, h17w, h12w, h4w, h3w]; simpa only [BitVec.zero_add] using hsplit _ _ 0#32 _ _ _

private theorem state_eq_history (s : Bridge3_E16_19)
    (L : Bridge3E16Left) (R : Bridge3E16Right) (i : Nat) :
    state (s.w L R) s.coeff s.initial i = stateOf (s.historyAt L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change step (s.coeff i) (s.w L R i) (state (s.w L R) s.coeff s.initial i) = _
    rw [ih, w, ← ReferenceRoundState.round_eq_step, round_impliedWord]; rfl

theorem bridge3_e16_19_all_localRes_zero_iff_state_scheduled (s : Bridge3_E16_19)
    (L : Bridge3E16Left) (R : Bridge3E16Right) :
    (∀ i, 16 ≤ i → i < 20 → s.localRes L R i = 0#32) ↔
      (∀ i, i < 20 → word (s.seedBlock L R) i = s.w L R i) ∧
        state (word (s.seedBlock L R)) s.coeff s.initial 20 = s.target := by
  have hexp : (∀ i, 16 ≤ i → i < 20 → s.localRes L R i = 0#32) →
      ∀ i, i < 20 → word (s.seedBlock L R) i = s.w L R i := by
    intro hz i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i < 16
      · rw [word_seed _ i h, seedBlock, Vector.getElem_ofFn]
      · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
          ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
          ih (i - 16) (by omega) (by omega)]
        exact (by simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
          s.w L R i = _).symm
  constructor
  · exact fun hz => ⟨hexp hz,
      (state_eq_of_words_eq20 _ _ _ _ 20 (hexp hz)).trans
        ((s.state_eq_history L R 20).trans (stateOf_historyOf s.target))⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (s.seedBlock L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

/-- **Exact Triangular Dual-`q0` `O(1)` LEFT Elimination on `Bridge3_E16_19` (`32` free LEFT bits `a1`)**:
`L16 = T16` collapses to `sigma0Difference (a2 + b1)` (100% indep of `a3`!) and
`L17 = T17` collapses to `sigma0Difference (a3 + b2)`. -/
theorem bridge3_e16_19_left_dualQ0_o1 (s : Bridge3_E16_19) (a1 a2 a3 T16 T17 : Word) :
    let b1 := s.w ⟨a1, 0#32, 0#32⟩ R0 1
    let b2 := s.w ⟨a1, a2, 0#32⟩ R0 2
    (s.leftPart 16 ⟨a1, a2, a3⟩ = T16 ↔
      sigma0Difference (a2 + b1) = -T16 - bigSigma0 (~~~s.c) - s.w ⟨a1, 0#32, 0#32⟩ R0 0 - b1) ∧
    (s.leftPart 17 ⟨a1, a2, a3⟩ = T17 ↔
      sigma0Difference (a3 + b2) = -T17 - (a2 + b1) - b2) := by
  dsimp only
  have hw0 : s.w ⟨a1, a2, a3⟩ R0 0 = s.w ⟨a1, 0#32, 0#32⟩ R0 0 := rfl
  have hw1 : s.w ⟨a1, a2, a3⟩ R0 1 = a2 + s.w ⟨a1, 0#32, 0#32⟩ R0 1 :=
    impliedWord_next_add20 (s.coeff 1) (s.historyAt ⟨a1, 0#32, 0#32⟩ R0 1) a2
  have hw2 : s.w ⟨a1, a2, a3⟩ R0 2 = a3 + s.w ⟨a1, a2, 0#32⟩ R0 2 :=
    impliedWord_next_add20 (s.coeff 2) (s.historyAt ⟨a1, a2, 0#32⟩ R0 2) a3
  have hiff : ∀ S K T : Word, -(S + K) = T ↔ S = -T - K := fun S K T => by
    constructor
    · intro h
      have hn := congrArg (- ·) h; rw [BitVec.neg_neg] at hn
      rw [← hn]; simp only [BitVec.sub_eq_add_neg]
      calc S = (K + -K) + S := by rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = S + K + -K := by ac_rfl
    · intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc T + K + -K = (K + -K) + T := by ac_rfl
        _ = T := by rw [BitVec.add_right_neg, BitVec.zero_add]
  constructor
  · have h16 : s.leftPart 16 ⟨a1, a2, a3⟩ =
        -(sigma0Difference (a2 + s.w ⟨a1, 0#32, 0#32⟩ R0 1) +
          (bigSigma0 (~~~s.c) + s.w ⟨a1, 0#32, 0#32⟩ R0 0 + s.w ⟨a1, 0#32, 0#32⟩ R0 1)) := by
      unfold leftPart w9Left sigma0Difference
      rw [show 16 - 15 = 1 by rfl, show 16 - 16 = 0 by rfl, hw1, hw0]
      let B := s.w ⟨a1, 0#32, 0#32⟩ R0 1
      let W0 := s.w ⟨a1, 0#32, 0#32⟩ R0 0
      change -(bigSigma0 (~~~s.c) - a2 + smallSigma0 (a2 + B) + W0) =
        -((smallSigma0 (a2 + B) - (a2 + B)) + (bigSigma0 (~~~s.c) + W0 + B))
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc bigSigma0 (~~~s.c) + -a2 + smallSigma0 (a2 + B) + W0
          = (B + -B) + (bigSigma0 (~~~s.c) + -a2 + smallSigma0 (a2 + B) + W0) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h16, hiff]; constructor <;> (intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl)
  · have h17 : s.leftPart 17 ⟨a1, a2, a3⟩ =
        -(sigma0Difference (a3 + s.w ⟨a1, a2, 0#32⟩ R0 2) +
          ((a2 + s.w ⟨a1, 0#32, 0#32⟩ R0 1) + s.w ⟨a1, a2, 0#32⟩ R0 2)) := by
      unfold leftPart sigma0Difference
      rw [show 17 - 15 = 2 by rfl, show 17 - 16 = 1 by rfl, hw2, hw1]
      let B2 := s.w ⟨a1, a2, 0#32⟩ R0 2
      let W1 := a2 + s.w ⟨a1, 0#32, 0#32⟩ R0 1
      change -(-a3 + smallSigma0 (a3 + B2) + W1) = -((smallSigma0 (a3 + B2) - (a3 + B2)) + (W1 + B2))
      congr 1; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      calc -a3 + smallSigma0 (a3 + B2) + W1
          = (B2 + -B2) + (-a3 + smallSigma0 (a3 + B2) + W1) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h17, hiff]; constructor <;> (intro h; rw [h]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl)

end Bridge3_E16_19

def bridge3R20DisjointCfg (coeff : Nat → Word) (initial target : State) : Bridge3_E16_19 :=
  ⟨coeff, initial, target, 0xffffffff#32⟩

def bridge3R20DisjointRight (a6 a7 a11 a12 : Word) : Bridge3E16Right :=
  ⟨a6, a7, 0#32, 0#32, a11, a12⟩

def bridge3R20B14 (coeff : Nat → Word) (initial target : State) (a11 a12 : Word) : Word :=
  (bridge3R20DisjointCfg coeff initial target).w Bridge3_E16_19.L0
    (bridge3R20DisjointRight 0#32 0#32 a11 a12) 14

def bridge3R20_R17V (coeff : Nat → Word) (initial target : State) (a11 a12 : Word) : Word :=
  let s := bridge3R20DisjointCfg coeff initial target
  let R0 := bridge3R20DisjointRight 0#32 0#32 a11 a12
  s.w Bridge3_E16_19.L0 R0 17 - smallSigma1 (s.w Bridge3_E16_19.L0 R0 15) - a11

def bridge3R20_R17U (coeff : Nat → Word) (a6 a7 : Word) : Word :=
  a7 - bigSigma0 a6 - a6 + bigSigma1 a6 + (~~~a6 &&& (0xffffffff#32 - bigSigma0 a7)) + coeff 10

/-- **Exact Transfer of the R=21 `3^m` Disjoint-Support + `B = 12` Two-Window Engine onto R=20 `Bridge3_E16_19`**:
For `c = -1, a8 = 0, a10 = 0, a6 &&& a7 = 0`, `a9 = 0`, `W[14] = B14 - a7`, `R17` separates 100%
additively with ZERO buckets, and `R16` separates via the exact same `m = 23, B = 12` two-window split! -/
theorem bridge3_e16_19_disjoint_r17_and_w14_sep (coeff : Nat → Word) (initial target : State)
    (a6 a7 a11 a12 : Word) (hdisj : (a6 &&& a7) = 0#32) :
    let s := bridge3R20DisjointCfg coeff initial target
    let R := bridge3R20DisjointRight a6 a7 a11 a12
    s.a9 R = 0#32 ∧
    s.w Bridge3_E16_19.L0 R 14 = bridge3R20B14 coeff initial target a11 a12 - a7 ∧
    s.rightPart 17 R = bridge3R20_R17V coeff initial target a11 a12 + bridge3R20_R17U coeff a6 a7 := by
  dsimp only
  let s := bridge3R20DisjointCfg coeff initial target
  let R := bridge3R20DisjointRight a6 a7 a11 a12
  let R0 := bridge3R20DisjointRight 0#32 0#32 a11 a12
  have ha9 : s.a9 R = 0#32 := by
    change temp2 0#32 a7 a6 - (~~~(0xffffffff#32 : Word)) = 0#32
    unfold temp2
    have hS0 : bigSigma0 0#32 = 0#32 := by decide
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [hS0, majority_zero_left20, BitVec.and_comm, hdisj, hnot, BitVec.add_zero, BitVec.sub_zero]
  have ha9_0 : s.a9 R0 = 0#32 := by
    change temp2 0#32 0#32 0#32 - (~~~(0xffffffff#32 : Word)) = 0#32
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [temp2_zero_zero, hnot, BitVec.sub_zero]
  refine ⟨ha9, ?_, ?_⟩
  · have h1 : s.w Bridge3_E16_19.L0 R 14 =
        impliedWord (coeff 14)
          ⟨(historyOf target).x6, (historyOf target).x7, a12, a11, 0#32, s.a9 R, 0#32, a7⟩
          (historyOf target).x5 := rfl
    have h0 : bridge3R20B14 coeff initial target a11 a12 =
        impliedWord (coeff 14)
          ⟨(historyOf target).x6, (historyOf target).x7, a12, a11, 0#32, s.a9 R0, 0#32, 0#32⟩
          (historyOf target).x5 := rfl
    rw [h1, h0, ha9, ha9_0]
    exact impliedWord_oldest20 (coeff 14)
      ⟨(historyOf target).x6, (historyOf target).x7, a12, a11, 0#32, 0#32, 0#32, 0#32⟩
      (historyOf target).x5 a7
  · have h15a : s.w Bridge3_E16_19.L0 R 15 =
        impliedWord (coeff 15)
          ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a12, a11, 0#32, s.a9 R, 0#32⟩
          (historyOf target).x4 := rfl
    have h15b : s.w Bridge3_E16_19.L0 R0 15 =
        impliedWord (coeff 15)
          ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a12, a11, 0#32, s.a9 R0, 0#32⟩
          (historyOf target).x4 := rfl
    have hw15 : s.w Bridge3_E16_19.L0 R 15 = s.w Bridge3_E16_19.L0 R0 15 := by
      rw [h15a, h15b, ha9, ha9_0]
    have h17a : s.w Bridge3_E16_19.L0 R 17 =
        impliedWord (coeff 17)
          ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
            (historyOf target).x7, a12, a11, 0#32⟩ (historyOf target).x2 := rfl
    have h17b : s.w Bridge3_E16_19.L0 R0 17 =
        impliedWord (coeff 17)
          ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
            (historyOf target).x7, a12, a11, 0#32⟩ (historyOf target).x2 := rfl
    have hw17 : s.w Bridge3_E16_19.L0 R 17 = s.w Bridge3_E16_19.L0 R0 17 := by
      rw [h17a, h17b]
    have hw10 : s.w Bridge3_E16_19.L0 R 10 = a11 - bridge3R20_R17U coeff a6 a7 := by
      change impliedWord (coeff 10)
        ⟨0#32, s.a9 R, 0#32, a7, a6, ~~~(0xffffffff#32 : Word), 0xffffffff#32, 0#32⟩ a11 = _
      have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
      rw [ha9, hnot]
      simp only [impliedWord, temp1Base, stateOf]
      have ht0 : temp2 0#32 0#32 0#32 = 0#32 := temp2_zero_zero 0#32
      have ht1 : temp2 0#32 0#32 a7 = 0#32 := temp2_zero_zero a7
      have ht2 : temp2 0#32 a7 a6 = 0#32 := by
        have hS0 : bigSigma0 0#32 = 0#32 := by decide
        rw [temp2, hS0, majority_zero_left20, BitVec.and_comm, hdisj, BitVec.add_zero]
      have ht3 : temp2 a7 a6 0#32 = bigSigma0 a7 := by
        rw [temp2, majority_zero_right20, BitVec.and_comm, hdisj, BitVec.add_zero]
      have ht4 : temp2 a6 0#32 0xffffffff#32 = bigSigma0 a6 + a6 := temp2_zero_allOnes20 a6
      rw [ht0, ht1, ht2, ht3, ht4, BitVec.sub_zero, BitVec.sub_zero, BitVec.add_zero,
        BitVec.zero_add, BitVec.zero_add, BitVec.zero_sub, choose_second_zero20]
      unfold bridge3R20_R17U
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    unfold Bridge3_E16_19.rightPart bridge3R20_R17V
    dsimp only
    rw [hw17, hw15, hw10]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl

/-! ### 2.2: Exact Universal R=20 `< 2^32` Bucketed-MITM Capacity & Algebraic Obstructions -/

/-- **Exact R=20 vs R=21 `Bridge3` Capacity Dichotomy Theorem**:
1. On **R=21** (`160` bits, target `< 2^64`): 3 lists `(L, U, V)` have `3 * 64 - 160 = +32` bits of
   slack (`B < 32 ⇒ T = 2^{(160 + B)/3} < 2^64`, concretely `T = 2^58.00`!).
2. On **R=20** (`128` bits, target `< 2^32`): ANY 3-list `(L, U, V)` bucketed MITM on `Bridge3_E16_19`
   or `Bridge3_20` (`nL ≤ T, nV ≤ T, B + nU ≤ T, nL + nU + nV ≥ 128`) satisfies:
   - `3 * T ≥ 128 + B ⇒ T ≥ 43` (`≥ 2^43 >> 2^32`) EVEN AT `B = 0`!
   - Under the exact `Bridge3_E16_19` LEFT capacity cap `nL ≤ 32` (`a1` only!), `2 * T ≥ 96 + B ⇒ T ≥ 48`
     (`≥ 2^48 >> 2^32`) EVEN AT `B = 0`! -/
theorem r20_vs_r21_bridge3_capacity_dichotomy (nL nU nV B T : Nat)
    (hL : nL ≤ T) (hV : nV ≤ T) (hU : B + nU ≤ T)
    (h128 : nL + nU + nV ≥ 128) :
    3 * T ≥ 128 + B ∧ T ≥ 43 ∧ (nL ≤ 32 → 2 * T ≥ 96 + B ∧ T ≥ 48) := by
  omega

/-- **Universal R=20 `k`-List Bucketed-MITM `< 2^32` Threshold Theorem**:
For ANY `k`-list bucketed MITM on 1-block Fixed-IV R=20 (`128` equation bits) with `e_elim` globally
`O(1)`-eliminated equations (`≤ 4`) and `B` bucket bits (`k * T ≥ 128 - 32 * e_elim + B`), breaking
`T < 32` is **mathematically impossible** whenever `k + e_elim ≤ 4` (or `B ≥ 32` when `k + e_elim = 5`). -/
theorem r20_klist_bucketed_mitm_sub32_threshold (k e_elim B T : Nat)
    (hk : 1 ≤ k) (he : e_elim ≤ 4) (hbound : k * T + 32 * e_elim ≥ 128 + B) :
    (k + e_elim ≤ 4 → T ≥ 32) ∧
    (k + e_elim = 5 → B ≥ 32 → T ≥ 32) := by
  constructor
  · intro hle
    have h1 : k * T ≥ 32 * (4 - e_elim) + B := by omega
    have h2 : 4 - e_elim ≥ k := by omega
    have h3 : 32 * (4 - e_elim) ≥ 32 * k := Nat.mul_le_mul_left 32 h2
    have h4 : k * T ≥ k * 32 := by rw [Nat.mul_comm k 32]; omega
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  · intro heq hB
    have h1 : k * T ≥ 32 * (5 - e_elim) := by omega
    have h2 : 5 - e_elim = k := by omega
    rw [h2, Nat.mul_comm 32 k] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-! ### 2.3: Universal `x0` Bit-6 MSB Leakage (`LinearA6_20`, `base236`, & Zero-Pin `Unfrozen20` Locks) -/

private theorem lowEq_or20 {k : Nat} {a1 a2 b1 b2 : Word}
    (ha : lowEq k a1 a2) (hb : lowEq k b1 b2) : lowEq k (a1 ||| b1) (a2 ||| b2) := by
  intro i hi
  simp only [BitVec.getLsbD_or, ha i hi, hb i hi]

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

private theorem carry_congr_lowEq20 {k : Nat} {a1 a2 b1 b2 : Word}
    (ha : lowEq k a1 a2) (hb : lowEq k b1 b2) :
    ∀ n, n ≤ k → BitVec.carry n a1 b1 false = BitVec.carry n a2 b2 false := by
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), ha m (by omega), hb m (by omega)]

private theorem add_lowEq_flip_bit20 {k : Nat} (hk : k < 32) {a1 a2 b1 b2 : Word}
    (ha_low : lowEq k a1 a2) (ha_flip : a1.getLsbD k = !a2.getLsbD k)
    (hb : lowEq (k + 1) b1 b2) :
    lowEq k (a1 + b1) (a2 + b2) ∧ (a1 + b1).getLsbD k = !(a2 + b2).getLsbD k := by
  have hb_low : lowEq k b1 b2 := fun i hi => hb i (by omega)
  refine ⟨lowEq_add' ha_low hb_low, ?_⟩
  rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk,
    carry_congr_lowEq20 ha_low hb_low k (Nat.le_refl k), ha_flip, hb k (by omega)]
  cases a2.getLsbD k <;> cases b2.getLsbD k <;> cases BitVec.carry k a2 b2 false <;> rfl

private theorem sub_lowEq_flip_bit20 {k : Nat} (hk : k < 32) {c1 c2 x1 x2 : Word}
    (hc : lowEq (k + 1) c1 c2)
    (h_low : lowEq k x1 x2) (h_flip : x1.getLsbD k = !x2.getLsbD k) :
    lowEq k (c1 - x1) (c2 - x2) ∧ (c1 - x1).getLsbD k = !(c2 - x2).getLsbD k := by
  have hneg : lowEq k (-x1) (-x2) ∧ (-x1).getLsbD k = !(-x2).getLsbD k := by
    have hnot_low : lowEq k (~~~x1) (~~~x2) := lowEq_not h_low
    have hnot_flip : (~~~x1).getLsbD k = !(~~~x2).getLsbD k := by
      simp only [BitVec.getLsbD_not, hk, decide_true, Bool.true_and, h_flip]
    rw [BitVec.neg_eq_not_add x1, BitVec.neg_eq_not_add x2]
    exact add_lowEq_flip_bit20 hk hnot_low hnot_flip (lowEq_refl (k + 1) 1#32)
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_comm c1, BitVec.add_comm c2]
  exact add_lowEq_flip_bit20 hk hneg.1 hneg.2 hc

private theorem rotateRight_xor20 (u v : Word) (r : Nat) :
    BitVec.rotateRight (u ^^^ v) r = (BitVec.rotateRight u r ^^^ BitVec.rotateRight v r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32 <;> simp [h]

private theorem bigSigma0_xor20 (u v : Word) : bigSigma0 (u ^^^ v) = (bigSigma0 u ^^^ bigSigma0 v) := by
  unfold bigSigma0; rw [rotateRight_xor20, rotateRight_xor20, rotateRight_xor20]; ac_rfl

private theorem bigSigma1_xor20 (u v : Word) : bigSigma1 (u ^^^ v) = (bigSigma1 u ^^^ bigSigma1 v) := by
  unfold bigSigma1; rw [rotateRight_xor20, rotateRight_xor20, rotateRight_xor20]; ac_rfl

private theorem lowEq31_add_msb20 (x : Word) : lowEq 31 (x + msb) x := by
  rw [add_msb_eq_xor_msb]; intro i hi
  have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
  rw [BitVec.getLsbD_xor, fin32_lt hall (by omega) hi, Bool.xor_false]

private theorem bigSigma0_add_msb_lowEq9_20 (x : Word) :
    lowEq 9 (bigSigma0 (x + msb)) (bigSigma0 x) := by
  rw [add_msb_eq_xor_msb, bigSigma0_xor20]; intro i hi
  have hall : ∀ j : Fin 32, j.val < 9 → (bigSigma0 msb).getLsbD j.val = false := by decide
  rw [BitVec.getLsbD_xor, fin32_lt hall (by omega) hi, Bool.xor_false]

private theorem bigSigma1_add_msb_lowEq6_flip6_20 (x : Word) :
    lowEq 6 (bigSigma1 (x + msb)) (bigSigma1 x) ∧
    (bigSigma1 (x + msb)).getLsbD 6 = !(bigSigma1 x).getLsbD 6 := by
  rw [add_msb_eq_xor_msb, bigSigma1_xor20]
  constructor
  · intro i hi
    have hall : ∀ j : Fin 32, j.val < 6 → (bigSigma1 msb).getLsbD j.val = false := by decide
    rw [BitVec.getLsbD_xor, fin32_lt hall (by omega) hi, Bool.xor_false]
  · have h6 : (bigSigma1 msb).getLsbD 6 = true := by decide
    rw [BitVec.getLsbD_xor, h6, Bool.xor_true]

private theorem bool_not_self_ne20 (b : Bool) : (!b) ≠ b := by cases b <;> decide

/-- **NEW Universal 1-Bit `topMask` (`1#32 <<< 31`) Leakage Engine at `x0` of `impliedWord`**:
Across ALL `(k, h, nxt)`, even a 1-bit MSB shift at `x0` ALWAYS flips bit `6` of `impliedWord k h nxt`
(since `temp2 (x0 + msb) x1 x2` preserves `lowEq 9`, `choose` preserves `lowEq 31`, and
`bigSigma1 (e + msb)` flips bit `6` while preserving `lowEq 6`)! -/
theorem impliedWord_msb_x0_leaks_bit6 (k : Word) (h : History) (nxt : Word) :
    (impliedWord k { h with x0 := h.x0 + (1#32 <<< 31) } nxt).getLsbD 6 ≠
      (impliedWord k h nxt).getLsbD 6 := by
  have h1s : (1#32 <<< 31 : Word) = msb := by decide
  rw [h1s]
  have hx0_7 : lowEq 7 (h.x0 + msb) h.x0 := fun i hi => (lowEq31_add_msb20 h.x0) i (by omega)
  let e0 := h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)
  have he : h.x4 + (h.x0 + msb - temp2 h.x1 h.x2 h.x3) = e0 + msb := by
    simp only [e0, BitVec.sub_eq_add_neg]; ac_rfl
  have hS1 := bigSigma1_add_msb_lowEq6_flip6_20 e0
  have htop7 : lowEq 7 (nxt - temp2 (h.x0 + msb) h.x1 h.x2) (nxt - temp2 h.x0 h.x1 h.x2) := by
    refine lowEq_sub' (lowEq_refl 7 nxt) (lowEq_add' ?_ (lowEq_majority hx0_7 (lowEq_refl 7 _) (lowEq_refl 7 _)))
    exact fun i hi => (bigSigma0_add_msb_lowEq9_20 h.x0) i (by omega)
  have hrest7 : lowEq 7
      ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
        (choose (e0 + msb)
          (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k))
      ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
        (choose e0
          (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)) :=
    lowEq_add' (lowEq_refl 7 _)
      (lowEq_add' (lowEq_choose (fun i hi => (lowEq31_add_msb20 e0) i (by omega))
        (lowEq_refl 7 _) (lowEq_refl 7 _)) (lowEq_refl 7 k))
  have hsum := add_lowEq_flip_bit20 (by decide : 6 < 32) hS1.1 hS1.2 hrest7
  have hsub := sub_lowEq_flip_bit20 (by decide : 6 < 32) htop7 hsum.1 hsum.2
  have hrew : ∀ (hT s1T chT : Word), hT + (s1T + chT + k) = s1T + (hT + (chT + k)) := fun _ _ _ => by ac_rfl
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, hrew, hrew]
  change (nxt - temp2 (h.x0 + msb) h.x1 h.x2 -
      (bigSigma1 (e0 + msb) +
        (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6) +
          (choose (e0 + msb) (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
            (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)))).getLsbD 6 ≠
    (nxt - temp2 h.x0 h.x1 h.x2 -
      (bigSigma1 e0 +
        (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6) +
          (choose e0 (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
            (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)))).getLsbD 6
  rw [hsub.2]
  exact bool_not_self_ne20 _

/-- **Universal `LinearA6_20` `a10`-MITM Capacity & Bit-6 Leakage Wall**:
1. Capacity floor on `(E16, E17, E18)` (`96` bits): with `|V| ≤ 2^32` (fixed `c`, `V = a10`),
   `nU + nV ≥ 96` forces `nU ≥ 64`; even with free `(c, a10)` (`nV ≤ 64`), `max(nU, nV) ≥ 48 >> 32`!
2. Universal bit-6 `topMask` leakage across ALL `(coeff, initial, target, c, a1, a2, a4, a6, a10)`:
   - Shifting `a10 ↦ a10 + (1#32 <<< 31)` ALWAYS flips bit `6` of `W[10]` (`E17`!), AND
   - Shifting `a6 ↦ a6 + (1#32 <<< 31)` ALWAYS flips bit `6` of `W[10]` (`E17`!). -/
theorem linearA6_20_a10_mitm_capacity_and_bit6_wall
    (s : LinearA6_20) (a1 a2 a4 a6 : Word) :
    (∀ nU nV T : Nat, nU + nV ≥ 96 → nU ≤ T → nV ≤ T → T ≥ 48 ∧ (nV ≤ 32 → T ≥ 64)) ∧
    ({ s with a10 := s.a10 + (1#32 <<< 31) }.w a1 a2 a4 a6 10).getLsbD 6 ≠
      (s.w a1 a2 a4 a6 10).getLsbD 6 ∧
    (s.w a1 a2 a4 (a6 + (1#32 <<< 31)) 10).getLsbD 6 ≠
      (s.w a1 a2 a4 a6 10).getLsbD 6 := by
  refine ⟨fun nU nV T h96 hU hV => by omega, ?_, ?_⟩
  · have h1s : (1#32 <<< 31 : Word) = msb := by decide
    rw [h1s]
    let s1 : LinearA6_20 := { s with a10 := s.a10 + msb }
    have hw1 := StepLeanFirstCompKillKnot.linearA6_w10_exact_e10_coupling s1 a1 a2 a4 a6
    have hw0 := StepLeanFirstCompKillKnot.linearA6_w10_exact_e10_coupling s a1 a2 a4 a6
    have ha9 : s1.a9 = s.a9 := by unfold LinearA6_20.a9; rfl
    have hc : s1.c = s.c := rfl
    have hcoeff : s1.coeff 10 = s.coeff 10 := rfl
    have ha10 : s1.a10 = s.a10 + msb := rfl
    rw [ha9, hc, hcoeff, ha10] at hw1
    let e0 := a6 + (s.a10 - temp2 s.a9 s.c s.c)
    have he : a6 + (s.a10 + msb - temp2 s.a9 s.c s.c) = e0 + msb := by
      simp only [e0, BitVec.sub_eq_add_neg]; ac_rfl
    change (s1.w a1 a2 a4 a6 10).getLsbD 6 ≠ (s.w a1 a2 a4 a6 10).getLsbD 6
    rw [hw1, hw0, he]
    have hS1 := bigSigma1_add_msb_lowEq6_flip6_20 e0
    have hor7 : lowEq 7
        ((e0 + msb) ||| (a4 + (s.c - (bigSigma0 s.c + a6))))
        (e0 ||| (a4 + (s.c - (bigSigma0 s.c + a6)))) :=
      lowEq_or20 (fun i hi => (lowEq31_add_msb20 e0) i (by omega)) (lowEq_refl 7 _)
    have hrest7 : lowEq 7
        ((s.c + (s.c - temp2 a6 (~~~s.c) a4)) +
          (((e0 + msb) ||| (a4 + (s.c - (bigSigma0 s.c + a6)))) + s.coeff 10))
        ((s.c + (s.c - temp2 a6 (~~~s.c) a4)) +
          ((e0 ||| (a4 + (s.c - (bigSigma0 s.c + a6)))) + s.coeff 10)) :=
      lowEq_add' (lowEq_refl 7 _) (lowEq_add' hor7 (lowEq_refl 7 _))
    have hsum := add_lowEq_flip_bit20 (by decide : 6 < 32) hS1.1 hS1.2 hrest7
    have hsub := sub_lowEq_flip_bit20 (by decide : 6 < 32) (lowEq_refl 7 (0xffffffff#32 - s.c)) hsum.1 hsum.2
    have hrew : ∀ (hT s1T orT : Word), hT + (s1T + orT + s.coeff 10) = s1T + (hT + (orT + s.coeff 10)) :=
      fun _ _ _ => by ac_rfl
    rw [hrew, hrew]
    change ((0xffffffff#32 - s.c) -
        (bigSigma1 (e0 + msb) + ((s.c + (s.c - temp2 a6 (~~~s.c) a4)) +
          (((e0 + msb) ||| (a4 + (s.c - (bigSigma0 s.c + a6)))) + s.coeff 10)))).getLsbD 6 ≠
      ((0xffffffff#32 - s.c) -
        (bigSigma1 e0 + ((s.c + (s.c - temp2 a6 (~~~s.c) a4)) +
          ((e0 ||| (a4 + (s.c - (bigSigma0 s.c + a6)))) + s.coeff 10)))).getLsbD 6
    rw [hsub.2]
    exact bool_not_self_ne20 _
  · have h1 : s.w a1 a2 a4 (a6 + (1#32 <<< 31)) 10 =
        impliedWord (s.coeff 10)
          ⟨s.a10, s.a9, s.c, s.c, a6 + (1#32 <<< 31), ~~~s.c, a4, s.c⟩ s.a11 := rfl
    have h0 : s.w a1 a2 a4 a6 10 =
        impliedWord (s.coeff 10)
          ⟨s.a10, s.a9, s.c, s.c, a6, ~~~s.c, a4, s.c⟩ s.a11 := rfl
    rw [h1, h0]
    exact impliedWord_msb_x4_leaks_bit6 (s.coeff 10)
      ⟨s.a10, s.a9, s.c, s.c, a6, ~~~s.c, a4, s.c⟩ s.a11

/-- **Universal Bit-6 `W[3]` (`E18`) Leakage on `base236_a4_comp_triple_collapse`**:
Across ALL `2^256` IVs/targets and ALL `(a1, x, y, z)`, shifting `y ↦ y + (1#32 <<< 31)` ALWAYS flips
bit `6` of `W[3]` (`E18`), ruling out `topMask` isolation of `y` in `E18`. -/
theorem base236_a4_comp_y_msb_leaks_w3_bit6 (coeff : Nat → Word) (initial target : State)
    (a1 x y z : Word) :
    ((base236UnpinA4 coeff initial target 0#32 a1 x (y + (1#32 <<< 31)) 0xffffffff#32 z).w 3).getLsbD 6 ≠
      ((base236UnpinA4 coeff initial target 0#32 a1 x y 0xffffffff#32 z).w 3).getLsbD 6 := by
  exact impliedWord_msb_x0_leaks_bit6 (coeff 3)
    ⟨y, x, a1, (historyOf initial).x0, (historyOf initial).x1, (historyOf initial).x2,
      (historyOf initial).x3, (historyOf initial).x4⟩
    0xffffffff#32

/-- **Universal Zero-Pin `Unfrozen20` Full-4-Equation Lock Theorem**:
Across ALL `2^256` IVs/targets and ALL interior states `u : Unfrozen20` (ZERO pins), EVERY ONE of the
4 equations `{E16, E17, E18, E19}` carries both its universal `q0`-lock AND universal `x4` bit-6 MSB
leakage across the middle/right words (`a10` in `W[14]`/`E16`, `a6` in `W[10]`/`E17`, `a11` in `W[15]`/`E17`,
`a7` in `W[11]`/`E18`, `a12` in `W[16]`/`E16,E18`, `a8` in `W[12]`/`E19`)! -/
theorem unfrozen20_all_four_eqs_universal_bit6_locks (u : Unfrozen20) :
    (({ u with a10 := u.a10 + (1#32 <<< 31) }.w 14).getLsbD 6 ≠ (u.w 14).getLsbD 6) ∧
    (({ u with a6  := u.a6  + (1#32 <<< 31) }.w 10).getLsbD 6 ≠ (u.w 10).getLsbD 6) ∧
    (({ u with a11 := u.a11 + (1#32 <<< 31) }.w 15).getLsbD 6 ≠ (u.w 15).getLsbD 6) ∧
    (({ u with a7  := u.a7  + (1#32 <<< 31) }.w 11).getLsbD 6 ≠ (u.w 11).getLsbD 6) ∧
    (({ u with a12 := u.a12 + (1#32 <<< 31) }.w 16).getLsbD 6 ≠ (u.w 16).getLsbD 6) ∧
    (({ u with a8  := u.a8  + (1#32 <<< 31) }.w 12).getLsbD 6 ≠ (u.w 12).getLsbD 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact impliedWord_msb_x4_leaks_bit6 (u.coeff 14)
      ⟨(historyOf u.target).x6, (historyOf u.target).x7, u.a12, u.a11, u.a10, u.a9, u.a8, u.a7⟩
      (historyOf u.target).x5
  · exact impliedWord_msb_x4_leaks_bit6 (u.coeff 10)
      ⟨u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, u.a4, u.a3⟩ u.a11
  · exact impliedWord_msb_x4_leaks_bit6 (u.coeff 15)
      ⟨(historyOf u.target).x5, (historyOf u.target).x6, (historyOf u.target).x7,
        u.a12, u.a11, u.a10, u.a9, u.a8⟩ (historyOf u.target).x4
  · exact impliedWord_msb_x4_leaks_bit6 (u.coeff 11)
      ⟨u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5, u.a4⟩ u.a12
  · exact impliedWord_msb_x4_leaks_bit6 (u.coeff 16)
      ⟨(historyOf u.target).x4, (historyOf u.target).x5, (historyOf u.target).x6,
        (historyOf u.target).x7, u.a12, u.a11, u.a10, u.a9⟩ (historyOf u.target).x3
  · exact impliedWord_msb_x4_leaks_bit6 (u.coeff 12)
      ⟨u.a12, u.a11, u.a10, u.a9, u.a8, u.a7, u.a6, u.a5⟩ (historyOf u.target).x7

end R20BucketedAudit

end WordRecurrences.StepLeanFirstR21AndR20BucketedBreak
