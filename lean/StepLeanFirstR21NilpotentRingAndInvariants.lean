import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import SwanBlockModel
import StepLeanFirstR21NonSepAudit

namespace WordRecurrences.StepLeanFirstR21NilpotentRingAndInvariants

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open SwanBlockModel (initial roundConstant)
open StepLeanFirstR21NonSepAudit (Unfrozen21)

/-!
# Three New Algebraic Frameworks on Round-20 / Round-21 SHA-256:
# 1. The Nilpotent Local Artinian Ring `𝔽₂[x]/(x^32 - 1) ≅ 𝔽₂[t]/(t^32)` (`t = I ⊕ ROTR_1`),
#    Ideal Filtration `(t^k)`, `fold16`/`fold8`/`fold4`/`fold2`, & Periodic Subspaces `P_{16}, P_8, P_4`
# 2. Nonlinear Invariant Cryptanalysis (`Todo–Leander–Sasaki` / `Beyne`) & Sparse Low-Bit
#    (`Bit-0` Linear + `Bit-1` Bent) Audit on `E16..E20`
# 3. Exact Multi-Addition Linear-Hull (`4 × 4` Carry-MPO Spectrum, Closed-Form Hull Amplification,
#    Universal `|C_4| ≤ 1/4` Bent Ceiling) & Algebraic Immunity (`AI`, `MQ` Degree) of Full `E_i`

Pure `BitVec 32` & exact `Nat`/`Int` Lean-First formalization directly on exact definitions
(`Trajectory.impliedWord`, `ReferenceSchedule.word`, `ReferenceRoundState.step`, `Unfrozen21`,
`SwanBlockModel.initial`, `SwanBlockModel.roundConstant`) quantified over ALL `2^256` backgrounds
(**zero `sorry`**, **zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`).
-/

/-! ## Shared Bitwise, Rotation, and Circulant `𝔽₂`-Linear Basis Helpers -/

private theorem xor_eq_zero_iff {n : Nat} (a b : BitVec n) : a ^^^ b = 0#n ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hb := congrArg (fun w : BitVec n => w.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
    cases ha : a.getLsbD i <;> cases hc : b.getLsbD i <;> simp_all
  · intro h; rw [h, BitVec.xor_self]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem rotateRight_getLsbD_mod_n {n : Nat} (hn : 0 < n) (x : BitVec n) (r i : Nat) (hi : i < n) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % n) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  have hmod : r % n < n := Nat.mod_lt r hn
  have hrm : (i + r) % n = (i + r % n) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.add_mod i (r % n), Nat.mod_eq_of_lt hi, Nat.mod_mod]
  rw [hrm]
  by_cases h : i < n - r % n
  · simp only [h, ↓reduceIte]; congr 1
    have hlt : i + r % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  · simp only [h, ↓reduceIte]; congr 1
    have hge : n ≤ i + r % n := by omega
    have hlt : i + r % n - n < n := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]; omega

private theorem rotateRight_zero_word (r : Nat) : (0#32 : Word).rotateRight r = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod _ _ _ hi, BitVec.getLsbD_zero, BitVec.getLsbD_zero]

private theorem rotateRight_xor_word (x y : Word) (r : Nat) :
    (x ^^^ y).rotateRight r = (x.rotateRight r) ^^^ (y.rotateRight r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod _ _ _ hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      rotateRight_getLsbD_mod _ _ _ hi, rotateRight_getLsbD_mod _ _ _ hi]

private theorem rotateRight_rotateRight_word (x : Word) (r1 r2 : Nat) :
    (x.rotateRight r1).rotateRight r2 = x.rotateRight (r1 + r2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod _ _ _ hi,
      rotateRight_getLsbD_mod _ _ _ (Nat.mod_lt _ (by decide)),
      rotateRight_getLsbD_mod _ _ _ hi]
  congr 1; omega

private theorem rotateRight_comm_word (x : Word) (r1 r2 : Nat) :
    (x.rotateRight r1).rotateRight r2 = (x.rotateRight r2).rotateRight r1 := by
  rw [rotateRight_rotateRight_word, rotateRight_rotateRight_word, Nat.add_comm]

private theorem getLsbD_one_shl (k i : Nat) (hk : k < 32) (_hi : i < 32) :
    ((1#32 : Word) <<< k).getLsbD i = decide (i = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < k
  · simp [hlt, show i ≠ k by omega]
  · by_cases heq : i = k
    · subst heq; simp [hk]
    · have h0 : (1#32 : Word).getLsbD (i - k) = false := by
        cases hm : i - k with
        | zero => omega
        | succ m => rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
      simp [show ¬(i < k) by omega, heq, h0]

private theorem one_shl_eq_rotr (k : Nat) (hk : k < 32) :
    (1#32 : Word) <<< k = (1#32 : Word).rotateRight (32 - k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_one_shl k i hk hi, rotateRight_getLsbD_mod _ _ _ hi]
  by_cases heq : i = k
  · subst heq
    have hmod : (i + (32 - i)) % 32 = 0 := by omega
    rw [hmod]; simp
  · have hne : (i + (32 - k)) % 32 ≠ 0 := by omega
    have h0 : (1#32 : Word).getLsbD ((i + (32 - k)) % 32) = false := by
      cases hm : (i + (32 - k)) % 32 with
      | zero => omega
      | succ m => rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
    simp [heq, h0]

private theorem nat_or_eq_add_of_and_zero (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h0 : (a &&& b) = 0) : (a ||| b) = a + b := by
  induction n generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv_and : (a / 2 &&& b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hb' := congrArg (fun z => z.testBit (i + 1)) h0
      simpa [Nat.testBit_and, Nat.testBit_div_two] using hb'
    have hih := ih (a / 2) (b / 2) (by omega) (by omega) hdiv_and
    have hbit0 : (a % 2 &&& b % 2) = 0 := by
      have hb' := congrArg (fun z => z.testBit 0) h0
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit] at hb'
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;> simp_all
    have hdiv_or : (a ||| b) / 2 = a / 2 ||| b / 2 :=
      Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_div_two, Nat.testBit_or]
    have hmod_or : (a ||| b) % 2 = a % 2 ||| b % 2 := by
      have hb0 : ∀ w : Nat, w % 2 = if w.testBit 0 then 1 else 0 := fun w => by
        rw [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [h]
      rw [hb0, hb0 a, hb0 b, Nat.testBit_or]
      cases a.testBit 0 <;> cases b.testBit 0 <;> rfl
    have hlow : (a % 2 ||| b % 2) = a % 2 + b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;> simp_all
    have h1 := (Nat.div_add_mod (a ||| b) 2).symm
    have h2 := (Nat.div_add_mod a 2).symm
    have h3 := (Nat.div_add_mod b 2).symm
    omega

private theorem append16_toNat (u v : BitVec 16) :
    (u ++ v).toNat = u.toNat * 65536 + v.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hu : u.toNat < 2 ^ 16 := u.isLt
  have hv : v.toNat < 2 ^ 16 := v.isLt
  have hand0 : ((u.toNat * 2 ^ 16) &&& v.toNat) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 16
    · have h0 : (u.toNat * 2 ^ 16).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬(16 ≤ i) by omega]
      rw [h0, Bool.false_and]
    · have h0 : v.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        calc v.toNat < 2 ^ 16 := hv
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega))
      rw [h0, Bool.and_false]
  have hor := nat_or_eq_add_of_and_zero 32 (u.toNat * 2 ^ 16) v.toNat (by omega) (by omega) hand0
  simpa only [show (2 : Nat) ^ 16 = 65536 by decide] using hor

private theorem word_eq_append_halves (x : Word) :
    x = x.extractLsb' 16 16 ++ x.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases hlt : i < 16
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 16 < 16 by omega,
      decide_true, Bool.true_and, show 16 + (i - 16) = i by omega]

private theorem word_toNat_decomp_16 (x : Word) :
    x.toNat = (x.extractLsb' 16 16).toNat * 65536 + (x.extractLsb' 0 16).toNat := by
  have h := congrArg BitVec.toNat (word_eq_append_halves x)
  rw [append16_toNat] at h
  exact h

/-- Expand any 32-bit word as the XOR of its active basis vectors `1#32 <<< i`. -/
private def basisExpand (x : Word) (n : Nat) : Word :=
  match n with
  | 0 => 0#32
  | k + 1 => basisExpand x k ^^^ (if x.getLsbD k then (1#32 : Word) <<< k else 0#32)

private theorem basisExpand_getLsbD (x : Word) (n : Nat) (hn : n ≤ 32) (i : Nat) (hi : i < 32) :
    (basisExpand x n).getLsbD i = if i < n then x.getLsbD i else false := by
  induction n with
  | zero => simp [basisExpand]
  | succ k ih =>
    simp only [basisExpand, BitVec.getLsbD_xor, ih (by omega)]
    by_cases hlt : i < k
    · have hne : i ≠ k := by omega
      have hlt' : i < k + 1 := by omega
      cases hx : x.getLsbD k
      · simp [hlt, hlt']
      · simp [hlt, hlt', getLsbD_one_shl k i (by omega) hi, hne]
    · by_cases heq : i = k
      · subst heq
        have hlt' : i < i + 1 := by omega
        cases hx : x.getLsbD i
        · simp [hlt, hlt']
        · simp [hlt, hlt', getLsbD_one_shl i i (by omega) hi]
      · have hgt : ¬(i < k + 1) := by omega
        cases hx : x.getLsbD k
        · simp [hlt, hgt]
        · simp [hlt, hgt, getLsbD_one_shl k i (by omega) hi, heq]

private theorem basisExpand_32 (x : Word) : basisExpand x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [basisExpand_getLsbD x 32 (Nat.le_refl 32) i hi]
  simp [hi]

/-- **Basis Linearity Principle**: any `𝔽₂`-linear operator `L : Word → Word` vanishing on all
`32` standard basis vectors `1#32 <<< k` vanishes identically on all `2^32` words. -/
private theorem gf2_linear_eq_zero_of_basis (L : Word → Word)
    (h0 : L 0#32 = 0#32)
    (hxor : ∀ x y, L (x ^^^ y) = L x ^^^ L y)
    (hbasis : ∀ k, k < 32 → L ((1#32 : Word) <<< k) = 0#32) :
    ∀ x : Word, L x = 0#32 := by
  have hrec : ∀ n, n ≤ 32 → ∀ x : Word, L (basisExpand x n) = 0#32 := by
    intro n hn x
    induction n with
    | zero => exact h0
    | succ k ih =>
      simp only [basisExpand, hxor, ih (by omega)]
      cases x.getLsbD k
      · simp [h0]
      · simp [hbasis k (by omega)]
  intro x
  rw [← basisExpand_32 x]
  exact hrec 32 (Nat.le_refl 32) x

/-- **Circulant Basis Principle**: any `𝔽₂`-linear operator `L : Word → Word` commuting with
`rotateRight` vanishes identically on all `2^32` words as soon as `L 1#32 = 0#32`! -/
private theorem circulant_eq_zero_of_one (L : Word → Word)
    (h0 : L 0#32 = 0#32)
    (hxor : ∀ x y, L (x ^^^ y) = L x ^^^ L y)
    (hrot : ∀ x r, L (x.rotateRight r) = (L x).rotateRight r)
    (hone : L 1#32 = 0#32) :
    ∀ x : Word, L x = 0#32 := by
  apply gf2_linear_eq_zero_of_basis L h0 hxor
  intro k hk
  rw [one_shl_eq_rotr k hk, hrot, hone, rotateRight_zero_word]

/-! ## Section 1: Nilpotent Local Artinian Ring `𝔽₂[x]/(x^32 - 1) ≅ 𝔽₂[t]/(t^32)`,
    Ideal Filtration `(t^k)`, `fold16`/`fold8`/`fold4`/`fold2`, & Periodic Subspaces `P_{16}, P_8, P_4` -/

section NilpotentRingAndPeriodicSubspaces

/-- The nilpotent generator `t = I ⊕ ROTR_1` of the local Artinian ring
`𝔽₂[x]/(x^32 - 1) ≅ 𝔽₂[t]/(t^32)`. -/
def opT (x : Word) : Word :=
  x ^^^ x.rotateRight 1

/-- The `k`-th iterate `t^k` of the nilpotent operator `opT`. -/
def opTPow : Nat → Word → Word
  | 0, x => x
  | k + 1, x => opT (opTPow k x)

/-- Exact XOR-parity (Hamming weight mod 2) of all 32 bits of a word. -/
def wordParity (x : Word) : Bool :=
  (List.range 32).foldl (fun acc i => acc ^^ x.getLsbD i) false

/-- Broadcast the 32-bit parity across all 32 bit positions (`0xffffffff` if odd, `0` if even). -/
def parityAllOnes (x : Word) : Word :=
  if wordParity x then 0xffffffff#32 else 0#32

theorem opT_zero : opT 0#32 = 0#32 := by decide

theorem opT_xor (x y : Word) : opT (x ^^^ y) = opT x ^^^ opT y := by
  unfold opT
  rw [rotateRight_xor_word]
  ac_rfl

theorem opT_rotr_comm (x : Word) (r : Nat) : opT (x.rotateRight r) = (opT x).rotateRight r := by
  unfold opT
  rw [rotateRight_xor_word, rotateRight_comm_word]

theorem opTPow_zero (k : Nat) : opTPow k 0#32 = 0#32 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [opTPow, ih, opT_zero]

theorem opTPow_xor (k : Nat) (x y : Word) : opTPow k (x ^^^ y) = opTPow k x ^^^ opTPow k y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [opTPow, ih, opT_xor]

theorem opTPow_rotr_comm (k : Nat) (x : Word) (r : Nat) :
    opTPow k (x.rotateRight r) = (opTPow k x).rotateRight r := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [opTPow, ih, opT_rotr_comm]

theorem opTPow_add (a b : Nat) (x : Word) : opTPow (a + b) x = opTPow a (opTPow b x) := by
  induction a with
  | zero => simp [opTPow]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [opTPow, ih]

private theorem bigSigma0_zero : bigSigma0 0#32 = 0#32 := by decide
private theorem bigSigma1_zero : bigSigma1 0#32 = 0#32 := by decide

private theorem bigSigma0_xor (x y : Word) :
    bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  unfold bigSigma0
  rw [rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word]
  ac_rfl

private theorem bigSigma1_xor (x y : Word) :
    bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  unfold bigSigma1
  rw [rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word]
  ac_rfl

private theorem bigSigma0_rotr_comm (x : Word) (r : Nat) :
    bigSigma0 (x.rotateRight r) = (bigSigma0 x).rotateRight r := by
  unfold bigSigma0
  rw [rotateRight_xor_word, rotateRight_xor_word,
      rotateRight_comm_word x r 2, rotateRight_comm_word x r 13, rotateRight_comm_word x r 22]

private theorem bigSigma1_rotr_comm (x : Word) (r : Nat) :
    bigSigma1 (x.rotateRight r) = (bigSigma1 x).rotateRight r := by
  unfold bigSigma1
  rw [rotateRight_xor_word, rotateRight_xor_word,
      rotateRight_comm_word x r 6, rotateRight_comm_word x r 11, rotateRight_comm_word x r 25]

private theorem wordParity_zero : wordParity 0#32 = false := by decide

private theorem foldl_xor_acc (l : List Nat) (f : Nat → Bool) (init : Bool) :
    l.foldl (fun acc i => acc ^^ f i) init = (init ^^ l.foldl (fun acc i => acc ^^ f i) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f a), ih (f a)]
    cases init <;> cases f a <;> cases t.foldl (fun acc i => acc ^^ f i) false <;> rfl

private theorem wordParity_xor (x y : Word) :
    wordParity (x ^^^ y) = (wordParity x ^^ wordParity y) := by
  have hgen : ∀ l : List Nat,
      l.foldl (fun acc i => acc ^^ (x ^^^ y).getLsbD i) false =
      (l.foldl (fun acc i => acc ^^ x.getLsbD i) false ^^
       l.foldl (fun acc i => acc ^^ y.getLsbD i) false) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_acc t (fun i => (x ^^^ y).getLsbD i),
          foldl_xor_acc t (fun i => x.getLsbD i),
          foldl_xor_acc t (fun i => y.getLsbD i), ih, BitVec.getLsbD_xor]
      cases x.getLsbD a <;> cases y.getLsbD a <;>
        cases t.foldl (fun acc i => acc ^^ x.getLsbD i) false <;>
        cases t.foldl (fun acc i => acc ^^ y.getLsbD i) false <;> rfl
  exact hgen (List.range 32)

private theorem parityAllOnes_zero : parityAllOnes 0#32 = 0#32 := by decide

private theorem parityAllOnes_xor (x y : Word) :
    parityAllOnes (x ^^^ y) = parityAllOnes x ^^^ parityAllOnes y := by
  unfold parityAllOnes
  rw [wordParity_xor]
  cases wordParity x <;> cases wordParity y <;> decide

/-- **Nilpotency Theorem (`t^{32} = 0` in `𝔽₂[t]/(t^{32})`)**:
For every 32-bit word `x`, `(I ⊕ ROTR_1)^{32}(x) = 0`. -/
theorem rotr_diff_pow32_eq_zero (x : Word) : opTPow 32 x = 0#32 := by
  exact circulant_eq_zero_of_one (opTPow 32) (opTPow_zero 32) (opTPow_xor 32)
    (opTPow_rotr_comm 32) (by decide) x

/-- **Exact Frobenius Power-of-2 Identities (`t^{2^m} = I ⊕ ROTR_{2^m}`)**:
`t^2 = I ⊕ ROTR_2`, `t^4 = I ⊕ ROTR_4`, `t^8 = I ⊕ ROTR_8`, `t^{16} = I ⊕ ROTR_{16}`. -/
theorem opTPow_two_pow_identities (x : Word) :
    opTPow 2 x = (x ^^^ x.rotateRight 2) ∧
    opTPow 4 x = (x ^^^ x.rotateRight 4) ∧
    opTPow 8 x = (x ^^^ x.rotateRight 8) ∧
    opTPow 16 x = (x ^^^ x.rotateRight 16) := by
  have mk : ∀ k : Nat, opTPow k 1#32 = (1#32 ^^^ (1#32 : Word).rotateRight k) →
      opTPow k x = (x ^^^ x.rotateRight k) := by
    intro k hk
    have h0 := circulant_eq_zero_of_one (fun z => opTPow k z ^^^ (z ^^^ z.rotateRight k))
      (by simp [opTPow_zero, rotateRight_zero_word])
      (fun u v => by rw [opTPow_xor, rotateRight_xor_word]; ac_rfl)
      (fun u r => by
        rw [opTPow_rotr_comm, rotateRight_xor_word, rotateRight_xor_word, rotateRight_comm_word u r k])
      (by rw [hk, BitVec.xor_self]) x
    exact (xor_eq_zero_iff _ _).mp h0
  exact ⟨mk 2 (by decide), mk 4 (by decide), mk 8 (by decide), mk 16 (by decide)⟩

/-- **Exact `t^{24}` Identity**: `t^{24}(x) = x ⊕ ROTR_8(x) ⊕ ROTR_{16}(x) ⊕ ROTR_{24}(x)`. -/
theorem opTPow24_eq (x : Word) :
    opTPow 24 x = (x ^^^ x.rotateRight 8 ^^^ x.rotateRight 16 ^^^ x.rotateRight 24) := by
  have h0 := circulant_eq_zero_of_one
    (fun z => opTPow 24 z ^^^ (z ^^^ z.rotateRight 8 ^^^ z.rotateRight 16 ^^^ z.rotateRight 24))
    (by simp [opTPow_zero, rotateRight_zero_word])
    (fun u v => by
      rw [opTPow_xor, rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word]; ac_rfl)
    (fun u r => by
      rw [opTPow_rotr_comm, rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word,
          rotateRight_xor_word, rotateRight_comm_word u r 8, rotateRight_comm_word u r 16,
          rotateRight_comm_word u r 24])
    (by decide) x
  exact (xor_eq_zero_iff _ _).mp h0

/-- **Exact Socle Identity (`t^{31} = parity_allOnes`)**:
The unique minimal non-zero ideal `(t^{31})` is the 1-dimensional parity-broadcast image. -/
theorem opTPow31_eq_parityAllOnes (x : Word) :
    opTPow 31 x = parityAllOnes x := by
  have h0 := gf2_linear_eq_zero_of_basis
    (fun z => opTPow 31 z ^^^ parityAllOnes z)
    (by rw [opTPow_zero, parityAllOnes_zero]; rfl)
    (fun u v => by rw [opTPow_xor, parityAllOnes_xor]; ac_rfl)
    (fun k hk => by
      have hfin : ∀ j : Fin 32, opTPow 31 ((1#32 : Word) <<< j.val) ^^^ parityAllOnes ((1#32 : Word) <<< j.val) = 0#32 := by
        decide
      exact hfin ⟨k, hk⟩) x
  exact (xor_eq_zero_iff _ _).mp h0

/-- Membership in the unique principal ideal `(t^k) = ker(t^{32 - k})` of `𝔽₂[t]/(t^{32})`. -/
abbrev inIdeal (k : Nat) (x : Word) : Prop :=
  opTPow (32 - k) x = 0#32

theorem inIdeal_mono {k1 k2 : Nat} (hk : k1 ≤ k2) (hk2 : k2 ≤ 32) {x : Word}
    (hx : inIdeal k2 x) : inIdeal k1 x := by
  unfold inIdeal at hx ⊢
  have hsplit : 32 - k1 = (k2 - k1) + (32 - k2) := by omega
  rw [hsplit, opTPow_add, hx, opTPow_zero]

/-- The unique maximal ideal `(t^1)` is literally the set of even-Hamming-weight words. -/
theorem inIdeal_one_iff_even_parity (x : Word) :
    inIdeal 1 x ↔ wordParity x = false := by
  unfold inIdeal
  rw [show 32 - 1 = 31 by rfl, opTPow31_eq_parityAllOnes]
  unfold parityAllOnes
  cases wordParity x <;> decide

/-- **Circulant Unit Invariance Theorem**:
`bigSigma0` and `bigSigma1` are units in `𝔽₂[t]/(t^{32})` (`v_t = 0`), preserving every ideal
`(t^k)` (`0 ≤ k ≤ 32`) and word parity (`wordParity`). -/
theorem bigSigma0_bigSigma1_preserve_ideals (k : Nat) (x : Word) :
    (inIdeal k x → inIdeal k (bigSigma0 x)) ∧
    (inIdeal k x → inIdeal k (bigSigma1 x)) ∧
    wordParity (bigSigma0 x) = wordParity x ∧
    wordParity (bigSigma1 x) = wordParity x := by
  have hcomm0 : ∀ m z, opTPow m (bigSigma0 z) = bigSigma0 (opTPow m z) := fun m z => by
    unfold bigSigma0
    rw [opTPow_xor, opTPow_xor, opTPow_rotr_comm, opTPow_rotr_comm, opTPow_rotr_comm]
  have hcomm1 : ∀ m z, opTPow m (bigSigma1 z) = bigSigma1 (opTPow m z) := fun m z => by
    unfold bigSigma1
    rw [opTPow_xor, opTPow_xor, opTPow_rotr_comm, opTPow_rotr_comm, opTPow_rotr_comm]
  have hpar0 : wordParity (bigSigma0 x) = wordParity x := by
    have h0 := gf2_linear_eq_zero_of_basis (fun z => parityAllOnes (bigSigma0 z) ^^^ parityAllOnes z)
      (by rw [bigSigma0_zero, parityAllOnes_zero]; rfl)
      (fun u v => by rw [bigSigma0_xor, parityAllOnes_xor, parityAllOnes_xor]; ac_rfl)
      (fun j hj => by
        have hf : ∀ i : Fin 32, parityAllOnes (bigSigma0 ((1#32 : Word) <<< i.val)) ^^^
            parityAllOnes ((1#32 : Word) <<< i.val) = 0#32 := by decide
        exact hf ⟨j, hj⟩) x
    unfold parityAllOnes at h0
    cases h1 : wordParity (bigSigma0 x) <;> cases h2 : wordParity x <;> simp_all
  have hpar1 : wordParity (bigSigma1 x) = wordParity x := by
    have h0 := gf2_linear_eq_zero_of_basis (fun z => parityAllOnes (bigSigma1 z) ^^^ parityAllOnes z)
      (by rw [bigSigma1_zero, parityAllOnes_zero]; rfl)
      (fun u v => by rw [bigSigma1_xor, parityAllOnes_xor, parityAllOnes_xor]; ac_rfl)
      (fun j hj => by
        have hf : ∀ i : Fin 32, parityAllOnes (bigSigma1 ((1#32 : Word) <<< i.val)) ^^^
            parityAllOnes ((1#32 : Word) <<< i.val) = 0#32 := by decide
        exact hf ⟨j, hj⟩) x
    unfold parityAllOnes at h0
    cases h1 : wordParity (bigSigma1 x) <;> cases h2 : wordParity x <;> simp_all
  refine ⟨fun hx => ?_, fun hx => ?_, hpar0, hpar1⟩
  · unfold inIdeal at hx ⊢; rw [hcomm0, hx, bigSigma0_zero]
  · unfold inIdeal at hx ⊢; rw [hcomm1, hx, bigSigma1_zero]

/-- **Exact `t`-Adic Valuations & Hidden Nilpotent Collapses of `Σ₀` and `Σ₁`**:
1. `v_t(Σ₀ ⊕ I) = 1` (`im(Σ₀ ⊕ I) = (t^1)`, `ker(Σ₀ ⊕ I) = ker(t^1) = {0, -1}`).
2. `v_t(Σ₁ ⊕ I) = 3` (**hidden 3-dimensional fixed-point subspace `ker(t^3)` of size `8`**, e.g. `0x33333333`!).
3. `v_t(Σ₀ ⊕ ROTR_1) = 5` (**SHARP MAX over all 32 rotations**: `Σ₀ x = ROTR_1 x` on ALL `32` words
   of `ker(t^5)`, and `Σ₀ x ⊕ ROTR_1 x ∈ (t^5)` for ALL `2^32` words `x`!).
4. `v_t(Σ₀ ⊕ Σ₁) = 1` (`im(Σ₀ ⊕ Σ₁) = (t^1)`). -/
theorem sigma_exact_t_adic_valuations (x : Word) :
    -- (1) v_t(Σ0 ⊕ I) = 1 (exact)
    (inIdeal 1 (bigSigma0 x ^^^ x) ∧ ¬ inIdeal 2 (bigSigma0 1#32 ^^^ 1#32)) ∧
    -- (2) v_t(Σ1 ⊕ I) = 3 (exact) + non-trivial fixed point 0x33333333
    (inIdeal 3 (bigSigma1 x ^^^ x) ∧ ¬ inIdeal 4 (bigSigma1 1#32 ^^^ 1#32) ∧
      bigSigma1 0x33333333#32 = 0x33333333#32) ∧
    -- (3) v_t(Σ0 ⊕ ROTR_1) = 5 (exact sharp max)
    (inIdeal 5 (bigSigma0 x ^^^ x.rotateRight 1) ∧
      ¬ inIdeal 6 (bigSigma0 1#32 ^^^ (1#32 : Word).rotateRight 1)) ∧
    -- (4) v_t(Σ0 ⊕ Σ1) = 1 (exact)
    (inIdeal 1 (bigSigma0 x ^^^ bigSigma1 x) ∧ ¬ inIdeal 2 (bigSigma0 1#32 ^^^ bigSigma1 1#32)) := by
  have h1 : inIdeal 1 (bigSigma0 x ^^^ x) :=
    circulant_eq_zero_of_one (fun z => opTPow 31 (bigSigma0 z ^^^ z))
      (by rw [bigSigma0_zero]; decide)
      (fun u v => by rw [bigSigma0_xor, show (bigSigma0 u ^^^ bigSigma0 v) ^^^ (u ^^^ v) =
        (bigSigma0 u ^^^ u) ^^^ (bigSigma0 v ^^^ v) by ac_rfl, opTPow_xor])
      (fun u r => by rw [bigSigma0_rotr_comm, ← rotateRight_xor_word, opTPow_rotr_comm])
      (by decide) x
  have h2 : inIdeal 3 (bigSigma1 x ^^^ x) :=
    circulant_eq_zero_of_one (fun z => opTPow 29 (bigSigma1 z ^^^ z))
      (by rw [bigSigma1_zero]; decide)
      (fun u v => by rw [bigSigma1_xor, show (bigSigma1 u ^^^ bigSigma1 v) ^^^ (u ^^^ v) =
        (bigSigma1 u ^^^ u) ^^^ (bigSigma1 v ^^^ v) by ac_rfl, opTPow_xor])
      (fun u r => by rw [bigSigma1_rotr_comm, ← rotateRight_xor_word, opTPow_rotr_comm])
      (by decide) x
  have h3 : inIdeal 5 (bigSigma0 x ^^^ x.rotateRight 1) :=
    circulant_eq_zero_of_one (fun z => opTPow 27 (bigSigma0 z ^^^ z.rotateRight 1))
      (by rw [bigSigma0_zero, rotateRight_zero_word]; decide)
      (fun u v => by
        rw [bigSigma0_xor, rotateRight_xor_word,
            show (bigSigma0 u ^^^ bigSigma0 v) ^^^ (u.rotateRight 1 ^^^ v.rotateRight 1) =
              (bigSigma0 u ^^^ u.rotateRight 1) ^^^ (bigSigma0 v ^^^ v.rotateRight 1) by ac_rfl,
            opTPow_xor])
      (fun u r => by
        rw [bigSigma0_rotr_comm, rotateRight_comm_word u r 1, ← rotateRight_xor_word, opTPow_rotr_comm])
      (by decide) x
  have h4 : inIdeal 1 (bigSigma0 x ^^^ bigSigma1 x) :=
    circulant_eq_zero_of_one (fun z => opTPow 31 (bigSigma0 z ^^^ bigSigma1 z))
      (by rw [bigSigma0_zero, bigSigma1_zero]; decide)
      (fun u v => by
        rw [bigSigma0_xor, bigSigma1_xor,
            show (bigSigma0 u ^^^ bigSigma0 v) ^^^ (bigSigma1 u ^^^ bigSigma1 v) =
              (bigSigma0 u ^^^ bigSigma1 u) ^^^ (bigSigma0 v ^^^ bigSigma1 v) by ac_rfl,
            opTPow_xor])
      (fun u r => by
        rw [bigSigma0_rotr_comm, bigSigma1_rotr_comm, ← rotateRight_xor_word, opTPow_rotr_comm])
      (by decide) x
  exact ⟨⟨h1, by decide⟩, ⟨h2, by decide, by decide⟩, ⟨h3, by decide⟩, ⟨h4, by decide⟩⟩

/-- **Exact Jordan Kernel Collapse (`Σ₁` fixes `ker(t^3)`, `Σ₀ = ROTR_1` on `ker(t^5)`)**:
Because `Σ₁ ⊕ I = t^3 · U₁` and `Σ₀ ⊕ ROTR_1 = t^5 · U₀` in `𝔽₂[t]/(t^32)`,
`Σ₁` acts as the identity on all `8` words of `ker(t^3)` and `Σ₀` acts as `ROTR_1` on all `32`
words of `ker(t^5)`. -/
theorem sigma_exact_kernel_collapse (x : Word) :
    (opTPow 3 x = 0#32 → bigSigma1 x = x) ∧
    (opTPow 5 x = 0#32 → bigSigma0 x = x.rotateRight 1) := by
  have h1 : opTPow 3 x = 0#32 → bigSigma1 x = x := by
    intro h3
    have h4 : opTPow 4 x = 0#32 := by rw [show (4 : Nat) = 1 + 3 by rfl, opTPow_add, h3, opTPow_zero]
    have hper4 : x.rotateRight 4 = x := by
      have heq := (opTPow_two_pow_identities x).2.1
      rw [h4] at heq
      exact ((xor_eq_zero_iff x (x.rotateRight 4)).mp heq.symm).symm
    have hrot_mod4 : ∀ r, x.rotateRight r = x.rotateRight (r % 4) := by
      intro r
      have hstep : ∀ q m, x.rotateRight (4 * q + m) = x.rotateRight m := by
        intro q
        induction q with
        | zero => intro m; simp
        | succ q ih =>
          intro m
          rw [show 4 * (q + 1) + m = 4 + (4 * q + m) by omega, ← rotateRight_rotateRight_word,
              hper4, ih]
      have hdiv := hstep (r / 4) (r % 4)
      rwa [Nat.div_add_mod] at hdiv
    have hT3 : opTPow 3 x = (x ^^^ x.rotateRight 1 ^^^ x.rotateRight 2 ^^^ x.rotateRight 3) := by
      have h0 := circulant_eq_zero_of_one
        (fun z => opTPow 3 z ^^^ (z ^^^ z.rotateRight 1 ^^^ z.rotateRight 2 ^^^ z.rotateRight 3))
        (by simp [opTPow_zero, rotateRight_zero_word])
        (fun u v => by
          rw [opTPow_xor, rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word]; ac_rfl)
        (fun u r => by
          rw [opTPow_rotr_comm, rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word,
              rotateRight_xor_word, rotateRight_comm_word u r 1, rotateRight_comm_word u r 2,
              rotateRight_comm_word u r 3])
        (by decide) x
      exact (xor_eq_zero_iff _ _).mp h0
    have hsum : bigSigma1 x ^^^ x = 0#32 := by
      unfold bigSigma1
      rw [hrot_mod4 6, hrot_mod4 11, hrot_mod4 25]
      change (x.rotateRight 2 ^^^ x.rotateRight 3 ^^^ x.rotateRight 1) ^^^ x = 0#32
      have hre : (x.rotateRight 2 ^^^ x.rotateRight 3 ^^^ x.rotateRight 1) ^^^ x =
          (x ^^^ x.rotateRight 1 ^^^ x.rotateRight 2 ^^^ x.rotateRight 3) := by ac_rfl
      rw [hre, ← hT3, h3]
    exact (xor_eq_zero_iff _ _).mp hsum
  have h2 : opTPow 5 x = 0#32 → bigSigma0 x = x.rotateRight 1 := by
    intro h5
    have h8 : opTPow 8 x = 0#32 := by rw [show (8 : Nat) = 3 + 5 by rfl, opTPow_add, h5, opTPow_zero]
    have hper8 : x.rotateRight 8 = x := by
      have heq := (opTPow_two_pow_identities x).2.2.1
      rw [h8] at heq
      exact ((xor_eq_zero_iff x (x.rotateRight 8)).mp heq.symm).symm
    have hrot_mod8 : ∀ r, x.rotateRight r = x.rotateRight (r % 8) := by
      intro r
      have hstep : ∀ q m, x.rotateRight (8 * q + m) = x.rotateRight m := by
        intro q
        induction q with
        | zero => intro m; simp
        | succ q ih =>
          intro m
          rw [show 8 * (q + 1) + m = 8 + (8 * q + m) by omega, ← rotateRight_rotateRight_word,
              hper8, ih]
      have hdiv := hstep (r / 8) (r % 8)
      rwa [Nat.div_add_mod] at hdiv
    have hT5 : opTPow 5 x = (x ^^^ x.rotateRight 1 ^^^ x.rotateRight 4 ^^^ x.rotateRight 5) := by
      have h0 := circulant_eq_zero_of_one
        (fun z => opTPow 5 z ^^^ (z ^^^ z.rotateRight 1 ^^^ z.rotateRight 4 ^^^ z.rotateRight 5))
        (by simp [opTPow_zero, rotateRight_zero_word])
        (fun u v => by
          rw [opTPow_xor, rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word]; ac_rfl)
        (fun u r => by
          rw [opTPow_rotr_comm, rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word,
              rotateRight_xor_word, rotateRight_comm_word u r 1, rotateRight_comm_word u r 4,
              rotateRight_comm_word u r 5])
        (by decide) x
      exact (xor_eq_zero_iff _ _).mp h0
    have hsum : bigSigma0 x ^^^ x.rotateRight 1 = 0#32 := by
      unfold bigSigma0
      rw [hrot_mod8 2, hrot_mod8 13, hrot_mod8 22]
      change (x.rotateRight 2 ^^^ x.rotateRight 5 ^^^ x.rotateRight 6) ^^^ x.rotateRight 1 = 0#32
      have hrotT5 : (opTPow 5 x).rotateRight 1 =
          (x.rotateRight 1 ^^^ x.rotateRight 2 ^^^ x.rotateRight 5 ^^^ x.rotateRight 6) := by
        rw [hT5, rotateRight_xor_word, rotateRight_xor_word, rotateRight_xor_word,
            rotateRight_rotateRight_word, rotateRight_rotateRight_word, rotateRight_rotateRight_word]
      have hre : (x.rotateRight 2 ^^^ x.rotateRight 5 ^^^ x.rotateRight 6) ^^^ x.rotateRight 1 =
          (opTPow 5 x).rotateRight 1 := by
        rw [hrotT5]; ac_rfl
      rw [hre, h5, rotateRight_zero_word]
    exact (xor_eq_zero_iff _ _).mp hsum
  exact ⟨h1, h2⟩

/-! ### 1.2: Exact Quotient Homomorphisms `fold16`, `fold8`, `fold4`, `fold2` & Periodic Subspaces `P_{16}, P_8, P_4, P_2` -/

/-- Exact 16-bit XOR folding `𝔽₂[x]/(x^32 - 1) → 𝔽₂[x]/(x^16 - 1)`. -/
def fold16 (x : Word) : BitVec 16 :=
  x.extractLsb' 0 16 ^^^ x.extractLsb' 16 16

/-- Exact 8-bit XOR folding `𝔽₂[x]/(x^32 - 1) → 𝔽₂[x]/(x^8 - 1)`. -/
def fold8 (x : Word) : BitVec 8 :=
  (fold16 x).extractLsb' 0 8 ^^^ (fold16 x).extractLsb' 8 8

/-- Exact 4-bit XOR folding `𝔽₂[x]/(x^32 - 1) → 𝔽₂[x]/(x^4 - 1)`. -/
def fold4 (x : Word) : BitVec 4 :=
  (fold8 x).extractLsb' 0 4 ^^^ (fold8 x).extractLsb' 4 4

/-- Exact 2-bit XOR folding `𝔽₂[x]/(x^32 - 1) → 𝔽₂[x]/(x^2 - 1)`. -/
def fold2 (x : Word) : BitVec 2 :=
  (fold4 x).extractLsb' 0 2 ^^^ (fold4 x).extractLsb' 2 2

/-- Induced 16-bit `Σ₀^{(16)}` and `Σ₁^{(16)}` operators on the quotient `𝔽₂[x]/(x^16 - 1)`. -/
def bigSigma0_16 (y : BitVec 16) : BitVec 16 :=
  y.rotateRight 2 ^^^ y.rotateRight 13 ^^^ y.rotateRight 6

def bigSigma1_16 (y : BitVec 16) : BitVec 16 :=
  y.rotateRight 6 ^^^ y.rotateRight 11 ^^^ y.rotateRight 9

/-- Induced 8-bit `Σ₀^{(8)}` and `Σ₁^{(8)}` operators on the quotient `𝔽₂[x]/(x^8 - 1)`. -/
def bigSigma0_8 (y : BitVec 8) : BitVec 8 :=
  y.rotateRight 2 ^^^ y.rotateRight 5 ^^^ y.rotateRight 6

def bigSigma1_8 (y : BitVec 8) : BitVec 8 :=
  y.rotateRight 6 ^^^ y.rotateRight 3 ^^^ y.rotateRight 1

/-- Induced 4-bit `Σ₁^{(4)}` operator (`Σ₀^{(4)} = ROTR_1^{(4)}`!). -/
def bigSigma1_4 (y : BitVec 4) : BitVec 4 :=
  y.rotateRight 2 ^^^ y.rotateRight 3 ^^^ y.rotateRight 1

private theorem bool_xor_four_swap (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem fold16_xor (x y : Word) : fold16 (x ^^^ y) = fold16 x ^^^ fold16 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fold16, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact bool_xor_four_swap ..

theorem fold16_rotr (x : Word) (r : Nat) : fold16 (x.rotateRight r) = (fold16 x).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod_n (by decide) _ r i hi]
  have hlt16 : (i + r) % 16 < 16 := Nat.mod_lt _ (by decide)
  simp only [fold16, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, hlt16, decide_true,
    Bool.true_and, Nat.zero_add]
  rw [rotateRight_getLsbD_mod _ r i (by omega), rotateRight_getLsbD_mod _ r (16 + i) (by omega)]
  by_cases h : (i + r) % 32 < 16
  · have h1 : (i + r) % 32 = (i + r) % 16 := by omega
    have h2 : (16 + i + r) % 32 = 16 + (i + r) % 16 := by omega
    rw [h1, h2]
  · have h1 : (i + r) % 32 = 16 + (i + r) % 16 := by omega
    have h2 : (16 + i + r) % 32 = (i + r) % 16 := by omega
    rw [h1, h2, Bool.xor_comm]

theorem fold8_xor (x y : Word) : fold8 (x ^^^ y) = fold8 x ^^^ fold8 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fold8, fold16_xor, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact bool_xor_four_swap ..

theorem fold8_rotr (x : Word) (r : Nat) : fold8 (x.rotateRight r) = (fold8 x).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod_n (by decide) _ r i hi]
  have hlt8 : (i + r) % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [fold8, fold16_rotr, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, hlt8,
    decide_true, Bool.true_and, Nat.zero_add]
  rw [rotateRight_getLsbD_mod_n (by decide) _ r i (by omega),
      rotateRight_getLsbD_mod_n (by decide) _ r (8 + i) (by omega)]
  by_cases h : (i + r) % 16 < 8
  · have h1 : (i + r) % 16 = (i + r) % 8 := by omega
    have h2 : (8 + i + r) % 16 = 8 + (i + r) % 8 := by omega
    rw [h1, h2]
  · have h1 : (i + r) % 16 = 8 + (i + r) % 8 := by omega
    have h2 : (8 + i + r) % 16 = (i + r) % 8 := by omega
    rw [h1, h2, Bool.xor_comm]

theorem fold4_xor (x y : Word) : fold4 (x ^^^ y) = fold4 x ^^^ fold4 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fold4, fold8_xor, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact bool_xor_four_swap ..

theorem fold4_rotr (x : Word) (r : Nat) : fold4 (x.rotateRight r) = (fold4 x).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod_n (by decide) _ r i hi]
  have hlt4 : (i + r) % 4 < 4 := Nat.mod_lt _ (by decide)
  simp only [fold4, fold8_rotr, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, hlt4,
    decide_true, Bool.true_and, Nat.zero_add]
  rw [rotateRight_getLsbD_mod_n (by decide) _ r i (by omega),
      rotateRight_getLsbD_mod_n (by decide) _ r (4 + i) (by omega)]
  by_cases h : (i + r) % 8 < 4
  · have h1 : (i + r) % 8 = (i + r) % 4 := by omega
    have h2 : (4 + i + r) % 8 = 4 + (i + r) % 4 := by omega
    rw [h1, h2]
  · have h1 : (i + r) % 8 = 4 + (i + r) % 4 := by omega
    have h2 : (4 + i + r) % 8 = (i + r) % 4 := by omega
    rw [h1, h2, Bool.xor_comm]

theorem fold2_xor (x y : Word) : fold2 (x ^^^ y) = fold2 x ^^^ fold2 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fold2, fold4_xor, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact bool_xor_four_swap ..

theorem fold2_rotr (x : Word) (r : Nat) : fold2 (x.rotateRight r) = (fold2 x).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod_n (by decide) _ r i hi]
  have hlt2 : (i + r) % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [fold2, fold4_rotr, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, hlt2,
    decide_true, Bool.true_and, Nat.zero_add]
  rw [rotateRight_getLsbD_mod_n (by decide) _ r i (by omega),
      rotateRight_getLsbD_mod_n (by decide) _ r (2 + i) (by omega)]
  by_cases h : (i + r) % 4 < 2
  · have h1 : (i + r) % 4 = (i + r) % 2 := by omega
    have h2 : (2 + i + r) % 4 = 2 + (i + r) % 2 := by omega
    rw [h1, h2]
  · have h1 : (i + r) % 4 = 2 + (i + r) % 2 := by omega
    have h2 : (2 + i + r) % 4 = (i + r) % 2 := by omega
    rw [h1, h2, Bool.xor_comm]

private theorem rotr_mod_eq {n : Nat} (hn : 0 < n) (y : BitVec n) (r1 r2 : Nat)
    (h : r1 % n = r2 % n) : y.rotateRight r1 = y.rotateRight r2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rotateRight_getLsbD_mod_n hn _ r1 i hi, rotateRight_getLsbD_mod_n hn _ r2 i hi]
  congr 1
  rw [Nat.add_mod, h, ← Nat.add_mod]

/-- **Complete Tower of Exact Quotient Homomorphisms (`fold16`, `fold8`, `fold4`, `fold2`)**:
- `fold16(Σ₀ x) = Σ₀^{(16)}(fold16 x)` and `fold16(Σ₁ x) = Σ₁^{(16)}(fold16 x)`,
- `fold8(Σ₀ x) = Σ₀^{(8)}(fold8 x)` and `fold8(Σ₁ x) = Σ₁^{(8)}(fold8 x)`,
- **`fold4(Σ₀ x) = ROTR_1^{(4)}(fold4 x)`** (exact 4-bit collapse: `ROTR_2` and `ROTR_{22}` cancel!),
- **`fold2(Σ₁ x) = fold2 x`** and **`fold2(Σ₀ x) = ROTR_1^{(2)}(fold2 x)`**! -/
theorem fold_tower_bigSigma_homomorphisms (x : Word) :
    fold16 (bigSigma0 x) = bigSigma0_16 (fold16 x) ∧
    fold16 (bigSigma1 x) = bigSigma1_16 (fold16 x) ∧
    fold8 (bigSigma0 x) = bigSigma0_8 (fold8 x) ∧
    fold8 (bigSigma1 x) = bigSigma1_8 (fold8 x) ∧
    fold4 (bigSigma0 x) = (fold4 x).rotateRight 1 ∧
    fold4 (bigSigma1 x) = bigSigma1_4 (fold4 x) ∧
    fold2 (bigSigma0 x) = (fold2 x).rotateRight 1 ∧
    fold2 (bigSigma1 x) = fold2 x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bigSigma0 bigSigma0_16
    rw [fold16_xor, fold16_xor, fold16_rotr, fold16_rotr, fold16_rotr,
        rotr_mod_eq (by decide) _ 22 6 (by decide)]
  · unfold bigSigma1 bigSigma1_16
    rw [fold16_xor, fold16_xor, fold16_rotr, fold16_rotr, fold16_rotr,
        rotr_mod_eq (by decide) _ 25 9 (by decide)]
  · unfold bigSigma0 bigSigma0_8
    rw [fold8_xor, fold8_xor, fold8_rotr, fold8_rotr, fold8_rotr,
        rotr_mod_eq (by decide) _ 13 5 (by decide),
        rotr_mod_eq (by decide) _ 22 6 (by decide)]
  · unfold bigSigma1 bigSigma1_8
    rw [fold8_xor, fold8_xor, fold8_rotr, fold8_rotr, fold8_rotr,
        rotr_mod_eq (by decide) _ 11 3 (by decide),
        rotr_mod_eq (by decide) _ 25 1 (by decide)]
  · unfold bigSigma0
    rw [fold4_xor, fold4_xor, fold4_rotr, fold4_rotr, fold4_rotr,
        rotr_mod_eq (by decide) _ 13 1 (by decide),
        rotr_mod_eq (by decide) _ 22 2 (by decide)]
    have hre : ((fold4 x).rotateRight 2 ^^^ (fold4 x).rotateRight 1) ^^^ (fold4 x).rotateRight 2 =
        (fold4 x).rotateRight 1 ^^^ ((fold4 x).rotateRight 2 ^^^ (fold4 x).rotateRight 2) := by ac_rfl
    rw [hre, BitVec.xor_self, BitVec.xor_zero]
  · unfold bigSigma1 bigSigma1_4
    rw [fold4_xor, fold4_xor, fold4_rotr, fold4_rotr, fold4_rotr,
        rotr_mod_eq (by decide) _ 6 2 (by decide),
        rotr_mod_eq (by decide) _ 11 3 (by decide),
        rotr_mod_eq (by decide) _ 25 1 (by decide)]
  · unfold bigSigma0
    rw [fold2_xor, fold2_xor, fold2_rotr, fold2_rotr, fold2_rotr,
        rotr_mod_eq (by decide) _ 2 0 (by decide),
        rotr_mod_eq (by decide) _ 13 1 (by decide),
        rotr_mod_eq (by decide) _ 22 0 (by decide)]
    have hre : ((fold2 x).rotateRight 0 ^^^ (fold2 x).rotateRight 1) ^^^ (fold2 x).rotateRight 0 =
        (fold2 x).rotateRight 1 ^^^ ((fold2 x).rotateRight 0 ^^^ (fold2 x).rotateRight 0) := by ac_rfl
    rw [hre, BitVec.xor_self, BitVec.xor_zero]
  · unfold bigSigma1
    rw [fold2_xor, fold2_xor, fold2_rotr, fold2_rotr, fold2_rotr,
        rotr_mod_eq (by decide) _ 6 0 (by decide),
        rotr_mod_eq (by decide) _ 11 1 (by decide),
        rotr_mod_eq (by decide) _ 25 1 (by decide),
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rotateRight_getLsbD_mod_n (by decide) _ 0 i hi, Nat.add_zero, Nat.mod_eq_of_lt hi]

/-! ### 1.3: Periodic Subspaces `P_{16}, P_8, P_4`, Exact Bitwise Closure, & 1-Bit Carry-Defect on `P_{16}` -/

/-- Periodic subspaces `P_{16} = ker(I ⊕ ROTR_{16})`, `P_8`, `P_4`. -/
abbrev inP16 (x : Word) : Prop := x.rotateRight 16 = x
abbrev inP8  (x : Word) : Prop := x.rotateRight 8 = x
abbrev inP4  (x : Word) : Prop := x.rotateRight 4 = x

/-- Diagonal embedding `y ↦ y || y` of `BitVec 16` into `P_{16} ⊂ Word`. -/
def diag16 (y : BitVec 16) : Word := y ++ y

/-- Additive half-word defect `Δ₁₆(x) = high16(x) - low16(x)` in `BitVec 16`. -/
def addDefect16 (x : Word) : BitVec 16 :=
  x.extractLsb' 16 16 - x.extractLsb' 0 16

theorem diag16_toNat (y : BitVec 16) : (diag16 y).toNat = 65537 * y.toNat := by
  unfold diag16
  rw [append16_toNat]
  omega

/-- **Four-Way Characterization of `P_{16}`**:
`inP16 x ↔ opTPow 16 x = 0#32 ↔ fold16 x = 0#16 ↔ ∃ y : BitVec 16, x = diag16 y`! -/
theorem inP16_characterizations (x : Word) :
    (inP16 x ↔ opTPow 16 x = 0#32) ∧
    (inP16 x ↔ fold16 x = 0#16) ∧
    (inP16 x ↔ ∃ y : BitVec 16, x = diag16 y) := by
  have h1 : inP16 x ↔ opTPow 16 x = 0#32 := by
    rw [(opTPow_two_pow_identities x).2.2.2, xor_eq_zero_iff]
    exact eq_comm
  have h2 : inP16 x ↔ fold16 x = 0#16 := by
    unfold inP16 fold16
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        Nat.zero_add, BitVec.getLsbD_zero]
      have hbit := congrArg (fun w : Word => w.getLsbD i) h
      rw [rotateRight_getLsbD_mod _ 16 i (by omega), show (i + 16) % 32 = 16 + i by omega] at hbit
      rw [hbit, Bool.xor_self]
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [rotateRight_getLsbD_mod _ 16 i hi]
      by_cases hlt : i < 16
      · have hbit := congrArg (fun w : BitVec 16 => w.getLsbD i) h
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and,
          Nat.zero_add, BitVec.getLsbD_zero] at hbit
        rw [show (i + 16) % 32 = 16 + i by omega]
        cases ha : x.getLsbD i <;> cases hb : x.getLsbD (16 + i) <;> simp_all
      · have hj : i - 16 < 16 := by omega
        have hbit := congrArg (fun w : BitVec 16 => w.getLsbD (i - 16)) h
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
          Nat.zero_add, BitVec.getLsbD_zero, show 16 + (i - 16) = i by omega] at hbit
        rw [show (i + 16) % 32 = i - 16 by omega]
        cases ha : x.getLsbD (i - 16) <;> cases hb : x.getLsbD i <;> simp_all
  have h3 : inP16 x ↔ ∃ y : BitVec 16, x = diag16 y := by
    constructor
    · intro h
      refine ⟨x.extractLsb' 0 16, ?_⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold diag16
      rw [BitVec.getLsbD_append]
      by_cases hlt : i < 16
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb',
          show i - 16 < 16 by omega, decide_true, Bool.true_and, Nat.zero_add]
        have hbit := congrArg (fun w : Word => w.getLsbD (i - 16)) h
        rw [rotateRight_getLsbD_mod _ 16 (i - 16) (by omega),
            show (i - 16 + 16) % 32 = i by omega] at hbit
        exact hbit
    · rintro ⟨y, rfl⟩
      unfold inP16 diag16
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [rotateRight_getLsbD_mod _ 16 i hi, BitVec.getLsbD_append, BitVec.getLsbD_append]
      by_cases hlt : i < 16
      · have h1 : (i + 16) % 32 = 16 + i := by omega
        have h2 : ¬(16 + i < 16) := by omega
        simp [hlt, h1, h2]
      · have h1 : (i + 16) % 32 = i - 16 := by omega
        have h2 : i - 16 < 16 := by omega
        simp [hlt, h1, h2]
  exact ⟨h1, h2, h3⟩

/-- **Exact Bitwise & Circulant Sub-Algebra Closure of `P_{16}`, `P_8`, `P_4`**:
Every periodic subspace `P_m` (`m ∈ {16, 8, 4}`) is strictly closed under `XOR`, `AND`, `NOT`,
`ROTR_r`, `bigSigma0`, `bigSigma1`, `choose`, and `majority`! -/
theorem periodic_subspace_closure (m : Nat) (x y z : Word)
    (hx : x.rotateRight m = x) (hy : y.rotateRight m = y) (hz : z.rotateRight m = z) :
    (x ^^^ y).rotateRight m = (x ^^^ y) ∧
    (x &&& y).rotateRight m = (x &&& y) ∧
    (~~~x).rotateRight m = (~~~x) ∧
    (∀ r, (x.rotateRight r).rotateRight m = x.rotateRight r) ∧
    (bigSigma0 x).rotateRight m = bigSigma0 x ∧
    (bigSigma1 x).rotateRight m = bigSigma1 x ∧
    (choose x y z).rotateRight m = choose x y z ∧
    (majority x y z).rotateRight m = majority x y z := by
  have hand : ∀ a b : Word, (a &&& b).rotateRight m = (a.rotateRight m) &&& (b.rotateRight m) := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rotateRight_getLsbD_mod _ m i hi, BitVec.getLsbD_and, BitVec.getLsbD_and,
        rotateRight_getLsbD_mod _ m i hi, rotateRight_getLsbD_mod _ m i hi]
  have hnot : ∀ a : Word, (~~~a).rotateRight m = ~~~(a.rotateRight m) := by
    intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmod : (i + m) % 32 < 32 := Nat.mod_lt _ (by decide)
    rw [rotateRight_getLsbD_mod _ m i hi, BitVec.getLsbD_not, BitVec.getLsbD_not,
        rotateRight_getLsbD_mod _ m i hi]
    simp [hi, hmod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rotateRight_xor_word, hx, hy]
  · rw [hand, hx, hy]
  · rw [hnot, hx]
  · intro r; rw [rotateRight_comm_word, hx]
  · rw [← bigSigma0_rotr_comm, hx]
  · rw [← bigSigma1_rotr_comm, hx]
  · unfold choose; rw [rotateRight_xor_word, hand, hand, hnot, hx, hy, hz]
  · unfold majority; rw [rotateRight_xor_word, rotateRight_xor_word, hand, hand, hand, hx, hy, hz]

/-- **Exact 1-Bit Carry-Defect Theorem for Modular Addition on `P_{16}`**:
For ALL `y1 y2 : BitVec 16`:
1. `diag16 y1 + diag16 y2 = (y1 + y2 + carry16) ++ (y1 + y2)` where `carry16 = 1` iff `y1.toNat + y2.toNat ≥ 65536`.
2. `inP16 (diag16 y1 + diag16 y2) ↔ y1.toNat + y2.toNat < 65536` (exact `2^{31} + 2^{15}` of `2^{32}` pairs, `50.00076%`!). -/
theorem diag16_add_exact_carry_defect (y1 y2 : BitVec 16) :
    let c16 : BitVec 16 := if y1.toNat + y2.toNat ≥ 65536 then 1#16 else 0#16
    diag16 y1 + diag16 y2 = (y1 + y2 + c16) ++ (y1 + y2) ∧
    (inP16 (diag16 y1 + diag16 y2) ↔ y1.toNat + y2.toNat < 65536) := by
  intro c16
  have hlo : (y1 + y2).toNat = (y1.toNat + y2.toNat) % 65536 := BitVec.toNat_add y1 y2
  have hy1 : y1.toNat < 65536 := y1.isLt
  have hy2 : y2.toNat < 65536 := y2.isLt
  have heq : diag16 y1 + diag16 y2 = (y1 + y2 + c16) ++ (y1 + y2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, diag16_toNat, diag16_toNat, append16_toNat]
    by_cases hc : y1.toNat + y2.toNat ≥ 65536
    · have hc1 : c16 = 1#16 := by simp [c16, hc]
      rw [hc1, BitVec.toNat_add, hlo]
      have h16 : (1#16 : BitVec 16).toNat = 1 := rfl
      rw [h16]
      have hsum_lo : (y1.toNat + y2.toNat) % 65536 = y1.toNat + y2.toNat - 65536 := by omega
      rw [hsum_lo]
      have hpow16 : (2 : Nat) ^ 16 = 65536 := by decide
      have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
      rw [hpow16, hpow32]
      have hhi_lt : y1.toNat + y2.toNat - 65536 + 1 < 65536 := by omega
      rw [Nat.mod_eq_of_lt hhi_lt]
      have hbig : 65537 * y1.toNat + 65537 * y2.toNat =
          4294967296 + ((y1.toNat + y2.toNat - 65536 + 1) * 65536 + (y1.toNat + y2.toNat - 65536)) := by
        omega
      rw [hbig, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hc0 : c16 = 0#16 := by simp [c16, hc]
      rw [hc0, BitVec.add_zero, hlo]
      have hsum_lo : (y1.toNat + y2.toNat) % 65536 = y1.toNat + y2.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hsum_lo]
      have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
      rw [hpow32, Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨heq, ?_⟩
  rw [(inP16_characterizations _).2.1, heq]
  have hfold : fold16 ((y1 + y2 + c16) ++ (y1 + y2)) = (y1 + y2) ^^^ (y1 + y2 + c16) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [fold16, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and, Nat.zero_add, BitVec.getLsbD_append, show ¬(16 + i < 16) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hfold, xor_eq_zero_iff]
  by_cases hc : y1.toNat + y2.toNat < 65536
  · have hc0 : c16 = 0#16 := by simp [c16, show ¬(y1.toNat + y2.toNat ≥ 65536) by omega]
    simp [hc, hc0]
  · have hc1 : c16 = 1#16 := by simp [c16, show y1.toNat + y2.toNat ≥ 65536 by omega]
    simp only [hc, hc1, iff_false]
    intro h2
    have hnat := congrArg BitVec.toNat h2.symm
    rw [BitVec.toNat_add] at hnat
    have h16 : (1#16 : BitVec 16).toNat = 1 := rfl
    have hpow16 : (2 : Nat) ^ 16 = 65536 := by decide
    have hlt : (y1 + y2).toNat < 65536 := (y1 + y2).isLt
    rw [h16, hpow16] at hnat
    omega

/-- **Exact Additive Defect Law `Δ₁₆(a + b) = Δ₁₆(a) + Δ₁₆(b) + carry16(low16 a, low16 b)`**:
Tracks how modular addition propagates half-word defects across arbitrary words `a, b : Word`. -/
theorem addDefect16_add (a b : Word) :
    let c16 : BitVec 16 :=
      if (a.extractLsb' 0 16).toNat + (b.extractLsb' 0 16).toNat ≥ 65536 then 1#16 else 0#16
    addDefect16 (a + b) = addDefect16 a + addDefect16 b + c16 := by
  intro c16
  have ha := word_toNat_decomp_16 a
  have hb := word_toNat_decomp_16 b
  have hab := word_toNat_decomp_16 (a + b)
  have hsum : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add a b
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hpow16 : (2 : Nat) ^ 16 = 65536 := by decide
  rw [hpow32] at hsum
  have hal : (a.extractLsb' 0 16).toNat < 65536 := (a.extractLsb' 0 16).isLt
  have hah : (a.extractLsb' 16 16).toNat < 65536 := (a.extractLsb' 16 16).isLt
  have hbl : (b.extractLsb' 0 16).toNat < 65536 := (b.extractLsb' 0 16).isLt
  have hbh : (b.extractLsb' 16 16).toNat < 65536 := (b.extractLsb' 16 16).isLt
  have hsl : ((a + b).extractLsb' 0 16).toNat < 65536 := ((a + b).extractLsb' 0 16).isLt
  have hsh : ((a + b).extractLsb' 16 16).toNat < 65536 := ((a + b).extractLsb' 16 16).isLt
  have hlo_eq : (a + b).extractLsb' 0 16 = a.extractLsb' 0 16 + b.extractLsb' 0 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hpow16]
    omega
  have hhi_eq : (a + b).extractLsb' 16 16 = a.extractLsb' 16 16 + b.extractLsb' 16 16 + c16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hpow16]
    by_cases hc : (a.extractLsb' 0 16).toNat + (b.extractLsb' 0 16).toNat ≥ 65536
    · have hc1 : c16 = 1#16 := by simp only [c16, hc, ↓reduceIte]
      rw [hc1]; change ((a + b).extractLsb' 16 16).toNat =
        (((a.extractLsb' 16 16).toNat + (b.extractLsb' 16 16).toNat) % 65536 + 1) % 65536
      omega
    · have hc0 : c16 = 0#16 := by simp only [c16, hc, ↓reduceIte]
      rw [hc0]; change ((a + b).extractLsb' 16 16).toNat =
        (((a.extractLsb' 16 16).toNat + (b.extractLsb' 16 16).toNat) % 65536 + 0) % 65536
      omega
  unfold addDefect16
  rw [hlo_eq, hhi_eq]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-! ### 1.4: Universal `P_{16}` & `(t^k)`-Ideal Obstruction on Fixed-IV SHA-256 vs Structured `P_{16}` Sub-Algebra -/

/-- **Exact `SHR` Obstruction Breaking `P_{16}` inside `smallSigma0` and `smallSigma1`**:
For EVERY `y : BitVec 16`:
- `fold16 (smallSigma0 (diag16 y)) = y <<< 13` → `smallSigma0 (diag16 y) ∈ P_{16} ↔ (y &&& 7#16) = 0#16` (`1/8` of `P_{16}`!).
- `fold16 (smallSigma1 (diag16 y)) = y <<< 6` → `smallSigma1 (diag16 y) ∈ P_{16} ↔ (y &&& 0x3ff#16) = 0#16` (`1/1024` of `P_{16}`!). -/
theorem smallSigma_diag16_exact_fold16_obstruction (y : BitVec 16) :
    fold16 (smallSigma0 (diag16 y)) = (y <<< 13) ∧
    (inP16 (smallSigma0 (diag16 y)) ↔ (y &&& 7#16) = 0#16) ∧
    fold16 (smallSigma1 (diag16 y)) = (y <<< 6) ∧
    (inP16 (smallSigma1 (diag16 y)) ↔ (y &&& 0x3ff#16) = 0#16) := by
  have hdiag_f : fold16 (diag16 y) = 0#16 :=
    (inP16_characterizations (diag16 y)).2.1.mp ((inP16_characterizations (diag16 y)).2.2.mpr ⟨y, rfl⟩)
  have hrotr_f : ∀ r, fold16 ((diag16 y).rotateRight r) = 0#16 := by
    intro r; rw [fold16_rotr, hdiag_f]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rotateRight_getLsbD_mod_n (by decide) _ r i hi, BitVec.getLsbD_zero, BitVec.getLsbD_zero]
  have hshr_f : ∀ s, s < 16 → fold16 ((diag16 y) >>> s) = (y <<< (16 - s)) := by
    intro s hs
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [fold16, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and, Nat.zero_add, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    unfold diag16
    by_cases hhi : i < 16 - s
    · have h1 : s + i < 16 := by omega
      have h2 : ¬(s + (16 + i) < 16) := by omega
      have h3 : s + (16 + i) - 16 = s + i := by omega
      simp only [BitVec.getLsbD_append, h1, h2, h3, hhi, ↓reduceIte, Bool.xor_self,
        decide_true, Bool.not_true, Bool.false_and]
    · have h1 : ¬(s + i < 16) := by omega
      have h2 : 32 ≤ s + (16 + i) := by omega
      have h3 : s + i - 16 = i - (16 - s) := by omega
      rw [BitVec.getLsbD_of_ge (y ++ y) (s + (16 + i)) h2, Bool.xor_false, BitVec.getLsbD_append]
      simp only [h1, h3, hhi, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
  have hf0 : fold16 (smallSigma0 (diag16 y)) = (y <<< 13) := by
    unfold smallSigma0
    rw [fold16_xor, fold16_xor, hrotr_f 7, hrotr_f 18, hshr_f 3 (by decide)]
    simp only [BitVec.zero_xor]
  have hf1 : fold16 (smallSigma1 (diag16 y)) = (y <<< 6) := by
    unfold smallSigma1
    rw [fold16_xor, fold16_xor, hrotr_f 17, hrotr_f 19, hshr_f 10 (by decide)]
    simp only [BitVec.zero_xor]
  refine ⟨hf0, ?_, hf1, ?_⟩
  · rw [(inP16_characterizations _).2.1, hf0]
    constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hlt : i < 3
      · have hbit := congrArg (fun w : BitVec 16 => w.getLsbD (i + 13)) h
        simp only [BitVec.getLsbD_shiftLeft, show i + 13 < 16 by omega, decide_true,
          show ¬(i + 13 < 13) by omega, decide_false, Bool.not_false, Bool.true_and,
          Nat.add_sub_cancel, BitVec.getLsbD_zero] at hbit
        rw [hbit, Bool.false_and]
      · have h7 : (7#16 : BitVec 16).getLsbD i = false := by
          have hf : ∀ j : Fin 16, j.val ≥ 3 → (7#16 : BitVec 16).getLsbD j.val = false := by decide
          exact hf ⟨i, hi⟩ (show i ≥ 3 by omega)
        rw [h7, Bool.and_false]
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      by_cases hlt : i < 13
      · simp [hlt]
      · have hbit := congrArg (fun w : BitVec 16 => w.getLsbD (i - 13)) h
        have h7 : (7#16 : BitVec 16).getLsbD (i - 13) = true := by
          have hf : ∀ j : Fin 16, j.val < 3 → (7#16 : BitVec 16).getLsbD j.val = true := by decide
          exact hf ⟨i - 13, by omega⟩ (show i - 13 < 3 by omega)
        simp only [BitVec.getLsbD_and, h7, Bool.and_true, BitVec.getLsbD_zero] at hbit
        simp [hlt, hbit]
  · rw [(inP16_characterizations _).2.1, hf1]
    constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hlt : i < 10
      · have hbit := congrArg (fun w : BitVec 16 => w.getLsbD (i + 6)) h
        simp only [BitVec.getLsbD_shiftLeft, show i + 6 < 16 by omega, decide_true,
          show ¬(i + 6 < 6) by omega, decide_false, Bool.not_false, Bool.true_and,
          Nat.add_sub_cancel, BitVec.getLsbD_zero] at hbit
        rw [hbit, Bool.false_and]
      · have h10 : (0x3ff#16 : BitVec 16).getLsbD i = false := by
          have hf : ∀ j : Fin 16, j.val ≥ 10 → (0x3ff#16 : BitVec 16).getLsbD j.val = false := by decide
          exact hf ⟨i, hi⟩ (show i ≥ 10 by omega)
        rw [h10, Bool.and_false]
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      by_cases hlt : i < 6
      · simp [hlt]
      · have hbit := congrArg (fun w : BitVec 16 => w.getLsbD (i - 6)) h
        have h10 : (0x3ff#16 : BitVec 16).getLsbD (i - 6) = true := by
          have hf : ∀ j : Fin 16, j.val < 10 → (0x3ff#16 : BitVec 16).getLsbD j.val = true := by decide
          exact hf ⟨i - 6, by omega⟩ (show i - 6 < 10 by omega)
        simp only [BitVec.getLsbD_and, h10, Bool.and_true, BitVec.getLsbD_zero] at hbit
        simp [hlt, hbit]

/-- **Universal Fixed-IV SHA-256 `P_{16}` & Maximal-Ideal `(t^1)` Obstruction Theorem**:
1. ZERO of the `8` FIPS 180-4 initial state words `SwanBlockModel.initial` lie in `P_{16}`.
2. ZERO of the `21` Round-21 constants `SwanBlockModel.roundConstant 0..20` lie in `P_{16}`.
3. Even the unique loosest non-trivial ideal `(t^1)` (`even Hamming weight`) is universally
   broken by ALL FIVE non-circulant SHA-256 primitives (`+`, `Ch`, `Maj`, `smallSigma0`,
   `smallSigma1`) AND by `SwanBlockModel.initial.b` and `SwanBlockModel.roundConstant 0`! -/
theorem sha256_fixed_iv_breaks_P16_and_maximal_ideal :
    (¬ inP16 initial.a ∧ ¬ inP16 initial.b ∧ ¬ inP16 initial.c ∧ ¬ inP16 initial.d ∧
     ¬ inP16 initial.e ∧ ¬ inP16 initial.f ∧ ¬ inP16 initial.g ∧ ¬ inP16 initial.h) ∧
    (∀ i : Fin 21, ¬ inP16 (roundConstant i.val)) ∧
    -- Maximal ideal (t^1) broken by all 5 non-circulant ARX primitives + IV + K[0]:
    (inIdeal 1 3#32 ∧ inIdeal 1 5#32 ∧ inIdeal 1 6#32 ∧ inIdeal 1 9#32 ∧ inIdeal 1 0x401#32 ∧
     ¬ inIdeal 1 (3#32 + 5#32) ∧
     ¬ inIdeal 1 (choose 3#32 5#32 0#32) ∧
     ¬ inIdeal 1 (majority 3#32 5#32 6#32) ∧
     ¬ inIdeal 1 (smallSigma0 9#32) ∧
     ¬ inIdeal 1 (smallSigma1 0x401#32) ∧
     ¬ inIdeal 1 initial.b ∧
     ¬ inIdeal 1 (roundConstant 0)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩,
          by decide,
          ⟨by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- **Structured `P_{16}` Half-Word Compression Theorem (Positive Dual)**:
On structured `P_{16}` inputs (`s`, `k`, `w` all in `P_{16}`), if the intermediate 16-bit half-sums
of `step k w s` are carry-free, then `step k w s` stays strictly inside `P_{16}` (reducing the
entire 256-bit SHA-256 round to a 128-bit half-word round!). -/
theorem p16_structured_round_closure (k w : BitVec 16)
    (a b c d e f g h : BitVec 16)
    (h1 : h.toNat + (bigSigma1_16 e).toNat < 65536)
    (h2 : (h + bigSigma1_16 e).toNat + ((choose (diag16 e) (diag16 f) (diag16 g)).extractLsb' 0 16).toNat < 65536)
    (h3 : (h + bigSigma1_16 e + (choose (diag16 e) (diag16 f) (diag16 g)).extractLsb' 0 16).toNat + k.toNat < 65536)
    (h4 : (h + bigSigma1_16 e + (choose (diag16 e) (diag16 f) (diag16 g)).extractLsb' 0 16 + k).toNat + w.toNat < 65536)
    (h5 : (bigSigma0_16 a).toNat + ((majority (diag16 a) (diag16 b) (diag16 c)).extractLsb' 0 16).toNat < 65536)
    (h6 : (h + bigSigma1_16 e + (choose (diag16 e) (diag16 f) (diag16 g)).extractLsb' 0 16 + k + w).toNat +
          (bigSigma0_16 a + (majority (diag16 a) (diag16 b) (diag16 c)).extractLsb' 0 16).toNat < 65536)
    (h7 : d.toNat + (h + bigSigma1_16 e + (choose (diag16 e) (diag16 f) (diag16 g)).extractLsb' 0 16 + k + w).toNat < 65536) :
    let s : State := ⟨diag16 a, diag16 b, diag16 c, diag16 d, diag16 e, diag16 f, diag16 g, diag16 h⟩
    let s' := step (diag16 k) (diag16 w) s
    inP16 s'.a ∧ inP16 s'.b ∧ inP16 s'.c ∧ inP16 s'.d ∧
    inP16 s'.e ∧ inP16 s'.f ∧ inP16 s'.g ∧ inP16 s'.h := by
  have hdiagP : ∀ y : BitVec 16, inP16 (diag16 y) := fun y =>
    (inP16_characterizations (diag16 y)).2.2.mpr ⟨y, rfl⟩
  have hdiag_add : ∀ y1 y2 : BitVec 16, y1.toNat + y2.toNat < 65536 →
      diag16 y1 + diag16 y2 = diag16 (y1 + y2) := by
    intro y1 y2 hlt
    have hd := (diag16_add_exact_carry_defect y1 y2).1
    have hc0 : (if y1.toNat + y2.toNat ≥ 65536 then (1#16 : BitVec 16) else 0#16) = 0#16 := by
      simp [show ¬(y1.toNat + y2.toNat ≥ 65536) by omega]
    rw [hc0, BitVec.add_zero] at hd
    exact hd
  have hdiag_rotr : ∀ (y : BitVec 16) (r : Nat), (diag16 y).rotateRight r = diag16 (y.rotateRight r) := by
    intro y r
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rotateRight_getLsbD_mod _ r i hi]
    unfold diag16
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases hlt : i < 16
    · simp only [hlt, ↓reduceIte, rotateRight_getLsbD_mod_n (by decide) _ r i hlt]
      by_cases hlt2 : (i + r) % 32 < 16
      · simp only [hlt2, ↓reduceIte]; congr 1; omega
      · simp only [hlt2, ↓reduceIte]; congr 1; omega
    · have hj : i - 16 < 16 := by omega
      simp only [hlt, ↓reduceIte, rotateRight_getLsbD_mod_n (by decide) _ r (i - 16) hj]
      by_cases hlt2 : (i + r) % 32 < 16
      · simp only [hlt2, ↓reduceIte]; congr 1; omega
      · simp only [hlt2, ↓reduceIte]; congr 1; omega
  have hdiag_xor : ∀ y1 y2 : BitVec 16, diag16 y1 ^^^ diag16 y2 = diag16 (y1 ^^^ y2) := by
    intro y1 y2; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold diag16
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases hlt : i < 16 <;> simp [hlt, BitVec.getLsbD_xor]
  have hs0 : bigSigma0 (diag16 a) = diag16 (bigSigma0_16 a) := by
    unfold bigSigma0 bigSigma0_16
    rw [hdiag_rotr, hdiag_rotr, hdiag_rotr, hdiag_xor, hdiag_xor,
        rotr_mod_eq (by decide) a 22 6 (by decide)]
  have hs1 : bigSigma1 (diag16 e) = diag16 (bigSigma1_16 e) := by
    unfold bigSigma1 bigSigma1_16
    rw [hdiag_rotr, hdiag_rotr, hdiag_rotr, hdiag_xor, hdiag_xor,
        rotr_mod_eq (by decide) e 25 9 (by decide)]
  have hch_in : inP16 (choose (diag16 e) (diag16 f) (diag16 g)) :=
    (periodic_subspace_closure 16 (diag16 e) (diag16 f) (diag16 g)
      (hdiagP e) (hdiagP f) (hdiagP g)).2.2.2.2.2.2.1
  have hmaj_in : inP16 (majority (diag16 a) (diag16 b) (diag16 c)) :=
    (periodic_subspace_closure 16 (diag16 a) (diag16 b) (diag16 c)
      (hdiagP a) (hdiagP b) (hdiagP c)).2.2.2.2.2.2.2
  have hrec_diag : ∀ x : Word, inP16 x → x = diag16 (x.extractLsb' 0 16) := by
    intro x hx
    rcases (inP16_characterizations x).2.2.mp hx with ⟨y, rfl⟩
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold diag16
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  have hch_eq := hrec_diag _ hch_in
  have hmaj_eq := hrec_diag _ hmaj_in
  dsimp only [step]
  rw [hs0, hs1, hch_eq, hmaj_eq,
      hdiag_add _ _ h1, hdiag_add _ _ h2, hdiag_add _ _ h3, hdiag_add _ _ h4,
      hdiag_add _ _ h5, hdiag_add _ _ h6, hdiag_add _ _ h7]
  exact ⟨hdiagP _, hdiagP _, hdiagP _, hdiagP _, hdiagP _, hdiagP _, hdiagP _, hdiagP _⟩

end NilpotentRingAndPeriodicSubspaces

/-! ## Section 2: Nonlinear Invariant Cryptanalysis (`Todo–Leander–Sasaki` / `Beyne`)
    & Sparse Low-Bit (`Bit-0` Linear + `Bit-1` Bent) Audit on `E16..E20` -/

section NonlinearInvariantsAndLowBitAudit

/-- Bitwise `𝔽₂` inner product `⟨u, x⟩ = parity(u &&& x)` on 32-bit words. -/
def wordDot (u x : Word) : Bool :=
  wordParity (u &&& x)

/-- Bitwise `𝔽₂` inner product `⟨u, s⟩` on 256-bit SHA-256 states. -/
def stateDot (u s : State) : Bool :=
  wordDot u.a s.a ^^ wordDot u.b s.b ^^ wordDot u.c s.c ^^ wordDot u.d s.d ^^
  wordDot u.e s.e ^^ wordDot u.f s.f ^^ wordDot u.g s.g ^^ wordDot u.h s.h

private theorem wordDot_zero_right (u : Word) : wordDot u 0#32 = false := by
  unfold wordDot
  rw [BitVec.and_zero]
  exact wordParity_zero

private theorem wordDot_zero_left (x : Word) : wordDot 0#32 x = false := by
  unfold wordDot
  rw [BitVec.zero_and]
  exact wordParity_zero

private theorem wordDot_one_shl (u : Word) (k : Nat) (hk : k < 32) :
    wordDot u ((1#32 : Word) <<< k) = u.getLsbD k := by
  unfold wordDot
  have hand : (u &&& ((1#32 : Word) <<< k)) = if u.getLsbD k then (1#32 : Word) <<< k else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, getLsbD_one_shl k i hk hi]
    by_cases heq : i = k
    · subst heq; cases hu : u.getLsbD i <;> simp [getLsbD_one_shl i i hk hi]
    · cases hu : u.getLsbD k <;> simp [heq, getLsbD_one_shl k i hk hi]
  rw [hand]
  cases hu : u.getLsbD k
  · simp [wordParity_zero]
  · simp only [↓reduceIte]
    have hf : ∀ j : Fin 32, wordParity ((1#32 : Word) <<< j.val) = true := by decide
    exact hf ⟨k, hk⟩

private theorem word_eq_zero_of_wordDot_zero (u : Word)
    (h : ∀ x : Word, wordDot u x = false) : u = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_zero, ← wordDot_one_shl u i hi]
  exact h ((1#32 : Word) <<< i)

private theorem wordDot_bit0_only (v : Word)
    (hhi : ∀ j, 1 ≤ j → j < 32 → v.getLsbD j = false) (z : Word) :
    wordDot v z = (v.getLsbD 0 && z.getLsbD 0) := by
  have hv_eq : v = if v.getLsbD 0 then 1#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0; cases h : v.getLsbD 0 <;> simp
    · have h0 := hhi i (by omega) hi
      cases h : v.getLsbD 0
      · simp [h0]
      · simp only [↓reduceIte, h0]
        have hf : ∀ j : Fin 32, j.val ≥ 1 → (1#32 : Word).getLsbD j.val = false := by decide
        exact (hf ⟨i, hi⟩ (show i ≥ 1 by omega)).symm
  rw [hv_eq]
  cases v.getLsbD 0
  · simp [wordDot_zero_left]
  · simp only [↓reduceIte]
    have h1 : (1#32 : Word) &&& z = if z.getLsbD 0 then 1#32 else 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and]
      by_cases hi0 : i = 0
      · subst hi0; cases z.getLsbD 0 <;> decide
      · have hf : ∀ j : Fin 32, j.val ≥ 1 → (1#32 : Word).getLsbD j.val = false := by decide
        have h10 := hf ⟨i, hi⟩ (show i ≥ 1 by omega)
        cases z.getLsbD 0 <;> simp [h10]
    unfold wordDot; rw [h1]; cases z.getLsbD 0 <;> decide

private theorem wordDot_affine_kills_ge1 (v : Word)
    (haff : ∀ x y : Word,
      (wordDot v (x + y) ^^ wordDot v x ^^ wordDot v y ^^ wordDot v 0#32) = false) :
    ∀ j, 1 ≤ j → j < 32 → v.getLsbD j = false := by
  intro j hj1 hj32
  have h := haff ((1#32 : Word) <<< (j - 1)) ((1#32 : Word) <<< (j - 1))
  have hsum : ((1#32 : Word) <<< (j - 1)) + ((1#32 : Word) <<< (j - 1)) = (1#32 : Word) <<< j := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hlt1 : 2 ^ (j - 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlt2 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj32
    have hpow : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
      have h1 : 2 ^ (j - 1) * 2 = 2 ^ ((j - 1) + 1) := (Nat.pow_succ 2 (j - 1)).symm
      rw [Nat.mul_two, show (j - 1) + 1 = j by omega] at h1
      exact h1
    rw [Nat.one_mul, Nat.mod_eq_of_lt hlt1, Nat.one_mul, Nat.mod_eq_of_lt hlt2, hpow,
        Nat.mod_eq_of_lt hlt2]
  rw [hsum, wordDot_one_shl v j hj32, wordDot_zero_right] at h
  cases hv : v.getLsbD j <;> cases hwx : wordDot v ((1#32 : Word) <<< (j - 1)) <;>
    rw [hv, hwx] at h <;> first | rfl | exact absurd h (by decide)

/-- **Classification of Additive Boolean Characters on `(Word, +)`**:
Every homomorphism `χ : (ℤ/2^32ℤ, +) → (ℤ/2ℤ, ⊕)` is either identically `false` or the LSB `w.getLsbD 0`. -/
theorem word_add_hom_bool_classify (χ : Word → Bool)
    (hhom : ∀ u v : Word, χ (u + v) = (χ u ^^ χ v)) :
    (∀ w, χ w = false) ∨ (∀ w, χ w = w.getLsbD 0) := by
  have h0 : χ 0#32 = false := by
    have h := hhom 0#32 0#32
    rw [BitVec.add_zero] at h
    cases hx : χ 0#32 <;> rw [hx] at h <;> first | rfl | exact absurd h (by decide)
  have hmul : ∀ n : Nat, χ (BitVec.ofNat 32 n) = (decide (n % 2 = 1) && χ 1#32) := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih =>
      have hadd : BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [hadd, hhom, ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp [hk, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        cases χ 1#32 <;> simp [hk, hk1]
  have hbit : ∀ w : Word, χ w = (w.getLsbD 0 && χ 1#32) := by
    intro w
    have hof : BitVec.ofNat 32 w.toNat = w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]
    have h := hmul w.toNat
    rw [hof] at h
    rw [h, BitVec.getLsbD, Nat.testBit_zero]
  cases h1 : χ 1#32
  · left; intro w; rw [hbit w, h1, Bool.and_false]
  · right; intro w; rw [hbit w, h1, Bool.and_true]

/-- **Unconditional All-Degree (`1..256`) `Todo–Leander–Sasaki` Nonlinear Invariant No-Go Theorem**:
For EVERY round constant `k : Word`, EVERY Boolean function `g : State → Bool` (of **arbitrary
algebraic degree `1..256`**, ZERO degree assumption!), and EVERY shift function `c : Word → Bool`,
if `g` is a message-independent invariant of a single SHA-256 round:
`∀ s w, g (step k w s) = (g s ^^ c w)`,
then `g` is **CONSTANT** (`∀ s1 s2, g s1 = g s2`)! -/
theorem sha256_round_no_nonlinear_invariant_any_degree (k : Word)
    (g : State → Bool) (c : Word → Bool)
    (hinv : ∀ s w, g (step k w s) = (g s ^^ c w)) :
    ∀ s1 s2 : State, g s1 = g s2 := by
  have hshift_step : ∀ (s0 : State) (w : Word),
      step k w s0 =
        { step k 0#32 s0 with a := (step k 0#32 s0).a + w, e := (step k 0#32 s0).e + w } := by
    intro s0 w
    cases s0
    simp only [step, BitVec.add_zero]
    congr 1 <;> ac_rfl
  let χ : Word → Bool := fun w => c w ^^ c 0#32
  have hshift_g : ∀ (s : State) (w : Word),
      g { s with a := s.a + w, e := s.e + w } = (g s ^^ χ w) := by
    intro s w
    let s0 := unstep k 0#32 s
    have h0 : step k 0#32 s0 = s := ReferenceRoundState.step_unstep k 0#32 s
    have hw := hinv s0 w
    have h0g := hinv s0 0#32
    rw [hshift_step s0 w, h0] at hw
    rw [h0] at h0g
    rw [hw]
    dsimp only [χ]
    cases hs0 : g s0 <;> cases hs : g s <;> cases hc0 : c 0#32 <;> cases hcw : c w <;>
      rw [hs0, hs, hc0] at h0g <;> first | rfl | exact absurd h0g (by decide)
  have hχ_hom : ∀ u v : Word, χ (u + v) = (χ u ^^ χ v) := by
    intro u v
    let s0 : State := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    have h1 := hshift_g s0 (u + v)
    have h2 := hshift_g { s0 with a := s0.a + u, e := s0.e + u } v
    rw [hshift_g s0 u] at h2
    have hst : { { s0 with a := s0.a + u, e := s0.e + u } with
        a := s0.a + u + v, e := s0.e + u + v } =
        { s0 with a := s0.a + (u + v), e := s0.e + (u + v) } := by
      simp [BitVec.add_assoc]
    rw [hst] at h2
    have heq := h1.symm.trans h2
    cases hs : g s0 <;> cases h12 : χ (u + v) <;> cases hu : χ u <;> cases hv : χ v <;>
      rw [hs, h12, hu, hv] at heq <;> first | rfl | exact absurd heq (by decide)
  rcases word_add_hom_bool_classify χ hχ_hom with hfalse | hlsb
  · -- Case 1: `χ ≡ false` → `g` is invariant under `(a, e) ↦ (a + w, e + w)`, forcing independence of all 8 words!
    have hinv_ae : ∀ (s : State) (w : Word), g { s with a := s.a + w, e := s.e + w } = g s := by
      intro s w; rw [hshift_g s w, hfalse w, Bool.xor_false]
    have hstep0 : ∀ s1 s2 : State, g (step k 0#32 s1) = g (step k 0#32 s2) → g s1 = g s2 := by
      intro s1 s2 h
      rw [hinv s1 0#32, hinv s2 0#32] at h
      cases h1 : g s1 <;> cases h2 : g s2 <;> cases hc0 : c 0#32 <;>
        rw [h1, h2, hc0] at h <;> first | rfl | exact absurd h (by decide)
    have hdelta_eq : ∀ (x y z : Word), x + z = y + z + (x - y) := fun x y z => by
      simp only [BitVec.sub_eq_add_neg]
      calc x + z = x + z + (y + -y) := by rw [BitVec.add_right_neg, BitVec.add_zero]
        _ = y + z + (x + -y) := by ac_rfl
    have hind_h : ∀ (s : State) (h' : Word), g { s with h := h' } = g s := by
      intro s h'
      apply hstep0
      have hst : step k 0#32 { s with h := h' } =
          { step k 0#32 s with a := (step k 0#32 s).a + (h' - s.h),
                               e := (step k 0#32 s).e + (h' - s.h) } := by
        cases s with | mk a b c d e f gr h0 =>
        simp only [step]
        congr 1
        · calc h' + bigSigma1 e + choose e f gr + k + 0#32 + (bigSigma0 a + majority a b c)
              = h' + (bigSigma1 e + choose e f gr + k + 0#32 + (bigSigma0 a + majority a b c)) := by ac_rfl
            _ = h0 + (bigSigma1 e + choose e f gr + k + 0#32 + (bigSigma0 a + majority a b c)) + (h' - h0) :=
                  hdelta_eq h' h0 _
            _ = _ := by ac_rfl
        · calc d + (h' + bigSigma1 e + choose e f gr + k + 0#32)
              = h' + (d + bigSigma1 e + choose e f gr + k + 0#32) := by ac_rfl
            _ = h0 + (d + bigSigma1 e + choose e f gr + k + 0#32) + (h' - h0) := hdelta_eq h' h0 _
            _ = _ := by ac_rfl
      rw [hst, hinv_ae]
    have hind_g : ∀ (s : State) (g' : Word), g { s with g := g' } = g s := by
      intro s g'
      apply hstep0
      let δ := choose s.e s.f g' - choose s.e s.f s.g
      have hst : step k 0#32 { s with g := g' } =
          { { step k 0#32 s with a := (step k 0#32 s).a + δ, e := (step k 0#32 s).e + δ } with h := g' } := by
        cases s with | mk a b c d e f gr h0 =>
        simp only [step, δ]
        congr 1
        · calc h0 + bigSigma1 e + choose e f g' + k + 0#32 + (bigSigma0 a + majority a b c)
              = choose e f g' + (h0 + bigSigma1 e + k + 0#32 + (bigSigma0 a + majority a b c)) := by ac_rfl
            _ = choose e f gr + (h0 + bigSigma1 e + k + 0#32 + (bigSigma0 a + majority a b c)) +
                  (choose e f g' - choose e f gr) := hdelta_eq _ _ _
            _ = _ := by ac_rfl
        · calc d + (h0 + bigSigma1 e + choose e f g' + k + 0#32)
              = choose e f g' + (d + h0 + bigSigma1 e + k + 0#32) := by ac_rfl
            _ = choose e f gr + (d + h0 + bigSigma1 e + k + 0#32) +
                  (choose e f g' - choose e f gr) := hdelta_eq _ _ _
            _ = _ := by ac_rfl
      rw [hst, hind_h, hinv_ae]
    have hind_f : ∀ (s : State) (f' : Word), g { s with f := f' } = g s := by
      intro s f'
      apply hstep0
      let δ := choose s.e f' s.g - choose s.e s.f s.g
      have hst : step k 0#32 { s with f := f' } =
          { { step k 0#32 s with a := (step k 0#32 s).a + δ, e := (step k 0#32 s).e + δ } with g := f' } := by
        cases s with | mk a b c d e f gr h0 =>
        simp only [step, δ]
        congr 1
        · calc h0 + bigSigma1 e + choose e f' gr + k + 0#32 + (bigSigma0 a + majority a b c)
              = choose e f' gr + (h0 + bigSigma1 e + k + 0#32 + (bigSigma0 a + majority a b c)) := by ac_rfl
            _ = choose e f gr + (h0 + bigSigma1 e + k + 0#32 + (bigSigma0 a + majority a b c)) +
                  (choose e f' gr - choose e f gr) := hdelta_eq _ _ _
            _ = _ := by ac_rfl
        · calc d + (h0 + bigSigma1 e + choose e f' gr + k + 0#32)
              = choose e f' gr + (d + h0 + bigSigma1 e + k + 0#32) := by ac_rfl
            _ = choose e f gr + (d + h0 + bigSigma1 e + k + 0#32) +
                  (choose e f' gr - choose e f gr) := hdelta_eq _ _ _
            _ = _ := by ac_rfl
      rw [hst, hind_g, hinv_ae]
    have hind_e : ∀ (s : State) (e' : Word), g { s with e := e' } = g s := by
      intro s e'
      apply hstep0
      let δ := (bigSigma1 e' + choose e' s.f s.g) - (bigSigma1 s.e + choose s.e s.f s.g)
      have hst : step k 0#32 { s with e := e' } =
          { { step k 0#32 s with a := (step k 0#32 s).a + δ, e := (step k 0#32 s).e + δ } with f := e' } := by
        cases s with | mk a b c d e f gr h0 =>
        simp only [step, δ]
        congr 1
        · calc h0 + bigSigma1 e' + choose e' f gr + k + 0#32 + (bigSigma0 a + majority a b c)
              = (bigSigma1 e' + choose e' f gr) + (h0 + k + 0#32 + (bigSigma0 a + majority a b c)) := by ac_rfl
            _ = (bigSigma1 e + choose e f gr) + (h0 + k + 0#32 + (bigSigma0 a + majority a b c)) +
                  ((bigSigma1 e' + choose e' f gr) - (bigSigma1 e + choose e f gr)) := hdelta_eq _ _ _
            _ = _ := by ac_rfl
        · calc d + (h0 + bigSigma1 e' + choose e' f gr + k + 0#32)
              = (bigSigma1 e' + choose e' f gr) + (d + h0 + k + 0#32) := by ac_rfl
            _ = (bigSigma1 e + choose e f gr) + (d + h0 + k + 0#32) +
                  ((bigSigma1 e' + choose e' f gr) - (bigSigma1 e + choose e f gr)) := hdelta_eq _ _ _
            _ = _ := by ac_rfl
      rw [hst, hind_f, hinv_ae]
    have hind_a : ∀ (s : State) (a' : Word), g { s with a := a' } = g s := by
      intro s a'
      have h1 := hinv_ae s (a' - s.a)
      have ha : s.a + (a' - s.a) = a' := by
        simp only [BitVec.sub_eq_add_neg]
        calc s.a + (a' + -s.a) = a' + (s.a + -s.a) := by ac_rfl
          _ = a' := by rw [BitVec.add_right_neg, BitVec.add_zero]
      rw [ha] at h1
      have h2 := hind_e { s with a := a' } (s.e + (a' - s.a))
      exact h2.symm.trans h1
    have hind_d : ∀ (s : State) (d' : Word), g { s with d := d' } = g s := by
      intro s d'
      apply hstep0
      have hst : step k 0#32 { s with d := d' } =
          { step k 0#32 s with e := d' + (s.h + bigSigma1 s.e + choose s.e s.f s.g + k + 0#32) } := by
        cases s; rfl
      rw [hst, hind_e]
    have hind_c : ∀ (s : State) (c' : Word), g { s with c := c' } = g s := by
      intro s c'
      apply hstep0
      have hst : step k 0#32 { s with c := c' } =
          { { step k 0#32 s with d := c' } with a := (step k 0#32 { s with c := c' }).a } := by
        cases s; rfl
      rw [hst, hind_a, hind_d]
    have hind_b : ∀ (s : State) (b' : Word), g { s with b := b' } = g s := by
      intro s b'
      apply hstep0
      have hst : step k 0#32 { s with b := b' } =
          { { step k 0#32 s with c := b' } with a := (step k 0#32 { s with b := b' }).a } := by
        cases s; rfl
      rw [hst, hind_a, hind_c]
    intro s1 s2
    cases s1 with | mk a1 b1 c1 d1 e1 f1 g1 h1 =>
    cases s2 with | mk a2 b2 c2 d2 e2 f2 g2 h2 =>
    calc g ⟨a1, b1, c1, d1, e1, f1, g1, h1⟩
        = g ⟨a2, b1, c1, d1, e1, f1, g1, h1⟩ := (hind_a _ a2).symm
      _ = g ⟨a2, b2, c1, d1, e1, f1, g1, h1⟩ := (hind_b _ b2).symm
      _ = g ⟨a2, b2, c2, d1, e1, f1, g1, h1⟩ := (hind_c _ c2).symm
      _ = g ⟨a2, b2, c2, d2, e1, f1, g1, h1⟩ := (hind_d _ d2).symm
      _ = g ⟨a2, b2, c2, d2, e2, f1, g1, h1⟩ := (hind_e _ e2).symm
      _ = g ⟨a2, b2, c2, d2, e2, f2, g1, h1⟩ := (hind_f _ f2).symm
      _ = g ⟨a2, b2, c2, d2, e2, f2, g2, h1⟩ := (hind_g _ g2).symm
      _ = g ⟨a2, b2, c2, d2, e2, f2, g2, h2⟩ := (hind_h _ h2).symm
  · -- Case 2: `χ w = w.getLsbD 0` — immediate contradiction via `Ch(e, 0, g)` at `e = 0` vs `e = 1`!
    have hflip_ae : ∀ s : State, g { s with a := s.a + 1#32, e := s.e + 1#32 } = !g s := by
      intro s
      have h := hshift_g s 1#32
      rw [hlsb 1#32] at h
      have h1 : (1#32 : Word).getLsbD 0 = true := by decide
      rw [h1, Bool.xor_true] at h
      exact h
    have hflip_h : ∀ s : State, g { s with h := s.h + 1#32 } = !g s := by
      intro s
      have h1 := hinv { s with h := s.h + 1#32 } 0#32
      have h2 := hinv s 0#32
      have hst : step k 0#32 { s with h := s.h + 1#32 } =
          { step k 0#32 s with a := (step k 0#32 s).a + 1#32, e := (step k 0#32 s).e + 1#32 } := by
        cases s; simp only [step]; congr 1 <;> ac_rfl
      rw [hst, hflip_ae, h2] at h1
      cases ha : g { s with h := s.h + 1#32 } <;> cases hb : g s <;> cases hc0 : c 0#32 <;>
        rw [ha, hb, hc0] at h1 <;> first | rfl | exact absurd h1 (by decide)
    let s0 : State := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    let s0g : State := { s0 with g := 1#32 }
    have hstep_s0g : step k 0#32 s0g =
        { { step k 0#32 s0 with a := (step k 0#32 s0).a + 1#32,
                                e := (step k 0#32 s0).e + 1#32 } with h := (step k 0#32 s0).h + 1#32 } := by
      dsimp only [s0, s0g, step]
      have hch0 : choose 0#32 0#32 0#32 = 0#32 := by decide
      have hch1 : choose 0#32 0#32 1#32 = 1#32 := by decide
      rw [hch0, hch1]
      congr 1 <;> ac_rfl
    have heq_s0 : g s0g = g s0 := by
      have h1 := hinv s0g 0#32
      have h2 := hinv s0 0#32
      rw [hstep_s0g, hflip_h, hflip_ae, Bool.not_not, h2] at h1
      cases ha : g s0g <;> cases hb : g s0 <;> cases hc0 : c 0#32 <;>
        rw [ha, hb, hc0] at h1 <;> first | rfl | exact absurd h1 (by decide)
    let s1 : State := { s0 with a := s0.a + 1#32, e := s0.e + 1#32 }
    let s1g : State := { s0g with a := s0g.a + 1#32, e := s0g.e + 1#32 }
    have heq_s1 : g s1g = g s1 := by
      rw [hflip_ae s0g, hflip_ae s0, heq_s0]
    have hstep_s1g : step k 0#32 s1g = { step k 0#32 s1 with h := (step k 0#32 s1).h + 1#32 } := by
      dsimp only [s0, s0g, s1, s1g, step]
      have hch0 : choose (0#32 + 1#32) 0#32 0#32 = 0#32 := by decide
      have hch1 : choose (0#32 + 1#32) 0#32 1#32 = 0#32 := by decide
      rw [hch0, hch1]
      rfl
    have hneq_s1 : g s1g = !g s1 := by
      have h1 := hinv s1g 0#32
      have h2 := hinv s1 0#32
      rw [hstep_s1g, hflip_h, h2] at h1
      cases ha : g s1g <;> cases hb : g s1 <;> cases hc0 : c 0#32 <;>
        rw [ha, hb, hc0] at h1 <;> first | rfl | exact absurd h1 (by decide)
    have hbot : g s1 = !g s1 := heq_s1.symm.trans hneq_s1
    cases h : g s1 <;> rw [h] at hbot <;> exact absurd hbot (by decide)

private theorem xor4_eq {a1 a2 a3 a4 b1 b2 b3 b4 : Bool}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) :
    ((a1 ^^ a2) ^^ (a3 ^^ a4)) = ((b1 ^^ b2) ^^ (b3 ^^ b4)) := by
  rw [h1, h2, h3, h4]

/-- **Fixed-`(k, w)` Single-Round Linear Invariant No-Go Theorem**:
Even for a **SINGLE FIXED `(k, w)`** (no variation in `w`!), NO non-zero linear mask `u : State`
can satisfy `∀ s, stateDot u (step k w s) = (stateDot u s ^^ c)`! -/
theorem sha256_round_no_linear_invariant_fixed_kw (k w : Word) (u : State) (c : Bool)
    (hinv : ∀ s : State, stateDot u (step k w s) = (stateDot u s ^^ c)) :
    u = ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by
  let base0 : Word := bigSigma1 0#32 + choose 0#32 0#32 0#32 + k + w
  have ht1_cancel : ∀ h : Word,
      h - base0 + bigSigma1 0#32 + choose 0#32 0#32 0#32 + k + w = h := by
    intro h; dsimp only [base0]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc h + (-bigSigma1 0#32 + -choose 0#32 0#32 0#32 + -k + -w) + bigSigma1 0#32 +
          choose 0#32 0#32 0#32 + k + w
        = h + (bigSigma1 0#32 + -bigSigma1 0#32) + (choose 0#32 0#32 0#32 + -choose 0#32 0#32 0#32) +
          (k + -k) + (w + -w) := by ac_rfl
      _ = h := by simp [BitVec.add_right_neg]
  -- Step 1: Vary `(d, h)` at fixed `a=b=c=e=f=g=0` to force `u.e` onto bit 0 only.
  have hue_aff : ∀ x y : Word,
      (wordDot u.e (x + y) ^^ wordDot u.e x ^^ wordDot u.e y ^^ wordDot u.e 0#32) = false := by
    intro x y
    let mkS : Word → Word → State := fun d h => ⟨0#32, 0#32, 0#32, d, 0#32, 0#32, 0#32, h - base0⟩
    have hstep_mk : ∀ d h,
        step k w (mkS d h) = ⟨h, 0#32, 0#32, 0#32, d + h, 0#32, 0#32, 0#32⟩ := by
      intro d h; dsimp only [mkS, step]
      have ht2 : bigSigma0 0#32 + majority 0#32 0#32 0#32 = 0#32 := by decide
      rw [ht1_cancel h, ht2, BitVec.add_zero]
    have h00 := hinv (mkS 0#32 0#32)
    have h10 := hinv (mkS x 0#32)
    have h01 := hinv (mkS 0#32 y)
    have h11 := hinv (mkS x y)
    rw [hstep_mk] at h00 h10 h01 h11
    dsimp only [stateDot, mkS] at h00 h10 h01 h11
    simp only [wordDot_zero_right, BitVec.add_zero, BitVec.zero_add, Bool.false_xor, Bool.xor_false] at h00 h10 h01 h11
    have h4 : (((wordDot u.a y ^^ wordDot u.e (x + y)) ^^ wordDot u.e x) ^^
               ((wordDot u.a y ^^ wordDot u.e y) ^^ false)) =
              (((wordDot u.d x ^^ wordDot u.h (y - base0) ^^ c) ^^
                (wordDot u.d x ^^ wordDot u.h (0#32 - base0) ^^ c)) ^^
               ((wordDot u.h (y - base0) ^^ c) ^^ (wordDot u.h (0#32 - base0) ^^ c))) := by
      rw [h11, h10, h01, h00]
    have hrhs : (((wordDot u.d x ^^ wordDot u.h (y - base0) ^^ c) ^^
                  (wordDot u.d x ^^ wordDot u.h (0#32 - base0) ^^ c)) ^^
                 ((wordDot u.h (y - base0) ^^ c) ^^ (wordDot u.h (0#32 - base0) ^^ c))) = false := by
      generalize wordDot u.d x = a; generalize wordDot u.h (y - base0) = b
      generalize wordDot u.h (0#32 - base0) = d
      cases a <;> cases b <;> cases d <;> cases c <;> rfl
    rw [hrhs] at h4
    rw [wordDot_zero_right]
    generalize wordDot u.e (x + y) = e11 at h4 ⊢
    generalize wordDot u.e x = e10 at h4 ⊢
    generalize wordDot u.e y = e01 at h4 ⊢
    generalize wordDot u.a y = ay at h4
    cases e11 <;> cases e10 <;> cases e01 <;> cases ay <;>
      first | rfl | exact absurd h4 (by decide)
  have hue_hi : ∀ j, 1 ≤ j → j < 32 → u.e.getLsbD j = false := wordDot_affine_kills_ge1 u.e hue_aff
  have hue_dot : ∀ z : Word, wordDot u.e z = (u.e.getLsbD 0 && z.getLsbD 0) :=
    wordDot_bit0_only u.e hue_hi
  -- Step 2: Vary `(b, h)` with `a = 0, c = 0xffffffff` (`Maj(0, b, -1) = b`) to force `u.a` onto bit 0 only.
  have hua_aff : ∀ x y : Word,
      (wordDot u.a (x + y) ^^ wordDot u.a x ^^ wordDot u.a y ^^ wordDot u.a 0#32) = false := by
    intro x y
    let mkS : Word → Word → State := fun b h => ⟨0#32, b, 0xffffffff#32, 0#32, 0#32, 0#32, 0#32, h - base0⟩
    have hmaj : ∀ b : Word, majority 0#32 b 0xffffffff#32 = b := by
      intro b; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hff : ∀ j : Fin 32, (0xffffffff#32 : Word).getLsbD j.val = true := by decide
      simp [majority, hff ⟨i, hi⟩]
    have hstep_mk : ∀ b h,
        step k w (mkS b h) = ⟨h + b, 0#32, b, 0xffffffff#32, h, 0#32, 0#32, 0#32⟩ := by
      intro b h; dsimp only [mkS, step]
      have hs0 : bigSigma0 0#32 = 0#32 := by decide
      rw [ht1_cancel h, hs0, BitVec.zero_add, hmaj, BitVec.zero_add]
    have h00 := hinv (mkS 0#32 0#32)
    have h10 := hinv (mkS x 0#32)
    have h01 := hinv (mkS 0#32 y)
    have h11 := hinv (mkS x y)
    rw [hstep_mk] at h00 h10 h01 h11
    dsimp only [stateDot, mkS] at h00 h10 h01 h11
    simp only [wordDot_zero_right, BitVec.add_zero, BitVec.zero_add, Bool.false_xor, Bool.xor_false] at h00 h10 h01 h11
    rw [BitVec.add_comm y x] at h11
    have h4 : (((wordDot u.a (x + y) ^^ wordDot u.c x ^^ wordDot u.d 0xffffffff#32 ^^ wordDot u.e y) ^^
                (wordDot u.a x ^^ wordDot u.c x ^^ wordDot u.d 0xffffffff#32)) ^^
               ((wordDot u.a y ^^ wordDot u.d 0xffffffff#32 ^^ wordDot u.e y) ^^
                wordDot u.d 0xffffffff#32)) =
              (((wordDot u.b x ^^ wordDot u.c 0xffffffff#32 ^^ wordDot u.h (y - base0) ^^ c) ^^
                (wordDot u.b x ^^ wordDot u.c 0xffffffff#32 ^^ wordDot u.h (0#32 - base0) ^^ c)) ^^
               ((wordDot u.c 0xffffffff#32 ^^ wordDot u.h (y - base0) ^^ c) ^^
                (wordDot u.c 0xffffffff#32 ^^ wordDot u.h (0#32 - base0) ^^ c))) := by
      rw [h11, h10, h01, h00]
    have hrhs : (((wordDot u.b x ^^ wordDot u.c 0xffffffff#32 ^^ wordDot u.h (y - base0) ^^ c) ^^
                  (wordDot u.b x ^^ wordDot u.c 0xffffffff#32 ^^ wordDot u.h (0#32 - base0) ^^ c)) ^^
                 ((wordDot u.c 0xffffffff#32 ^^ wordDot u.h (y - base0) ^^ c) ^^
                  (wordDot u.c 0xffffffff#32 ^^ wordDot u.h (0#32 - base0) ^^ c))) = false := by
      generalize wordDot u.b x = p; generalize wordDot u.c 0xffffffff#32 = q
      generalize wordDot u.h (y - base0) = r; generalize wordDot u.h (0#32 - base0) = s
      cases p <;> cases q <;> cases r <;> cases s <;> cases c <;> rfl
    rw [hrhs] at h4
    rw [wordDot_zero_right]
    generalize wordDot u.a (x + y) = a11 at h4 ⊢
    generalize wordDot u.a x = a10 at h4 ⊢
    generalize wordDot u.a y = a01 at h4 ⊢
    generalize wordDot u.c x = cx at h4
    generalize wordDot u.d 0xffffffff#32 = dm at h4
    generalize wordDot u.e y = ey at h4
    cases a11 <;> cases a10 <;> cases a01 <;> cases cx <;> cases dm <;> cases ey <;>
      first | rfl | exact absurd h4 (by decide)
  have hua_hi : ∀ j, 1 ≤ j → j < 32 → u.a.getLsbD j = false := wordDot_affine_kills_ge1 u.a hua_aff
  have hua_dot : ∀ z : Word, wordDot u.a z = (u.a.getLsbD 0 && z.getLsbD 0) :=
    wordDot_bit0_only u.a hua_hi
  -- Step 3: Quadratic `Maj(a_0, b_0, 0)` kills `u.a.getLsbD 0`!
  have hua0 : u.a.getLsbD 0 = false := by
    let mkM : Word → Word → State := fun a b => ⟨a, b, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32 - base0⟩
    have hstep_m : ∀ a b,
        step k w (mkM a b) = ⟨bigSigma0 a + majority a b 0#32, a, b, 0#32, 0#32, 0#32, 0#32, 0#32⟩ := by
      intro a b; dsimp only [mkM, step]
      rw [ht1_cancel 0#32, BitVec.zero_add, BitVec.add_zero]
    have h00 := hinv (mkM 0#32 0#32)
    have h10 := hinv (mkM 1#32 0#32)
    have h01 := hinv (mkM 0#32 1#32)
    have h11 := hinv (mkM 1#32 1#32)
    rw [hstep_m] at h00 h10 h01 h11
    dsimp only [stateDot, mkM] at h00 h10 h01 h11
    simp only [hua_dot, wordDot_zero_right] at h00 h10 h01 h11
    have hb00 : (bigSigma0 0#32 + majority 0#32 0#32 0#32).getLsbD 0 = false := by decide
    have hb10 : (bigSigma0 1#32 + majority 1#32 0#32 0#32).getLsbD 0 = false := by decide
    have hb01 : (bigSigma0 0#32 + majority 0#32 1#32 0#32).getLsbD 0 = false := by decide
    have hb11 : (bigSigma0 1#32 + majority 1#32 1#32 0#32).getLsbD 0 = true := by decide
    have h0_0 : (0#32 : Word).getLsbD 0 = false := by decide
    have h1_0 : (1#32 : Word).getLsbD 0 = true := by decide
    rw [hb00, h0_0] at h00; rw [hb10, h1_0] at h10
    rw [hb01, h0_0] at h01; rw [hb11, h1_0] at h11
    simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false] at h00 h10 h01 h11
    have h4 := xor4_eq h11 h10 h01 h00
    generalize wordDot u.b 1#32 = b1 at h4
    generalize wordDot u.c 1#32 = c1 at h4
    generalize wordDot u.h (0#32 - base0) = h0 at h4
    cases ha : u.a.getLsbD 0 <;> rw [ha] at h4 <;>
      cases b1 <;> cases c1 <;> cases h0 <;> cases c <;>
      first | rfl | exact absurd h4 (by decide)
  have hua_zero : u.a = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; exact hua0
    · exact hua_hi i (by omega) hi
  -- Step 4: With `u.a = 0`, quadratic `Ch(e_0, f_0, 0)` kills `u.e.getLsbD 0`!
  have hue0 : u.e.getLsbD 0 = false := by
    let mkC : Word → Word → State := fun e f => ⟨0#32, 0#32, 0#32, 0#32, e, f, 0#32, 0#32⟩
    have h00 := hinv (mkC 0#32 0#32)
    have h10 := hinv (mkC 1#32 0#32)
    have h01 := hinv (mkC 0#32 1#32)
    have h11 := hinv (mkC 1#32 1#32)
    dsimp only [stateDot, step, mkC] at h00 h10 h01 h11
    rw [hua_zero] at h00 h10 h01 h11
    simp only [wordDot_zero_left, wordDot_zero_right, BitVec.zero_add, hue_dot] at h00 h10 h01 h11
    have hbit0_add : ∀ x y : Word, (x + y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := fun x y => by
      rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
    simp only [hbit0_add] at h00 h10 h01 h11
    have hs1_0 : (bigSigma1 0#32).getLsbD 0 = false := by decide
    have hs1_1 : (bigSigma1 1#32).getLsbD 0 = false := by decide
    have hc00 : (choose 0#32 0#32 0#32).getLsbD 0 = false := by decide
    have hc10 : (choose 1#32 0#32 0#32).getLsbD 0 = false := by decide
    have hc01 : (choose 0#32 1#32 0#32).getLsbD 0 = false := by decide
    have hc11 : (choose 1#32 1#32 0#32).getLsbD 0 = true := by decide
    have h0_0 : (0#32 : Word).getLsbD 0 = false := by decide
    have h1_0 : (1#32 : Word).getLsbD 0 = true := by decide
    rw [hs1_0, hc00, h0_0] at h00; rw [hs1_1, hc10, h1_0] at h10
    rw [hs1_0, hc01, h0_0] at h01; rw [hs1_1, hc11, h1_0] at h11
    simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false] at h00 h10 h01 h11
    have h4 := xor4_eq h11 h10 h01 h00
    generalize wordDot u.f 1#32 = f1 at h4
    generalize wordDot u.g 1#32 = g1 at h4
    generalize k.getLsbD 0 = k0 at h4
    generalize w.getLsbD 0 = w0 at h4
    cases he : u.e.getLsbD 0 <;> rw [he] at h4 <;>
      cases f1 <;> cases g1 <;> cases k0 <;> cases w0 <;> cases c <;>
      first | rfl | exact absurd h4 (by decide)
  have hue_zero : u.e = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; exact hue0
    · exact hue_hi i (by omega) hi
  -- Step 5: Pure shift cascade kills all 6 remaining masks!
  have hshift_only : ∀ s : State,
      (wordDot u.b s.a ^^ wordDot u.c s.b ^^ wordDot u.d s.c ^^
       wordDot u.f s.e ^^ wordDot u.g s.f ^^ wordDot u.h s.g) =
      (wordDot u.b s.b ^^ wordDot u.c s.c ^^ wordDot u.d s.d ^^
       wordDot u.f s.f ^^ wordDot u.g s.g ^^ wordDot u.h s.h ^^ c) := by
    intro s
    have h := hinv s
    dsimp only [stateDot, step] at h
    rw [hua_zero, hue_zero] at h
    simp only [wordDot_zero_left, Bool.false_xor, Bool.xor_false] at h
    exact h
  have hc0 : c = false := by
    have h := hshift_only ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    simp only [wordDot_zero_right, Bool.false_xor] at h
    exact h.symm
  have huh : u.h = 0#32 := word_eq_zero_of_wordDot_zero u.h fun x => by
    have h := hshift_only ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, x⟩
    simp only [wordDot_zero_right, hc0, Bool.false_xor, Bool.xor_false] at h
    exact h.symm
  have hug : u.g = 0#32 := word_eq_zero_of_wordDot_zero u.g fun x => by
    have h := hshift_only ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, x, 0#32⟩
    simp only [huh, wordDot_zero_left, wordDot_zero_right, hc0, Bool.false_xor, Bool.xor_false] at h
    exact h.symm
  have huf : u.f = 0#32 := word_eq_zero_of_wordDot_zero u.f fun x => by
    have h := hshift_only ⟨0#32, 0#32, 0#32, 0#32, 0#32, x, 0#32, 0#32⟩
    simp only [hug, wordDot_zero_left, wordDot_zero_right, hc0, Bool.false_xor, Bool.xor_false] at h
    exact h.symm
  have hud : u.d = 0#32 := word_eq_zero_of_wordDot_zero u.d fun x => by
    have h := hshift_only ⟨0#32, 0#32, 0#32, x, 0#32, 0#32, 0#32, 0#32⟩
    simp only [wordDot_zero_right, hc0, Bool.false_xor, Bool.xor_false] at h
    exact h.symm
  have huc : u.c = 0#32 := word_eq_zero_of_wordDot_zero u.c fun x => by
    have h := hshift_only ⟨0#32, 0#32, x, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    simp only [hud, wordDot_zero_left, wordDot_zero_right, hc0, Bool.false_xor, Bool.xor_false] at h
    exact h.symm
  have hub : u.b = 0#32 := word_eq_zero_of_wordDot_zero u.b fun x => by
    have h := hshift_only ⟨0#32, x, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    simp only [huc, wordDot_zero_left, wordDot_zero_right, hc0, Bool.xor_false] at h
    exact h.symm
  cases u
  simp_all

/-- **Exact Probability-1 `Bit-0` Linear Recurrence of the SHA-256 Message Schedule**:
For EVERY 16-word seed block and EVERY round `i ≥ 16`:
`W[i]_0 = (W[i-2]_{10} ⊕ W[i-2]_{17} ⊕ W[i-2]_{19}) ⊕ W[i-7]_0 ⊕ (W[i-15]_3 ⊕ W[i-15]_7 ⊕ W[i-15]_{18}) ⊕ W[i-16]_0`. -/
theorem schedule_bit0_exact_linear_recurrence (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i) :
    (word seed i).getLsbD 0 =
      (((word seed (i - 2)).getLsbD 10 ^^ (word seed (i - 2)).getLsbD 17 ^^ (word seed (i - 2)).getLsbD 19) ^^
       (word seed (i - 7)).getLsbD 0 ^^
       ((word seed (i - 15)).getLsbD 3 ^^ (word seed (i - 15)).getLsbD 7 ^^ (word seed (i - 15)).getLsbD 18) ^^
       (word seed (i - 16)).getLsbD 0) := by
  have hadd0 : ∀ a b : Word, (a + b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := fun a b => by
    rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
  have hs0_0 : ∀ x : Word, (smallSigma0 x).getLsbD 0 = (x.getLsbD 3 ^^ x.getLsbD 7 ^^ x.getLsbD 18) := by
    intro x; unfold smallSigma0
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ 0 (by decide)]
    cases x.getLsbD 7 <;> cases x.getLsbD 18 <;> cases x.getLsbD 3 <;> rfl
  have hs1_0 : ∀ x : Word, (smallSigma1 x).getLsbD 0 = (x.getLsbD 10 ^^ x.getLsbD 17 ^^ x.getLsbD 19) := by
    intro x; unfold smallSigma1
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ 0 (by decide)]
    cases x.getLsbD 17 <;> cases x.getLsbD 19 <;> cases x.getLsbD 10 <;> rfl
  rw [word_step seed i hi, hadd0, hadd0, hadd0, hs1_0, hs0_0]

/-- One-step 16-word SHA-256 message-schedule state transition (on `Fin 16 → Word`). -/
def schedStep (S : Fin 16 → Word) : Fin 16 → Word := fun j =>
  match j.val with
  | 0 => S ⟨1, by decide⟩
  | 1 => S ⟨2, by decide⟩
  | 2 => S ⟨3, by decide⟩
  | 3 => S ⟨4, by decide⟩
  | 4 => S ⟨5, by decide⟩
  | 5 => S ⟨6, by decide⟩
  | 6 => S ⟨7, by decide⟩
  | 7 => S ⟨8, by decide⟩
  | 8 => S ⟨9, by decide⟩
  | 9 => S ⟨10, by decide⟩
  | 10 => S ⟨11, by decide⟩
  | 11 => S ⟨12, by decide⟩
  | 12 => S ⟨13, by decide⟩
  | 13 => S ⟨14, by decide⟩
  | 14 => S ⟨15, by decide⟩
  | _ => smallSigma1 (S ⟨14, by decide⟩) + S ⟨9, by decide⟩ +
         smallSigma0 (S ⟨1, by decide⟩) + S ⟨0, by decide⟩

/-- Bitwise `𝔽₂` inner product on 16-word schedule states (`Fin 16 → Word`). -/
def vecDot16 (u S : Fin 16 → Word) : Bool :=
  wordDot (u ⟨0, by decide⟩) (S ⟨0, by decide⟩) ^^
  wordDot (u ⟨1, by decide⟩) (S ⟨1, by decide⟩) ^^
  wordDot (u ⟨2, by decide⟩) (S ⟨2, by decide⟩) ^^
  wordDot (u ⟨3, by decide⟩) (S ⟨3, by decide⟩) ^^
  wordDot (u ⟨4, by decide⟩) (S ⟨4, by decide⟩) ^^
  wordDot (u ⟨5, by decide⟩) (S ⟨5, by decide⟩) ^^
  wordDot (u ⟨6, by decide⟩) (S ⟨6, by decide⟩) ^^
  wordDot (u ⟨7, by decide⟩) (S ⟨7, by decide⟩) ^^
  wordDot (u ⟨8, by decide⟩) (S ⟨8, by decide⟩) ^^
  wordDot (u ⟨9, by decide⟩) (S ⟨9, by decide⟩) ^^
  wordDot (u ⟨10, by decide⟩) (S ⟨10, by decide⟩) ^^
  wordDot (u ⟨11, by decide⟩) (S ⟨11, by decide⟩) ^^
  wordDot (u ⟨12, by decide⟩) (S ⟨12, by decide⟩) ^^
  wordDot (u ⟨13, by decide⟩) (S ⟨13, by decide⟩) ^^
  wordDot (u ⟨14, by decide⟩) (S ⟨14, by decide⟩) ^^
  wordDot (u ⟨15, by decide⟩) (S ⟨15, by decide⟩)

/-- **Message-Schedule Step Linear Invariant No-Go Theorem**:
NO non-zero 512-bit linear mask `u : Fin 16 → Word` can be an invariant of the SHA-256
16-word schedule transition (`∀ S, vecDot16 u (schedStep S) = (vecDot16 u S ^^ c)`):
either `u 15 = 0` (cascading `u 0..14 = 0`) or `u 15 = 1#32` (forcing a bit-3
contradiction `u 1_3 = ... = u 14_3 = true ≠ 0 = u 15_3`)! -/
theorem schedule_step_no_linear_invariant (u : Fin 16 → Word) (c : Bool)
    (hinv : ∀ S : Fin 16 → Word, vecDot16 u (schedStep S) = (vecDot16 u S ^^ c)) :
    ∀ j : Fin 16, u j = 0#32 := by
  have hs0z : smallSigma0 0#32 = 0#32 := by decide
  have hs1z : smallSigma1 0#32 = 0#32 := by decide
  let basis : Fin 16 → Word → (Fin 16 → Word) := fun idx x j => if j.val = idx.val then x else 0#32
  have hc0 : c = false := by
    have h := hinv (fun _ => 0#32)
    dsimp only [vecDot16, schedStep] at h
    simp only [hs0z, hs1z, BitVec.add_zero, wordDot_zero_right, Bool.false_xor] at h
    exact h.symm
  -- Step 1: Vary `(S 0, S 9)` to force `u 15` onto bit 0 only!
  have hu15_aff : ∀ x y : Word,
      (wordDot (u ⟨15, by decide⟩) (x + y) ^^ wordDot (u ⟨15, by decide⟩) x ^^
       wordDot (u ⟨15, by decide⟩) y ^^ wordDot (u ⟨15, by decide⟩) 0#32) = false := by
    intro x y
    let mkS : Word → Word → (Fin 16 → Word) := fun a b j =>
      match j.val with
      | 0 => a
      | 9 => b
      | _ => 0#32
    have h10 := hinv (mkS x 0#32)
    have h01 := hinv (mkS 0#32 y)
    have h11 := hinv (mkS x y)
    dsimp only [vecDot16, schedStep, mkS] at h10 h01 h11
    simp only [hs0z, hs1z, hc0, BitVec.zero_add, BitVec.add_zero,
      wordDot_zero_right, Bool.false_xor, Bool.xor_false] at h10 h01 h11
    rw [BitVec.add_comm y x] at h11
    have h4 : ((wordDot (u ⟨8, by decide⟩) y ^^ wordDot (u ⟨15, by decide⟩) (x + y)) ^^
               wordDot (u ⟨15, by decide⟩) x ^^
               (wordDot (u ⟨8, by decide⟩) y ^^ wordDot (u ⟨15, by decide⟩) y)) =
              ((wordDot (u ⟨0, by decide⟩) x ^^ wordDot (u ⟨9, by decide⟩) y) ^^
               wordDot (u ⟨0, by decide⟩) x ^^ wordDot (u ⟨9, by decide⟩) y) := by
      rw [h11, h10, h01]
    rw [wordDot_zero_right]
    generalize wordDot (u ⟨15, by decide⟩) (x + y) = d11 at h4 ⊢
    generalize wordDot (u ⟨15, by decide⟩) x = d10 at h4 ⊢
    generalize wordDot (u ⟨15, by decide⟩) y = d01 at h4 ⊢
    generalize wordDot (u ⟨8, by decide⟩) y = u8y at h4
    generalize wordDot (u ⟨0, by decide⟩) x = u0x at h4
    generalize wordDot (u ⟨9, by decide⟩) y = u9y at h4
    cases d11 <;> cases d10 <;> cases d01 <;> cases u8y <;> cases u0x <;> cases u9y <;>
      first | rfl | exact absurd h4 (by decide)
  have hu15_hi : ∀ j, 1 ≤ j → j < 32 → (u ⟨15, by decide⟩).getLsbD j = false :=
    wordDot_affine_kills_ge1 (u ⟨15, by decide⟩) hu15_aff
  have hu15_dot : ∀ z : Word, wordDot (u ⟨15, by decide⟩) z = ((u ⟨15, by decide⟩).getLsbD 0 && z.getLsbD 0) :=
    wordDot_bit0_only (u ⟨15, by decide⟩) hu15_hi
  -- Helper: evaluate `vecDot16 u` on a vector supported on at most `{a, b}` (or `{a}`).
  have hdot_eval : ∀ (f : Fin 16 → Word) (idx : Fin 16),
      (∀ j, j ≠ idx → f j = 0#32) → vecDot16 u f = wordDot (u idx) (f idx) := by
    intro f idx hf
    unfold vecDot16
    have h0 : ∀ j : Fin 16, j ≠ idx → wordDot (u j) (f j) = false := fun j hj => by
      rw [hf j hj, wordDot_zero_right]
    rcases idx with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp [h0]
    | v + 16 => omega
  have hdot_sched_basis : ∀ (k : Nat) (hk : k < 16) (x : Word),
      vecDot16 u (schedStep (basis ⟨k, hk⟩ x)) =
        ((if h0 : k = 0 then false else wordDot (u ⟨k - 1, by omega⟩) x) ^^
          wordDot (u ⟨15, by decide⟩) (schedStep (basis ⟨k, hk⟩ x) ⟨15, by decide⟩)) := by
    intro k hk x
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      dsimp only [vecDot16, schedStep, basis]
      simp [wordDot_zero_right]
    | k + 16 => omega
  have hinv_basis : ∀ (k : Nat) (hk : k < 16) (x : Word),
      ((if h0 : k = 0 then false else wordDot (u ⟨k - 1, by omega⟩) x) ^^
        wordDot (u ⟨15, by decide⟩) (schedStep (basis ⟨k, hk⟩ x) ⟨15, by decide⟩)) =
      wordDot (u ⟨k, hk⟩) x := by
    intro k hk x
    have h := hinv (basis ⟨k, hk⟩ x)
    rw [hdot_sched_basis k hk x,
        hdot_eval (basis ⟨k, hk⟩ x) ⟨k, hk⟩ (fun j hj => by
          dsimp only [basis]; split
          · rename_i heq; exact absurd (Fin.ext heq) hj
          · rfl),
        hc0, Bool.xor_false] at h
    simpa [basis] using h
  -- Step 2: Bit-3 cascade contradiction kills `(u 15).getLsbD 0`!
  have hu15_0 : (u ⟨15, by decide⟩).getLsbD 0 = false := by
    cases hb : (u ⟨15, by decide⟩).getLsbD 0
    · rfl
    · exfalso
      let e3 : Word := 1#32 <<< 3
      have h0_e3 : e3.getLsbD 0 = false := by decide
      have hs0_e3 : (smallSigma0 e3).getLsbD 0 = true := by decide
      have hs1_e3 : (smallSigma1 e3).getLsbD 0 = false := by decide
      have hdot_e3 : ∀ k : Fin 16, wordDot (u k) e3 = (u k).getLsbD 3 :=
        fun k => wordDot_one_shl (u k) 3 (by decide)
      have hstep_e3 : ∀ (k : Nat) (hk : k < 16),
          ((if h0 : k = 0 then false else (u ⟨k - 1, by omega⟩).getLsbD 3) ^^
            (schedStep (basis ⟨k, hk⟩ e3) ⟨15, by decide⟩).getLsbD 0) = (u ⟨k, hk⟩).getLsbD 3 := by
        intro k hk
        have h := hinv_basis k hk e3
        rw [hu15_dot, hb, Bool.true_and, hdot_e3] at h
        by_cases hk0 : k = 0
        · simp [hk0, hdot_e3] at h ⊢; exact h
        · simp [hk0, hdot_e3] at h ⊢; exact h
      have hW16_bit0 : ∀ (k : Nat) (hk : k < 16),
          (schedStep (basis ⟨k, hk⟩ e3) ⟨15, by decide⟩).getLsbD 0 = decide (k = 1) := by
        intro k hk
        dsimp only [schedStep, basis]
        match k with
        | 0 => simp [hs0z, hs1z]; decide
        | 1 => simp [hs1z, hs0_e3]
        | 9 => simp [hs0z, hs1z]; decide
        | 14 => simp [hs0z]; decide
        | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 15 => simp [hs0z, hs1z]
        | k + 16 => omega
      have hchain : ∀ (k : Nat) (hk : k < 16),
          (u ⟨k, hk⟩).getLsbD 3 = decide (1 ≤ k) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h := hstep_e3 0 hk
          rw [hW16_bit0 0 hk] at h
          simpa using h.symm
        | succ m ih =>
          intro hk
          have h := hstep_e3 (m + 1) hk
          rw [hW16_bit0 (m + 1) hk] at h
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel] at h
          rw [ih (by omega)] at h
          cases m with
          | zero => simpa using h.symm
          | succ m' => simpa using h.symm
      have h15_true : (u ⟨15, by decide⟩).getLsbD 3 = true := hchain 15 (by decide)
      have h15_false : (u ⟨15, by decide⟩).getLsbD 3 = false := hu15_hi 3 (by decide) (by decide)
      exact absurd (h15_true.symm.trans h15_false) (by decide)
  -- Step 3: `u 15 = 0#32`, cascading `u 0 = u 1 = ... = u 14 = 0#32`!
  have hu15 : u ⟨15, by decide⟩ = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; exact hu15_0
    · exact hu15_hi i (by omega) hi
  have hall : ∀ (k : Nat) (hk : k < 16), u ⟨k, hk⟩ = 0#32 := by
    intro k
    induction k with
    | zero =>
      intro hk
      apply word_eq_zero_of_wordDot_zero (u ⟨0, hk⟩)
      intro x
      have h := hinv_basis 0 hk x
      simp only [↓reduceDIte, hu15, wordDot_zero_left, Bool.false_xor] at h
      exact h.symm
    | succ m ih =>
      intro hk
      apply word_eq_zero_of_wordDot_zero (u ⟨m + 1, hk⟩)
      intro x
      have h := hinv_basis (m + 1) hk x
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, ih (by omega), hu15, wordDot_zero_left, Bool.false_xor] at h
      exact h.symm
  intro j
  exact hall j.val j.isLt

/-- **Exact `Bit-0` Formula for `Trajectory.impliedWord`**:
At bit 0, all modular additions/subtractions collapse to XOR, exposing `Maj(a_0, b_0, c_0)`,
`Ch(e_0, f_0, g_0)`, `Σ₀(a)_0 = a_2 ⊕ a_{13} ⊕ a_{22}`, and `Σ₁(e)_0 = e_6 ⊕ e_{11} ⊕ e_{25}`! -/
theorem impliedWord_bit0_exact (k : Word) (h : History) (next : Word) :
    let s := stateOf h
    (impliedWord k h next).getLsbD 0 =
      (next.getLsbD 0 ^^
       (s.a.getLsbD 2 ^^ s.a.getLsbD 13 ^^ s.a.getLsbD 22) ^^
       ((s.a.getLsbD 0 && s.b.getLsbD 0) ^^ (s.a.getLsbD 0 && s.c.getLsbD 0) ^^ (s.b.getLsbD 0 && s.c.getLsbD 0)) ^^
       s.h.getLsbD 0 ^^
       (s.e.getLsbD 6 ^^ s.e.getLsbD 11 ^^ s.e.getLsbD 25) ^^
       ((s.e.getLsbD 0 && s.f.getLsbD 0) ^^ (!(s.e.getLsbD 0) && s.g.getLsbD 0)) ^^
       k.getLsbD 0) := by
  have hadd0 : ∀ a b : Word, (a + b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := fun a b => by
    rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
  have hsub0 : ∀ a b : Word, (a - b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := fun a b => by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, hadd0, hadd0, BitVec.getLsbD_not]
    simp only [show (0 : Nat) < 32 by decide, decide_true, Bool.true_and]
    have h1 : (1#32 : Word).getLsbD 0 = true := by decide
    rw [h1]
    cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> rfl
  have hs0 : ∀ x : Word, (bigSigma0 x).getLsbD 0 = (x.getLsbD 2 ^^ x.getLsbD 13 ^^ x.getLsbD 22) := by
    intro x; unfold bigSigma0
    simp only [BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ 0 (by decide)]
  have hs1 : ∀ x : Word, (bigSigma1 x).getLsbD 0 = (x.getLsbD 6 ^^ x.getLsbD 11 ^^ x.getLsbD 25) := by
    intro x; unfold bigSigma1
    simp only [BitVec.getLsbD_xor, rotateRight_getLsbD_mod _ _ 0 (by decide)]
  have hmaj : ∀ a b c : Word, (majority a b c).getLsbD 0 =
      ((a.getLsbD 0 && b.getLsbD 0) ^^ (a.getLsbD 0 && c.getLsbD 0) ^^ (b.getLsbD 0 && c.getLsbD 0)) := by
    intro a b c; unfold majority; simp
  have hch : ∀ e f g : Word, (choose e f g).getLsbD 0 =
      ((e.getLsbD 0 && f.getLsbD 0) ^^ (!(e.getLsbD 0) && g.getLsbD 0)) := by
    intro e f g; unfold choose
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      show (0 : Nat) < 32 by decide, decide_true, Bool.true_and]
  have ha : h.x0 = (stateOf h).a := rfl
  have hb : h.x1 = (stateOf h).b := rfl
  have hc : h.x2 = (stateOf h).c := rfl
  intro s
  dsimp only [impliedWord, temp2, temp1Base]
  simp only [hsub0, hadd0, hs0, hs1, hmaj, hch]
  rw [ha, hb, hc]
  change (next.getLsbD 0 ^^
      ((s.a.getLsbD 2 ^^ s.a.getLsbD 13 ^^ s.a.getLsbD 22) ^^
        ((s.a.getLsbD 0 && s.b.getLsbD 0) ^^ (s.a.getLsbD 0 && s.c.getLsbD 0) ^^ (s.b.getLsbD 0 && s.c.getLsbD 0))) ^^
      (s.h.getLsbD 0 ^^ ((s.e.getLsbD 6 ^^ s.e.getLsbD 11 ^^ s.e.getLsbD 25) ^^
        ((s.e.getLsbD 0 && s.f.getLsbD 0) ^^ (!(s.e.getLsbD 0) && s.g.getLsbD 0)) ^^ k.getLsbD 0))) = _
  generalize next.getLsbD 0 = b0
  generalize (s.a.getLsbD 2 ^^ s.a.getLsbD 13 ^^ s.a.getLsbD 22) = b1
  generalize ((s.a.getLsbD 0 && s.b.getLsbD 0) ^^ (s.a.getLsbD 0 && s.c.getLsbD 0) ^^ (s.b.getLsbD 0 && s.c.getLsbD 0)) = b2
  generalize s.h.getLsbD 0 = b3
  generalize (s.e.getLsbD 6 ^^ s.e.getLsbD 11 ^^ s.e.getLsbD 25) = b4
  generalize ((s.e.getLsbD 0 && s.f.getLsbD 0) ^^ (!(s.e.getLsbD 0) && s.g.getLsbD 0)) = b5
  generalize k.getLsbD 0 = b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

/-- **Sparse Low-Bit (`e_j[0]` Pinning) Information-Conservation & Nonlocal Obstruction Theorem**:
1. **1-for-1 Information Conservation on `{E16[0]..E20[0]}`**: the direct bit-0 word index sets
   `{16..20}`, `{9..13}`, `{0..4}` are pairwise disjoint — every `W[j]_0` (and every single-bit
   `e_{j,0}` `Ch`-linearization!) appears at bit 0 in **at most ONE** equation of `{E16[0]..E20[0]}`,
   so pinning 1 bit `e_{j,0}` buys `≤ 1` linearized bit (`0` net gain)!
2. **Three Nonlocal Obstructions Surviving `e_j[0]` Pinning**:
   (a) `temp2(a, b, c)[0]` retains nonzero quadratic `(a_0, b_0)` mixed derivative (`Maj`!),
   (b) `bigSigma1(e)[0] = e_6 ⊕ e_{11} ⊕ e_{25}` receives nonlocal carries from bit 0 (`0x3f → 0x40`),
   (c) `smallSigma0(W)[0] = W_3 ⊕ W_7 ⊕ W_{18}` and `smallSigma1(W)[0] = W_{10} ⊕ W_{17} ⊕ W_{19}`
       receive nonlocal carries from bit 0 (`7 → 8` and `0x3ff → 0x400`)! -/
theorem lowbit_e0_pin_information_conservation_and_obstruction :
    (∀ i1 i2 : Fin 5,
      i1.val + 16 ≠ i2.val + 9 ∧
      i1.val + 16 ≠ i2.val ∧
      i1.val + 9 ≠ i2.val) ∧
    (∀ c : Word,
      ((temp2 0#32 0#32 c).getLsbD 0 ^^ (temp2 1#32 0#32 c).getLsbD 0 ^^
       (temp2 0#32 1#32 c).getLsbD 0 ^^ (temp2 1#32 1#32 c).getLsbD 0) = true) ∧
    ((bigSigma1 (0x3f#32 + 0#32)).getLsbD 0 ≠ (bigSigma1 (0x3f#32 + 1#32)).getLsbD 0) ∧
    ((smallSigma0 (0x7#32 + 0#32)).getLsbD 0 ≠ (smallSigma0 (0x7#32 + 1#32)).getLsbD 0) ∧
    ((smallSigma1 (0x3ff#32 + 0#32)).getLsbD 0 ≠ (smallSigma1 (0x3ff#32 + 1#32)).getLsbD 0) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro c
  have hadd0 : ∀ a b : Word, (a + b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := fun a b => by
    rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero, Bool.xor_false]
  simp only [temp2, hadd0, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  have hs0_0 : (bigSigma0 0#32).getLsbD 0 = false := by decide
  have hs0_1 : (bigSigma0 1#32).getLsbD 0 = false := by decide
  have h0 : (0#32 : Word).getLsbD 0 = false := by decide
  have h1 : (1#32 : Word).getLsbD 0 = true := by decide
  rw [hs0_0, hs0_1, h0, h1]
  cases c.getLsbD 0 <;> rfl

end NonlinearInvariantsAndLowBitAudit

/-! ## Section 3: Exact Multi-Addition Linear-Hull (`4 × 4` Carry-MPO Spectrum,
    Closed-Form Hull Amplification, Universal `|C_4| ≤ 1/4` Bent Ceiling)
    & Algebraic Immunity (`AI`, `MQ` Degree) of Full Unsplit `E_i` -/

section MultiAddLinearHullsAndAlgebraicImmunity

/-- Exact Walsh–Hadamard sign `(-1)^b` in `ℤ`. -/
def walshSign (b : Bool) : Int :=
  if b then -1 else 1

private def b2n (b : Bool) : Nat := if b then 1 else 0

private theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

private theorem sum4_cin_div2_lt_4 (a b c d : Bool) (cin : Fin 4) :
    (b2n a + b2n b + b2n c + b2n d + cin.val) / 2 < 4 := by
  have ha := b2n_le_one a; have hb := b2n_le_one b
  have hc := b2n_le_one c; have hd := b2n_le_one d
  have hcin := cin.isLt
  omega

/-- Exact `4 × 4` integer carry-transfer matrix `16 · M_4(m_a, m_b, m_c, m_d; m_g)[c_in, c_out]`
for 1 bit slice of the 4-term modular addition `a + b + c + d` (the exact arithmetic core of
the SHA-256 message schedule `W[i] = σ₁(W[i-2]) + W[i-7] + σ₀(W[i-15]) + W[i-16]`). -/
def M4 (ma mb mc md mg : Bool) (cin cout : Fin 4) : Int :=
  (List.range 16).foldl (fun acc bits =>
    let a := bits.testBit 0
    let b := bits.testBit 1
    let c := bits.testBit 2
    let d := bits.testBit 3
    let tot := b2n a + b2n b + b2n c + b2n d + cin.val
    if tot / 2 = cout.val then
      let s := (tot % 2 == 1)
      let par := (ma && a) ^^ (mb && b) ^^ (mc && c) ^^ (md && d) ^^ (mg && s)
      acc + walshSign par
    else acc) 0

/-- Exact 4-element row-vector × `4 × 4` matrix product. -/
def vecMat4 (v : Fin 4 → Int) (M : Fin 4 → Fin 4 → Int) : Fin 4 → Int := fun j =>
  v 0 * M 0 j + v 1 * M 1 j + v 2 * M 2 j + v 3 * M 3 j

/-- Exact `4 × 4` matrix × 4-element column-vector product. -/
def matVec4 (M : Fin 4 → Fin 4 → Int) (w : Fin 4 → Int) : Fin 4 → Int := fun i =>
  M i 0 * w 0 + M i 1 * w 1 + M i 2 * w 2 + M i 3 * w 3

/-- Exact 4-element dot product. -/
def dot4 (v w : Fin 4 → Int) : Int :=
  v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3

/-- Forward `4 × 4` Carry-MPO state vector after `n` bit slices (`0 .. n-1`). -/
def corr4Vec : Nat → Word → Word → Word → Word → Word → (Fin 4 → Int)
  | 0, _, _, _, _, _ => fun c => if c.val = 0 then 1 else 0
  | k + 1, ma, mb, mc, md, mg =>
      vecMat4 (corr4Vec k ma mb mc md mg)
        (M4 (ma.getLsbD k) (mb.getLsbD k) (mc.getLsbD k) (md.getLsbD k) (mg.getLsbD k))

/-- Exact scaled 4-addition linear-hull correlation `16^n · C_4(ma, mb, mc, md; mg)`
(summing ALL intermediate linear trails simultaneously!). -/
def corr4Int (n : Nat) (ma mb mc md mg : Word) : Int :=
  dot4 (corr4Vec n ma mb mc md mg) (fun _ => 1)

/-- Backward `4 × 4` Carry-MPO vector from bit `lo` up to bit `hi` (`lo + len`). -/
def corr4Back (ma mb mc md mg : Word) : Nat → Nat → (Fin 4 → Int) → (Fin 4 → Int)
  | _, 0, w => w
  | lo, len + 1, w =>
      matVec4 (M4 (ma.getLsbD lo) (mb.getLsbD lo) (mc.getLsbD lo) (md.getLsbD lo) (mg.getLsbD lo))
        (corr4Back ma mb mc md mg (lo + 1) len w)

private theorem dot4_vecMat4 (v : Fin 4 → Int) (M : Fin 4 → Fin 4 → Int) (w : Fin 4 → Int) :
    dot4 (vecMat4 v M) w = dot4 v (matVec4 M w) := by
  unfold dot4 vecMat4 matVec4
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  ac_rfl

private theorem corr4_split_at (k len : Nat) (ma mb mc md mg : Word) (w : Fin 4 → Int) :
    dot4 (corr4Vec (k + len) ma mb mc md mg) w =
      dot4 (corr4Vec k ma mb mc md mg) (corr4Back ma mb mc md mg k len w) := by
  induction len generalizing k w with
  | zero => simp [corr4Back]
  | succ m ih =>
    have h1 : k + (m + 1) = (k + 1) + m := by omega
    rw [h1, ih (k + 1) w]
    simp only [corr4Vec, corr4Back]
    rw [dot4_vecMat4]

/-- **Exact Forward–Backward Carry-MPO Duality**:
`corr4Int n ma mb mc md mg = (corr4Back ma mb mc md mg 0 n (fun _ => 1)) 0`. -/
theorem corr4Int_eq_back0 (n : Nat) (ma mb mc md mg : Word) :
    corr4Int n ma mb mc md mg = corr4Back ma mb mc md mg 0 n (fun _ => 1) 0 := by
  unfold corr4Int
  have h := corr4_split_at 0 n ma mb mc md mg (fun _ => 1)
  rw [Nat.zero_add] at h
  rw [h]
  unfold dot4 corr4Vec
  simp

/-- Exact direct `n`-bit 4-term addition Walsh sum with carry-in `cin : Fin 4`
(defined directly over all `16^n` bit-vector tuples `(a, b, c, d)` by LSB-first splitting). -/
def directWalsh4 : Nat → Word → Word → Word → Word → Word → Fin 4 → Int
  | 0, _, _, _, _, _, _ => 1
  | n + 1, ma, mb, mc, md, mg, cin =>
      (List.range 16).foldl (fun acc bits =>
        let a := bits.testBit 0; let b := bits.testBit 1
        let c := bits.testBit 2; let d := bits.testBit 3
        let tot := b2n a + b2n b + b2n c + b2n d + cin.val
        let s := (tot % 2 == 1)
        let cout : Fin 4 := ⟨tot / 2, sum4_cin_div2_lt_4 a b c d cin⟩
        let par := (ma.getLsbD 0 && a) ^^ (mb.getLsbD 0 && b) ^^
                   (mc.getLsbD 0 && c) ^^ (md.getLsbD 0 && d) ^^ (mg.getLsbD 0 && s)
        acc + walshSign par *
          directWalsh4 n (ma >>> 1) (mb >>> 1) (mc >>> 1) (md >>> 1) (mg >>> 1) cout) 0

/-- **Exact Equivalence of `4 × 4` Carry-MPO `corr4Int` and Direct `16^n`-Term Walsh Sum**:
For EVERY width `n : Nat` (including `n = 32`!) and EVERY 5-tuple of bit-masks
`(ma, mb, mc, md; mg)`, `corr4Int n ma mb mc md mg` equals the exact `16^n`-term
Walsh–Hadamard sum `directWalsh4 n ma mb mc md mg 0`! -/
theorem corr4Int_eq_directWalsh4 (n : Nat) (ma mb mc md mg : Word) :
    corr4Int n ma mb mc md mg = directWalsh4 n ma mb mc md mg 0 := by
  rw [corr4Int_eq_back0]
  have hgen : ∀ (m lo : Nat) (u1 u2 u3 u4 ug : Word) (cin : Fin 4),
      (∀ k, k < m →
        u1.getLsbD k = ma.getLsbD (lo + k) ∧ u2.getLsbD k = mb.getLsbD (lo + k) ∧
        u3.getLsbD k = mc.getLsbD (lo + k) ∧ u4.getLsbD k = md.getLsbD (lo + k) ∧
        ug.getLsbD k = mg.getLsbD (lo + k)) →
      corr4Back ma mb mc md mg lo m (fun _ => 1) cin = directWalsh4 m u1 u2 u3 u4 ug cin := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _ _; rfl
    | succ k ih =>
      intro lo u1 u2 u3 u4 ug cin hshift
      have h0 := hshift 0 (Nat.zero_lt_succ k)
      simp only [Nat.add_zero] at h0
      have hsub : ∀ j, j < k →
          (u1 >>> 1).getLsbD j = ma.getLsbD (lo + 1 + j) ∧
          (u2 >>> 1).getLsbD j = mb.getLsbD (lo + 1 + j) ∧
          (u3 >>> 1).getLsbD j = mc.getLsbD (lo + 1 + j) ∧
          (u4 >>> 1).getLsbD j = md.getLsbD (lo + 1 + j) ∧
          (ug >>> 1).getLsbD j = mg.getLsbD (lo + 1 + j) := by
        intro j hj
        have h' := hshift (j + 1) (by omega)
        simp only [BitVec.getLsbD_ushiftRight, show 1 + j = j + 1 by omega,
          show lo + 1 + j = lo + (j + 1) by omega]
        exact h'
      have hih : ∀ cout : Fin 4,
          corr4Back ma mb mc md mg (lo + 1) k (fun _ => 1) cout =
            directWalsh4 k (u1 >>> 1) (u2 >>> 1) (u3 >>> 1) (u4 >>> 1) (ug >>> 1) cout :=
        fun cout => ih (lo + 1) (u1 >>> 1) (u2 >>> 1) (u3 >>> 1) (u4 >>> 1) (ug >>> 1) cout hsub
      simp only [corr4Back, directWalsh4, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2]
      have hlin : ∀ (b1 b2 b3 b4 bg : Bool) (c : Fin 4) (w : Fin 4 → Int),
          matVec4 (M4 b1 b2 b3 b4 bg) w c =
            (List.range 16).foldl (fun acc bits =>
              let a := bits.testBit 0; let b := bits.testBit 1
              let cc := bits.testBit 2; let d := bits.testBit 3
              let tot := b2n a + b2n b + b2n cc + b2n d + c.val
              let s := (tot % 2 == 1)
              let cout : Fin 4 := ⟨tot / 2, sum4_cin_div2_lt_4 a b cc d c⟩
              let par := (b1 && a) ^^ (b2 && b) ^^ (b3 && cc) ^^ (b4 && d) ^^ (bg && s)
              acc + walshSign par * w cout) 0 := by
        intro b1 b2 b3 b4 bg c w
        have hfold_lin : ∀ (l : List Nat) (init0 init1 init2 init3 : Int),
            (l.foldl (fun acc bits =>
              let a := bits.testBit 0; let b := bits.testBit 1
              let cc := bits.testBit 2; let d := bits.testBit 3
              let tot := b2n a + b2n b + b2n cc + b2n d + c.val
              let s := (tot % 2 == 1)
              let cout : Fin 4 := ⟨tot / 2, sum4_cin_div2_lt_4 a b cc d c⟩
              let par := (b1 && a) ^^ (b2 && b) ^^ (b3 && cc) ^^ (b4 && d) ^^ (bg && s)
              acc + walshSign par * w cout) (init0 * w 0 + init1 * w 1 + init2 * w 2 + init3 * w 3)) =
            (l.foldl (fun acc bits =>
              let a := bits.testBit 0; let b := bits.testBit 1
              let cc := bits.testBit 2; let d := bits.testBit 3
              let tot := b2n a + b2n b + b2n cc + b2n d + c.val
              if tot / 2 = 0 then
                let s := (tot % 2 == 1)
                let par := (b1 && a) ^^ (b2 && b) ^^ (b3 && cc) ^^ (b4 && d) ^^ (bg && s)
                acc + walshSign par
              else acc) init0) * w 0 +
            (l.foldl (fun acc bits =>
              let a := bits.testBit 0; let b := bits.testBit 1
              let cc := bits.testBit 2; let d := bits.testBit 3
              let tot := b2n a + b2n b + b2n cc + b2n d + c.val
              if tot / 2 = 1 then
                let s := (tot % 2 == 1)
                let par := (b1 && a) ^^ (b2 && b) ^^ (b3 && cc) ^^ (b4 && d) ^^ (bg && s)
                acc + walshSign par
              else acc) init1) * w 1 +
            (l.foldl (fun acc bits =>
              let a := bits.testBit 0; let b := bits.testBit 1
              let cc := bits.testBit 2; let d := bits.testBit 3
              let tot := b2n a + b2n b + b2n cc + b2n d + c.val
              if tot / 2 = 2 then
                let s := (tot % 2 == 1)
                let par := (b1 && a) ^^ (b2 && b) ^^ (b3 && cc) ^^ (b4 && d) ^^ (bg && s)
                acc + walshSign par
              else acc) init2) * w 2 +
            (l.foldl (fun acc bits =>
              let a := bits.testBit 0; let b := bits.testBit 1
              let cc := bits.testBit 2; let d := bits.testBit 3
              let tot := b2n a + b2n b + b2n cc + b2n d + c.val
              if tot / 2 = 3 then
                let s := (tot % 2 == 1)
                let par := (b1 && a) ^^ (b2 && b) ^^ (b3 && cc) ^^ (b4 && d) ^^ (bg && s)
                acc + walshSign par
              else acc) init3) * w 3 := by
          intro l
          induction l with
          | nil => intro i0 i1 i2 i3; rfl
          | cons hd tl ihtl =>
            intro i0 i1 i2 i3
            simp only [List.foldl_cons]
            let tot := b2n (hd.testBit 0) + b2n (hd.testBit 1) +
                       b2n (hd.testBit 2) + b2n (hd.testBit 3) + c.val
            have htot_lt : tot / 2 < 4 :=
              sum4_cin_div2_lt_4 (hd.testBit 0) (hd.testBit 1) (hd.testBit 2) (hd.testBit 3) c
            have hcases : tot / 2 = 0 ∨ tot / 2 = 1 ∨ tot / 2 = 2 ∨ tot / 2 = 3 := by omega
            rcases hcases with hq | hq | hq | hq
            · have hq' : (b2n (hd.testBit 0) + b2n (hd.testBit 1) + b2n (hd.testBit 2) +
                b2n (hd.testBit 3) + c.val) / 2 = 0 := hq
              simp only [hq', ↓reduceIte, show ¬(0 = 1) by decide, show ¬(0 = 2) by decide,
                show ¬(0 = 3) by decide]
              rw [← ihtl]
              congr 1; simp only [Int.add_mul]
              change _ + _ * w 0 = _
              omega
            · have hq' : (b2n (hd.testBit 0) + b2n (hd.testBit 1) + b2n (hd.testBit 2) +
                b2n (hd.testBit 3) + c.val) / 2 = 1 := hq
              simp only [hq', ↓reduceIte, show ¬(1 = 0) by decide, show ¬(1 = 2) by decide,
                show ¬(1 = 3) by decide]
              rw [← ihtl]
              congr 1; simp only [Int.add_mul]
              change _ + _ * w 1 = _
              omega
            · have hq' : (b2n (hd.testBit 0) + b2n (hd.testBit 1) + b2n (hd.testBit 2) +
                b2n (hd.testBit 3) + c.val) / 2 = 2 := hq
              simp only [hq', ↓reduceIte, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide,
                show ¬(2 = 3) by decide]
              rw [← ihtl]
              congr 1; simp only [Int.add_mul]
              change _ + _ * w 2 = _
              omega
            · have hq' : (b2n (hd.testBit 0) + b2n (hd.testBit 1) + b2n (hd.testBit 2) +
                b2n (hd.testBit 3) + c.val) / 2 = 3 := hq
              simp only [hq', ↓reduceIte, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide,
                show ¬(3 = 2) by decide]
              rw [← ihtl]
              congr 1; simp only [Int.add_mul]
              change _ + _ * w 3 = _
              omega
        have h := (hfold_lin (List.range 16) 0 0 0 0).symm
        simp only [Int.zero_mul, Int.add_zero] at h
        exact h
      have hvec_eq : corr4Back ma mb mc md mg (lo + 1) k (fun _ => 1) =
          directWalsh4 k (u1 >>> 1) (u2 >>> 1) (u3 >>> 1) (u4 >>> 1) (ug >>> 1) := funext hih
      rw [hvec_eq]
      exact hlin ..
  exact hgen n 0 ma mb mc md mg 0 (fun k _ => by simp)

/-- The `4 × 4` unmasked carry Markov transition matrix `P4 = 16 · P` of 4-term addition. -/
def P4 : Fin 4 → Fin 4 → Int := M4 false false false false false

/-- Alternating carry-parity vector `(+1, -1, +1, -1)`. -/
def altVec4 : Fin 4 → Int := fun c => if c.val % 2 = 0 then 1 else -1

/-- **Theorem 3A — Exact `4 × 4` Carry-Chain Markov Spectrum & Stationary Distribution**:
For `P4 = 16 · P` (the exact carry transition matrix of `a + b + c + d`):
1. Every row sums to `16` (stochastic matrix `P = P4 / 16`).
2. Unique stationary left eigenvector **`π = (1, 11, 11, 1) / 24`** (`vecMat4 π P4 = 16 • π`).
3. Complete exact rational eigensystem **`λ ∈ {1, 1/2, 1/4, 1/8}`** (scaled `16, 8, 4, 2`):
   - `λ = 1`: `(1, 1, 1, 1)`
   - `λ = 1/2`: `(3, 1, -1, -3)`
   - `λ = 1/4`: `(-11, 1, 1, -11)`
   - `λ = 1/8`: `(-3, 1, -1, 3)`! -/
theorem carry4_markov_exact_spectrum :
    let pi : Fin 4 → Int := fun c => match c.val with | 0 => 1 | 1 => 11 | 2 => 11 | _ => 1
    let e1 : Fin 4 → Int := fun _ => 1
    let e2 : Fin 4 → Int := fun c => match c.val with | 0 => 3 | 1 => 1 | 2 => -1 | _ => -3
    let e3 : Fin 4 → Int := fun c => match c.val with | 0 => -11 | 1 => 1 | 2 => 1 | _ => -11
    let e4 : Fin 4 → Int := fun c => match c.val with | 0 => -3 | 1 => 1 | 2 => -1 | _ => 3
    (∀ i : Fin 4, matVec4 P4 e1 i = 16 * e1 i) ∧
    (∀ j : Fin 4, vecMat4 pi P4 j = 16 * pi j) ∧
    (∀ i : Fin 4, matVec4 P4 e2 i = 8 * e2 i) ∧
    (∀ i : Fin 4, matVec4 P4 e3 i = 4 * e3 i) ∧
    (∀ i : Fin 4, matVec4 P4 e4 i = 2 * e4 i) := by
  decide

private theorem matVec4_add (M : Fin 4 → Fin 4 → Int) (u v : Fin 4 → Int) (i : Fin 4) :
    matVec4 M (fun c => u c + v c) i = matVec4 M u i + matVec4 M v i := by
  unfold matVec4; simp only [Int.mul_add]; omega

private theorem matVec4_scale (M : Fin 4 → Fin 4 → Int) (s : Int) (u : Fin 4 → Int) (i : Fin 4) :
    matVec4 M (fun c => s * u c) i = s * matVec4 M u i := by
  unfold matVec4
  simp only [Int.mul_add]
  have h1 : ∀ a b : Int, a * (s * b) = s * (a * b) := fun a b => by
    rw [← Int.mul_assoc, Int.mul_comm a s, Int.mul_assoc]
  rw [h1, h1, h1, h1]

private theorem P4_iter_eigenvector (lam : Int) (v : Fin 4 → Int)
    (heig : ∀ i : Fin 4, matVec4 P4 v i = lam * v i) :
    ∀ (k : Nat) (i : Fin 4),
      corr4Back 0#32 0#32 0#32 0#32 0#32 0 k v i = lam ^ k * v i := by
  have hgen : ∀ (k lo : Nat) (i : Fin 4),
      corr4Back 0#32 0#32 0#32 0#32 0#32 lo k v i = lam ^ k * v i := by
    intro k
    induction k with
    | zero => intro lo i; simp [corr4Back]
    | succ m ih =>
      intro lo i
      simp only [corr4Back, BitVec.getLsbD_zero]
      have hvec : corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) m v = fun c => lam ^ m * v c :=
        funext (ih (lo + 1))
      rw [hvec]
      change matVec4 P4 (fun c => lam ^ m * v c) i = lam ^ (m + 1) * v i
      rw [matVec4_scale, heig i, ← Int.mul_assoc, Int.pow_succ]
  intro k i
  exact hgen k 0 i

private theorem corr4Back_eq_of_masks_agree (lo len : Nat)
    (a1 b1 c1 d1 g1 a2 b2 c2 d2 g2 : Word) (w : Fin 4 → Int)
    (h : ∀ j, lo ≤ j → j < lo + len →
      a1.getLsbD j = a2.getLsbD j ∧ b1.getLsbD j = b2.getLsbD j ∧
      c1.getLsbD j = c2.getLsbD j ∧ d1.getLsbD j = d2.getLsbD j ∧
      g1.getLsbD j = g2.getLsbD j) :
    corr4Back a1 b1 c1 d1 g1 lo len w = corr4Back a2 b2 c2 d2 g2 lo len w := by
  induction len generalizing lo with
  | zero => rfl
  | succ m ih =>
    simp only [corr4Back]
    have h0 := h lo (Nat.le_refl lo) (by omega)
    rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2]
    congr 1
    exact ih (lo + 1) (fun j hj1 hj2 => h j (by omega) (by omega))

/-- **Theorem 3B — Exact Closed-Form 1-Bit Carry-Parity Linear Hull (`C_4 = -(1/2)^k + 2·(1/8)^k`)**:
For EVERY bit position `k < 32` (with `m = 1#32 <<< k`), the exact 32-bit 4-addition linear hull
satisfies:
`corr4Int 32 m m m m m = 16 ^ (32 - k) * (-8 ^ k + 2 * 2 ^ k)`
(i.e. `C_4(2^k, 2^k, 2^k, 2^k; 2^k) = -(1/2)^k + 2 · (1/8)^k`),
exhibiting exact **`2^{2k - 1} - 1`× linear-hull amplification** over the naive 3-addition
piling-up estimate `2^{-3k}` (`2×` at `k = 1`, `14×` at `k = 2`, `62×` at `k = 3`, `≈ 2^{61}×` at `k = 31`!)! -/
theorem corr4_1bit_carry_parity_exact (k : Nat) (hk : k < 32) :
    let m : Word := (1#32 : Word) <<< k
    corr4Int 32 m m m m m = (16 : Int) ^ (32 - k) * (-(8 : Int) ^ k + 2 * (2 : Int) ^ k) := by
  intro m
  rw [corr4Int_eq_back0]
  -- Split `corr4Back m ... 0 32 (fun _ => 1)` at `k` and `k + 1`!
  have hsplit : ∀ (lo a b : Nat) (w : Fin 4 → Int),
      corr4Back m m m m m lo (a + b) w =
        corr4Back m m m m m lo a (corr4Back m m m m m (lo + a) b w) := by
    intro lo a
    induction a generalizing lo with
    | zero => intro b w; simp [corr4Back]
    | succ a ih =>
      intro b w
      rw [Nat.succ_add]
      simp only [corr4Back]
      rw [ih (lo + 1) b w, show lo + 1 + a = lo + (a + 1) by omega]
  have h32 : (32 : Nat) = k + (1 + (31 - k)) := by omega
  rw [h32, hsplit 0 k (1 + (31 - k)), Nat.zero_add, hsplit k 1 (31 - k)]
  -- Above bit `k` (`lo = k + 1`, `len = 31 - k`), mask `m` is all zero, so `corr4Back = 16^(31-k) • ones`!
  have hhi_eq : corr4Back m m m m m (k + 1) (31 - k) (fun _ => 1) =
      fun _ => (16 : Int) ^ (31 - k) := by
    rw [corr4Back_eq_of_masks_agree (k + 1) (31 - k) m m m m m 0#32 0#32 0#32 0#32 0#32 (fun _ => 1)
      (fun j hj1 hj2 => by
        have hmj : m.getLsbD j = false := by
          dsimp only [m]; rw [getLsbD_one_shl k j hk (by omega)]; simp [show j ≠ k by omega]
        simp [hmj])]
    have hlo_indep : ∀ (len lo1 lo2 : Nat) (w : Fin 4 → Int),
        corr4Back 0#32 0#32 0#32 0#32 0#32 lo1 len w =
          corr4Back 0#32 0#32 0#32 0#32 0#32 lo2 len w := by
      intro len
      induction len with
      | zero => intro _ _ _; rfl
      | succ n ihn =>
        intro lo1 lo2 w; simp only [corr4Back, BitVec.getLsbD_zero]; rw [ihn (lo1 + 1) (lo2 + 1) w]
    rw [hlo_indep (31 - k) (k + 1) 0 (fun _ => 1)]
    funext i
    simpa using P4_iter_eigenvector 16 (fun _ => 1) carry4_markov_exact_spectrum.1 (31 - k) i
  rw [hhi_eq]
  -- At bit `k`, `m.getLsbD k = true`, and `matVec4 (M4 true true true true true) ones = 16 • altVec4`!
  have hmid : corr4Back m m m m m k 1 (fun _ => (16 : Int) ^ (31 - k)) =
      fun c => (16 : Int) ^ (32 - k) * altVec4 c := by
    have hmk : m.getLsbD k = true := by
      dsimp only [m]; rw [getLsbD_one_shl k k hk hk]; simp
    have hm_alt : ∀ c : Fin 4, matVec4 (M4 true true true true true) (fun _ => 1) c = 16 * altVec4 c := by
      decide
    funext c
    simp only [corr4Back, hmk]
    have hsc : (fun _ : Fin 4 => (16 : Int) ^ (31 - k)) = fun _ => (16 : Int) ^ (31 - k) * 1 := by
      funext _; simp
    rw [hsc, matVec4_scale, hm_alt c, ← Int.mul_assoc,
        show (32 - k : Nat) = (31 - k) + 1 by omega, Int.pow_succ]
  rw [hmid]
  -- Below bit `k` (`0 .. k-1`), mask `m` is all zero!
  rw [corr4Back_eq_of_masks_agree 0 k m m m m m 0#32 0#32 0#32 0#32 0#32 _
    (fun j hj1 hj2 => by
      have hmj : m.getLsbD j = false := by
        dsimp only [m]; rw [getLsbD_one_shl k j hk (by omega)]; simp [show j ≠ k by omega]
      simp [hmj])]
  -- Decompose `3 * altVec4 = -e2 + (-2) * e4` in the antisymmetric eigenbasis of `P4`!
  let e2 : Fin 4 → Int := fun c => match c.val with | 0 => 3 | 1 => 1 | 2 => -1 | _ => -3
  let e4 : Fin 4 → Int := fun c => match c.val with | 0 => -3 | 1 => 1 | 2 => -1 | _ => 3
  have hdecomp : ∀ c : Fin 4, 3 * altVec4 c = (-1) * e2 c + (-2) * e4 c := by decide
  have hlin_back : ∀ (len : Nat) (s : Int) (u : Fin 4 → Int) (c : Fin 4),
      corr4Back 0#32 0#32 0#32 0#32 0#32 0 len (fun x => s * u x) c =
        s * corr4Back 0#32 0#32 0#32 0#32 0#32 0 len u c := by
    have hgen : ∀ (len lo : Nat) (s : Int) (u : Fin 4 → Int) (c : Fin 4),
        corr4Back 0#32 0#32 0#32 0#32 0#32 lo len (fun x => s * u x) c =
          s * corr4Back 0#32 0#32 0#32 0#32 0#32 lo len u c := by
      intro len
      induction len with
      | zero => intro _ _ _ _; rfl
      | succ n ihn =>
        intro lo s u c
        simp only [corr4Back, BitVec.getLsbD_zero]
        have hvec : corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n (fun x => s * u x) =
            fun x => s * corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n u x :=
          funext (ihn (lo + 1) s u)
        rw [hvec, matVec4_scale]
    intro len s u c; exact hgen len 0 s u c
  have hadd_back : ∀ (len : Nat) (u v : Fin 4 → Int) (c : Fin 4),
      corr4Back 0#32 0#32 0#32 0#32 0#32 0 len (fun x => u x + v x) c =
        corr4Back 0#32 0#32 0#32 0#32 0#32 0 len u c +
        corr4Back 0#32 0#32 0#32 0#32 0#32 0 len v c := by
    have hgen : ∀ (len lo : Nat) (u v : Fin 4 → Int) (c : Fin 4),
        corr4Back 0#32 0#32 0#32 0#32 0#32 lo len (fun x => u x + v x) c =
          corr4Back 0#32 0#32 0#32 0#32 0#32 lo len u c +
          corr4Back 0#32 0#32 0#32 0#32 0#32 lo len v c := by
      intro len
      induction len with
      | zero => intro _ _ _ _; rfl
      | succ n ihn =>
        intro lo u v c
        simp only [corr4Back, BitVec.getLsbD_zero]
        have hvec : corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n (fun x => u x + v x) =
            fun x => corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n u x +
                     corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n v x :=
          funext (ihn (lo + 1) u v)
        rw [hvec, matVec4_add]
    intro len u v c; exact hgen len 0 u v c
  have h3alt : 3 * corr4Back 0#32 0#32 0#32 0#32 0#32 0 k altVec4 0 =
      3 * (-(8 : Int) ^ k + 2 * (2 : Int) ^ k) := by
    rw [← hlin_back k 3 altVec4 0]
    have hfun : (fun x => 3 * altVec4 x) = fun x => (-1) * e2 x + (-2) * e4 x := funext hdecomp
    rw [hfun, hadd_back k _ _ 0, hlin_back k (-1) e2 0, hlin_back k (-2) e4 0,
        P4_iter_eigenvector 8 e2 carry4_markov_exact_spectrum.2.2.1 k 0,
        P4_iter_eigenvector 2 e4 carry4_markov_exact_spectrum.2.2.2.2 k 0]
    have he20 : e2 0 = 3 := rfl
    have he40 : e4 0 = -3 := rfl
    rw [he20, he40]
    omega
  have halt0 : corr4Back 0#32 0#32 0#32 0#32 0#32 0 k altVec4 0 = -(8 : Int) ^ k + 2 * (2 : Int) ^ k := by
    omega
  rw [hlin_back k ((16 : Int) ^ (32 - k)) altVec4 0, halt0, ← h32]

/-- **Theorem 3C — Exact Non-Decaying Adjacent-Bit Linear Hull (`C_4 → 5/24` as `k → 31`)**:
For EVERY bit position `k` with `1 ≤ k < 32` (`m = 1#32 <<< k`, `g = m ^^^ (1#32 <<< (k - 1))`):
`24 * corr4Int 32 m m m m g = 16 ^ (32 - k) * (5 * 16 ^ k - 44 * 4 ^ k)`
(i.e. `C_4(2^k, 2^k, 2^k, 2^k; 2^k + 2^{k-1}) = 5/24 - (11/24) · (1/4)^{k - 1}`)!
Unlike 1-bit carry-parity masks, this exact 4-addition hull **NEVER decays as `k → 31`**,
converging monotonically to **`+5/24 ≈ 0.20833`** and beating the naive 3-addition single-trail
ceiling `1/8 = 3/24` by **`5/3 ×` in correlation (`25/9 ≈ 2.78 ×` in correlation potential `C^2`)**
for EVERY `k ≥ 4`! -/
theorem corr4_adjacent_bit_nondecaying_hull_exact (k : Nat) (hk1 : 1 ≤ k) (hk32 : k < 32) :
    let m : Word := (1#32 : Word) <<< k
    let g : Word := ((1#32 : Word) <<< k) ^^^ ((1#32 : Word) <<< (k - 1))
    24 * corr4Int 32 m m m m g =
      (16 : Int) ^ (32 - k) * (5 * (16 : Int) ^ k - 44 * (4 : Int) ^ k) := by
  intro m g
  rw [corr4Int_eq_back0]
  have hsplit : ∀ (lo a b : Nat) (w : Fin 4 → Int),
      corr4Back m m m m g lo (a + b) w =
        corr4Back m m m m g lo a (corr4Back m m m m g (lo + a) b w) := by
    intro lo a
    induction a generalizing lo with
    | zero => intro b w; simp [corr4Back]
    | succ a ih =>
      intro b w
      rw [Nat.succ_add]
      simp only [corr4Back]
      rw [ih (lo + 1) b w, show lo + 1 + a = lo + (a + 1) by omega]
  have h32 : (32 : Nat) = (k - 1) + (1 + (1 + (31 - k))) := by omega
  have hsplit32 : corr4Back m m m m g 0 32 (fun _ => 1) 0 =
      corr4Back m m m m g 0 (k - 1)
        (corr4Back m m m m g (k - 1) 1
          (corr4Back m m m m g k 1
            (corr4Back m m m m g (k + 1) (31 - k) (fun _ => 1)))) 0 := by
    rw [h32, hsplit 0 (k - 1) _, Nat.zero_add, hsplit (k - 1) 1 _,
        show k - 1 + 1 = k by omega, hsplit k 1 (31 - k)]
  rw [hsplit32]
  -- Above bit `k`: both `m` and `g` are zero!
  have hlo_indep : ∀ (len lo1 lo2 : Nat) (w : Fin 4 → Int),
      corr4Back 0#32 0#32 0#32 0#32 0#32 lo1 len w =
        corr4Back 0#32 0#32 0#32 0#32 0#32 lo2 len w := by
    intro len
    induction len with
    | zero => intro _ _ _; rfl
    | succ n ihn =>
      intro lo1 lo2 w; simp only [corr4Back, BitVec.getLsbD_zero]; rw [ihn (lo1 + 1) (lo2 + 1) w]
  have hhi_eq : corr4Back m m m m g (k + 1) (31 - k) (fun _ => 1) =
      fun _ => (16 : Int) ^ (31 - k) := by
    rw [corr4Back_eq_of_masks_agree (k + 1) (31 - k) m m m m g 0#32 0#32 0#32 0#32 0#32 (fun _ => 1)
      (fun j hj1 hj2 => by
        have hmj : m.getLsbD j = false := by
          dsimp only [m]; rw [getLsbD_one_shl k j hk32 (by omega)]; simp [show j ≠ k by omega]
        have hgj : g.getLsbD j = false := by
          dsimp only [g]
          rw [BitVec.getLsbD_xor, getLsbD_one_shl k j hk32 (by omega),
              getLsbD_one_shl (k - 1) j (by omega) (by omega)]
          simp [show j ≠ k by omega, show j ≠ k - 1 by omega]
        simp [hmj, hgj])]
    rw [hlo_indep (31 - k) (k + 1) 0]
    funext i
    simpa using P4_iter_eigenvector 16 (fun _ => 1) carry4_markov_exact_spectrum.1 (31 - k) i
  rw [hhi_eq]
  -- At bit `k`: `m_k = true`, `g_k = true` → `16^(32 - k) • altVec4`!
  have hbitk : corr4Back m m m m g k 1 (fun _ => (16 : Int) ^ (31 - k)) =
      fun c => (16 : Int) ^ (32 - k) * altVec4 c := by
    have hmk : m.getLsbD k = true := by dsimp only [m]; rw [getLsbD_one_shl k k hk32 hk32]; simp
    have hgk : g.getLsbD k = true := by
      dsimp only [g]; rw [BitVec.getLsbD_xor, getLsbD_one_shl k k hk32 hk32,
        getLsbD_one_shl (k - 1) k (by omega) hk32]
      simp [show k ≠ k - 1 by omega]
    have hm_alt : ∀ c : Fin 4, matVec4 (M4 true true true true true) (fun _ => 1) c = 16 * altVec4 c := by
      decide
    funext c
    simp only [corr4Back, hmk, hgk]
    have hsc : (fun _ : Fin 4 => (16 : Int) ^ (31 - k)) = fun _ => (16 : Int) ^ (31 - k) * 1 := by
      funext _; simp
    rw [hsc, matVec4_scale, hm_alt c, ← Int.mul_assoc,
        show (32 - k : Nat) = (31 - k) + 1 by omega, Int.pow_succ]
  rw [hbitk]
  -- At bit `k - 1`: `m_{k-1} = false`, `g_{k-1} = true` → symmetric response `r = (-4, +4, +4, -4)`!
  let resp : Fin 4 → Int := fun c => match c.val with | 0 => -4 | 1 => 4 | 2 => 4 | _ => -4
  have hbitkm1 : corr4Back m m m m g (k - 1) 1 (fun c => (16 : Int) ^ (32 - k) * altVec4 c) =
      fun c => (16 : Int) ^ (32 - k) * resp c := by
    have hm1 : m.getLsbD (k - 1) = false := by
      dsimp only [m]; rw [getLsbD_one_shl k (k - 1) hk32 (by omega)]; simp [show k - 1 ≠ k by omega]
    have hg1 : g.getLsbD (k - 1) = true := by
      dsimp only [g]
      rw [BitVec.getLsbD_xor, getLsbD_one_shl k (k - 1) hk32 (by omega),
          getLsbD_one_shl (k - 1) (k - 1) (by omega) (by omega)]
      simp [show k - 1 ≠ k by omega]
    have hresp : ∀ c : Fin 4, matVec4 (M4 false false false false true) altVec4 c = resp c := by
      decide
    funext c
    simp only [corr4Back, hm1, hg1]
    rw [matVec4_scale, hresp c]
  rw [hbitkm1]
  -- Below bit `k - 1`: both `m` and `g` are zero!
  rw [corr4Back_eq_of_masks_agree 0 (k - 1) m m m m g 0#32 0#32 0#32 0#32 0#32 _
    (fun j hj1 hj2 => by
      have hmj : m.getLsbD j = false := by
        dsimp only [m]; rw [getLsbD_one_shl k j hk32 (by omega)]; simp [show j ≠ k by omega]
      have hgj : g.getLsbD j = false := by
        dsimp only [g]
        rw [BitVec.getLsbD_xor, getLsbD_one_shl k j hk32 (by omega),
            getLsbD_one_shl (k - 1) j (by omega) (by omega)]
        simp [show j ≠ k by omega, show j ≠ k - 1 by omega]
      simp [hmj, hgj])]
  -- Decompose `3 * resp = 10 * e1 + 1 * e3` in the symmetric eigenbasis (`λ = 16, 4`) of `P4`!
  let e1 : Fin 4 → Int := fun _ => 1
  let e3 : Fin 4 → Int := fun c => match c.val with | 0 => -11 | 1 => 1 | 2 => 1 | _ => -11
  have hdecomp : ∀ c : Fin 4, 24 * resp c = 80 * e1 c + 16 * e3 c := by decide
  have hlin_back : ∀ (len : Nat) (s : Int) (u : Fin 4 → Int) (c : Fin 4),
      corr4Back 0#32 0#32 0#32 0#32 0#32 0 len (fun x => s * u x) c =
        s * corr4Back 0#32 0#32 0#32 0#32 0#32 0 len u c := by
    have hgen : ∀ (len lo : Nat) (s : Int) (u : Fin 4 → Int) (c : Fin 4),
        corr4Back 0#32 0#32 0#32 0#32 0#32 lo len (fun x => s * u x) c =
          s * corr4Back 0#32 0#32 0#32 0#32 0#32 lo len u c := by
      intro len
      induction len with
      | zero => intro _ _ _ _; rfl
      | succ n ihn =>
        intro lo s u c
        simp only [corr4Back, BitVec.getLsbD_zero]
        have hvec : corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n (fun x => s * u x) =
            fun x => s * corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n u x :=
          funext (ihn (lo + 1) s u)
        rw [hvec, matVec4_scale]
    intro len s u c; exact hgen len 0 s u c
  have hadd_back : ∀ (len : Nat) (u v : Fin 4 → Int) (c : Fin 4),
      corr4Back 0#32 0#32 0#32 0#32 0#32 0 len (fun x => u x + v x) c =
        corr4Back 0#32 0#32 0#32 0#32 0#32 0 len u c +
        corr4Back 0#32 0#32 0#32 0#32 0#32 0 len v c := by
    have hgen : ∀ (len lo : Nat) (u v : Fin 4 → Int) (c : Fin 4),
        corr4Back 0#32 0#32 0#32 0#32 0#32 lo len (fun x => u x + v x) c =
          corr4Back 0#32 0#32 0#32 0#32 0#32 lo len u c +
          corr4Back 0#32 0#32 0#32 0#32 0#32 lo len v c := by
      intro len
      induction len with
      | zero => intro _ _ _ _; rfl
      | succ n ihn =>
        intro lo u v c
        simp only [corr4Back, BitVec.getLsbD_zero]
        have hvec : corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n (fun x => u x + v x) =
            fun x => corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n u x +
                     corr4Back 0#32 0#32 0#32 0#32 0#32 (lo + 1) n v x :=
          funext (ihn (lo + 1) u v)
        rw [hvec, matVec4_add]
    intro len u v c; exact hgen len 0 u v c
  have h24 : 24 * corr4Back 0#32 0#32 0#32 0#32 0#32 0 (k - 1) resp 0 =
      5 * (16 : Int) ^ k - 44 * (4 : Int) ^ k := by
    rw [← hlin_back (k - 1) 24 resp 0]
    have hfun : (fun x => 24 * resp x) = fun x => 80 * e1 x + 16 * e3 x := funext hdecomp
    rw [hfun, hadd_back (k - 1) _ _ 0, hlin_back (k - 1) 80 e1 0, hlin_back (k - 1) 16 e3 0,
        P4_iter_eigenvector 16 e1 carry4_markov_exact_spectrum.1 (k - 1) 0,
        P4_iter_eigenvector 4 e3 carry4_markov_exact_spectrum.2.2.2.1 (k - 1) 0]
    have he10 : e1 0 = 1 := rfl
    have he30 : e3 0 = -11 := rfl
    rw [he10, he30]
    have hk16 : (16 : Int) ^ k = (16 : Int) ^ (k - 1) * 16 := by
      rw [← Int.pow_succ]; congr 1; omega
    have hk4 : (4 : Int) ^ k = (4 : Int) ^ (k - 1) * 4 := by
      rw [← Int.pow_succ]; congr 1; omega
    rw [hk16, hk4]
    omega
  rw [hlin_back (k - 1) ((16 : Int) ^ (32 - k)) resp 0]
  have hmul : 24 * ((16 : Int) ^ (32 - k) * corr4Back 0#32 0#32 0#32 0#32 0#32 0 (k - 1) resp 0) =
      (16 : Int) ^ (32 - k) * (24 * corr4Back 0#32 0#32 0#32 0#32 0#32 0 (k - 1) resp 0) := by
    rw [← Int.mul_assoc, Int.mul_comm 24 _, Int.mul_assoc]
  rw [hmul, h24]

/-- **Theorem 3D — Universal 4-Addition Linear-Hull Ceiling (`|C_4| ≤ 1/4` for ALL `2^{160}` Masks Touching Any Bit `≥ 1`)**:
1. **128-Entry Bent Carry Lemma**: for ALL `32` bit-mask combinations `(ma, mb, mc, md, mg) ∈ Bool^5`
   and ALL `4` carry states `cin : Fin 4`, `|matVec4 (M4 ma mb mc md mg) altVec4 cin| = 4` (EXACTLY `1/4`!).
2. **Row `L_1`-Norm Contraction**: for ALL `32` bit-mask combinations and ALL `cin : Fin 4`,
   `∑_{cout} |M4 ... cin cout| ≤ 16`.
3. **Universal Ceiling (Sharp!)**: For EVERY 5-tuple `(ma, mb, mc, md, mg : Word)` where output
   mask `mg` touches ANY bit `≥ 1` (`mg &&& 0xfffffffe#32 ≠ 0#32`), the EXACT 32-bit 4-addition
   linear hull satisfies:
   **`4 * (corr4Int 32 ma mb mc md mg).natAbs ≤ 16 ^ 32`** (i.e. **`|C_4| ≤ 1/4`**!),
   attained sharply at bit 1 (`m = 2#32`, `4 * |corr4Int 32 2 2 2 2 2| = 16 ^ 32`)! -/
theorem corr4_universal_bent_ceiling :
    -- (1) Exact 128-entry Bent flat spectrum on top-carry parity:
    (∀ ma mb mc md mg : Bool, ∀ cin : Fin 4,
      (matVec4 (M4 ma mb mc md mg) altVec4 cin).natAbs = 4) ∧
    -- (2) Exact row L1-norm contraction (≤ 16):
    (∀ ma mb mc md mg : Bool, ∀ cin : Fin 4,
      (M4 ma mb mc md mg cin 0).natAbs + (M4 ma mb mc md mg cin 1).natAbs +
      (M4 ma mb mc md mg cin 2).natAbs + (M4 ma mb mc md mg cin 3).natAbs ≤ 16) ∧
    -- (3) Universal ceiling `|C_4| ≤ 1/4` across ALL 2^160 mask 5-tuples with `mg` touching bit ≥ 1:
    (∀ ma mb mc md mg : Word, (∃ m, 1 ≤ m ∧ m < 32 ∧ mg.getLsbD m = true) →
      4 * (corr4Int 32 ma mb mc md mg).natAbs ≤ 16 ^ 32) ∧
    -- (4) Sharpness witness at bit 1 (`|C_4(2,2,2,2;2)| = 1/4`):
    4 * (corr4Int 32 2#32 2#32 2#32 2#32 2#32).natAbs = 16 ^ 32 := by
  have h128 : ∀ ma mb mc md mg : Bool, ∀ cin : Fin 4,
      (matVec4 (M4 ma mb mc md mg) altVec4 cin).natAbs = 4 := by decide
  have hl1 : ∀ ma mb mc md mg : Bool, ∀ cin : Fin 4,
      (M4 ma mb mc md mg cin 0).natAbs + (M4 ma mb mc md mg cin 1).natAbs +
      (M4 ma mb mc md mg cin 2).natAbs + (M4 ma mb mc md mg cin 3).natAbs ≤ 16 := by decide
  have htop_zero : ∀ ma mb mc md : Bool,
      (∀ cin : Fin 4, matVec4 (M4 ma mb mc md false) (fun _ => 1) cin =
        if (!ma && !mb && !mc && !md) then 16 else 0) := by decide
  have htop_one : ∀ ma mb mc md : Bool,
      (∀ cin : Fin 4, matVec4 (M4 ma mb mc md true) (fun _ => 1) cin =
        if (ma && mb && mc && md) then 16 * altVec4 cin else 0) := by decide
  -- Contraction step: if `∀ c, (w c).natAbs ≤ B`, then `∀ c, (matVec4 M4 w c).natAbs ≤ 16 * B`!
  have hcontract : ∀ (ma mb mc md mg : Bool) (w : Fin 4 → Int) (B : Nat),
      (∀ c : Fin 4, (w c).natAbs ≤ B) →
      ∀ cin : Fin 4, (matVec4 (M4 ma mb mc md mg) w cin).natAbs ≤ 16 * B := by
    intro ma mb mc md mg w B hB cin
    unfold matVec4
    have htri : ∀ a b : Int, (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le
    have h1 := htri (M4 ma mb mc md mg cin 0 * w 0 + M4 ma mb mc md mg cin 1 * w 1 +
                     M4 ma mb mc md mg cin 2 * w 2) (M4 ma mb mc md mg cin 3 * w 3)
    have h2 := htri (M4 ma mb mc md mg cin 0 * w 0 + M4 ma mb mc md mg cin 1 * w 1)
                    (M4 ma mb mc md mg cin 2 * w 2)
    have h3 := htri (M4 ma mb mc md mg cin 0 * w 0) (M4 ma mb mc md mg cin 1 * w 1)
    simp only [Int.natAbs_mul] at h1 h2 h3
    have hb0 : (M4 ma mb mc md mg cin 0).natAbs * (w 0).natAbs ≤ (M4 ma mb mc md mg cin 0).natAbs * B :=
      Nat.mul_le_mul_left _ (hB 0)
    have hb1 : (M4 ma mb mc md mg cin 1).natAbs * (w 1).natAbs ≤ (M4 ma mb mc md mg cin 1).natAbs * B :=
      Nat.mul_le_mul_left _ (hB 1)
    have hb2 : (M4 ma mb mc md mg cin 2).natAbs * (w 2).natAbs ≤ (M4 ma mb mc md mg cin 2).natAbs * B :=
      Nat.mul_le_mul_left _ (hB 2)
    have hb3 : (M4 ma mb mc md mg cin 3).natAbs * (w 3).natAbs ≤ (M4 ma mb mc md mg cin 3).natAbs * B :=
      Nat.mul_le_mul_left _ (hB 3)
    have hsum_le :
        ((M4 ma mb mc md mg cin 0).natAbs + (M4 ma mb mc md mg cin 1).natAbs +
         (M4 ma mb mc md mg cin 2).natAbs + (M4 ma mb mc md mg cin 3).natAbs) * B ≤ 16 * B :=
      Nat.mul_le_mul_right B (hl1 ma mb mc md mg cin)
    have hdist :
        ((M4 ma mb mc md mg cin 0).natAbs + (M4 ma mb mc md mg cin 1).natAbs +
         (M4 ma mb mc md mg cin 2).natAbs + (M4 ma mb mc md mg cin 3).natAbs) * B =
        (M4 ma mb mc md mg cin 0).natAbs * B + (M4 ma mb mc md mg cin 1).natAbs * B +
        (M4 ma mb mc md mg cin 2).natAbs * B + (M4 ma mb mc md mg cin 3).natAbs * B := by
      simp only [Nat.add_mul]
    omega
  have hcontract_iter : ∀ (ma mb mc md mg : Word) (lo len : Nat) (w : Fin 4 → Int) (B : Nat),
      (∀ c : Fin 4, (w c).natAbs ≤ B) →
      ∀ cin : Fin 4, (corr4Back ma mb mc md mg lo len w cin).natAbs ≤ 16 ^ len * B := by
    intro ma mb mc md mg lo len
    induction len generalizing lo with
    | zero => intro w B hB cin; simpa [corr4Back] using hB cin
    | succ n ih =>
      intro w B hB cin
      simp only [corr4Back]
      have hsub := ih (lo + 1) w B hB
      have hstep := hcontract (ma.getLsbD lo) (mb.getLsbD lo) (mc.getLsbD lo) (md.getLsbD lo)
        (mg.getLsbD lo) (corr4Back ma mb mc md mg (lo + 1) n w) (16 ^ n * B) hsub cin
      have hpow : 16 * (16 ^ n * B) = 16 ^ (n + 1) * B := by
        rw [Nat.pow_succ, Nat.mul_comm (16 ^ n) 16, Nat.mul_assoc]
      omega
  -- Prove the universal bound by finding the HIGHEST active bit `m ≥ 1` of `mg`!
  have huniv : ∀ ma mb mc md mg : Word, (∃ m, 1 ≤ m ∧ m < 32 ∧ mg.getLsbD m = true) →
      4 * (corr4Int 32 ma mb mc md mg).natAbs ≤ 16 ^ 32 := by
    intro ma mb mc md mg hex
    -- Find the largest `m < 32` with `mg.getLsbD m = true` via finite scan!
    have hmax : ∃ m, 1 ≤ m ∧ m < 32 ∧ mg.getLsbD m = true ∧
        ∀ j, m < j → j < 32 → mg.getLsbD j = false := by
      have hrec : ∀ n, n ≤ 32 → (∃ m, 1 ≤ m ∧ m < n ∧ mg.getLsbD m = true) →
          ∃ m, 1 ≤ m ∧ m < n ∧ mg.getLsbD m = true ∧ ∀ j, m < j → j < n → mg.getLsbD j = false := by
        intro n
        induction n with
        | zero => intro _ ⟨m, _, hm, _⟩; omega
        | succ n ih =>
          intro hn hex'
          by_cases htop : 1 ≤ n ∧ mg.getLsbD n = true
          · exact ⟨n, htop.1, by omega, htop.2, fun j hj1 hj2 => by omega⟩
          · rcases hex' with ⟨m, hm1, hmn, hmg⟩
            have hlt : m < n := by
              by_cases heq : m = n
              · subst heq; exact absurd ⟨hm1, hmg⟩ htop
              · omega
            rcases ih (by omega) ⟨m, hm1, hlt, hmg⟩ with ⟨m', hm'1, hm'lt, hm'g, hm'hi⟩
            refine ⟨m', hm'1, by omega, hm'g, fun j hj1 hj2 => ?_⟩
            by_cases hjn : j = n
            · subst hjn
              cases hgn : mg.getLsbD j
              · rfl
              · exact absurd ⟨by omega, hgn⟩ htop
            · exact hm'hi j hj1 (by omega)
      exact hrec 32 (Nat.le_refl 32) hex
    rcases hmax with ⟨m, hm1, hm32, hmg_m, hmg_hi⟩
    rw [corr4Int_eq_back0]
    have hsplit : ∀ (lo a b : Nat) (w : Fin 4 → Int),
        corr4Back ma mb mc md mg lo (a + b) w =
          corr4Back ma mb mc md mg lo a (corr4Back ma mb mc md mg (lo + a) b w) := by
      intro lo a
      induction a generalizing lo with
      | zero => intro b w; simp [corr4Back]
      | succ a ih =>
        intro b w; rw [Nat.succ_add]; simp only [corr4Back]
        rw [ih (lo + 1) b w, show lo + 1 + a = lo + (a + 1) by omega]
    have h32 : (32 : Nat) = (m - 1) + (1 + (1 + (31 - m))) := by omega
    have hsplit32 : corr4Back ma mb mc md mg 0 32 (fun _ => 1) 0 =
        corr4Back ma mb mc md mg 0 (m - 1)
          (corr4Back ma mb mc md mg (m - 1) 1
            (corr4Back ma mb mc md mg m 1
              (corr4Back ma mb mc md mg (m + 1) (31 - m) (fun _ => 1)))) 0 := by
      rw [h32, hsplit 0 (m - 1) _, Nat.zero_add, hsplit (m - 1) 1 _,
          show m - 1 + 1 = m by omega, hsplit m 1 (31 - m)]
    rw [hsplit32]
    -- Above bit `m`: `mg` is all false, so `corr4Back (m+1) (31-m) ones` is either `0` or `16^(31-m) • ones`!
    have hhi_form : ∀ (lo len : Nat), lo + len ≤ 32 → (∀ j, lo ≤ j → j < lo + len → mg.getLsbD j = false) →
        (corr4Back ma mb mc md mg lo len (fun _ => 1) = fun _ => 0) ∨
        (corr4Back ma mb mc md mg lo len (fun _ => 1) = fun _ => (16 : Int) ^ len) := by
      intro lo len
      induction len generalizing lo with
      | zero => intro _ _; right; rfl
      | succ n ih =>
        intro hle hzero
        have hg0 := hzero lo (Nat.le_refl lo) (by omega)
        rcases ih (lo + 1) (by omega) (fun j hj1 hj2 => hzero j (by omega) (by omega)) with hz | h16
        · left; funext c; simp only [corr4Back, hz]; unfold matVec4; simp
        · simp only [corr4Back, h16, hg0]
          have hsc : (fun _ : Fin 4 => (16 : Int) ^ n) = fun _ => (16 : Int) ^ n * 1 := by funext _; simp
          by_cases hall0 : (!ma.getLsbD lo && !mb.getLsbD lo && !mc.getLsbD lo && !md.getLsbD lo) = true
          · right; funext c
            rw [hsc, matVec4_scale, htop_zero _ _ _ _ c, hall0]
            simp only [↓reduceIte, Int.pow_succ]
          · left; funext c
            rw [hsc, matVec4_scale, htop_zero _ _ _ _ c]
            simp [hall0]
    rcases hhi_form (m + 1) (31 - m) (by omega) (fun j hj1 hj2 => hmg_hi j (by omega) (by omega)) with hz | h16
    · -- Zero tail → whole correlation is 0!
      have hzero_back : ∀ (lo len : Nat), corr4Back ma mb mc md mg lo len (fun _ => 0) = fun _ => 0 := by
        intro lo len
        induction len generalizing lo with
        | zero => rfl
        | succ n ihn => funext c; simp only [corr4Back, ihn (lo + 1)]; unfold matVec4; simp
      rw [hz, hzero_back, hzero_back, hzero_back]; simp
    · -- Nonzero tail `16^(31 - m) • ones`: at bit `m`, `mg_m = true` gives either `0` or `16^(32 - m) • altVec4`!
      rw [h16]
      have hsc : (fun _ : Fin 4 => (16 : Int) ^ (31 - m)) = fun _ => (16 : Int) ^ (31 - m) * 1 := by
        funext _; simp
      by_cases hall1 : (ma.getLsbD m && mb.getLsbD m && mc.getLsbD m && md.getLsbD m) = true
      · have hbitm : corr4Back ma mb mc md mg m 1 (fun _ => (16 : Int) ^ (31 - m)) =
            fun c => (16 : Int) ^ (32 - m) * altVec4 c := by
          funext c; simp only [corr4Back, hmg_m]
          rw [hsc, matVec4_scale, htop_one _ _ _ _ c, hall1]
          simp only [↓reduceIte, ← Int.mul_assoc, show (32 - m : Nat) = (31 - m) + 1 by omega, Int.pow_succ]
        rw [hbitm]
        -- At bit `m - 1`, by `h128` EVERY entry has `natAbs = 4 * 16^(32 - m)`!
        have hbitm1 : ∀ c : Fin 4,
            (corr4Back ma mb mc md mg (m - 1) 1 (fun x => (16 : Int) ^ (32 - m) * altVec4 x) c).natAbs =
              16 ^ (32 - m) * 4 := by
          intro c
          simp only [corr4Back]
          rw [matVec4_scale, Int.natAbs_mul, h128 _ _ _ _ _ c]
          simp [Int.natAbs_pow]
        have hbound := hcontract_iter ma mb mc md mg 0 (m - 1) _ (16 ^ (32 - m) * 4)
          (fun c => Nat.le_of_eq (hbitm1 c)) 0
        have hpow : 4 * (16 ^ (m - 1) * (16 ^ (32 - m) * 4)) = 16 ^ 32 := by
          calc 4 * (16 ^ (m - 1) * (16 ^ (32 - m) * 4))
              = 16 ^ (m - 1) * 16 ^ (32 - m) * (4 * 4) := by ac_rfl
            _ = 16 ^ ((m - 1) + (32 - m)) * 16 := by rw [← Nat.pow_add]
            _ = 16 ^ ((m - 1) + (32 - m) + 1) := (Nat.pow_succ 16 _).symm
            _ = 16 ^ 32 := by congr 1; omega
        calc 4 * (corr4Back ma mb mc md mg 0 (m - 1)
              (corr4Back ma mb mc md mg (m - 1) 1 fun x => (16 : Int) ^ (32 - m) * altVec4 x) 0).natAbs
            ≤ 4 * (16 ^ (m - 1) * (16 ^ (32 - m) * 4)) := Nat.mul_le_mul_left 4 hbound
          _ = 16 ^ 32 := hpow
      · have hbitm : corr4Back ma mb mc md mg m 1 (fun _ => (16 : Int) ^ (31 - m)) = fun _ => 0 := by
          funext c; simp only [corr4Back, hmg_m]
          rw [hsc, matVec4_scale, htop_one _ _ _ _ c]; simp [hall1]
        have hzero_back : ∀ (lo len : Nat), corr4Back ma mb mc md mg lo len (fun _ => 0) = fun _ => 0 := by
          intro lo len
          induction len generalizing lo with
          | zero => rfl
          | succ n ihn => funext c; simp only [corr4Back, ihn (lo + 1)]; unfold matVec4; simp
        rw [hbitm, hzero_back, hzero_back]; simp
  have hsharp : 4 * (corr4Int 32 2#32 2#32 2#32 2#32 2#32).natAbs = 16 ^ 32 := by
    have h1 := corr4_1bit_carry_parity_exact 1 (by decide)
    have hm : ((1#32 : Word) <<< 1) = 2#32 := by decide
    rw [hm] at h1
    rw [h1]
    have hval : (-(8 : Int) ^ 1 + 2 * (2 : Int) ^ 1) = -4 := by decide
    rw [hval, Int.natAbs_mul, Int.natAbs_pow]
    have h4 : (-4 : Int).natAbs = 4 := rfl
    have h16 : (16 : Int).natAbs = 16 := rfl
    rw [h4, h16]
  exact ⟨h128, hl1, huniv, hsharp⟩

/-- **Theorem 3E — Exact 1-Round `temp1` Bit-1 Linear Hull**:
For `temp1 = h + Σ₁(e) + Ch(e, f, g) + k + w`, the exact bit-1 carry correlation over all `64`
bit-0 assignments `(h_0, w_0, Σ₁(e)_0, e_0, f_0, g_0)` equals **`-1/4` (`-16 / 64`)** for BOTH
`k_0 = false` and `k_0 = true`, and the exact linear approximation correlating `temp1_1` with
`h_1 ⊕ w_1 ⊕ Σ₁(e)_1 ⊕ f_1` over all `512` bit-`{0, 1}` assignments equals **`-1/8` (`-64 / 512`)**! -/
theorem temp1_bit1_exact_carry_and_linear_corr :
    (∀ k0 : Bool,
      (List.range 64).foldl (fun acc m =>
        let h0 := m.testBit 0; let w0 := m.testBit 1; let s10 := m.testBit 2
        let e0 := m.testBit 3; let f0 := m.testBit 4; let g0 := m.testBit 5
        let ch0 := (e0 && f0) ^^ (!e0 && g0)
        let tot := b2n h0 + b2n w0 + b2n s10 + b2n ch0 + b2n k0
        acc + walshSign ((tot / 2) % 2 == 1)) 0 = -16) ∧
    ((List.range 64).foldl (fun acc m0 =>
        let h0 := m0.testBit 0; let w0 := m0.testBit 1; let s10 := m0.testBit 2
        let e0 := m0.testBit 3; let f0 := m0.testBit 4; let g0 := m0.testBit 5
        let ch0 := (e0 && f0) ^^ (!e0 && g0)
        let tot := b2n h0 + b2n w0 + b2n s10 + b2n ch0
        let c1 := ((tot / 2) % 2 == 1)
        acc + (List.range 8).foldl (fun acc1 m1 =>
          let e1 := m1.testBit 0; let f1 := m1.testBit 1; let g1 := m1.testBit 2
          let ch1 := (e1 && f1) ^^ (!e1 && g1)
          acc1 + walshSign (ch1 ^^ f1 ^^ c1)) 0) 0 = -64) := by
  decide

/-! ### 3.2: Exact Algebraic Immunity (`AI(schedCarry1) = 2`, `AI(schedCarry2) ≥ 3`)
    & Full Word-Width `MQ` Algebraic Degree Lower Bound (`deg ≥ k + 1`, Bit-31 `≥ 32`) -/

/-- Exact 4-variable bit-1 schedule carry `⌊(a_0 + b_0 + c_0 + d_0) / 2⌋ mod 2`. -/
def schedCarry1Bit (x : Nat) : Bool :=
  let tot := (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
             (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0)
  (tot / 2) % 2 == 1

/-- Exact 8-variable bit-2 schedule carry `⌊(a_0+b_0+c_0+d_0 + 2(a_1+b_1+c_1+d_1)) / 4⌋ mod 2`. -/
def schedCarry2Bit (x : Nat) : Bool :=
  let s0 := (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
            (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0)
  let s1 := (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0) +
            (if x.testBit 6 then 1 else 0) + (if x.testBit 7 then 1 else 0)
  ((s0 + 2 * s1) / 4) % 2 == 1

/-- **Exact Algebraic Immunity `AI(schedCarry1) = 2` (Maximal for 4 Variables)**:
For EVERY non-zero degree-`≤ 1` Boolean polynomial `g(x) = c ⊕ ⟨u, x⟩` (`(u, c) ≠ (0, false)`),
`g` annihilates NEITHER `schedCarry1Bit` NOR `!schedCarry1Bit`! -/
theorem schedCarry1_exact_ai_2 :
    ∀ (u : Fin 16) (cst : Bool), ¬(u.val = 0 ∧ cst = false) →
      (∃ x : Fin 16, schedCarry1Bit x.val = true ∧
        (((u.val.testBit 0 && x.val.testBit 0) ^^ (u.val.testBit 1 && x.val.testBit 1) ^^
          (u.val.testBit 2 && x.val.testBit 2) ^^ (u.val.testBit 3 && x.val.testBit 3) ^^ cst) = true)) ∧
      (∃ x : Fin 16, schedCarry1Bit x.val = false ∧
        (((u.val.testBit 0 && x.val.testBit 0) ^^ (u.val.testBit 1 && x.val.testBit 1) ^^
          (u.val.testBit 2 && x.val.testBit 2) ^^ (u.val.testBit 3 && x.val.testBit 3) ^^ cst) = true)) := by
  decide

/-- The `37` monomials of degree `≤ 2` in `8` Boolean variables (`1 + 8 + 28 = 37`),
encoded as 8-bit masks. -/
private def deg2Monomials8 : List Nat :=
  [0,
   1, 2, 4, 8, 16, 32, 64, 128,
   3, 5, 9, 17, 33, 65, 129,
   6, 10, 18, 34, 66, 130,
   12, 20, 36, 68, 132,
   24, 40, 72, 136,
   48, 80, 144,
   96, 160,
   192]

/-- Evaluate all `37` degree-`≤ 2` monomials at an 8-bit input `x : Nat` as a `BitVec 37`. -/
def monRow37 (x : Nat) : BitVec 37 :=
  (List.finRange 37).foldl (fun acc i =>
    let m := deg2Monomials8.getD i.val 0
    if (x &&& m) == m then acc ^^^ ((1#37 : BitVec 37) <<< i.val) else acc) 0#37

/-- Exact `𝔽₂` inner product on `BitVec 37` (evaluates degree-`≤ 2` polynomial `p` at `x`). -/
def parity37 (v : BitVec 37) : Bool :=
  (List.range 37).foldl (fun acc i => acc ^^ v.getLsbD i) false

def evalDeg2_8 (p : BitVec 37) (x : Nat) : Bool :=
  parity37 (p &&& monRow37 x)

private def sc2OnePts : List Nat :=
  [15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 35, 37, 38, 39, 41, 48, 49, 50,
   52, 56, 67, 69, 70, 71, 73, 80, 96, 131, 133, 134, 135, 137, 144, 160, 192]

private def sc2OneInv : List (BitVec 37) := [
  0x00003d47d7#37, 0x000006c018#37, 0x00000aa014#37, 0x0000129012#37,
  0x000023b036#37, 0x00003d4eb9#37, 0x00003d3eb7#37, 0x0001fd4eb7#37,
  0x00e03d4eb7#37, 0x0000000f00#37, 0x0000000cc0#37, 0x0000000c18#37,
  0x000006c3c0#37, 0x00000603d8#37, 0x000306c3d8#37, 0x018006c3d8#37,
  0x0000000aa0#37, 0x0000000a14#37, 0x00000aa5a0#37, 0x00000a05b4#37,
  0x00028aa5b4#37, 0x01400aa5b4#37, 0x0000000892#37, 0x0000129660#37,
  0x0000120672#37, 0x0002529672#37, 0x0120129672#37, 0x000023b6b8#37,
  0x000022068e#37, 0x0006e3b68e#37, 0x036023b68e#37, 0x00003f37d9#37,
  0x0009fd47d9#37, 0x04e03d47d9#37, 0x0011fd37d7#37, 0x08e03d37d7#37,
  0x10e1fd47d7#37]

private def sc2ZeroPts : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36,
   40, 63, 64, 65, 66, 68, 72, 95, 111, 128, 129, 130, 132, 136, 159, 175, 207]

private def sc2ZeroInv : List (BitVec 37) := [
  0x0000000001#37, 0x0000000003#37, 0x0000000005#37, 0x0000000011#37,
  0x0000000081#37, 0x0000000801#37, 0x0000010001#37, 0x0000400001#37,
  0x0020000001#37, 0x000000000f#37, 0x0000000033#37, 0x0000000183#37,
  0x0000001803#37, 0x0000030003#37, 0x0000c00003#37, 0x0060000003#37,
  0x0000000055#37, 0x0000000285#37, 0x0000002805#37, 0x0000050005#37,
  0x0001400005#37, 0x00a0000005#37, 0x0000000491#37, 0x0000004811#37,
  0x0000090011#37, 0x0002400011#37, 0x0120000011#37, 0x0000008881#37,
  0x0000110081#37, 0x0004400081#37, 0x0220000081#37, 0x00003fff69#37,
  0x000fc0ff69#37, 0x07e000ff69#37, 0x0017df0769#37, 0x0be01f0769#37,
  0x13e7c00769#37]

private def xorCombo37 (mask : BitVec 37) (pts : List Nat) : BitVec 37 :=
  (List.finRange 37).foldl (fun acc j =>
    if mask.getLsbD j.val then acc ^^^ monRow37 (pts.getD j.val 0) else acc) 0#37

private theorem parity37_zero : parity37 0#37 = false := by decide

private theorem parity37_xor (x y : BitVec 37) :
    parity37 (x ^^^ y) = (parity37 x ^^ parity37 y) := by
  have hgen : ∀ l : List Nat,
      l.foldl (fun acc i => acc ^^ (x ^^^ y).getLsbD i) false =
      (l.foldl (fun acc i => acc ^^ x.getLsbD i) false ^^
       l.foldl (fun acc i => acc ^^ y.getLsbD i) false) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_acc t (fun i => (x ^^^ y).getLsbD i),
          foldl_xor_acc t (fun i => x.getLsbD i),
          foldl_xor_acc t (fun i => y.getLsbD i), ih, BitVec.getLsbD_xor]
      cases x.getLsbD a <;> cases y.getLsbD a <;>
        cases t.foldl (fun acc i => acc ^^ x.getLsbD i) false <;>
        cases t.foldl (fun acc i => acc ^^ y.getLsbD i) false <;> rfl
  exact hgen (List.range 37)

private theorem parity37_and_one_shl (p : BitVec 37) (r : Fin 37) :
    parity37 (p &&& ((1#37 : BitVec 37) <<< r.val)) = p.getLsbD r.val := by
  have hsh : ∀ k i : Nat, k < 37 → i < 37 →
      ((1#37 : BitVec 37) <<< k).getLsbD i = decide (i = k) := by
    intro k i hk _
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < k
    · simp [hlt, show i ≠ k by omega]
    · by_cases heq : i = k
      · subst heq; simp [hk]
      · have h0 : (1#37 : BitVec 37).getLsbD (i - k) = false := by
          cases hm : i - k with
          | zero => omega
          | succ m => rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
        simp [show ¬(i < k) by omega, heq, h0]
  have hand : (p &&& ((1#37 : BitVec 37) <<< r.val)) =
      if p.getLsbD r.val then (1#37 : BitVec 37) <<< r.val else 0#37 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hsh r.val i r.isLt hi]
    by_cases heq : i = r.val
    · subst heq; cases hp : p.getLsbD r.val <;> simp
    · cases hp : p.getLsbD r.val <;> simp [heq, hsh r.val i r.isLt hi]
  rw [hand]
  cases hp : p.getLsbD r.val
  · simp [parity37_zero]
  · simp only [↓reduceIte]
    unfold parity37
    have hrange : ∀ n, n ≤ 37 →
        (List.range n).foldl (fun acc i => acc ^^ ((1#37 : BitVec 37) <<< r.val).getLsbD i) false =
          decide (r.val < n) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ih (by omega), hsh r.val m r.isLt (by omega)]
        by_cases hlt : r.val < m
        · simp [hlt, show r.val < m + 1 by omega, show m ≠ r.val by omega]
        · by_cases heq : m = r.val
          · subst heq; simp
          · simp [hlt, show ¬(r.val < m + 1) by omega, heq]
    rw [hrange 37 (Nat.le_refl 37)]
    simp [r.isLt]

private theorem no_deg2_annihilator_of_inv (b : Bool) (pts : List Nat) (inv : List (BitVec 37))
    (hpts_lt : ∀ j : Fin 37, pts.getD j.val 0 < 256)
    (hpts_val : ∀ j : Fin 37, schedCarry2Bit (pts.getD j.val 0) = b)
    (hinv_ok : ∀ r : Fin 37, xorCombo37 (inv.getD r.val 0#37) pts = ((1#37 : BitVec 37) <<< r.val))
    (p : BitVec 37) (hp : p ≠ 0#37) :
    ∃ x : Fin 256, schedCarry2Bit x.val = b ∧ evalDeg2_8 p x.val = true := by
  -- Contrapositive: if `evalDeg2_8 p (pts[j]) = false` for all `j : Fin 37`, then `p = 0#37`!
  by_cases hex : ∃ j : Fin 37, evalDeg2_8 p (pts.getD j.val 0) = true
  · rcases hex with ⟨j, hj⟩
    exact ⟨⟨pts.getD j.val 0, hpts_lt j⟩, hpts_val j, hj⟩
  · exfalso
    have hall0 : ∀ j : Fin 37, parity37 (p &&& monRow37 (pts.getD j.val 0)) = false := by
      intro j
      cases hv : evalDeg2_8 p (pts.getD j.val 0)
      · exact hv
      · exact absurd ⟨j, hv⟩ hex
    have hcombo0 : ∀ (l : List (Fin 37)) (mask : BitVec 37) (acc : BitVec 37),
        parity37 (p &&& acc) = false →
        parity37 (p &&& l.foldl (fun a j =>
          if mask.getLsbD j.val then a ^^^ monRow37 (pts.getD j.val 0) else a) acc) = false := by
      intro l
      induction l with
      | nil => intro _ _ h; exact h
      | cons hd tl ih =>
        intro mask acc hacc
        simp only [List.foldl_cons]
        apply ih
        by_cases hm : mask.getLsbD hd.val = true
        · simp only [hm, ↓reduceIte]
          have hand : (p &&& (acc ^^^ monRow37 (pts.getD hd.val 0))) =
              ((p &&& acc) ^^^ (p &&& monRow37 (pts.getD hd.val 0))) := by
            apply BitVec.eq_of_getLsbD_eq; intro i _
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
            cases p.getLsbD i <;> cases acc.getLsbD i <;> cases (monRow37 (pts.getD hd.val 0)).getLsbD i <;> rfl
          rw [hand, parity37_xor, hacc, hall0 hd]; rfl
        · simp only [hm]; exact hacc
    have hp0 : p = 0#37 := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      rw [BitVec.getLsbD_zero, ← parity37_and_one_shl p ⟨r, hr⟩, ← hinv_ok ⟨r, hr⟩]
      unfold xorCombo37
      exact hcombo0 (List.finRange 37) (inv.getD r 0#37) 0#37 (by rw [BitVec.and_zero]; exact parity37_zero)
    exact hp hp0

/-- **Exact Algebraic Immunity Lower Bound `AI(schedCarry2) ≥ 3` (Full `37 × 37` GF(2) Rank)**:
For EVERY non-zero degree-`≤ 2` polynomial `p : BitVec 37` in the 8 low schedule bits
`(a_0..d_0, a_1..d_1)`, `p` annihilates NEITHER `schedCarry2Bit` NOR `!schedCarry2Bit`! -/
theorem schedCarry2_algebraic_immunity_ge_3 (p : BitVec 37) (hp : p ≠ 0#37) :
    (∃ x : Fin 256, schedCarry2Bit x.val = true ∧ evalDeg2_8 p x.val = true) ∧
    (∃ x : Fin 256, schedCarry2Bit x.val = false ∧ evalDeg2_8 p x.val = true) :=
  ⟨no_deg2_annihilator_of_inv true sc2OnePts sc2OneInv (by decide) (by decide) (by decide) p hp,
   no_deg2_annihilator_of_inv false sc2ZeroPts sc2ZeroInv (by decide) (by decide) (by decide) p hp⟩

/-- Exact Boolean cube sum of `f` over a list of `d` flip directions `dirs`. -/
def boolCubeSum {α : Type} (flip : α → Nat → α) (f : α → Bool) (base : α) : List Nat → Bool
  | [] => f base
  | d :: ds => boolCubeSum flip f base ds ^^ boolCubeSum flip f (flip base d) ds

/-- **Exact Full Word-Width `MQ` Algebraic Degree Lower Bound on `ReferenceSchedule.word`**:
Directly on `ReferenceSchedule.word seed i` (`16 ≤ i`), for EVERY bit position `k < 32`,
varying ONLY the `k + 1` low bits `(W[i-7]_{0..k-1}, W[i-16]_0)` (with `W[i-2] = W[i-15] = 0`)
isolates the exact degree-`(k + 1)` monomial `W[i-16]_0 · ∏_{j=0}^{k-1} W[i-7]_j` in `(W[i])_k`!
Hence its `(k + 1)`-th order `𝔽₂` cube derivative is **`true`**, proving:
- **`deg((W[i])_k) ≥ k + 1`** for ALL `k < 32`, and in particular
- **`deg((W[i])_{31}) ≥ 32`** (full 32-bit word-width algebraic degree on every unsplit `E_i`!)! -/
theorem schedule_word_bit_k_exact_degree_lower_bound (k : Nat) (hk : k < 32)
    (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i)
    (hs1 : word seed (i - 2) = 0#32) (hs0 : word seed (i - 15) = 0#32)
    (ha : word seed (i - 7) < (1#32 : Word) <<< k)
    (hb : word seed (i - 16) = 0#32 ∨ word seed (i - 16) = 1#32) :
    (word seed i).getLsbD k =
      decide (word seed (i - 7) = ((1#32 : Word) <<< k) - 1#32 ∧ word seed (i - 16) = 1#32) := by
  have hs0z : smallSigma0 0#32 = 0#32 := by decide
  have hs1z : smallSigma1 0#32 = 0#32 := by decide
  rw [word_step seed i hi, hs1, hs0, hs1z, hs0z, BitVec.zero_add, BitVec.add_zero]
  generalize word seed (i - 7) = a at ha ⊢
  generalize word seed (i - 16) = b at hb ⊢
  have hshl : ((1#32 : Word) <<< k).toNat = 2 ^ k := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1m : 1 % 2 ^ 32 * 2 ^ k = 2 ^ k := by
      have h1 : 1 % 2 ^ 32 = 1 := by decide
      rw [h1, Nat.one_mul]
    rw [h1m]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)
  have hsub1 : (((1#32 : Word) <<< k) - 1#32).toNat = 2 ^ k - 1 := by
    have hlt : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    rw [BitVec.toNat_sub, hshl]
    have h1 : (1#32 : Word).toNat = 1 := rfl
    rw [h1]
    omega
  have ha_lt : a.toNat < 2 ^ k := by
    have hlt := BitVec.lt_def.mp ha
    rwa [hshl] at hlt
  have hpow32 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  rcases hb with hb0 | hb1
  · subst hb0
    rw [BitVec.add_zero]
    have hbit : a.getLsbD k = false := by
      rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow ha_lt
    have hne : (0#32 : Word) ≠ 1#32 := by decide
    simp [hbit, hne]
  · subst hb1
    have hsum_nat : (a + 1#32).toNat = a.toNat + 1 := by
      rw [BitVec.toNat_add]
      have h1 : (1#32 : Word).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    by_cases hmax : a.toNat = 2 ^ k - 1
    · have ha_eq : a = ((1#32 : Word) <<< k) - 1#32 := BitVec.eq_of_toNat_eq (by omega)
      have hsum_eq : (a + 1#32).toNat = 2 ^ k := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
      have hbit : (a + 1#32).getLsbD k = true := by
        rw [BitVec.getLsbD, hsum_eq, Nat.testBit_two_pow_self]
      rw [hbit, ha_eq]; simp
    · have ha_ne : a ≠ ((1#32 : Word) <<< k) - 1#32 := fun heq =>
        hmax (by have hn := congrArg BitVec.toNat heq; omega)
      have hsum_lt : (a + 1#32).toNat < 2 ^ k := by omega
      have hbit : (a + 1#32).getLsbD k = false := by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hsum_lt
      simp [hbit, ha_ne]

/-- **Explicit Bit-31 (`deg ≥ 32`) Corollary on `ReferenceSchedule.word`**:
On the exact `32`-variable restriction `(W[i-7] < 2^{31}, W[i-16] ∈ {0, 1})` at `W[i-2] = W[i-15] = 0`,
bit `31` of `W[i]` is the exact degree-`32` point-indicator monomial
`W[i-16]_0 · ∏_{j=0}^{30} W[i-7]_j` (`true` iff `W[i-7] = 0x7fffffff#32 ∧ W[i-16] = 1#32`)! -/
theorem schedule_word_bit31_exact_deg32_monomial (seed : Vector Word 16) (i : Nat) (hi : 16 ≤ i)
    (hs1 : word seed (i - 2) = 0#32) (hs0 : word seed (i - 15) = 0#32)
    (ha : word seed (i - 7) < 0x80000000#32)
    (hb : word seed (i - 16) = 0#32 ∨ word seed (i - 16) = 1#32) :
    (word seed i).getLsbD 31 =
      decide (word seed (i - 7) = 0x7fffffff#32 ∧ word seed (i - 16) = 1#32) := by
  have h := schedule_word_bit_k_exact_degree_lower_bound 31 (by decide) seed i hi hs1 hs0
    (by simpa [show ((1#32 : Word) <<< 31) = 0x80000000#32 by decide] using ha) hb
  simpa [show (((1#32 : Word) <<< 31) - 1#32) = 0x7fffffff#32 by decide] using h

end MultiAddLinearHullsAndAlgebraicImmunity

end WordRecurrences.StepLeanFirstR21NilpotentRingAndInvariants
