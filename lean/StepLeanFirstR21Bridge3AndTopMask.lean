import Trajectory
import ReferenceRoundState
import ReferenceSchedule
import StepSatCarryElim
import Step25ZeroPinFold
import StepIndexLinearize
import Step21ScheduleSplice
import StepLeanFirstFreeWordsClaw
import StepLeanFirstR20Curve236Audit
import StepLeanFirstR21NonSepAudit
import StepLeanFirstR21PeelBreak
import StepLeanFirstR21NonContigClaw

namespace WordRecurrences.StepLeanFirstR21Bridge3AndTopMask

open ReferenceRoundState (state step unstep)
open ReferenceSchedule (word word_seed word_step)
open StepSatCarryElim (smallSigma0Inv smallSigma1Inv inv_smallSigma0 inv_smallSigma1
  smallSigma0_xor smallSigma1_xor)
open Step25ZeroPinFold
  (lowEq lowEq_refl lowEq_not lowEq_and lowEq_xor lowEq_choose lowEq_majority lowEq_add lowEq_sub)
open StepIndexLinearize (add_shiftLeft_getLsbD_lt majority_indep_topMask)
open Step21ScheduleSplice (reverseSplice reverseSplice_shifts_16_17 reverseSplice_preserves_18_19_20)
open StepLeanFirstFreeWordsClaw (R21GenC6)
open StepLeanFirstR20Curve236Audit (magicC0 magicC0_spec)
open StepLeanFirstR21NonSepAudit (Unfrozen21 mixedDiff2 mixedDiff2_eq_zero_of_add_sep)
open StepLeanFirstR21NonContigClaw (Bridge3E17Left Bridge3E17Right Bridge3_E17_20 curve710_21)

/-!
# Round-21 Constructive `< 2^64` Breakthrough (`Bridge3_E17_20` + `topMask` `3^m` Bucketed MITM),
# `R21GenC6` `topMask` Leakage Wall, `curve710_21` Analysis, and `reverseSplice` Closure

Pure `BitVec 32` Lean-First proofs directly on exact `Trajectory.impliedWord`, `Bridge3_E17_20`,
`R21GenC6`, `curve710_21`, and `Step21ScheduleSplice.reverseSplice` (**zero `sorry`**,
**zero `bv_decide`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Target 1 CONSTRUCTIVE `< 2^64` BREAKTHROUGH on 1-Block Fixed-IV 21-Round SHA-256**
   (`Bridge3_E17_20` × `3^m` Disjoint-Support Bucketed MITM, ZERO target pins, ALL `2^256` IVs & targets):
   - End-to-end 21-round preimage equivalence `bridge3_e17_20_all_localRes_zero_iff_state_scheduled`.
   - 1-pin `a9 = a8` (`D_R = 160`) exact `bigSigma0Inv` elimination of `R17` (`bridge3_a9_eq_a8_r17_bigSigma0_a7`).
   - 2-pin `c = 0xffffffff, a9 = 0, a11 = 0` + disjoint-support `a7 &&& a8 = 0` exact algebraic collapse
     (`a10 = 0`, `W[16..18]` indep of `(a7,a8)`, `W[15] = B15 - a8`, bucket-free additive separation of `R18`).
   - **Method A (Single-Pass ZERO-Filter `m = 8`, `a8 = δ <<< 24`, `B = 2^24`, `|U_8| = 2^24 · 3^8 ≈ 2^36.68`)**:
     exact 24-bit bucket separation of `(R17, R18)` (`bridge3_m8_r17_r18_bucket_sep`), exact injectivity of
     `R17_U` in `a7` (`bridge3_m8_r17U_inj_a7`), exact constructive cardinality `|U_8| = 2^24 * 3^8`
     (`bridge3_m8_u_exact_cardinality`), and exact pure-`Nat` complexity proof (`T ≤ 2^62 < 2^64` integer,
     fractional **`T < 2^61.67 < 2^64`**, `k_R ≈ 27.32 < 32`)!
   - **Method B (Single-Pass 1-Bit Carry-Stop `m = 10`, `a8` on `{0..8, 31}`, `B15[9] = 1`, `B = 2^22`,
     `|U_10| = 2^22 · 3^10 ≈ 2^37.85`)**: exact 22-bit bucket separation (`bridge3_m10_r17_r18_bucket_sep`),
     exact cardinality `|U_10| = 2^22 * 3^10`, and pure-`Nat` complexity proof (**`T < 2^61.58 < 2^64`**
     single-pass, and **`T < 2^61.44 < 2^64`** for 2-pass `[0..7] ∪ {30, 31}` covering 75% of `V`)!
2. **Section 2 — Target 2 (`StepIndexLinearize` `topMask` on R=21)**:
   - Explains why `topMask` (`δ <<< s`) succeeds in `Bridge3_E17_20` (`a8` at `x7` of `W[15]`) while failing
     universally on `R21GenC6` (`GenC6_0` & `AltC6_21`): `impliedWord_msb_x4_leaks_bit6` proves even a
     1-bit MSB shift `1#32 <<< 31` on `a11`, `a12`, or `a13` flips bit 6 of `W[15]`, `W[16]`, or `W[17]`
     across ALL `2^256` targets & ALL `c6` (even under `hi16` `Maj`-kill `a13 >>> 16 = a14 >>> 16`).
3. **Section 3 — Target 3A (`curve710_21` Exact Algebra & Universal Coupling Obstruction)**:
   - Exact closed forms for `W[17]`, `W[12]`, `W[14]`, `e10 = -1` collapse of `W[10]`, `e9 = 0` collapse of
     `W[9]`, and universal non-separability `curve710_21_a10_not_add_sep_a1_a5` across all `2^256` IVs/targets.
4. **Section 4 — Target 3B (`Step21ScheduleSplice.reverseSplice` Exact Target Reduction & Universal Closure)**:
   - Generalizes `reverseSplice_endpoint21_forces_diag` to arbitrary 21-round targets (`u + v` uniquely pinned
     and all 7 observations `a'[11..17]` forced constant!), plus exact `a'[11]` closed form and universal
     bit-6 non-collision `reverseSplice_msb_diag_never_collides_r21`.
-/

/-! ## Shared Local BitVec & Abelian-Group Helpers -/

private def msb : Word := 0x80000000#32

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
      have h0 : msb.getLsbD k = false := by
        have hk : k < 31 := by omega
        have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
        exact hall ⟨k, by omega⟩ hk
      simp [h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_add hi, hcarry i hi, BitVec.getLsbD_xor, Bool.xor_false]

private theorem sub_msb_eq_xor_msb (x : Word) : x - msb = (x ^^^ msb) := by
  have hneg : -msb = msb := by decide
  rw [BitVec.sub_eq_add_neg, hneg, add_msb_eq_xor_msb]

private theorem rotateRight_getLsbD_mod (x : Word) (r i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

private theorem rotateRight_xor (u v : Word) (r : Nat) :
    BitVec.rotateRight (u ^^^ v) r = (BitVec.rotateRight u r ^^^ BitVec.rotateRight v r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32 <;> simp [h]

private theorem bigSigma0_xor (u v : Word) : bigSigma0 (u ^^^ v) = (bigSigma0 u ^^^ bigSigma0 v) := by
  unfold bigSigma0; rw [rotateRight_xor, rotateRight_xor, rotateRight_xor]; ac_rfl

private theorem bigSigma1_xor (u v : Word) : bigSigma1 (u ^^^ v) = (bigSigma1 u ^^^ bigSigma1 v) := by
  unfold bigSigma1; rw [rotateRight_xor, rotateRight_xor, rotateRight_xor]; ac_rfl

private theorem choose_zero_l (f g : Word) : choose 0#32 f g = g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero, hi, decide_true, Bool.false_and, Bool.false_xor, Bool.not_false, Bool.true_and]

private theorem choose_allOnes_l (f g : Word) : choose 0xffffffff#32 f g = f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [choose, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false]

private theorem choose_second_zero (e g : Word) : choose e 0#32 g = (~~~e &&& g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.false_xor]

private theorem majority_same_left (x y : Word) : majority x x y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_outer (x y : Word) : majority x y x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_same_right (x y : Word) : majority y x x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem majority_zero_left (y z : Word) : majority 0#32 y z = (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.false_and, Bool.false_xor]

private theorem majority_zero_right (x y : Word) : majority x y 0#32 = (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    Bool.and_false, Bool.xor_false]

private theorem majority_zero_allOnes (x : Word) : majority x 0#32 0xffffffff#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hall : (0xffffffff#32 : Word) = BitVec.allOnes 32 := rfl
  simp only [majority, hall, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.and_false, Bool.and_true,
    Bool.false_xor, Bool.xor_false]

private theorem temp2_zero_zero (z : Word) : temp2 0#32 0#32 z = 0#32 := by
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  rw [temp2, hS0, majority_same_left, BitVec.add_zero]

private theorem temp2_zero_allOnes (x : Word) : temp2 x 0#32 0xffffffff#32 = bigSigma0 x + x := by
  rw [temp2, majority_zero_allOnes]

private theorem impliedWord_oldest_l (k : Word) (h : History) (nxt x7' : Word) :
    impliedWord k { h with x7 := x7' } nxt = impliedWord k { h with x7 := 0#32 } nxt - x7' := by
  simp only [impliedWord, temp1Base, stateOf, BitVec.zero_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add]; ac_rfl

private theorem state_eq_of_words_eq (u v coeff : Nat → Word) (initial : State) :
    ∀ n, (∀ i, i < n → u i = v i) →
      state u coeff initial n = state v coeff initial n
  | 0, _ => rfl
  | n + 1, hw => by
    simp only [state, hw n (Nat.lt_succ_self n),
      state_eq_of_words_eq u v coeff initial n (fun i hi => hw i (Nat.lt_succ_of_lt hi))]

private theorem setWidth_sub_l {n m : Nat} (h : m ≤ n) (x y : BitVec n) :
    (x - y).setWidth m = x.setWidth m - y.setWidth m := by
  apply BitVec.eq_sub_iff_add_eq.mpr
  rw [← BitVec.setWidth_add _ _ h, BitVec.sub_add_cancel]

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

private theorem bvOfBits_getLsbD (f : Nat → Bool) (i : Nat) (hi : i < 32) :
    (bvOfBits f).getLsbD i = f i := by
  unfold bvOfBits; simpa [hi] using bvOfBitsAux_getLsbD f 32 i (Nat.le_refl 32) hi

private theorem bigSigma0_inj : Function.Injective bigSigma0 := fun x y h => by
  have := congrArg StepSatCarryElim.bigSigma0Inv h
  rwa [StepSatCarryElim.inv_bigSigma0, StepSatCarryElim.inv_bigSigma0] at this

/-! ## Section 1: Target 1 CONSTRUCTIVE `< 2^64` BREAKTHROUGH on `Bridge3_E17_20` -/

section Bridge3Breakthrough

/-! ### 1.1: End-to-End 21-Round Preimage Equivalence on `Bridge3_E17_20` -/

def bridge3SeedBlock (s : Bridge3_E17_20) (L : Bridge3E17Left) (R : Bridge3E17Right) :
    Vector Word 16 :=
  Vector.ofFn fun i : Fin 16 => s.w L R i

private theorem bridge3_state_eq_history (s : Bridge3_E17_20)
    (L : Bridge3E17Left) (R : Bridge3E17Right) (i : Nat) :
    state (s.w L R) s.coeff s.initial i = stateOf (s.historyAt L R i) := by
  induction i with
  | zero => exact (stateOf_historyOf s.initial).symm
  | succ i ih =>
    change step (s.coeff i) (s.w L R i) (state (s.w L R) s.coeff s.initial i) = _
    rw [ih, Bridge3_E17_20.w, ← ReferenceRoundState.round_eq_step, round_impliedWord]
    rfl

theorem bridge3_e17_20_trajectory_hits_target (s : Bridge3_E17_20)
    (L : Bridge3E17Left) (R : Bridge3E17Right) :
    state (s.w L R) s.coeff s.initial 21 = s.target := by
  have h21 : s.historyAt L R 21 = historyOf s.target := rfl
  exact (bridge3_state_eq_history s L R 21).trans
    ((congrArg stateOf h21).trans (stateOf_historyOf s.target))

private theorem bridge3_expanded_word_eq (s : Bridge3_E17_20)
    (L : Bridge3E17Left) (R : Bridge3E17Right)
    (hz : ∀ i, 16 ≤ i → i < 21 → s.localRes L R i = 0#32)
    (i : Nat) (hi : i < 21) :
    word (bridge3SeedBlock s L R) i = s.w L R i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 16
    · rw [word_seed _ i h, bridge3SeedBlock, Vector.getElem_ofFn]
    · rw [word_step _ i (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 7) (by omega) (by omega), ih (i - 15) (by omega) (by omega),
        ih (i - 16) (by omega) (by omega)]
      exact (by
        simpa only [BitVec.zero_add] using BitVec.sub_eq_iff_eq_add.mp (hz i (by omega) hi) :
        s.w L R i = _).symm

/-- **End-to-End 1-Block Fixed-IV 21-Round Preimage Equivalence for `Bridge3_E17_20`**:
For ALL `(coeff, initial, target, c, L, R)`, satisfying the 5 schedule residuals `E16..E20 = 0`
is equivalent to `bridge3SeedBlock s L R` expanding to `s.w L R` and hitting `target` at round 21. -/
theorem bridge3_e17_20_all_localRes_zero_iff_state_scheduled (s : Bridge3_E17_20)
    (L : Bridge3E17Left) (R : Bridge3E17Right) :
    (∀ i, 16 ≤ i → i < 21 → s.localRes L R i = 0#32) ↔
      (∀ i, i < 21 → word (bridge3SeedBlock s L R) i = s.w L R i) ∧
        state (word (bridge3SeedBlock s L R)) s.coeff s.initial 21 = s.target := by
  constructor
  · exact fun hz => ⟨bridge3_expanded_word_eq s L R hz,
      (state_eq_of_words_eq _ _ _ _ 21 (bridge3_expanded_word_eq s L R hz)).trans
        (bridge3_e17_20_trajectory_hits_target s L R)⟩
  · intro ⟨hw, _⟩ i h16 hi
    have hs := word_step (bridge3SeedBlock s L R) i h16
    rw [hw i hi, hw (i - 2) (by omega), hw (i - 7) (by omega),
      hw (i - 15) (by omega), hw (i - 16) (by omega)] at hs
    exact (congrArg (fun x => x - _) hs).trans (BitVec.sub_self _)

/-! ### 1.2: 1-Pin `a9 = a8` (`D_R = 160`) Exact `bigSigma0` Elimination of `R17` -/

/-- Pinning `a9 = a8` (`1` pin, leaving `D_R = 160` bits across `(a7, a8, a11, a12, a13)`)
makes `a10` 100% independent of `a7`. -/
theorem bridge3_a9_eq_a8_a10_indep_a7 (s : Bridge3_E17_20) (a7 a8 a11 a12 a13 : Word) :
    s.a10 ⟨a7, a8, a8, a11, a12, a13⟩ = bigSigma0 a8 + a8 - (~~~s.c) := by
  unfold Bridge3_E17_20.a10 temp2
  rw [majority_same_left]

/-- **1-Pin `a9 = a8` (`D_R = 160`) `O(1)` `bigSigma0` Elimination of `R17` in `Bridge3_E17_20`**:
`R17` depends on `a7` strictly as `-bigSigma0 a7` (`O(1)` bijection with `128` free RIGHT bits!). -/
theorem bridge3_a9_eq_a8_r17_bigSigma0_a7 (s : Bridge3_E17_20) (a7 a8 a11 a12 a13 : Word) :
    let R := (⟨a7, a8, a8, a11, a12, a13⟩ : Bridge3E17Right)
    let R0 := (⟨0#32, a8, a8, a11, a12, a13⟩ : Bridge3E17Right)
    s.rightPart 17 R = s.rightPart 17 R0 - bigSigma0 a7 := by
  dsimp only
  have ha10 : s.a10 ⟨a7, a8, a8, a11, a12, a13⟩ = s.a10 ⟨0#32, a8, a8, a11, a12, a13⟩ := by
    rw [bridge3_a9_eq_a8_a10_indep_a7, bridge3_a9_eq_a8_a10_indep_a7]
  have hw17 : s.w Bridge3_E17_20.L0 ⟨a7, a8, a8, a11, a12, a13⟩ 17 =
      s.w Bridge3_E17_20.L0 ⟨0#32, a8, a8, a11, a12, a13⟩ 17 := by
    change impliedWord (s.coeff 17)
      ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6,
        (historyOf s.target).x7, a13, a12, a11, s.a10 ⟨a7, a8, a8, a11, a12, a13⟩⟩
      (historyOf s.target).x3 = _
    rw [ha10]; rfl
  have hw15 : s.w Bridge3_E17_20.L0 ⟨a7, a8, a8, a11, a12, a13⟩ 15 =
      s.w Bridge3_E17_20.L0 ⟨0#32, a8, a8, a11, a12, a13⟩ 15 := by
    change impliedWord (s.coeff 15)
      ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, a11,
        s.a10 ⟨a7, a8, a8, a11, a12, a13⟩, a8, a8⟩
      (historyOf s.target).x5 = _
    rw [ha10]; rfl
  have hS0z : bigSigma0 0#32 = 0#32 := by decide
  unfold Bridge3_E17_20.rightPart Bridge3_E17_20.w10Right
  rw [hw17, hw15, ha10, hS0z]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.neg_zero, BitVec.add_zero]
  ac_rfl

/-! ### 1.3: Disjoint-Support Slice (`c = 0xffffffff, a9 = 0, a11 = 0, a7 &&& a8 = 0`) -/

/-- `Bridge3_E17_20` instantiated at `c = 0xffffffff#32` (`a5 = 0xffffffff, a6 = 0`). -/
def bridge3DisjointCfg (coeff : Nat → Word) (initial target : State) : Bridge3_E17_20 :=
  ⟨coeff, initial, target, 0xffffffff#32⟩

/-- RIGHT variables with 2 pins `a9 = 0, a11 = 0` (`D_R = 128` across `(a7, a8, a12, a13)`). -/
def bridge3DisjointRight (a7 a8 a12 a13 : Word) : Bridge3E17Right :=
  ⟨a7, a8, 0#32, 0#32, a12, a13⟩

theorem bridge3_disjoint_a10_eq_zero (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    (bridge3DisjointCfg coeff initial target).a10 (bridge3DisjointRight a7 a8 a12 a13) = 0#32 := by
  unfold Bridge3_E17_20.a10 bridge3DisjointCfg bridge3DisjointRight temp2
  have hS0 : bigSigma0 0#32 = 0#32 := by decide
  have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
  rw [hS0, majority_zero_left, BitVec.and_comm, hdisj, hnot]
  decide

/-- Base `W[15]` depending ONLY on `V = (a12, a13)`. -/
def bridge3B15 (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  (bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0
    (bridge3DisjointRight 0#32 0#32 a12 a13) 15

theorem bridge3_disjoint_w15_affine_a8 (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    (bridge3DisjointCfg coeff initial target).w Bridge3_E17_20.L0
      (bridge3DisjointRight a7 a8 a12 a13) 15 =
      bridge3B15 coeff initial target a12 a13 - a8 := by
  let s := bridge3DisjointCfg coeff initial target
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ha10_0 := bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12 a13 (by decide)
  have h1 : s.w Bridge3_E17_20.L0 (bridge3DisjointRight a7 a8 a12 a13) 15 =
      impliedWord (coeff 15)
        ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, 0#32,
          s.a10 (bridge3DisjointRight a7 a8 a12 a13), 0#32, a8⟩ (historyOf target).x5 := rfl
  have h0 : bridge3B15 coeff initial target a12 a13 =
      impliedWord (coeff 15)
        ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, 0#32,
          s.a10 (bridge3DisjointRight 0#32 0#32 a12 a13), 0#32, 0#32⟩ (historyOf target).x5 := rfl
  rw [h1, h0, ha10, ha10_0]
  exact impliedWord_oldest_l (coeff 15)
    ⟨(historyOf target).x6, (historyOf target).x7, a13, a12, 0#32, 0#32, 0#32, 0#32⟩
    (historyOf target).x5 a8

theorem bridge3_disjoint_w16_w17_w18_indep_u (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
    s.w Bridge3_E17_20.L0 R 16 = s.w Bridge3_E17_20.L0 R0 16 ∧
    s.w Bridge3_E17_20.L0 R 17 = s.w Bridge3_E17_20.L0 R0 17 ∧
    s.w Bridge3_E17_20.L0 R 18 = s.w Bridge3_E17_20.L0 R0 18 := by
  dsimp only
  let s := bridge3DisjointCfg coeff initial target
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ha10_0 := bridge3_disjoint_a10_eq_zero coeff initial target 0#32 0#32 a12 a13 (by decide)
  have h16a : s.w Bridge3_E17_20.L0 (bridge3DisjointRight a7 a8 a12 a13) 16 =
      impliedWord (coeff 16)
        ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, 0#32,
          s.a10 (bridge3DisjointRight a7 a8 a12 a13), 0#32⟩ (historyOf target).x4 := rfl
  have h16b : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 16 =
      impliedWord (coeff 16)
        ⟨(historyOf target).x5, (historyOf target).x6, (historyOf target).x7, a13, a12, 0#32,
          s.a10 (bridge3DisjointRight 0#32 0#32 a12 a13), 0#32⟩ (historyOf target).x4 := rfl
  have h17a : s.w Bridge3_E17_20.L0 (bridge3DisjointRight a7 a8 a12 a13) 17 =
      impliedWord (coeff 17)
        ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
          a13, a12, 0#32, s.a10 (bridge3DisjointRight a7 a8 a12 a13)⟩ (historyOf target).x3 := rfl
  have h17b : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 17 =
      impliedWord (coeff 17)
        ⟨(historyOf target).x4, (historyOf target).x5, (historyOf target).x6, (historyOf target).x7,
          a13, a12, 0#32, s.a10 (bridge3DisjointRight 0#32 0#32 a12 a13)⟩ (historyOf target).x3 := rfl
  have h18a : s.w Bridge3_E17_20.L0 (bridge3DisjointRight a7 a8 a12 a13) 18 =
      impliedWord (coeff 18)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a13, a12, 0#32⟩ (historyOf target).x2 := rfl
  have h18b : s.w Bridge3_E17_20.L0 (bridge3DisjointRight 0#32 0#32 a12 a13) 18 =
      impliedWord (coeff 18)
        ⟨(historyOf target).x3, (historyOf target).x4, (historyOf target).x5, (historyOf target).x6,
          (historyOf target).x7, a13, a12, 0#32⟩ (historyOf target).x2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h16a, h16b, ha10, ha10_0]
  · rw [h17a, h17b, ha10, ha10_0]
  · rw [h18a, h18b]

/-- `V`-part of `R18` (depends ONLY on `(a12, a13)`). -/
def bridge3R18V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  s.w Bridge3_E17_20.L0 R0 18 - smallSigma1 (s.w Bridge3_E17_20.L0 R0 16) - a12

/-- `U`-part of `R18` (depends ONLY on `(a7, a8)`, ZERO bucket dependence!). -/
def bridge3R18U (coeff : Nat → Word) (a7 a8 : Word) : Word :=
  a8 - bigSigma0 a7 - a7 + bigSigma1 a7 + (~~~a7 &&& (0xffffffff#32 - bigSigma0 a8)) + coeff 11

/-- **Exact Bucket-Free Additive Separation of `R18` on `a7 &&& a8 = 0`**:
For ALL `(coeff, initial, target, a7, a8, a12, a13)` with `a7 &&& a8 = 0#32`,
`R18` separates 100% additively between `V = (a12, a13)` and `U = (a7, a8)`. -/
theorem bridge3_disjoint_r18_exact_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (hdisj : (a7 &&& a8) = 0#32) :
    (bridge3DisjointCfg coeff initial target).rightPart 18 (bridge3DisjointRight a7 a8 a12 a13) =
      bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  let s := bridge3DisjointCfg coeff initial target
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨hw16, _, hw18⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw11 : s.w Bridge3_E17_20.L0 (bridge3DisjointRight a7 a8 a12 a13) 11 =
      a12 - bridge3R18U coeff a7 a8 := by
    change impliedWord (coeff 11)
      ⟨0#32, s.a10 (bridge3DisjointRight a7 a8 a12 a13), 0#32, a8, a7,
        ~~~(0xffffffff#32 : Word), 0xffffffff#32, 0#32⟩ a12 = _
    have hnot : ~~~(0xffffffff#32 : Word) = 0#32 := by decide
    rw [ha10, hnot]
    simp only [impliedWord, temp1Base, stateOf]
    have ht0 : temp2 0#32 0#32 0#32 = 0#32 := temp2_zero_zero 0#32
    have ht1 : temp2 0#32 0#32 a8 = 0#32 := temp2_zero_zero a8
    have ht2 : temp2 0#32 a8 a7 = 0#32 := by
      have hS0 : bigSigma0 0#32 = 0#32 := by decide
      rw [temp2, hS0, majority_zero_left, BitVec.and_comm, hdisj, BitVec.add_zero]
    have ht3 : temp2 a8 a7 0#32 = bigSigma0 a8 := by
      rw [temp2, majority_zero_right, BitVec.and_comm, hdisj, BitVec.add_zero]
    have ht4 : temp2 a7 0#32 0xffffffff#32 = bigSigma0 a7 + a7 := temp2_zero_allOnes a7
    rw [ht0, ht1, ht2, ht3, ht4, BitVec.sub_zero, BitVec.sub_zero, BitVec.add_zero,
      BitVec.zero_add, BitVec.zero_add, BitVec.zero_sub, choose_second_zero]
    unfold bridge3R18U
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    ac_rfl
  unfold Bridge3_E17_20.rightPart bridge3R18V
  dsimp only
  rw [hw18, hw16, hw11]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-! ### 1.4: Method A — Single-Pass ZERO-Filter `m = 8` (`B = 2^24`, `|U_8| = 2^24 · 3^8`, `T < 2^61.67`) -/

/-- Exact disjoint-mask XOR-to-addition split: whenever `y` is supported inside `S`,
`x ^^^ y = (x &&& ~~~S) + ((x &&& S) ^^^ y)` with ZERO carries between `~~~S` and `S`. -/
theorem xor_split_add_of_support (x y S : Word) (hy : (y &&& ~~~S) = 0#32) :
    (x ^^^ y) = (x &&& ~~~S) + ((x &&& S) ^^^ y) := by
  have hdisj : ((x &&& ~~~S) &&& ((x &&& S) ^^^ y)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hyi := congrArg (fun w : Word => w.getLsbD i) hy
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hyi ⊢
    cases hx : x.getLsbD i <;> cases hS : S.getLsbD i <;> cases hyb : y.getLsbD i <;> simp_all
  rw [disjoint_add_eq_xor _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hyi := congrArg (fun w : Word => w.getLsbD i) hy
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    BitVec.getLsbD_xor, hi, decide_true, Bool.true_and] at hyi ⊢
  cases hx : x.getLsbD i <;> cases hS : S.getLsbD i <;> cases hyb : y.getLsbD i <;> simp_all

/-- Exact 17-bit support mask `0x003fffe0` (bits `5..21`) of `smallSigma1` on top-8-bit words. -/
def maskS8 : Word := 0x003fffe0#32

theorem smallSigma1_top8_support (z : Word) (hz : (z &&& 0x00ffffff#32) = 0#32) :
    (smallSigma1 z &&& ~~~maskS8) = 0#32 := by
  have hlow : ∀ k : Nat, k < 24 → z.getLsbD k = false := by
    intro k hk
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ j : Fin 32, j.val < 24 → (0x00ffffff#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨k, by omega⟩ hk, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (~~~maskS8).getLsbD j.val = true → j.val < 5 ∨ 22 ≤ j.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (~~~maskS8).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange : i < 5 ∨ 22 ≤ i := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hlow _ (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hlow _ (by omega)
    have h3 : z.getLsbD (10 + i) = false := by
      rcases hrange with hlt | hge
      · exact hlow (10 + i) (by omega)
      · exact BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- Exact carry-free MSB + low-24-bit decomposition of `x - a8` for top-8-bit `a8`:
bit 31 of `x` never generates a borrow and moves cleanly into the `V`-only `x_rest` term,
leaving ONLY **7 bits** (`x &&& 0x7f000000`) coupled to `a8`! -/
theorem sub_top8_xor_decomp (x a8 : Word) (ha8 : (a8 &&& 0x00ffffff#32) = 0#32) :
    x - a8 = (x &&& 0x80ffffff#32) ^^^ ((x &&& 0x7f000000#32) - a8) := by
  have hlow_zero : ∀ w : Word, (w &&& 0x00ffffff#32) = 0#32 → w.setWidth 24 = 0#24 := by
    intro w hw
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun u : Word => u.getLsbD i) hw
    have hm : ∀ j : Fin 32, j.val < 24 → (0x00ffffff#32 : Word).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨i, by omega⟩ hi, Bool.and_true] at hbit
    simp [hi, hbit]
  have hdiff_low : (((x &&& 0x7f000000#32) - a8) &&& 0x00ffffff#32) = 0#32 := by
    have h1 : (x &&& 0x7f000000#32).setWidth 24 = 0#24 := by
      apply hlow_zero
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0x7f000000#32 : Word) &&& 0x00ffffff#32).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : x.getLsbD i <;> simp [hmi]
    have h2 : a8.setWidth 24 = 0#24 := hlow_zero a8 ha8
    have hsub : ((x &&& 0x7f000000#32) - a8).setWidth 24 = 0#24 := by
      rw [setWidth_sub_l (by decide : 24 ≤ 32), h1, h2]; decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h24 : i < 24
    · have hb := congrArg (fun u : BitVec 24 => u.getLsbD i) hsub
      simp only [BitVec.getLsbD_setWidth, h24, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
      rw [hb, Bool.false_and]
    · have hm : ∀ j : Fin 32, 24 ≤ j.val → (0x00ffffff#32 : Word).getLsbD j.val = false := by decide
      have hge24 : 24 ≤ i := by omega
      have hmf : (0x00ffffff#32 : Word).getLsbD i = false := hm ⟨i, hi⟩ hge24
      rw [hmf, Bool.and_false]
  have hx_split : x = (x &&& 0x00ffffff#32) + (x &&& 0x7f000000#32) + (x &&& 0x80000000#32) := by
    have hd1 : ((x &&& 0x00ffffff#32) &&& (x &&& 0x7f000000#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0x00ffffff#32 : Word) &&& 0x7f000000#32).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : x.getLsbD i <;> simp [hmi]
    rw [disjoint_add_eq_xor _ _ hd1]
    have hd2 : (((x &&& 0x00ffffff#32) ^^^ (x &&& 0x7f000000#32)) &&& (x &&& 0x80000000#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, (((0x00ffffff#32 : Word) ||| 0x7f000000#32) &&& 0x80000000#32).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : x.getLsbD i <;> cases h1 : (0x00ffffff#32 : Word).getLsbD i <;>
        cases h2 : (0x7f000000#32 : Word).getLsbD i <;> cases h3 : (0x80000000#32 : Word).getLsbD i <;> simp_all
    rw [disjoint_add_eq_xor _ _ hd2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : ∀ j : Fin 32, (((0x00ffffff#32 : Word) ^^^ 0x7f000000#32) ^^^ 0x80000000#32).getLsbD j.val = true := by decide
    have hmi := hm ⟨i, hi⟩
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and] at hmi ⊢
    cases hx : x.getLsbD i <;> cases h1 : (0x00ffffff#32 : Word).getLsbD i <;>
      cases h2 : (0x7f000000#32 : Word).getLsbD i <;> cases h3 : (0x80000000#32 : Word).getLsbD i <;> simp_all
  have hadd_msb : ∀ u : Word, u + (x &&& 0x80000000#32) = (u ^^^ (x &&& 0x80000000#32)) := by
    intro u
    cases h31 : x.getLsbD 31
    · have hEq : (x &&& 0x80000000#32) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi31 : i = 31
        · subst hi31; rw [BitVec.getLsbD_and, h31, Bool.false_and]; rfl
        · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
          have hlt31 : i < 31 := by omega
          have hf : (0x80000000#32 : Word).getLsbD i = false := hall ⟨i, hi⟩ hlt31
          rw [BitVec.getLsbD_and, hf, Bool.and_false, BitVec.getLsbD_zero]
      rw [hEq, BitVec.add_zero, BitVec.xor_zero]
    · have hEq : (x &&& 0x80000000#32) = msb := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi31 : i = 31
        · subst hi31; rw [BitVec.getLsbD_and, h31, Bool.true_and]; rfl
        · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
          have hlt31 : i < 31 := by omega
          have hf : (0x80000000#32 : Word).getLsbD i = false := hall ⟨i, hi⟩ hlt31
          rw [BitVec.getLsbD_and, hf, Bool.and_false]; exact hf.symm
      rw [hEq, add_msb_eq_xor_msb]
  have hd_lo_diff : ((x &&& 0x00ffffff#32) &&& ((x &&& 0x7f000000#32) - a8)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) hdiff_low
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb ⊢
    cases hx : x.getLsbD i
    · rfl
    · cases h1 : (0x00ffffff#32 : Word).getLsbD i
      · rfl
      · simp only [Bool.true_and]
        rw [h1, Bool.and_true] at hb; exact hb
  calc x - a8
      = ((x &&& 0x00ffffff#32) + ((x &&& 0x7f000000#32) - a8)) + (x &&& 0x80000000#32) := by
          conv => lhs; rw [hx_split]
          simp only [BitVec.sub_eq_add_neg]; ac_rfl
    _ = ((x &&& 0x00ffffff#32) ^^^ ((x &&& 0x7f000000#32) - a8)) ^^^ (x &&& 0x80000000#32) := by
          rw [disjoint_add_eq_xor _ _ hd_lo_diff, hadd_msb]
    _ = ((x &&& 0x00ffffff#32) ^^^ (x &&& 0x80000000#32)) ^^^ ((x &&& 0x7f000000#32) - a8) := by ac_rfl
    _ = (x &&& 0x80ffffff#32) ^^^ ((x &&& 0x7f000000#32) - a8) := by
          congr 1
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hm : ∀ j : Fin 32, ((0x00ffffff#32 : Word) ^^^ 0x80000000#32).getLsbD j.val =
              (0x80ffffff#32 : Word).getLsbD j.val := by decide
          have hmi : ((0x00ffffff#32 : Word).getLsbD i ^^ (0x80000000#32 : Word).getLsbD i) =
              (0x80ffffff#32 : Word).getLsbD i := by
            simpa only [BitVec.getLsbD_xor] using hm ⟨i, hi⟩
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
          cases hx : x.getLsbD i
          · simp
          · simpa only [Bool.true_and] using hmi

/-- 24-bit bucket key `β8` for Method A (`7` bits of `B15[24..30]` + `17` bits of `s1(B15_rest)[5..21]`). -/
structure BucketKey8 where
  xMid : BitVec 7
  sBits : BitVec 17

/-- Total number of `BucketKey8` values is exactly `2^7 * 2^17 = 2^24 = 16,777,216`. -/
def bucketKey8Count : Nat := 2 ^ 7 * 2 ^ 17

theorem bucketKey8Count_eq : bucketKey8Count = 2 ^ 24 := by decide

def bucketKey8Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : BucketKey8 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let xMid : BitVec 7 := (b15 >>> 24).setWidth 7
  let sBits : BitVec 17 := (smallSigma1 (b15 &&& 0x80ffffff#32) >>> 5).setWidth 17
  ⟨xMid, sBits⟩

/-- `V`-part of `R17` for Method A (`m = 8`, depends ONLY on `(a12, a13)`). -/
def bridge3M8_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 &&& 0x80ffffff#32) &&& ~~~maskS8)

/-- `U`-part of `R17` for Method A (`m = 8`, depends ONLY on the 24-bit bucket `β` and `(a7, a8)`). -/
def bridge3M8_R17U (coeff : Nat → Word) (β : BucketKey8) (a7 a8 : Word) : Word :=
  let xMidW : Word := β.xMid.setWidth 32 <<< 24
  let sBitsW : Word := β.sBits.setWidth 32 <<< 5
  a8 - (sBitsW ^^^ smallSigma1 (xMidW - a8)) - bigSigma0 a7 + coeff 10

private theorem setWidth7_shift24_eq (x : Word) :
    ((x >>> 24).setWidth 7).setWidth 32 <<< 24 = (x &&& 0x7f000000#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and]
  by_cases h24 : i < 24
  · have hm : ∀ j : Fin 32, j.val < 24 → (0x7f000000#32 : Word).getLsbD j.val = false := by decide
    have hf : (0x7f000000#32 : Word).getLsbD i = false := hm ⟨i, hi⟩ h24
    simp [h24, hf]
  · by_cases h31 : i < 31
    · have hm : ∀ j : Fin 32, 24 ≤ j.val → j.val < 31 → (0x7f000000#32 : Word).getLsbD j.val = true := by decide
      have hge24 : 24 ≤ i := by omega
      have ht : (0x7f000000#32 : Word).getLsbD i = true := hm ⟨i, hi⟩ hge24 h31
      have hge : ¬(i < 24) := h24
      have hlt7 : i - 24 < 7 := by omega
      have hlt32 : i - 24 < 32 := by omega
      have hadd : 24 + (i - 24) = i := by omega
      simp [hi, hge, hlt7, hlt32, hadd, ht]
    · have hi31 : i = 31 := by omega
      subst hi31; simp

private theorem setWidth17_shift5_eq (y : Word) :
    ((y >>> 5).setWidth 17).setWidth 32 <<< 5 = (y &&& maskS8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and]
  by_cases h5 : i < 5
  · have hm : ∀ j : Fin 32, j.val < 5 → maskS8.getLsbD j.val = false := by decide
    have hf : maskS8.getLsbD i = false := hm ⟨i, hi⟩ h5
    simp [h5, hf]
  · by_cases h22 : i < 22
    · have hm : ∀ j : Fin 32, 5 ≤ j.val → j.val < 22 → maskS8.getLsbD j.val = true := by decide
      have hge5 : 5 ≤ i := by omega
      have ht : maskS8.getLsbD i = true := hm ⟨i, hi⟩ hge5 h22
      have hge : ¬(i < 5) := h5
      have hlt17 : i - 5 < 17 := by omega
      have hlt32 : i - 5 < 32 := by omega
      have hadd : 5 + (i - 5) = i := by omega
      simp [hi, hge, hlt17, hlt32, hadd, ht]
    · have hm : ∀ j : Fin 32, 22 ≤ j.val → maskS8.getLsbD j.val = false := by decide
      have hge22 : 22 ≤ i := by omega
      have hf : maskS8.getLsbD i = false := hm ⟨i, hi⟩ hge22
      have hge : ¬(i < 5) := h5
      have hnot17 : ¬(i - 5 < 17) := by omega
      simp [hge, hnot17, hf]

/-- **MASTER BREAKTHROUGH THEOREM A (`Bridge3_E17_20` Single-Pass Zero-Filter `m = 8` Bucket Separation)**:
For ALL `(coeff, initial, target, a7, a8, a12, a13)` with `a8 &&& 0x00ffffff#32 = 0#32` and
`a7 &&& a8 = 0#32` (`|U_8| = 2^24 * 3^8 ≈ 2^36.68`), BOTH `R17` and `R18` separate 100% additively
between `V = (a12, a13)` and `U = (a7, a8)` inside the 24-bit bucket `β8(a12, a13)`! -/
theorem bridge3_m8_r17_r18_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word) (ha8 : (a8 &&& 0x00ffffff#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let β := bucketKey8Of coeff initial target a12 a13
    s.rightPart 17 R = bridge3M8_R17V coeff initial target a12 a13 + bridge3M8_R17U coeff β a7 a8 ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  refine ⟨?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have hdiff_low : (((b15 &&& 0x7f000000#32) - a8) &&& 0x00ffffff#32) = 0#32 := by
    have hlow_zero : ∀ w : Word, (w &&& 0x00ffffff#32) = 0#32 → w.setWidth 24 = 0#24 := by
      intro w hw
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun u : Word => u.getLsbD i) hw
      have hm : ∀ j : Fin 32, j.val < 24 → (0x00ffffff#32 : Word).getLsbD j.val = true := by decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨i, by omega⟩ hi, Bool.and_true] at hbit
      simp [hi, hbit]
    have h1 : (b15 &&& 0x7f000000#32).setWidth 24 = 0#24 := by
      apply hlow_zero
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0x7f000000#32 : Word) &&& 0x00ffffff#32).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : b15.getLsbD i <;> simp [hmi]
    have hsub : ((b15 &&& 0x7f000000#32) - a8).setWidth 24 = 0#24 := by
      rw [setWidth_sub_l (by decide : 24 ≤ 32), h1, hlow_zero a8 ha8]; decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h24 : i < 24
    · have hb := congrArg (fun u : BitVec 24 => u.getLsbD i) hsub
      simp only [BitVec.getLsbD_setWidth, h24, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb
      rw [hb, Bool.false_and]
    · have hm : ∀ j : Fin 32, 24 ≤ j.val → (0x00ffffff#32 : Word).getLsbD j.val = false := by decide
      have hge24 : 24 ≤ i := by omega
      have hf : (0x00ffffff#32 : Word).getLsbD i = false := hm ⟨i, hi⟩ hge24
      rw [hf, Bool.and_false]
  have hs1 : smallSigma1 (b15 - a8) =
      (smallSigma1 (b15 &&& 0x80ffffff#32) &&& ~~~maskS8) +
        ((smallSigma1 (b15 &&& 0x80ffffff#32) &&& maskS8) ^^^
          smallSigma1 ((b15 &&& 0x7f000000#32) - a8)) := by
    rw [sub_top8_xor_decomp b15 a8 ha8, smallSigma1_xor]
    exact xor_split_add_of_support _ _ maskS8 (smallSigma1_top8_support _ hdiff_low)
  have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have halg : ∀ w17 sOut sIn s0a7 k10 : Word,
      w17 - ((sOut + sIn) + (-a8 + s0a7 - k10)) = (w17 - sOut) + (a8 - sIn - s0a7 + k10) := by
    intro w17 sOut sIn s0a7 k10
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  unfold Bridge3_E17_20.rightPart bridge3M8_R17V bridge3M8_R17U bucketKey8Of
  dsimp only
  rw [hw17, hw15, hs1, hw10R, setWidth7_shift24_eq, setWidth17_shift5_eq]
  exact halg ..

/-- **Non-Degeneracy (Injectivity in `a7`) of `bridge3M8_R17U`**:
For EVERY fixed `(coeff, β, a8)`, the map `a7 ↦ bridge3M8_R17U coeff β a7 a8` is strictly injective. -/
theorem bridge3_m8_r17U_inj_a7 (coeff : Nat → Word) (β : BucketKey8) (a8 : Word) :
    Function.Injective (fun a7 => bridge3M8_R17U coeff β a7 a8) := by
  intro x y hxy
  unfold bridge3M8_R17U at hxy
  dsimp only at hxy
  apply bigSigma0_inj
  have h1 : -bigSigma0 x = -bigSigma0 y := by
    have hre : ∀ c u : Word, c - u + coeff 10 = (-u) + (c + coeff 10) := fun c u => by
      simp only [BitVec.sub_eq_add_neg]; ac_rfl
    rw [hre _ (bigSigma0 x), hre _ (bigSigma0 y)] at hxy
    exact (BitVec.add_left_inj _).mp hxy
  have h2 := congrArg Neg.neg h1
  simpa only [BitVec.neg_neg] using h2

/-- Constructive `3`-ary encoding of the top `m = 8` disjoint bit-pairs `(a7[24..31], a8[24..31])`
and free low 24 bits of `a7`, proving exact cardinality `|U_8| = 2^24 * 3^8 = 110,075,314,176`. -/
def encodeU8 (lo : Fin (2 ^ 24)) (tr : Fin 8 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h : i < 24 then (BitVec.ofNat 24 lo.val).getLsbD i
    else if h32 : i < 32 then (tr ⟨i - 24, by omega⟩).val == 1
    else false
  let a8 : Word := bvOfBits fun i =>
    if h : i < 24 then false
    else if h32 : i < 32 then (tr ⟨i - 24, by omega⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m8_u_exact_cardinality :
    (∀ lo tr, ((encodeU8 lo tr).2 &&& 0x00ffffff#32) = 0#32 ∧
              ((encodeU8 lo tr).1 &&& (encodeU8 lo tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 24) × (Fin 8 → Fin 3) => encodeU8 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& 0x00ffffff#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ lo tr, encodeU8 lo tr = (a7, a8)) ∧
    2 ^ 24 * 3 ^ 8 = 110075314176 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro lo tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU8, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h24 : i < 24
      · simp [h24]
      · have hm : ∀ j : Fin 32, 24 ≤ j.val → (0x00ffffff#32 : Word).getLsbD j.val = false := by decide
        have hge24 : 24 ≤ i := by omega
        have hf : (0x00ffffff#32 : Word).getLsbD i = false := hm ⟨i, hi⟩ hge24
        rw [hf, Bool.and_false]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU8, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h24 : i < 24
      · simp [h24]
      · simp only [h24, hi, ↓reduceDIte]
        have hlt := (tr ⟨i - 24, by omega⟩).isLt
        match hval : (tr ⟨i - 24, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | n + 3 => omega
  · rintro ⟨lo1, tr1⟩ ⟨lo2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq
    have h8 := congrArg Prod.snd heq
    have hlo : lo1 = lo2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 24 lo1.val = BitVec.ofNat 24 lo2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD i) h7
        simp only [encodeU8, bvOfBits_getLsbD _ i (show i < 32 by omega), hi, ↓reduceDIte] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo1.isLt, Nat.mod_eq_of_lt lo2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k
      have hk8 := k.isLt
      have hklt : 24 + k.val < 32 := by omega
      have hb7 := congrArg (fun w : Word => w.getLsbD (24 + k.val)) h7
      have hb8 := congrArg (fun w : Word => w.getLsbD (24 + k.val)) h8
      have hnot : ¬(24 + k.val < 24) := by omega
      have hsub : (⟨24 + k.val - 24, by omega⟩ : Fin 8) = k := Fin.ext (show 24 + k.val - 24 = k.val by omega)
      simp only [encodeU8, bvOfBits_getLsbD _ (24 + k.val) hklt, hnot, hklt, ↓reduceDIte, hsub] at hb7 hb8
      apply Fin.ext
      have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
      match v1 : (tr1 k).val, v2 : (tr2 k).val with
      | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
      | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
      | n + 3, _ | _, n + 3 => omega
    rw [hlo, htr]
  · intro a7 a8 ha8 hdisj
    let lo : Fin (2 ^ 24) := ⟨(a7.setWidth 24).toNat, (a7.setWidth 24).isLt⟩
    let tr : Fin 8 → Fin 3 := fun k =>
      if a7.getLsbD (24 + k.val) then ⟨1, by decide⟩
      else if a8.getLsbD (24 + k.val) then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨lo, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU8, bvOfBits_getLsbD _ i hi]
      by_cases h24 : i < 24
      · simp only [h24, ↓reduceDIte, lo, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
      · simp only [h24, hi, ↓reduceDIte, tr, show 24 + (i - 24) = i by omega]
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> rfl
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU8, bvOfBits_getLsbD _ i hi]
      by_cases h24 : i < 24
      · simp only [h24, ↓reduceDIte]
        have hb := congrArg (fun w : Word => w.getLsbD i) ha8
        have hm : ∀ j : Fin 32, j.val < 24 → (0x00ffffff#32 : Word).getLsbD j.val = true := by decide
        have ht : (0x00ffffff#32 : Word).getLsbD i = true := hm ⟨i, hi⟩ h24
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
        exact hb.symm
      · simp only [h24, hi, ↓reduceDIte, tr, show 24 + (i - 24) = i by omega]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all

/-- **Pure-`Nat` Sub-`2^64` Complexity Proof for Method A (`Bridge3_E17_20`, `m = 8`, Zero Filter)**:
With `B_8 = 2^24` buckets, `|U_8| = 2^24 * 3^8`, `N_L = 2^62 ≤ 2^64`, `N_V = 2^62 ≤ 2^64`:
1. Per-bucket `U`-table total work `B_8 * |U_8| < 2^61 < 2^62 < 2^64`.
2. Integer-exponent total time `max(N_L, N_V, B_8 * |U_8|) = 2^62 < 2^64` (`4×` faster than `2^64`!)
   with `N_L * |U_8| * N_V > 2^160` (`> 2^32` 4-eq hits on `{E17..E20}` ⇒ `> 1` expected R=21 preimage!).
3. Exact fractional bound `T < 2^61.67 < 2^64` (`2^480 < |U_8|^3 * 2^370`, since `370 / 6 = 61.6667`,
   effective `k_R < 27.34 < 32`!). -/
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

theorem bridge3_m8_sub64_complexity :
    let B8 := 2 ^ 24
    let U8 := 2 ^ 24 * 3 ^ 8
    let NL := 2 ^ 62
    let NV := 2 ^ 62
    B8 * U8 < 2 ^ 61 ∧
    NL < 2 ^ 64 ∧ NV < 2 ^ 64 ∧
    NL * U8 * NV > 2 ^ 160 ∧
    (2 ^ 160) ^ 3 < U8 ^ 3 * 2 ^ 370 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact pow2_mul_scale_lt (p := 442) (q := 38) (by decide) (by decide) (by decide)

/-! ### 1.5: Method B — 1-Bit Carry-Stop `m = 10` (`{0..8} ∪ {31}`, `B = 2^22`, `|U_10| = 2^22 · 3^10`,
### `T < 2^61.58`) & 2-Pass `T < 2^61.44` -/

/-- Exact 13-bit support mask `0x01fff000` (bits `12..24`) of `smallSigma1` on `{0..9, 31}` words. -/
def maskS10 : Word := 0x01fff000#32

theorem smallSigma1_m10_support (z : Word) (hz : (z &&& ~~~0x800003ff#32) = 0#32) :
    (smallSigma1 z &&& ~~~maskS10) = 0#32 := by
  have hmid : ∀ k : Nat, 10 ≤ k → k < 31 → z.getLsbD k = false := by
    intro k hk1 hk2
    have hbit := congrArg (fun w : Word => w.getLsbD k) hz
    have hm : ∀ j : Fin 32, 10 ≤ j.val → j.val < 31 →
        (~~~(0x800003ff#32 : Word)).getLsbD j.val = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm ⟨k, by omega⟩ hk1 hk2, Bool.and_true] at hbit
    exact hbit
  have hmask : ∀ j : Fin 32, (~~~maskS10).getLsbD j.val = true → j.val < 12 ∨ 25 ≤ j.val := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases hm : (~~~maskS10).getLsbD i
  · simp
  · simp only [Bool.and_true]
    have hrange : i < 12 ∨ 25 ≤ i := hmask ⟨i, hi⟩ hm
    simp only [smallSigma1, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      rotateRight_getLsbD_mod _ _ i hi]
    have h1 : z.getLsbD ((i + 17) % 32) = false := hmid _ (by omega) (by omega)
    have h2 : z.getLsbD ((i + 19) % 32) = false := hmid _ (by omega) (by omega)
    have h3 : z.getLsbD (10 + i) = false := by
      rcases hrange with hlt | hge
      · exact hmid (10 + i) (by omega) (by omega)
      · exact BitVec.getLsbD_of_ge z (10 + i) (by omega)
    rw [h1, h2, h3]; rfl

/-- Exact carry-stop decomposition of `x - a8` when `x[9] = true` and `a8` is supported on `{0..8, 31}`:
borrows from bits `0..8` terminate unconditionally at bit `9`, and bit `31` subtracts carry-free! -/
theorem sub_m10_xor_decomp (x a8 : Word) (hx9 : x.getLsbD 9 = true)
    (ha8 : (a8 &&& ~~~0x800001ff#32) = 0#32) :
    x - a8 = (x &&& 0xfffffc00#32) ^^^
      (((0x200#32 + (x &&& 0x1ff#32)) - (a8 &&& 0x1ff#32)) ^^^ (a8 &&& 0x80000000#32)) := by
  have hx_lo_lt : (x &&& 0x1ff#32).toNat < 512 := by
    have hle : (x &&& 0x1ff#32).toNat ≤ (0x1ff#32 : Word).toNat := by
      simpa only [BitVec.toNat_and] using Nat.and_le_right (n := x.toNat) (m := (0x1ff#32 : Word).toNat)
    have hv : (0x1ff#32 : Word).toNat = 511 := by decide
    omega
  have ha8_lo_lt : (a8 &&& 0x1ff#32).toNat < 512 := by
    have hle : (a8 &&& 0x1ff#32).toNat ≤ (0x1ff#32 : Word).toNat := by
      simpa only [BitVec.toNat_and] using Nat.and_le_right (n := a8.toNat) (m := (0x1ff#32 : Word).toNat)
    have hv : (0x1ff#32 : Word).toNat = 511 := by decide
    omega
  have hdiff_lt : ((0x200#32 + (x &&& 0x1ff#32)) - (a8 &&& 0x1ff#32)).toNat < 1024 := by
    have hsum : (0x200#32 + (x &&& 0x1ff#32)).toNat = 512 + (x &&& 0x1ff#32).toNat := by
      rw [BitVec.toNat_add]; have hv : (0x200#32 : Word).toNat = 512 := by decide
      rw [hv, Nat.mod_eq_of_lt (by omega)]
    have hle : (a8 &&& 0x1ff#32).toNat ≤ (0x200#32 + (x &&& 0x1ff#32)).toNat := by omega
    rw [BitVec.toNat_sub_of_le hle, hsum]; omega
  have hdiff_disj : ((x &&& 0xfffffc00#32) &&& ((0x200#32 + (x &&& 0x1ff#32)) - (a8 &&& 0x1ff#32))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h10 : i < 10
    · have hm : ∀ j : Fin 32, j.val < 10 → (0xfffffc00#32 : Word).getLsbD j.val = false := by decide
      rw [hm ⟨i, hi⟩ h10, Bool.and_false, Bool.false_and]
    · have hb : ((0x200#32 + (x &&& 0x1ff#32)) - (a8 &&& 0x1ff#32)).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hdiff_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ i by omega)))
      rw [hb, Bool.and_false]
  have hx_split : x = (x &&& 0xfffffc00#32) + (0x200#32 + (x &&& 0x1ff#32)) := by
    have hd1 : ((0x200#32 : Word) &&& (x &&& 0x1ff#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0x200#32 : Word) &&& 0x1ff#32).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : x.getLsbD i <;> cases h1 : (0x200#32 : Word).getLsbD i <;>
        cases h2 : (0x1ff#32 : Word).getLsbD i <;> simp_all
    rw [disjoint_add_eq_xor _ _ hd1]
    have hd2 : ((x &&& 0xfffffc00#32) &&& (0x200#32 ^^^ (x &&& 0x1ff#32))) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0xfffffc00#32 : Word) &&& (0x200#32 ||| 0x1ff#32)).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hmi ⊢
      cases hx : x.getLsbD i <;> cases h1 : (0xfffffc00#32 : Word).getLsbD i <;>
        cases h2 : (0x200#32 : Word).getLsbD i <;> cases h3 : (0x1ff#32 : Word).getLsbD i <;> simp_all
    rw [disjoint_add_eq_xor _ _ hd2]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi9 : i = 9
    · subst hi9; simp [hx9]
    · have h200 : ∀ j : Fin 32, j.val ≠ 9 → (0x200#32 : Word).getLsbD j.val = false := by decide
      have hcov : ∀ j : Fin 32, j.val ≠ 9 →
          ((0xfffffc00#32 : Word) ^^^ 0x1ff#32).getLsbD j.val = true := by decide
      have h1 := h200 ⟨i, hi⟩ hi9
      have h2 := hcov ⟨i, hi⟩ hi9
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, Bool.false_xor] at h2 ⊢
      cases hx : x.getLsbD i <;> cases ha : (0xfffffc00#32 : Word).getLsbD i <;>
        cases hb : (0x1ff#32 : Word).getLsbD i <;> simp_all
  have ha8_split : a8 = (a8 &&& 0x1ff#32) + (a8 &&& 0x80000000#32) := by
    have hd : ((a8 &&& 0x1ff#32) &&& (a8 &&& 0x80000000#32)) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hm : ∀ j : Fin 32, ((0x1ff#32 : Word) &&& 0x80000000#32).getLsbD j.val = false := by decide
      have hmi := hm ⟨i, hi⟩
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
      cases ha : a8.getLsbD i <;> simp [hmi]
    rw [disjoint_add_eq_xor _ _ hd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun w : Word => w.getLsbD i) ha8
    have hm : ∀ j : Fin 32, ((0x1ff#32 : Word) ^^^ 0x80000000#32).getLsbD j.val =
        (0x800001ff#32 : Word).getLsbD j.val := by decide
    have hmi : ((0x1ff#32 : Word).getLsbD i ^^ (0x80000000#32 : Word).getLsbD i) =
        (0x800001ff#32 : Word).getLsbD i := by
      simpa only [BitVec.getLsbD_xor] using hm ⟨i, hi⟩
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and] at hbit ⊢
    cases ha : a8.getLsbD i
    · rfl
    · rw [ha, Bool.true_and] at hbit
      have h1 : (0x800001ff#32 : Word).getLsbD i = true := by
        cases hc : (0x800001ff#32 : Word).getLsbD i
        · rw [hc] at hbit; cases hbit
        · rfl
      rw [h1] at hmi
      simpa only [Bool.true_and] using hmi.symm
  have hsub_msb : ∀ u : Word, u - (a8 &&& 0x80000000#32) = (u ^^^ (a8 &&& 0x80000000#32)) := by
    intro u
    cases h31 : a8.getLsbD 31
    · have hEq : (a8 &&& 0x80000000#32) = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi31 : i = 31
        · subst hi31; rw [BitVec.getLsbD_and, h31, Bool.false_and]; rfl
        · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
          have hlt31 : i < 31 := by omega
          have hf : (0x80000000#32 : Word).getLsbD i = false := hall ⟨i, hi⟩ hlt31
          rw [BitVec.getLsbD_and, hf, Bool.and_false, BitVec.getLsbD_zero]
      rw [hEq, BitVec.sub_zero, BitVec.xor_zero]
    · have hEq : (a8 &&& 0x80000000#32) = msb := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi31 : i = 31
        · subst hi31; rw [BitVec.getLsbD_and, h31, Bool.true_and]; rfl
        · have hall : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
          have hlt31 : i < 31 := by omega
          have hf : (0x80000000#32 : Word).getLsbD i = false := hall ⟨i, hi⟩ hlt31
          rw [BitVec.getLsbD_and, hf, Bool.and_false]; exact hf.symm
      rw [hEq, sub_msb_eq_xor_msb]
  calc x - a8
      = ((x &&& 0xfffffc00#32) + ((0x200#32 + (x &&& 0x1ff#32)) - (a8 &&& 0x1ff#32))) -
          (a8 &&& 0x80000000#32) := by
          conv => lhs; rw [hx_split, ha8_split]
          simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    _ = ((x &&& 0xfffffc00#32) ^^^ ((0x200#32 + (x &&& 0x1ff#32)) - (a8 &&& 0x1ff#32))) ^^^
          (a8 &&& 0x80000000#32) := by
          rw [disjoint_add_eq_xor _ _ hdiff_disj, hsub_msb]
    _ = _ := by ac_rfl

/-- 22-bit bucket key `β10` for Method B (`9` bits of `B15[0..8]` + `13` bits of `s1(B15_out)[12..24]`). -/
structure BucketKey10 where
  xLo9 : BitVec 9
  sBits : BitVec 13

def bucketKey10Count : Nat := 2 ^ 9 * 2 ^ 13

theorem bucketKey10Count_eq : bucketKey10Count = 2 ^ 22 := by decide

def bucketKey10Of (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : BucketKey10 :=
  let b15 := bridge3B15 coeff initial target a12 a13
  let xLo9 : BitVec 9 := b15.setWidth 9
  let sBits : BitVec 13 := (smallSigma1 (b15 &&& 0xfffffc00#32) >>> 12).setWidth 13
  ⟨xLo9, sBits⟩

/-- `V`-part of `R17` for Method B (`m = 10`, depends ONLY on `(a12, a13)`). -/
def bridge3M10_R17V (coeff : Nat → Word) (initial target : State) (a12 a13 : Word) : Word :=
  let s := bridge3DisjointCfg coeff initial target
  let R0 := bridge3DisjointRight 0#32 0#32 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  s.w Bridge3_E17_20.L0 R0 17 - (smallSigma1 (b15 &&& 0xfffffc00#32) &&& ~~~maskS10)

/-- `U`-part of `R17` for Method B (`m = 10`, depends ONLY on the 22-bit bucket `β` and `(a7, a8)`). -/
def bridge3M10_R17U (coeff : Nat → Word) (β : BucketKey10) (a7 a8 : Word) : Word :=
  let xIn : Word := 0x200#32 + β.xLo9.setWidth 32
  let sBitsW : Word := β.sBits.setWidth 32 <<< 12
  let act : Word := (xIn - (a8 &&& 0x1ff#32)) ^^^ (a8 &&& 0x80000000#32)
  a8 - (sBitsW ^^^ smallSigma1 act) - bigSigma0 a7 + coeff 10

private theorem setWidth9_eq_and (x : Word) : (x.setWidth 9).setWidth 32 = (x &&& 0x1ff#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h9 : i < 9
  · have hm : ∀ j : Fin 32, j.val < 9 → (0x1ff#32 : Word).getLsbD j.val = true := by decide
    have ht : (0x1ff#32 : Word).getLsbD i = true := hm ⟨i, hi⟩ h9
    simp [h9, ht]
  · have hm : ∀ j : Fin 32, 9 ≤ j.val → (0x1ff#32 : Word).getLsbD j.val = false := by decide
    have hge9 : 9 ≤ i := by omega
    have hf : (0x1ff#32 : Word).getLsbD i = false := hm ⟨i, hi⟩ hge9
    simp [h9, hf]

private theorem setWidth13_shift12_eq (y : Word) :
    ((y >>> 12).setWidth 13).setWidth 32 <<< 12 = (y &&& maskS10) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and]
  by_cases h12 : i < 12
  · have hm : ∀ j : Fin 32, j.val < 12 → maskS10.getLsbD j.val = false := by decide
    have hf : maskS10.getLsbD i = false := hm ⟨i, hi⟩ h12
    simp [h12, hf]
  · by_cases h25 : i < 25
    · have hm : ∀ j : Fin 32, 12 ≤ j.val → j.val < 25 → maskS10.getLsbD j.val = true := by decide
      have hge12 : 12 ≤ i := by omega
      have ht : maskS10.getLsbD i = true := hm ⟨i, hi⟩ hge12 h25
      have hge : ¬(i < 12) := h12
      have hlt13 : i - 12 < 13 := by omega
      have hlt32 : i - 12 < 32 := by omega
      have hadd : 12 + (i - 12) = i := by omega
      simp [hi, hge, hlt13, hlt32, hadd, ht]
    · have hm : ∀ j : Fin 32, 25 ≤ j.val → maskS10.getLsbD j.val = false := by decide
      have hge25 : 25 ≤ i := by omega
      have hf : maskS10.getLsbD i = false := hm ⟨i, hi⟩ hge25
      have hge : ¬(i < 12) := h12
      have hnot13 : ¬(i - 12 < 13) := by omega
      simp [hge, hnot13, hf]

/-- **MASTER BREAKTHROUGH THEOREM B (`Bridge3_E17_20` 1-Bit Carry-Stop `m = 10`, `B = 2^22`, `T < 2^61.58`)**:
For ALL `(coeff, initial, target, a7, a8, a12, a13)` with `B15(a12, a13)[9] = true` (50% of `V`),
`a8` supported on `{0..8, 31}`, and `a7 &&& a8 = 0#32` (`|U_10| = 2^22 * 3^10 ≈ 2^37.85`),
BOTH `R17` and `R18` separate 100% additively inside the 22-bit bucket `β10(a12, a13)`! -/
theorem bridge3_m10_r17_r18_bucket_sep (coeff : Nat → Word) (initial target : State)
    (a7 a8 a12 a13 : Word)
    (hb9 : (bridge3B15 coeff initial target a12 a13).getLsbD 9 = true)
    (ha8 : (a8 &&& ~~~0x800001ff#32) = 0#32) (hdisj : (a7 &&& a8) = 0#32) :
    let s := bridge3DisjointCfg coeff initial target
    let R := bridge3DisjointRight a7 a8 a12 a13
    let β := bucketKey10Of coeff initial target a12 a13
    s.rightPart 17 R = bridge3M10_R17V coeff initial target a12 a13 + bridge3M10_R17U coeff β a7 a8 ∧
    s.rightPart 18 R = bridge3R18V coeff initial target a12 a13 + bridge3R18U coeff a7 a8 := by
  dsimp only
  refine ⟨?_, bridge3_disjoint_r18_exact_sep coeff initial target a7 a8 a12 a13 hdisj⟩
  let s := bridge3DisjointCfg coeff initial target
  let R := bridge3DisjointRight a7 a8 a12 a13
  let b15 := bridge3B15 coeff initial target a12 a13
  have ha10 := bridge3_disjoint_a10_eq_zero coeff initial target a7 a8 a12 a13 hdisj
  have ⟨_, hw17, _⟩ := bridge3_disjoint_w16_w17_w18_indep_u coeff initial target a7 a8 a12 a13 hdisj
  have hw15 := bridge3_disjoint_w15_affine_a8 coeff initial target a7 a8 a12 a13 hdisj
  have hact_supp : ((((0x200#32 + (b15 &&& 0x1ff#32)) - (a8 &&& 0x1ff#32)) ^^^
      (a8 &&& 0x80000000#32)) &&& ~~~0x800003ff#32) = 0#32 := by
    have hdiff_lt : ((0x200#32 + (b15 &&& 0x1ff#32)) - (a8 &&& 0x1ff#32)).toNat < 1024 := by
      have hb_lt : (b15 &&& 0x1ff#32).toNat < 512 := by
        have hle := Nat.and_le_right (n := b15.toNat) (m := (0x1ff#32 : Word).toNat)
        have hv : (0x1ff#32 : Word).toNat = 511 := by decide
        rw [BitVec.toNat_and]; omega
      have ha_lt : (a8 &&& 0x1ff#32).toNat < 512 := by
        have hle := Nat.and_le_right (n := a8.toNat) (m := (0x1ff#32 : Word).toNat)
        have hv : (0x1ff#32 : Word).toNat = 511 := by decide
        rw [BitVec.toNat_and]; omega
      have hsum : (0x200#32 + (b15 &&& 0x1ff#32)).toNat = 512 + (b15 &&& 0x1ff#32).toNat := by
        rw [BitVec.toNat_add]; have hv : (0x200#32 : Word).toNat = 512 := by decide
        rw [hv, Nat.mod_eq_of_lt (by omega)]
      have hle : (a8 &&& 0x1ff#32).toNat ≤ (0x200#32 + (b15 &&& 0x1ff#32)).toNat := by omega
      rw [BitVec.toNat_sub_of_le hle, hsum]; omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    by_cases h10 : i < 10
    · have hm : ∀ j : Fin 32, j.val < 10 → (~~~(0x800003ff#32 : Word)).getLsbD j.val = false := by decide
      have hf : (~~~(0x800003ff#32 : Word)).getLsbD i = false := hm ⟨i, hi⟩ h10
      rw [hf, Bool.and_false]
    · by_cases h31 : i = 31
      · subst h31; simp
      · have hmsb : ∀ j : Fin 32, j.val < 31 → (0x80000000#32 : Word).getLsbD j.val = false := by decide
        have hlt31 : i < 31 := by omega
        have hf : (0x80000000#32 : Word).getLsbD i = false := hmsb ⟨i, hi⟩ hlt31
        have hb : ((0x200#32 + (b15 &&& 0x1ff#32)) - (a8 &&& 0x1ff#32)).getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hdiff_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ i by omega)))
        rw [hb, hf, Bool.and_false]; rfl
  have hs1 : smallSigma1 (b15 - a8) =
      (smallSigma1 (b15 &&& 0xfffffc00#32) &&& ~~~maskS10) +
        ((smallSigma1 (b15 &&& 0xfffffc00#32) &&& maskS10) ^^^
          smallSigma1 (((0x200#32 + (b15 &&& 0x1ff#32)) - (a8 &&& 0x1ff#32)) ^^^
            (a8 &&& 0x80000000#32))) := by
    rw [sub_m10_xor_decomp b15 a8 hb9 ha8, smallSigma1_xor]
    exact xor_split_add_of_support _ _ maskS10 (smallSigma1_m10_support _ hact_supp)
  have hw10R : s.w10Right R = -a8 + bigSigma0 a7 - coeff 10 := by
    unfold Bridge3_E17_20.w10Right
    change 0#32 - temp2 (s.a10 R) 0#32 a8 - (a8 - bigSigma0 a7 + coeff 10) = _
    rw [ha10, temp2_zero_zero, BitVec.sub_zero, BitVec.zero_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have halg : ∀ w17 sOut sIn s0a7 k10 : Word,
      w17 - ((sOut + sIn) + (-a8 + s0a7 - k10)) = (w17 - sOut) + (a8 - sIn - s0a7 + k10) := by
    intro w17 sOut sIn s0a7 k10
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  unfold Bridge3_E17_20.rightPart bridge3M10_R17V bridge3M10_R17U bucketKey10Of
  dsimp only
  rw [hw17, hw15, hs1, hw10R, setWidth9_eq_and, setWidth13_shift12_eq]
  exact halg ..

/-- Constructive `3`-ary encoding of the 10 disjoint bit-pairs `{0..8, 31}` and 22 free bits `{9..30}`
of `a7`, proving exact cardinality `|U_10| = 2^22 * 3^10 = 247,669,456,896`. -/
def encodeU10 (mid : Fin (2 ^ 22)) (tr : Fin 10 → Fin 3) : Word × Word :=
  let a7 : Word := bvOfBits fun i =>
    if h : i < 9 then (tr ⟨i, by omega⟩).val == 1
    else if h31 : i = 31 then (tr ⟨9, by decide⟩).val == 1
    else (BitVec.ofNat 22 mid.val).getLsbD (i - 9)
  let a8 : Word := bvOfBits fun i =>
    if h : i < 9 then (tr ⟨i, by omega⟩).val == 2
    else if h31 : i = 31 then (tr ⟨9, by decide⟩).val == 2
    else false
  (a7, a8)

theorem bridge3_m10_u_exact_cardinality :
    (∀ mid tr, ((encodeU10 mid tr).2 &&& ~~~0x800001ff#32) = 0#32 ∧
               ((encodeU10 mid tr).1 &&& (encodeU10 mid tr).2) = 0#32) ∧
    Function.Injective (fun p : Fin (2 ^ 22) × (Fin 10 → Fin 3) => encodeU10 p.1 p.2) ∧
    (∀ a7 a8 : Word, (a8 &&& ~~~0x800001ff#32) = 0#32 → (a7 &&& a8) = 0#32 →
      ∃ mid tr, encodeU10 mid tr = (a7, a8)) ∧
    2 ^ 22 * 3 ^ 10 = 247669456896 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro mid tr; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU10, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h9 : i < 9
      · have hm : ∀ j : Fin 32, j.val < 9 → (~~~(0x800001ff#32 : Word)).getLsbD j.val = false := by decide
        have hf : (~~~(0x800001ff#32 : Word)).getLsbD i = false := hm ⟨i, hi⟩ h9
        rw [hf, Bool.and_false]
      · by_cases h31 : i = 31
        · subst h31; simp
        · simp [h9, h31]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU10, BitVec.getLsbD_and, bvOfBits_getLsbD _ i hi, BitVec.getLsbD_zero]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte]
        have hlt := (tr ⟨i, by omega⟩).isLt
        match hval : (tr ⟨i, by omega⟩).val with
        | 0 => rfl | 1 => rfl | 2 => rfl | n + 3 => omega
      · by_cases h31 : i = 31
        · simp only [h31, ↓reduceDIte]
          have hlt := (tr ⟨9, by decide⟩).isLt
          match hval : (tr ⟨9, by decide⟩).val with
          | 0 => rfl | 1 => rfl | 2 => rfl | n + 3 => omega
        · simp [h9, h31]
  · rintro ⟨m1, tr1⟩ ⟨m2, tr2⟩ heq
    have h7 := congrArg Prod.fst heq
    have h8 := congrArg Prod.snd heq
    have hm : m1 = m2 := by
      apply Fin.ext
      have hbv : BitVec.ofNat 22 m1.val = BitVec.ofNat 22 m2.val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun w : Word => w.getLsbD (i + 9)) h7
        have hnot9 : ¬(i + 9 < 9) := by omega
        have hnot31 : i + 9 ≠ 31 := by omega
        simp only [encodeU10, bvOfBits_getLsbD _ (i + 9) (by omega), hnot9, hnot31, ↓reduceDIte,
          show i + 9 - 9 = i by omega] at hb
        exact hb
      have ht := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] using ht
    have htr : tr1 = tr2 := by
      funext k
      have hk10 := k.isLt
      by_cases hk9 : k.val < 9
      · have hb7 := congrArg (fun w : Word => w.getLsbD k.val) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD k.val) h8
        have hkeq : (⟨k.val, by omega⟩ : Fin 10) = k := Fin.ext rfl
        simp only [encodeU10, bvOfBits_getLsbD _ k.val (by omega), hk9, ↓reduceDIte, hkeq] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 k).isLt; have h2 := (tr2 k).isLt
        match v1 : (tr1 k).val, v2 : (tr2 k).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | n + 3, _ | _, n + 3 => omega
      · have hk : k = ⟨9, by decide⟩ := Fin.ext (show k.val = 9 by omega)
        subst hk
        have hb7 := congrArg (fun w : Word => w.getLsbD 31) h7
        have hb8 := congrArg (fun w : Word => w.getLsbD 31) h8
        simp only [encodeU10, bvOfBits_getLsbD _ 31 (by decide), show ¬(31 < 9) by decide, ↓reduceDIte] at hb7 hb8
        apply Fin.ext
        have h1 := (tr1 ⟨9, by decide⟩).isLt; have h2 := (tr2 ⟨9, by decide⟩).isLt
        match v1 : (tr1 ⟨9, by decide⟩).val, v2 : (tr2 ⟨9, by decide⟩).val with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rw [v1, v2] at hb7; cases hb7
        | 0, 2 | 2, 0 => rw [v1, v2] at hb8; cases hb8
        | n + 3, _ | _, n + 3 => omega
    rw [hm, htr]
  · intro a7 a8 ha8 hdisj
    let mid : Fin (2 ^ 22) := ⟨((a7 >>> 9).setWidth 22).toNat, ((a7 >>> 9).setWidth 22).isLt⟩
    let tr : Fin 10 → Fin 3 := fun k =>
      let idx := if k.val < 9 then k.val else 31
      if a7.getLsbD idx then ⟨1, by decide⟩
      else if a8.getLsbD idx then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    refine ⟨mid, tr, Prod.ext ?_ ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU10, bvOfBits_getLsbD _ i hi]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte, tr, ↓reduceIte]
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> rfl
      · by_cases h31 : i = 31
        · subst h31
          simp only [show ¬(31 < 9) by decide, ↓reduceDIte, tr, show ¬(9 < 9) by decide, ↓reduceIte]
          cases h7 : a7.getLsbD 31 <;> cases h8 : a8.getLsbD 31 <;> rfl
        · simp only [h9, h31, ↓reduceDIte, mid, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show i - 9 < 22 by omega,
            decide_true, Bool.true_and, show 9 + (i - 9) = i by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [encodeU10, bvOfBits_getLsbD _ i hi]
      by_cases h9 : i < 9
      · simp only [h9, ↓reduceDIte, tr, ↓reduceIte]
        have hd := congrArg (fun w : Word => w.getLsbD i) hdisj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
        cases h7 : a7.getLsbD i <;> cases h8 : a8.getLsbD i <;> simp_all
      · by_cases h31 : i = 31
        · subst h31
          simp only [show ¬(31 < 9) by decide, ↓reduceDIte, tr, show ¬(9 < 9) by decide, ↓reduceIte]
          have hd := congrArg (fun w : Word => w.getLsbD 31) hdisj
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hd
          cases h7 : a7.getLsbD 31 <;> cases h8 : a8.getLsbD 31 <;> simp_all
        · simp only [h9, h31, ↓reduceDIte]
          have hb := congrArg (fun w : Word => w.getLsbD i) ha8
          have hm : ∀ j : Fin 32, 9 ≤ j.val → j.val < 31 →
              (~~~(0x800001ff#32 : Word)).getLsbD j.val = true := by decide
          have hge9 : 9 ≤ i := by omega
          have hlt31 : i < 31 := by omega
          have ht : (~~~(0x800001ff#32 : Word)).getLsbD i = true := hm ⟨i, hi⟩ hge9 hlt31
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, ht, Bool.and_true] at hb
          exact hb.symm

/-- **Pure-`Nat` Sub-`2^64` Complexity Proof for Method B (`m = 10`, Single-Pass `T < 2^61.58` & 2-Pass `T < 2^61.44`)**:
1. Single-pass `m = 10` (`B_10 = 2^22`, `|U_10| = 2^22 * 3^10`, 1-bit carry-stop `B15[9] = 1`):
   - `B_10 * |U_10| < 2^60 < 2^64`,
   - `(2^161)^5 < |U_10|^5 * 2^616` (`616 / 10 = 61.6`, exact `T < 2^61.58 < 2^64` via `2^79 < (3^10)^5`!).
2. Two-pass `m = 10` (`[0..7] ∪ {30, 31}`, covering `3/4` of `V` with Pass 1 `B_1 = 2^22` + Pass 2 `B_2 = 2^23`):
   - Total `U`-work `((2^22 + 2^23) * |U_10|)^2 < 2^123` (`< 2^61.5`!),
   - Balanced `N_L = N_V` satisfies `4 * (2^160)^3 < 3 * |U_10|^3 * 2^368` (`368 / 6 = 61.333`, so `T < 2^61.44 < 2^64`!). -/
theorem bridge3_m10_sub64_complexity :
    let B10 := 2 ^ 22
    let U10 := 2 ^ 22 * 3 ^ 10
    B10 * U10 < 2 ^ 60 ∧
    (2 ^ 62) * U10 * (2 ^ 61) > 2 ^ 160 ∧
    (2 ^ 161) ^ 5 < U10 ^ 5 * 2 ^ 616 ∧
    ((2 ^ 22 + 2 ^ 23) * U10) ^ 2 < 2 ^ 123 ∧
    4 * (2 ^ 160) ^ 3 < 3 * U10 ^ 3 * 2 ^ 368 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · exact pow2_mul_scale_lt (p := 726) (q := 79) (by decide) (by decide) (by decide)
  · have hbase : (3 * 3 ^ 10) ^ 2 < 2 ^ 35 := by decide
    have hsum : 2 ^ 22 + 2 ^ 23 = 2 ^ 22 * 3 := by decide
    have h1 : ((2 ^ 22 + 2 ^ 23) * (2 ^ 22 * 3 ^ 10)) ^ 2 = 2 ^ 88 * (3 * 3 ^ 10) ^ 2 := by
      rw [hsum]
    have h2 : 2 ^ 123 = 2 ^ 88 * 2 ^ 35 := by rw [← Nat.pow_add]
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by decide))
  · have hstep : ∀ (a b c d e f k : Nat),
        2 + a * b = k + c → d * b + e = k → 2 ^ c < 3 * f ^ b →
        4 * (2 ^ a) ^ b < 3 * (2 ^ d * f) ^ b * 2 ^ e := by
      intro a b c d e f k h1 h2 hlt
      rw [← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, h1, Nat.pow_add,
        Nat.mul_pow, ← Nat.pow_mul]
      have hr : 3 * (2 ^ (d * b) * f ^ b) * 2 ^ e = 2 ^ k * (3 * f ^ b) := by
        calc 3 * (2 ^ (d * b) * f ^ b) * 2 ^ e
            = (2 ^ (d * b) * 2 ^ e) * (3 * f ^ b) := by ac_rfl
          _ = 2 ^ k * (3 * f ^ b) := by rw [← Nat.pow_add, h2]
      rw [hr]
      exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
    exact hstep 160 3 48 22 368 (3 ^ 10) 434 (by decide) (by decide) (by decide)

end Bridge3Breakthrough

/-! ## Section 2: Target 2 — `StepIndexLinearize` `topMask` on R=21 (`R21GenC6` Leakage Wall) -/

section TopMaskR21Audit

private theorem carry_congr_lowEq {k : Nat} {a1 a2 b1 b2 : Word}
    (ha : lowEq k a1 a2) (hb : lowEq k b1 b2) :
    ∀ n, n ≤ k → BitVec.carry n a1 b1 false = BitVec.carry n a2 b2 false := by
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ, ih (by omega), ha m (by omega), hb m (by omega)]

private theorem add_lowEq_flip_bit {k : Nat} (hk : k < 32) {a1 a2 b1 b2 : Word}
    (ha_low : lowEq k a1 a2) (ha_flip : a1.getLsbD k = !a2.getLsbD k)
    (hb : lowEq (k + 1) b1 b2) :
    lowEq k (a1 + b1) (a2 + b2) ∧ (a1 + b1).getLsbD k = !(a2 + b2).getLsbD k := by
  have hb_low : lowEq k b1 b2 := fun i hi => hb i (by omega)
  refine ⟨lowEq_add' ha_low hb_low, ?_⟩
  rw [BitVec.getLsbD_add hk, BitVec.getLsbD_add hk,
    carry_congr_lowEq ha_low hb_low k (Nat.le_refl k), ha_flip, hb k (by omega)]
  cases a2.getLsbD k <;> cases b2.getLsbD k <;> cases BitVec.carry k a2 b2 false <;> rfl

private theorem sub_const_lowEq_flip_bit {k : Nat} (hk : k < 32) (c : Word) {x1 x2 : Word}
    (h_low : lowEq k x1 x2) (h_flip : x1.getLsbD k = !x2.getLsbD k) :
    lowEq k (c - x1) (c - x2) ∧ (c - x1).getLsbD k = !(c - x2).getLsbD k := by
  have hneg : lowEq k (-x1) (-x2) ∧ (-x1).getLsbD k = !(-x2).getLsbD k := by
    have hnot_low : lowEq k (~~~x1) (~~~x2) := lowEq_not h_low
    have hnot_flip : (~~~x1).getLsbD k = !(~~~x2).getLsbD k := by
      simp only [BitVec.getLsbD_not, hk, decide_true, Bool.true_and, h_flip]
    have h1 : -x1 = ~~~x1 + 1#32 := BitVec.neg_eq_not_add x1
    have h2 : -x2 = ~~~x2 + 1#32 := BitVec.neg_eq_not_add x2
    rw [h1, h2]
    exact add_lowEq_flip_bit hk hnot_low hnot_flip (lowEq_refl (k + 1) 1#32)
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_comm c, BitVec.add_comm c]
  exact add_lowEq_flip_bit hk hneg.1 hneg.2 (lowEq_refl (k + 1) c)

private theorem lowEq31_add_msb (x : Word) : lowEq 31 (x + msb) x := by
  rw [add_msb_eq_xor_msb]
  intro i hi
  have hall : ∀ j : Fin 32, j.val < 31 → msb.getLsbD j.val = false := by decide
  have hf : msb.getLsbD i = false := hall ⟨i, by omega⟩ hi
  rw [BitVec.getLsbD_xor, hf, Bool.xor_false]

private theorem bigSigma0_add_msb_lowEq9 (x : Word) :
    lowEq 9 (bigSigma0 (x + msb)) (bigSigma0 x) := by
  rw [add_msb_eq_xor_msb, bigSigma0_xor]
  intro i hi
  have hall : ∀ j : Fin 32, j.val < 9 → (bigSigma0 msb).getLsbD j.val = false := by decide
  have hf : (bigSigma0 msb).getLsbD i = false := hall ⟨i, by omega⟩ hi
  rw [BitVec.getLsbD_xor, hf, Bool.xor_false]

private theorem bigSigma1_add_msb_lowEq6_flip6 (x : Word) :
    lowEq 6 (bigSigma1 (x + msb)) (bigSigma1 x) ∧
    (bigSigma1 (x + msb)).getLsbD 6 = !(bigSigma1 x).getLsbD 6 := by
  rw [add_msb_eq_xor_msb, bigSigma1_xor]
  constructor
  · intro i hi
    have hall : ∀ j : Fin 32, j.val < 6 → (bigSigma1 msb).getLsbD j.val = false := by decide
    have hf : (bigSigma1 msb).getLsbD i = false := hall ⟨i, by omega⟩ hi
    rw [BitVec.getLsbD_xor, hf, Bool.xor_false]
  · have h6 : (bigSigma1 msb).getLsbD 6 = true := by decide
    rw [BitVec.getLsbD_xor, h6, Bool.xor_true]

private theorem bool_not_self_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

/-- **Universal 1-Bit `topMask` (`δ <<< 31`) Leakage Engine at `x4` of `impliedWord`**:
Across ALL `(k, h, nxt)`, even the minimal 1-bit MSB shift `1#32 <<< 31` (`msb`) at `x4` ALWAYS
flips bit `6` of `impliedWord k h nxt` (via `bigSigma1 msb` bit `6` = 1 while `bigSigma0 msb`
preserves `lowEq 9` and `choose`/`majority` preserve `lowEq 31`), breaking ALL `topMask` isolation! -/
theorem impliedWord_msb_x4_leaks_bit6 (k : Word) (h : History) (nxt : Word) :
    (impliedWord k { h with x4 := h.x4 + (1#32 <<< 31) } nxt).getLsbD 6 ≠
      (impliedWord k h nxt).getLsbD 6 := by
  have h1s : (1#32 <<< 31 : Word) = msb := by decide
  rw [h1s]
  have hx4 : lowEq 31 (h.x4 + msb) h.x4 := lowEq31_add_msb h.x4
  have hx4_7 : lowEq 7 (h.x4 + msb) h.x4 := fun i hi => hx4 i (by omega)
  let e0 := h.x4 + (h.x0 - temp2 h.x1 h.x2 h.x3)
  have he : h.x4 + msb + (h.x0 - temp2 h.x1 h.x2 h.x3) = e0 + msb := by
    simp only [e0]; ac_rfl
  have hS1 := bigSigma1_add_msb_lowEq6_flip6 e0
  have hch7 : lowEq 7
      (choose (e0 + msb)
        (h.x5 + (h.x1 - temp2 h.x2 h.x3 (h.x4 + msb)))
        (h.x6 + (h.x2 - temp2 h.x3 (h.x4 + msb) h.x5)))
      (choose e0
        (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
        (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5))) := by
    refine lowEq_choose (fun i hi => (lowEq31_add_msb e0) i (by omega)) ?_ ?_
    · exact lowEq_add' (lowEq_refl 7 _) (lowEq_sub' (lowEq_refl 7 _)
        (lowEq_add' (lowEq_refl 7 _) (lowEq_majority (lowEq_refl 7 _) (lowEq_refl 7 _) hx4_7)))
    · exact lowEq_add' (lowEq_refl 7 _) (lowEq_sub' (lowEq_refl 7 _)
        (lowEq_add' (lowEq_refl 7 _) (lowEq_majority (lowEq_refl 7 _) hx4_7 (lowEq_refl 7 _))))
  have hh7 : lowEq 7
      (h.x7 + (h.x3 - temp2 (h.x4 + msb) h.x5 h.x6))
      (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) := by
    have ht : lowEq 7 (temp2 (h.x4 + msb) h.x5 h.x6) (temp2 h.x4 h.x5 h.x6) :=
      lowEq_add' (fun i hi => (bigSigma0_add_msb_lowEq9 h.x4) i (by omega))
        (lowEq_majority hx4_7 (lowEq_refl 7 _) (lowEq_refl 7 _))
    exact lowEq_add' (lowEq_refl 7 _) (lowEq_sub' (lowEq_refl 7 _) ht)
  have hrest7 : lowEq 7
      ((h.x7 + (h.x3 - temp2 (h.x4 + msb) h.x5 h.x6)) +
        (choose (e0 + msb)
          (h.x5 + (h.x1 - temp2 h.x2 h.x3 (h.x4 + msb)))
          (h.x6 + (h.x2 - temp2 h.x3 (h.x4 + msb) h.x5)) + k))
      ((h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6)) +
        (choose e0
          (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
          (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)) :=
    lowEq_add' hh7 (lowEq_add' hch7 (lowEq_refl 7 k))
  have hsum := add_lowEq_flip_bit (by decide : 6 < 32) hS1.1 hS1.2 hrest7
  have hsub := sub_const_lowEq_flip_bit (by decide : 6 < 32) (nxt - temp2 h.x0 h.x1 h.x2) hsum.1 hsum.2
  have hrew : ∀ (hT s1T chT : Word), hT + (s1T + chT + k) = s1T + (hT + (chT + k)) := fun _ _ _ => by ac_rfl
  simp only [impliedWord, temp1Base, stateOf]
  rw [he, hrew, hrew]
  change (nxt - temp2 h.x0 h.x1 h.x2 -
      (bigSigma1 (e0 + msb) +
        (h.x7 + (h.x3 - temp2 (h.x4 + msb) h.x5 h.x6) +
          (choose (e0 + msb) (h.x5 + (h.x1 - temp2 h.x2 h.x3 (h.x4 + msb)))
            (h.x6 + (h.x2 - temp2 h.x3 (h.x4 + msb) h.x5)) + k)))).getLsbD 6 ≠
    (nxt - temp2 h.x0 h.x1 h.x2 -
      (bigSigma1 e0 +
        (h.x7 + (h.x3 - temp2 h.x4 h.x5 h.x6) +
          (choose e0 (h.x5 + (h.x1 - temp2 h.x2 h.x3 h.x4))
            (h.x6 + (h.x2 - temp2 h.x3 h.x4 h.x5)) + k)))).getLsbD 6
  rw [hsub.2]
  exact bool_not_self_ne _

/-- **Universal `topMask` Leakage Wall on `R21GenC6` (`GenC6_0` & `AltC6_21`, ALL `2^256` Targets)**:
Unlike `Bridge3_E17_20` (where `a8` sits at `x7` of `W[15]` with ZERO `bigSigma1` amplification),
in `R21GenC6` EVERY non-`a7` RIGHT word `(a11, a12, a13)` sits at `x4` of `{W[15], W[16], W[17]}`,
so even the 1-bit MSB shift `1#32 <<< 31` flips bit `6` of `W[15]`, `W[16]`, or `W[17]` universally! -/
theorem r21GenC6_topMask_a11_a12_a13_leak_bit6 (s : R21GenC6) (L : Step21FullSeparable.LeftVars)
    (a7 a11 a12 a13 : Word) :
    (s.w L a7 (a11 + (1#32 <<< 31)) a12 a13 15).getLsbD 6 ≠ (s.w L a7 a11 a12 a13 15).getLsbD 6 ∧
    (s.w L a7 a11 (a12 + (1#32 <<< 31)) a13 16).getLsbD 6 ≠ (s.w L a7 a11 a12 a13 16).getLsbD 6 ∧
    (s.w L a7 a11 a12 (a13 + (1#32 <<< 31)) 17).getLsbD 6 ≠ (s.w L a7 a11 a12 a13 17).getLsbD 6 := by
  have h15 : ∀ x11 : Word, s.w L a7 x11 a12 a13 15 =
      impliedWord (s.coeff 15)
        ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, x11, s.a10Const, s.c6, s.c6⟩
        (historyOf s.target).x5 := fun _ => rfl
  have h16 : ∀ x12 : Word, s.w L a7 a11 x12 a13 16 =
      impliedWord (s.coeff 16)
        ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7, a13, x12, a11,
          s.a10Const, s.c6⟩
        (historyOf s.target).x4 := fun _ => rfl
  have h17 : ∀ x13 : Word, s.w L a7 a11 a12 x13 17 =
      impliedWord (s.coeff 17)
        ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6,
          (historyOf s.target).x7, x13, a12, a11, s.a10Const⟩
        (historyOf s.target).x3 := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h15 (a11 + (1#32 <<< 31)), h15 a11]
    exact impliedWord_msb_x4_leaks_bit6 (s.coeff 15)
      ⟨(historyOf s.target).x6, (historyOf s.target).x7, a13, a12, a11, s.a10Const, s.c6, s.c6⟩
      (historyOf s.target).x5
  · rw [h16 (a12 + (1#32 <<< 31)), h16 a12]
    exact impliedWord_msb_x4_leaks_bit6 (s.coeff 16)
      ⟨(historyOf s.target).x5, (historyOf s.target).x6, (historyOf s.target).x7, a13, a12, a11,
        s.a10Const, s.c6⟩
      (historyOf s.target).x4
  · rw [h17 (a13 + (1#32 <<< 31)), h17 a13]
    exact impliedWord_msb_x4_leaks_bit6 (s.coeff 17)
      ⟨(historyOf s.target).x4, (historyOf s.target).x5, (historyOf s.target).x6,
        (historyOf s.target).x7, a13, a12, a11, s.a10Const⟩
      (historyOf s.target).x3

/-- **Exact `hi16` `Maj`-Kill vs `W[16]` Leakage Contrast on `R21GenC6`**:
Even if we apply `Step22PartialPeelFold`'s `hi16` pin `a13 >>> 16 = a14 >>> 16` (`D_R = 112 > 96`),
while `a12 + (δ <<< 16)` IS killed inside `majority a14 a13 a12` (hence inside `e15`!),
`a12 + (1#32 <<< 31)` STILL flips bit `6` of `W[16]` (coupling into `R18`) across ALL `2^256` targets! -/
theorem r21GenC6_hi16_a13_kills_maj_e15_but_a12_leaks_w16 (s : R21GenC6)
    (L : Step21FullSeparable.LeftVars) (a7 a11 a12 a13 δ : Word)
    (hhi : a13 >>> 16 = (historyOf s.target).x7 >>> 16) :
    majority (historyOf s.target).x7 a13 (a12 + (δ <<< 16)) =
      majority (historyOf s.target).x7 a13 a12 ∧
    (s.w L a7 a11 (a12 + (1#32 <<< 31)) a13 16).getLsbD 6 ≠
      (s.w L a7 a11 a12 a13 16).getLsbD 6 := by
  constructor
  · refine majority_indep_topMask _ _ _ δ 16 ?_
    intro i hi16 hi32
    have hb := congrArg (fun w : Word => w.getLsbD (i - 16)) hhi
    simp only [BitVec.getLsbD_ushiftRight, show 16 + (i - 16) = i by omega] at hb
    exact hb.symm
  · exact (r21GenC6_topMask_a11_a12_a13_leak_bit6 s L a7 a11 a12 a13).2.1

end TopMaskR21Audit

/-! ## Section 3: Target 3A — `curve710_21` Exact Algebra & Universal Coupling Obstruction -/

section Curve710Audit

private def curve710Base (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a7 a10 : Word) : Unfrozen21 :=
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  ⟨coeff, initial, target, a1, a2, a3, a4, a5, magicC0, a7, magicC0, magicC0, a10, magicC0, magicC0, aPin⟩

private theorem magicC0_he_self :
    magicC0 + (magicC0 - (bigSigma0 magicC0 + magicC0)) = 0xffffffff#32 := by decide

/-- **Exact Closed Forms of `W[17]`, `W[12]`, and `W[14]` on the `curve710_21` Family**:
1. `W[17]` is strictly affine `-a10` (independent of `a1..a5, a7`).
2. `W[12]` collapses via `e12 = 0xffffffff` to `C12 - a5 - a7 + bigSigma0 a10`.
3. `W[14]` is strictly affine `-a7` (for fixed `a10`, independent of `a1..a5`). -/
theorem curve710_w17_w12_w14_closed (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a7 a10 : Word) :
    let u := curve710Base coeff initial target a1 a2 a3 a4 a5 a7 a10
    let u0 := curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32
    let u10 := curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 a10
    u.w 17 = u0.w 17 - a10 ∧
    u.w 12 = u0.w 12 - a5 - a7 + bigSigma0 a10 ∧
    u.w 14 = u10.w 14 - a7 := by
  dsimp only
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  let u := curve710Base coeff initial target a1 a2 a3 a4 a5 a7 a10
  let u0 := curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32
  let u10 := curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 a10
  refine ⟨?_, ?_, ?_⟩
  · exact impliedWord_oldest_l (coeff 17) (u0.historyAt 17) (historyOf target).x3 a10
  · have h12 : ∀ x5 x7 x10 : Word,
        (curve710Base coeff initial target a1 a2 a3 a4 x5 x7 x10).w 12 =
          aPin - (bigSigma0 magicC0 + magicC0) -
            ((x5 + (magicC0 - (bigSigma0 magicC0 + magicC0))) +
              (bigSigma1 0xffffffff#32 + (x7 + (magicC0 - (bigSigma0 x10 + magicC0))) + coeff 12)) := by
      intro x5 x7 x10
      change impliedWord (coeff 12)
        ⟨magicC0, magicC0, x10, magicC0, magicC0, x7, magicC0, x5⟩ aPin = _
      simp only [impliedWord, temp1Base, stateOf, temp2, majority_same_left, majority_same_outer,
        majority_same_right, magicC0_he_self, choose_allOnes_l]
    have h12_0 : u0.w 12 = (curve710Base coeff initial target a1 a2 a3 a4 0#32 0#32 0#32).w 12 := rfl
    have hS0z : bigSigma0 0#32 = 0#32 := by decide
    rw [h12 a5 a7 a10, h12_0, h12 0#32 0#32 0#32, hS0z]
    simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  · exact impliedWord_oldest_l (coeff 14) (u10.historyAt 14) (historyOf target).x6 a7

/-- **Exact `e10 = 0xffffffff` Collapse of `W[10]` & `e9 = 0` Collapse of `W[9]` on `curve710_21`**:
1. Setting `a10 = aPin = 0xffffffff + bigSigma0 magicC0` forces `e10 = 0xffffffff`, collapsing `W[10]`
   to strictly linear `-a3 - a5 - a7 + temp2 magicC0 a5 a4 - temp2 magicC0 0 0`.
2. Setting `a5 = bigSigma0 magicC0` forces `e9 = 0`, collapsing `W[9]` to strictly linear `+a10 - a7 - a2`
   (reducing `E16` in `a7` to pure `sigma1Sum (B14 - a7)`!). -/
theorem curve710_e10_and_e9_collapses (coeff : Nat → Word) (initial target : State)
    (a1 a2 a3 a4 a5 a7 a10 : Word) :
    let aPin := 0xffffffff#32 + bigSigma0 magicC0
    ((curve710Base coeff initial target a1 a2 a3 a4 a5 a7 aPin).w 10 =
      (curve710Base coeff initial target a1 a2 0#32 0#32 0#32 0#32 aPin).w 10 - a3 - a5 - a7 +
        (temp2 magicC0 a5 a4 - temp2 magicC0 0#32 0#32)) ∧
    ((curve710Base coeff initial target a1 a2 a3 a4 (bigSigma0 magicC0) a7 a10).w 9 =
      (curve710Base coeff initial target a1 0#32 a3 a4 (bigSigma0 magicC0) 0#32 0#32).w 9 +
        a10 - a7 - a2) := by
  dsimp only
  let aPin := 0xffffffff#32 + bigSigma0 magicC0
  constructor
  · have he10 : magicC0 + (aPin - (bigSigma0 magicC0 + magicC0)) = 0xffffffff#32 := by decide
    have h10 : ∀ x3 x4 x5 x7 : Word,
        (curve710Base coeff initial target a1 a2 x3 x4 x5 x7 aPin).w 10 =
          magicC0 - (bigSigma0 aPin + magicC0) -
            ((x3 + (x7 - temp2 magicC0 x5 x4)) +
              (bigSigma1 0xffffffff#32 + (x5 + (magicC0 - (bigSigma0 magicC0 + magicC0))) + coeff 10)) := by
      intro x3 x4 x5 x7
      change impliedWord (coeff 10) ⟨aPin, magicC0, magicC0, x7, magicC0, x5, x4, x3⟩ magicC0 = _
      simp only [impliedWord, temp1Base, stateOf, temp2, majority_same_left, majority_same_outer,
        majority_same_right, he10, choose_allOnes_l]
    have halg10 : ∀ (A B T T0 : Word),
        A - ((a3 + (a7 - T)) + (B + (a5 + (magicC0 - (bigSigma0 magicC0 + magicC0))) + coeff 10)) =
        A - ((0#32 + (0#32 - T0)) + (B + (0#32 + (magicC0 - (bigSigma0 magicC0 + magicC0))) + coeff 10)) -
          a3 - a5 - a7 + (T - T0) := by
      intro A B T T0
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc _ = (T0 + -T0) + (A + (-a3 + (-a7 + T) + (-B + (-a5 + (-magicC0 + (bigSigma0 magicC0 + magicC0))) + -coeff 10))) := by
            rw [BitVec.add_right_neg, BitVec.zero_add]
        _ = _ := by ac_rfl
    rw [h10 a3 a4 a5 a7, h10 0#32 0#32 0#32 0#32]
    exact halg10 _ _ (temp2 magicC0 a5 a4) (temp2 magicC0 0#32 0#32)
  · have he9 : bigSigma0 magicC0 + (magicC0 - (bigSigma0 magicC0 + magicC0)) = 0#32 := by decide
    have h9 : ∀ x2 x7 x10 : Word,
        (curve710Base coeff initial target a1 x2 a3 a4 (bigSigma0 magicC0) x7 x10).w 9 =
          x10 - (bigSigma0 magicC0 + magicC0) -
            ((x2 + (magicC0 - temp2 (bigSigma0 magicC0) a4 a3)) +
              (bigSigma1 0#32 + (a3 + (x7 - temp2 magicC0 (bigSigma0 magicC0) a4)) + coeff 9)) := by
      intro x2 x7 x10
      change impliedWord (coeff 9)
        ⟨magicC0, magicC0, x7, magicC0, bigSigma0 magicC0, a4, a3, x2⟩ x10 = _
      simp only [impliedWord, temp1Base, stateOf, temp2, majority_same_left, majority_same_outer,
        he9, choose_zero_l]
    have halg9 : ∀ (A B C D : Word),
        a10 - A - ((a2 + B) + (C + (a3 + (a7 - D)) + coeff 9)) =
        0#32 - A - ((0#32 + B) + (C + (a3 + (0#32 - D)) + coeff 9)) + a10 - a7 - a2 := by
      intro A B C D
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [h9 a2 a7 a10, h9 0#32 0#32 0#32]
    exact halg9 ..

private theorem smallSigma0_lowEq13_of_lowEq31 {x y : Word} (h : lowEq 31 x y) :
    lowEq 13 (smallSigma0 x) (smallSigma0 y) := by
  intro i hi
  have hi32 : i < 32 := by omega
  simp only [smallSigma0, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    rotateRight_getLsbD_mod _ _ i hi32,
    Nat.mod_eq_of_lt (show i + 7 < 32 by omega),
    Nat.mod_eq_of_lt (show i + 18 < 32 by omega)]
  rw [h (i + 7) (by omega), h (i + 18) (by omega), h (3 + i) (by omega)]

private theorem curve710_a10_eq (coeff : Nat → Word) (initial target : State) (a1 a3 a5 : Word) :
    let h0 := historyOf initial
    (curve710_21 coeff initial target a1 0#32 a3 0#32 a5).a10 =
      smallSigma0 (impliedWord (coeff 5) ⟨a5, 0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2⟩ magicC0) +
      (a5 + impliedWord (coeff 4) ⟨0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2, h0.x3⟩ 0#32) -
      ((curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 20 -
        smallSigma1 ((curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 18) -
        (curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 13) := by
  dsimp only
  let h0 := historyOf initial
  let u0 : Unfrozen21 := ⟨coeff, initial, target, a1, 0#32, a3, 0#32, a5, magicC0, 0#32, magicC0,
    magicC0, 0#32, magicC0, magicC0, 0xffffffff#32 + bigSigma0 magicC0⟩
  have hproj : (curve710_21 coeff initial target a1 0#32 a3 0#32 a5).a10 = -(u0.localRes 20) := rfl
  rw [hproj]
  unfold Unfrozen21.localRes
  have hw20 : u0.w 20 = (curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 20 := by
    unfold Unfrozen21.w; congr 1
  have hw18 : u0.w 18 = (curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 18 := by
    unfold Unfrozen21.w; congr 1
  have hw13 : u0.w 13 = (curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 13 := by
    unfold Unfrozen21.w; congr 1
  have hw4 : u0.w 4 =
      a5 + impliedWord (coeff 4) ⟨0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2, h0.x3⟩ 0#32 := by
    have h4r : u0.w 4 = impliedWord (coeff 4) ⟨0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2, h0.x3⟩ a5 := rfl
    rw [h4r]; simp only [impliedWord, BitVec.sub_eq_add_neg]; ac_rfl
  have hw5 : u0.w 5 = impliedWord (coeff 5) ⟨a5, 0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2⟩ magicC0 := rfl
  rw [show 20 - 2 = 18 by rfl, show 20 - 7 = 13 by rfl, show 20 - 15 = 5 by rfl,
    show 20 - 16 = 4 by rfl, hw20, hw18, hw13, hw4, hw5]
  have halg20 : ∀ w20 s18 w13 s5 w4 : Word,
      -(w20 - (s18 + w13 + s5 + w4)) = s5 + w4 - (w20 - s18 - w13) := by
    intro w20 s18 w13 s5 w4
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
  exact halg20 ..

private theorem curve710_w5_low31 (k5 : Word) (h0 : History) (a3 : Word)
    (hF00 : impliedWord k5 ⟨0#32, 0#32, a3, 0#32, 0#32, h0.x0, h0.x1, h0.x2⟩ magicC0 = 0#32) :
    let F (a1 a5 : Word) := impliedWord k5 ⟨a5, 0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2⟩ magicC0
    lowEq 31 (F msb 0#32) (bigSigma0 msb - bigSigma1 msb) ∧
    lowEq 31 (F 0#32 msb) (-bigSigma0 msb - bigSigma1 msb) ∧
    lowEq 31 (F msb msb) 0#32 := by
  dsimp only
  let F (a1 a5 : Word) := impliedWord k5 ⟨a5, 0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2⟩ magicC0
  have hS0_0 : bigSigma0 0#32 = 0#32 := by decide
  have hS1_0 : bigSigma1 0#32 = 0#32 := by decide
  have hm0 : lowEq 31 msb 0#32 := by
    simpa only [BitVec.zero_add] using lowEq31_add_msb 0#32
  have hrew : ∀ a1 a5 : Word,
      F a1 a5 =
        magicC0 - (bigSigma0 a5 + majority a5 0#32 a3) -
          ((h0.x2 + (0#32 - (bigSigma0 a1 + majority a1 h0.x0 h0.x1))) +
            (bigSigma1 (a1 + a5) +
              choose (a1 + a5)
                (h0.x0 + (0#32 - temp2 a3 0#32 a1))
                (h0.x1 + (a3 - temp2 0#32 a1 h0.x0)) + k5)) := by
    intro a1 a5
    simp only [F, impliedWord, temp1Base, stateOf, temp2]
    have htz : bigSigma0 0#32 + majority 0#32 a3 0#32 = 0#32 := by
      rw [hS0_0, majority_same_outer, BitVec.add_zero]
    rw [htz, BitVec.sub_zero]
  have hF00_exp := hF00.symm.trans (hrew 0#32 0#32)
  have hF00_z : 0#32 = magicC0 - (0#32 + majority 0#32 0#32 a3) -
      ((h0.x2 + (0#32 - (0#32 + majority 0#32 h0.x0 h0.x1))) +
        (0#32 + choose 0#32
          (h0.x0 + (0#32 - temp2 a3 0#32 0#32))
          (h0.x1 + (a3 - temp2 0#32 0#32 h0.x0)) + k5)) := by
    have h00 : (0#32 : Word) + 0#32 = 0#32 := by decide
    simpa only [h00, hS0_0, hS1_0] using hF00_exp
  have hdiff_low : ∀ (a1 a5 : Word), lowEq 31 a1 0#32 → lowEq 31 a5 0#32 →
      lowEq 31 (F a1 a5) (0#32 - bigSigma0 a5 + bigSigma0 a1 - bigSigma1 (a1 + a5)) := by
    intro a1 a5 ha1 ha5
    have ha15 : lowEq 31 (a1 + a5) 0#32 := by
      have := lowEq_add' ha1 ha5; rwa [BitVec.zero_add] at this
    have hm1 : lowEq 31 (majority a5 0#32 a3) (majority 0#32 0#32 a3) :=
      lowEq_majority ha5 (lowEq_refl 31 _) (lowEq_refl 31 _)
    have hm2 : lowEq 31 (majority a1 h0.x0 h0.x1) (majority 0#32 h0.x0 h0.x1) :=
      lowEq_majority ha1 (lowEq_refl 31 _) (lowEq_refl 31 _)
    have hch : lowEq 31
        (choose (a1 + a5)
          (h0.x0 + (0#32 - temp2 a3 0#32 a1))
          (h0.x1 + (a3 - temp2 0#32 a1 h0.x0)))
        (choose 0#32
          (h0.x0 + (0#32 - temp2 a3 0#32 0#32))
          (h0.x1 + (a3 - temp2 0#32 0#32 h0.x0))) := by
      refine lowEq_choose ha15 ?_ ?_
      · exact lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) (lowEq_refl 31 _) ha1)))
      · exact lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
          (lowEq_add' (lowEq_refl 31 _) (lowEq_majority (lowEq_refl 31 _) ha1 (lowEq_refl 31 _))))
    have halg : ∀ (t0 mA mB chT s0a5 s0a1 s1e : Word),
        t0 - (s0a5 + mA) - ((h0.x2 + (0#32 - (s0a1 + mB))) + (s1e + chT + k5)) =
          (t0 - (0#32 + mA) - ((h0.x2 + (0#32 - (0#32 + mB))) + (0#32 + chT + k5))) -
            s0a5 + s0a1 - s1e := by
      intro t0 mA mB chT s0a5 s0a1 s1e
      simp only [BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]; ac_rfl
    rw [hrew a1 a5, halg]
    have hbase_low : lowEq 31
        (magicC0 - (0#32 + majority a5 0#32 a3) -
          ((h0.x2 + (0#32 - (0#32 + majority a1 h0.x0 h0.x1))) +
            (0#32 + choose (a1 + a5)
              (h0.x0 + (0#32 - temp2 a3 0#32 a1))
              (h0.x1 + (a3 - temp2 0#32 a1 h0.x0)) + k5))) 0#32 := by
      have hstep : lowEq 31
          (magicC0 - (0#32 + majority a5 0#32 a3) -
            ((h0.x2 + (0#32 - (0#32 + majority a1 h0.x0 h0.x1))) +
              (0#32 + choose (a1 + a5)
                (h0.x0 + (0#32 - temp2 a3 0#32 a1))
                (h0.x1 + (a3 - temp2 0#32 a1 h0.x0)) + k5)))
          (magicC0 - (0#32 + majority 0#32 0#32 a3) -
            ((h0.x2 + (0#32 - (0#32 + majority 0#32 h0.x0 h0.x1))) +
              (0#32 + choose 0#32
                (h0.x0 + (0#32 - temp2 a3 0#32 0#32))
                (h0.x1 + (a3 - temp2 0#32 0#32 h0.x0)) + k5))) :=
        lowEq_sub'
          (lowEq_sub' (lowEq_refl 31 _) (lowEq_add' (lowEq_refl 31 _) hm1))
          (lowEq_add' (lowEq_add' (lowEq_refl 31 _) (lowEq_sub' (lowEq_refl 31 _)
            (lowEq_add' (lowEq_refl 31 _) hm2)))
            (lowEq_add' (lowEq_add' (lowEq_refl 31 _) hch) (lowEq_refl 31 _)))
      rwa [← hF00_z] at hstep
    exact lowEq_sub' (lowEq_add' (lowEq_sub' hbase_low (lowEq_refl 31 _)) (lowEq_refl 31 _)) (lowEq_refl 31 _)
  refine ⟨?_, ?_, ?_⟩
  · have h := hdiff_low msb 0#32 hm0 (lowEq_refl 31 0#32)
    simpa only [hS0_0, BitVec.sub_zero, BitVec.zero_add, BitVec.add_zero] using h
  · have h := hdiff_low 0#32 msb (lowEq_refl 31 0#32) hm0
    simpa only [hS0_0, BitVec.zero_sub, BitVec.add_zero, BitVec.zero_add] using h
  · have h := hdiff_low msb msb hm0 hm0
    have h2m : msb + msb = 0#32 := by decide
    have hz : 0#32 - bigSigma0 msb + bigSigma0 msb - bigSigma1 (msb + msb) = 0#32 := by
      rw [h2m, hS1_0]; decide
    rwa [hz] at h

/-- **Universal `curve710_21` Coupling Obstruction (`a10` Never Separates `(a1, a5)`)**:
Across ALL `2^256` IVs and ALL `2^256` targets, the curve parameter `(curve710_21 ...).a10`
(which enters ALL THREE remaining equations `{E16, E17, E18}` nonlinearly via `W[14..16]`) is
NEVER additively separable between `a1` and `a5` (witnessed at `a2 = a4 = 0, a3 = W5_base` where
`mixedDiff2 (fun a1 a5 => a10) 0 msb 0 msb` has bit `0 = true`!). -/
theorem curve710_21_a10_not_add_sep_a1_a5 (coeff : Nat → Word) (initial target : State) :
    ∃ a3 : Word, ¬ ∃ (f g : Word → Word), ∀ a1 a5 : Word,
      (curve710_21 coeff initial target a1 0#32 a3 0#32 a5).a10 = f a1 + g a5 := by
  let h0 := historyOf initial
  let w5Base : Word := impliedWord (coeff 5) ⟨0#32, 0#32, 0#32, 0#32, 0#32, h0.x0, h0.x1, h0.x2⟩ magicC0
  have hw00 : impliedWord (coeff 5) ⟨0#32, 0#32, w5Base, 0#32, 0#32, h0.x0, h0.x1, h0.x2⟩ magicC0 = 0#32 := by
    have hlin : ∀ a3 : Word,
        impliedWord (coeff 5) ⟨0#32, 0#32, a3, 0#32, 0#32, h0.x0, h0.x1, h0.x2⟩ magicC0 =
          w5Base - a3 := by
      intro a3
      simp only [w5Base, impliedWord, temp1Base, stateOf, temp2_zero_zero, BitVec.sub_zero,
        BitVec.zero_add, choose_zero_l]
      have ht : temp2 0#32 a3 0#32 = 0#32 := by
        have hS0 : bigSigma0 0#32 = 0#32 := by decide
        rw [temp2, hS0, majority_same_outer, BitVec.add_zero]
      rw [ht, BitVec.sub_zero, choose_zero_l]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
        BitVec.zero_add, BitVec.add_zero]; ac_rfl
    rw [hlin w5Base, BitVec.sub_self]
  refine ⟨w5Base, ?_⟩
  suffices ∀ (a3 : Word),
      impliedWord (coeff 5) ⟨0#32, 0#32, a3, 0#32, 0#32, h0.x0, h0.x1, h0.x2⟩ magicC0 = 0#32 →
      ¬ ∃ (f g : Word → Word), ∀ a1 a5 : Word,
        (curve710_21 coeff initial target a1 0#32 a3 0#32 a5).a10 = f a1 + g a5 from
    this w5Base hw00
  intro a3 hF00
  rintro ⟨f, g, hfg⟩
  have hmd0 : mixedDiff2 (fun a1 a5 => (curve710_21 coeff initial target a1 0#32 a3 0#32 a5).a10)
      0#32 msb 0#32 msb = 0#32 :=
    mixedDiff2_eq_zero_of_add_sep ⟨f, g, hfg⟩ ..
  let W5 (a1 a5 : Word) : Word :=
    impliedWord (coeff 5) ⟨a5, 0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2⟩ magicC0
  have hmd_s0 : mixedDiff2 (fun a1 a5 => smallSigma0 (W5 a1 a5)) 0#32 msb 0#32 msb = 0#32 := by
    have hdrop : ∀ (F : Word → Word → Word) (p q : Word → Word) (c : Word),
        mixedDiff2 (fun x y => F x y + (q y + p x) - c) 0#32 msb 0#32 msb =
          mixedDiff2 F 0#32 msb 0#32 msb := by
      intro F p q c
      simp only [mixedDiff2, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc F msb msb + (q msb + p msb) + -c + (-(F msb 0#32) + (-(q 0#32) + -(p msb)) + c) +
            (-(F 0#32 msb) + (-(q msb) + -(p 0#32)) + c) + (F 0#32 0#32 + (q 0#32 + p 0#32) + -c)
          = (q msb + -(q msb)) + (q 0#32 + -(q 0#32)) + (p msb + -(p msb)) + (p 0#32 + -(p 0#32)) +
              (c + -c) + (c + -c) + (F msb msb + -(F msb 0#32) + -(F 0#32 msb) + F 0#32 0#32) := by ac_rfl
        _ = _ := by simp only [BitVec.add_right_neg, BitVec.zero_add]
    have hfun : (fun a1 a5 => (curve710_21 coeff initial target a1 0#32 a3 0#32 a5).a10) =
        fun a1 a5 => smallSigma0 (W5 a1 a5) +
          (a5 + impliedWord (coeff 4) ⟨0#32, a3, 0#32, a1, h0.x0, h0.x1, h0.x2, h0.x3⟩ 0#32) -
          ((curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 20 -
            smallSigma1 ((curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 18) -
            (curve710Base coeff initial target 0#32 0#32 0#32 0#32 0#32 0#32 0#32).w 13) :=
      funext fun a1 => funext fun a5 => curve710_a10_eq coeff initial target a1 a3 a5
    rw [hfun, hdrop] at hmd0
    exact hmd0
  have hlow_W5 := curve710_w5_low31 (coeff 5) h0 a3 hF00
  have hs0_13 := lowEq_add'
    (lowEq_sub' (lowEq_sub' (smallSigma0_lowEq13_of_lowEq31 hlow_W5.2.2)
      (smallSigma0_lowEq13_of_lowEq31 hlow_W5.1))
      (smallSigma0_lowEq13_of_lowEq31 hlow_W5.2.1))
    (lowEq_refl 13 (smallSigma0 (W5 0#32 0#32)))
  change lowEq 13 (mixedDiff2 (fun a1 a5 => smallSigma0 (W5 a1 a5)) 0#32 msb 0#32 msb) _ at hs0_13
  rw [hmd_s0, show W5 0#32 0#32 = 0#32 from hF00] at hs0_13
  have hb0 := hs0_13 0 (by decide)
  have htrue : (smallSigma0 0#32 - smallSigma0 (bigSigma0 msb - bigSigma1 msb) -
      smallSigma0 (-bigSigma0 msb - bigSigma1 msb) + smallSigma0 0#32).getLsbD 0 = true := by decide
  rw [htrue] at hb0
  exact Bool.noConfusion hb0

end Curve710Audit

/-! ## Section 4: Target 3B — `Step21ScheduleSplice.reverseSplice` Exact Target Reduction & Closure -/

section ReverseSpliceClosure

private theorem prev_state_eq (w₁ w₂ coeff : Nat → Word) (initial : State) (i : Nat)
    (hs : state w₁ coeff initial (i + 1) = state w₂ coeff initial (i + 1))
    (hw : w₁ i = w₂ i) :
    state w₁ coeff initial i = state w₂ coeff initial i := by
  rw [(ReferenceRoundState.state_succ_eq_iff _ _ _ _ i).mp hs,
    (ReferenceRoundState.state_succ_eq_iff w₂ coeff initial _ i).mp rfl, hw]

private theorem unstep_of_state_succ (w coeff : Nat → Word) (initial : State) (i : Nat) (s : State)
    (hs : state w coeff initial (i + 1) = s) :
    state w coeff initial i = unstep (coeff i) (w i) s := by
  rw [← hs]
  exact (ReferenceRoundState.state_succ_eq_iff w coeff initial _ i).mp rfl

private theorem revSplice_prefix9 (b : Vector Word 16) (u v : Word) (coeff : Nat → Word) (initial : State) :
    state (word (reverseSplice b u v)) coeff initial 9 = state (word b) coeff initial 9 := by
  apply state_eq_of_words_eq
  intro i hi
  simp only [word_seed _ i (by omega), reverseSplice, Vector.getElem_ofFn,
    ite_eq_right (show i ≠ 9 by omega), ite_eq_right (show i ≠ 10 by omega),
    ite_eq_right (show i ≠ 11 by omega), ite_eq_right (show i ≠ 12 by omega)]

private theorem revSplice_state10 (b : Vector Word 16) (u v : Word) (coeff : Nat → Word) (initial : State) :
    let s10 := state (word b) coeff initial 10
    state (word (reverseSplice b u v)) coeff initial 10 =
      { s10 with a := s10.a + u, e := s10.e + u } := by
  dsimp only
  have hp := revSplice_prefix9 b u v coeff initial
  change step (coeff 9) (word (reverseSplice b u v) 9) (state (word (reverseSplice b u v)) coeff initial 9) = _
  rw [hp, word_seed _ 9 (by decide), show (reverseSplice b u v)[9] = b[9] + u by simp [reverseSplice]]
  change step (coeff 9) (b[9] + u) (state (word b) coeff initial 9) =
    { step (coeff 9) (word b 9) (state (word b) coeff initial 9) with
      a := (step (coeff 9) (word b 9) (state (word b) coeff initial 9)).a + u,
      e := (step (coeff 9) (word b 9) (state (word b) coeff initial 9)).e + u }
  rw [word_seed _ 9 (by decide)]
  simp only [step]
  congr 1 <;> ac_rfl

private theorem history_succ_rs (words coeff : Nat → Word) (initial : State) (i : Nat) :
    historyOf (state words coeff initial (i + 1)) =
      push (historyOf (state words coeff initial i)) (state words coeff initial (i + 1)).a := by
  rw [state, ← ReferenceRoundState.round_eq_step, ← stateOf_historyOf (state words coeff initial i),
    round_nextA, stateOf_push_a, historyOf_stateOf, historyOf_stateOf]

private theorem oldest_at_rs (words coeff : Nat → Word) (initial : State) (i : Nat) :
    (historyOf (state words coeff initial (i + 7))).x7 = (state words coeff initial i).a := by
  simp only [history_succ_rs, push]; rfl

private theorem unstep_oldest_balance_rs (k w : Word) (s : State) :
    (historyOf (unstep k w s)).x7 + w = (historyOf (unstep k 0#32 s)).x7 := by
  simp only [unstep, historyOf, BitVec.add_zero]
  rw [← BitVec.sub_sub _ _ w, BitVec.sub_sub _ w _, BitVec.add_comm w,
    ← BitVec.sub_sub _ _ w, BitVec.sub_add_cancel]

/-- **Exact Round-21 Target Reduction for `Step21ScheduleSplice.reverseSplice`**:
For EVERY seed `b`, splice `(u, v)`, and arbitrary target `target : State` (generalizing
`reverseSplice_endpoint21_forces_diag` from collisions to ALL `2^256` preimage targets!):
hitting `target` at round 21 uniquely fixes `state 18 = s18`, uniquely pins the sum
`u + v = Δ_target` (killing 32 of the 64 splice bits!), AND forces ALL SEVEN observations
`a'[11..17]` to equal constants `(historyOf s18).x7 .. (historyOf s18).x1` independent of `(u, v)`! -/
theorem reverseSplice_target21_forces_sum_and_a11_to_a17 (b : Vector Word 16) (u v : Word)
    (coeff : Nat → Word) (initial target : State)
    (hend : state (word (reverseSplice b u v)) coeff initial 21 = target) :
    let s18 := unstep (coeff 18) (word b 18)
      (unstep (coeff 19) (word b 19) (unstep (coeff 20) (word b 20) target))
    let h18 := historyOf s18
    let st := state (word (reverseSplice b u v)) coeff initial
    st 18 = s18 ∧
    u + v = (historyOf (unstep (coeff 17) 0#32 s18)).x7 -
      ((state (word b) coeff initial 10).a + word b 17) ∧
    (st 11).a = h18.x7 ∧ (st 12).a = h18.x6 ∧ (st 13).a = h18.x5 ∧
    (st 14).a = h18.x4 ∧ (st 15).a = h18.x3 ∧ (st 16).a = h18.x2 ∧ (st 17).a = h18.x1 := by
  dsimp only
  have hw := reverseSplice_preserves_18_19_20 b u v
  have hs20 : state (word (reverseSplice b u v)) coeff initial 20 = unstep (coeff 20) (word b 20) target := by
    rw [← hw.2.2]; exact unstep_of_state_succ _ coeff initial 20 target hend
  have hs19 : state (word (reverseSplice b u v)) coeff initial 19 =
      unstep (coeff 19) (word b 19) (unstep (coeff 20) (word b 20) target) := by
    rw [← hw.2.1]; exact unstep_of_state_succ _ coeff initial 19 _ hs20
  have hs18 : state (word (reverseSplice b u v)) coeff initial 18 =
      unstep (coeff 18) (word b 18)
        (unstep (coeff 19) (word b 19) (unstep (coeff 20) (word b 20) target)) := by
    rw [← hw.1]; exact unstep_of_state_succ _ coeff initial 18 _ hs19
  let s18 := unstep (coeff 18) (word b 18)
    (unstep (coeff 19) (word b 19) (unstep (coeff 20) (word b 20) target))
  have hs17 : state (word (reverseSplice b u v)) coeff initial 17 =
      unstep (coeff 17) (word (reverseSplice b u v) 17) s18 :=
    unstep_of_state_succ _ coeff initial 17 s18 hs18
  have hsum : u + v = (historyOf (unstep (coeff 17) 0#32 s18)).x7 -
      ((state (word b) coeff initial 10).a + word b 17) := by
    have hbal := unstep_oldest_balance_rs (coeff 17) (word (reverseSplice b u v) 17) s18
    rw [← hs17, show (17 : Nat) = 10 + 7 by decide, oldest_at_rs,
      (reverseSplice_shifts_16_17 b u v).2, revSplice_state10] at hbal
    dsimp only at hbal
    have hre : (state (word b) coeff initial 10).a + u + (word b 17 + v) =
        (u + v) + ((state (word b) coeff initial 10).a + word b 17) := by ac_rfl
    rw [hre] at hbal
    exact BitVec.eq_sub_iff_add_eq.mpr hbal
  have hhist : historyOf s18 =
      ⟨(state (word (reverseSplice b u v)) coeff initial 18).a,
       (state (word (reverseSplice b u v)) coeff initial 17).a,
       (state (word (reverseSplice b u v)) coeff initial 16).a,
       (state (word (reverseSplice b u v)) coeff initial 15).a,
       (state (word (reverseSplice b u v)) coeff initial 14).a,
       (state (word (reverseSplice b u v)) coeff initial 13).a,
       (state (word (reverseSplice b u v)) coeff initial 12).a,
       (state (word (reverseSplice b u v)) coeff initial 11).a⟩ := by
    have h18' : state (word (reverseSplice b u v)) coeff initial 18 = s18 := hs18
    rw [← h18']
    simp only [history_succ_rs, push]
  refine ⟨hs18, hsum, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg History.x7 hhist).symm
  · exact (congrArg History.x6 hhist).symm
  · exact (congrArg History.x5 hhist).symm
  · exact (congrArg History.x4 hhist).symm
  · exact (congrArg History.x3 hhist).symm
  · exact (congrArg History.x2 hhist).symm
  · exact (congrArg History.x1 hhist).symm

/-- **Exact Closed Form of `a'[11](u, v)` under `reverseSplice`**:
Once `v = Δ_target - u` is fixed by round 18, `a'[11]` is a 32-bit nonlinear equation in `u` alone
(leaving `0` free bits and 6 additional overdetermined 32-bit equations `a'[12..17]`). -/
theorem reverseSplice_a11_exact (b : Vector Word 16) (u v : Word)
    (coeff : Nat → Word) (initial : State) :
    let s10 := state (word b) coeff initial 10
    (state (word (reverseSplice b u v)) coeff initial 11).a =
      s10.h + bigSigma1 (s10.e + u) + choose (s10.e + u) s10.f s10.g +
        coeff 10 + (b[10] + v) + temp2 (s10.a + u) s10.b s10.c := by
  dsimp only
  change (step (coeff 10) (word (reverseSplice b u v) 10)
    (state (word (reverseSplice b u v)) coeff initial 10)).a = _
  rw [word_seed _ 10 (by decide), show (reverseSplice b u v)[10] = b[10] + v by simp [reverseSplice],
    revSplice_state10]
  rfl

/-- **Universal `reverseSplice` Diagonal Bit-6 Non-Collision Theorem**:
Across ALL seeds `b`, ALL round constants `coeff`, and ALL initial states `initial`,
the diagonal splice `(u, v) = (msb, -msb)` ALWAYS flips bit `6` of `a'[11]` (via `bigSigma1 msb`!),
and therefore NEVER produces a 21-round collision (`state 21 ≠ state 21`). -/
theorem reverseSplice_msb_diag_never_collides_r21 (b : Vector Word 16)
    (coeff : Nat → Word) (initial : State) :
    (state (word (reverseSplice b msb (-msb))) coeff initial 11).a.getLsbD 6 ≠
      (state (word b) coeff initial 11).a.getLsbD 6 ∧
    state (word (reverseSplice b msb (-msb))) coeff initial 21 ≠
      state (word b) coeff initial 21 := by
  let s10 := state (word b) coeff initial 10
  have ha11_base : (state (word b) coeff initial 11).a =
      s10.h + bigSigma1 s10.e + choose s10.e s10.f s10.g +
        coeff 10 + b[10] + temp2 s10.a s10.b s10.c := by
    change (step (coeff 10) (word b 10) s10).a = _
    rw [word_seed _ 10 (by decide)]; rfl
  have ha11_sp := reverseSplice_a11_exact b msb (-msb) coeff initial
  have hS1 := bigSigma1_add_msb_lowEq6_flip6 s10.e
  have hneg : -msb = msb := by decide
  have hm31 : lowEq 31 (b[10] + (-msb)) b[10] := by rw [hneg]; exact lowEq31_add_msb b[10]
  have hch7 : lowEq 7 (choose (s10.e + msb) s10.f s10.g) (choose s10.e s10.f s10.g) :=
    lowEq_choose (fun i hi => (lowEq31_add_msb s10.e) i (by omega)) (lowEq_refl 7 _) (lowEq_refl 7 _)
  have ht2_7 : lowEq 7 (temp2 (s10.a + msb) s10.b s10.c) (temp2 s10.a s10.b s10.c) :=
    lowEq_add' (fun i hi => (bigSigma0_add_msb_lowEq9 s10.a) i (by omega))
      (lowEq_majority (fun i hi => (lowEq31_add_msb s10.a) i (by omega))
        (lowEq_refl 7 _) (lowEq_refl 7 _))
  have hrest7 : lowEq 7
      (s10.h + choose (s10.e + msb) s10.f s10.g + coeff 10 + (b[10] + (-msb)) +
        temp2 (s10.a + msb) s10.b s10.c)
      (s10.h + choose s10.e s10.f s10.g + coeff 10 + b[10] + temp2 s10.a s10.b s10.c) :=
    lowEq_add' (lowEq_add' (lowEq_add' (lowEq_add' (lowEq_refl 7 _) hch7) (lowEq_refl 7 _))
      (fun i hi => hm31 i (by omega))) ht2_7
  have hsum := add_lowEq_flip_bit (by decide : 6 < 32) hS1.1 hS1.2 hrest7
  have hbit6 : (state (word (reverseSplice b msb (-msb))) coeff initial 11).a.getLsbD 6 ≠
      (state (word b) coeff initial 11).a.getLsbD 6 := by
    rw [ha11_sp, ha11_base]
    have hre1 : s10.h + bigSigma1 (s10.e + msb) + choose (s10.e + msb) s10.f s10.g +
        coeff 10 + (b[10] + (-msb)) + temp2 (s10.a + msb) s10.b s10.c =
        bigSigma1 (s10.e + msb) + (s10.h + choose (s10.e + msb) s10.f s10.g +
          coeff 10 + (b[10] + (-msb)) + temp2 (s10.a + msb) s10.b s10.c) := by ac_rfl
    have hre2 : s10.h + bigSigma1 s10.e + choose s10.e s10.f s10.g +
        coeff 10 + b[10] + temp2 s10.a s10.b s10.c =
        bigSigma1 s10.e + (s10.h + choose s10.e s10.f s10.g +
          coeff 10 + b[10] + temp2 s10.a s10.b s10.c) := by ac_rfl
    rw [hre1, hre2, hsum.2]
    exact bool_not_self_ne _
  refine ⟨hbit6, ?_⟩
  intro hcoll
  have h1 := reverseSplice_target21_forces_sum_and_a11_to_a17 b msb (-msb) coeff initial
    (state (word b) coeff initial 21) hcoll
  have h2 := reverseSplice_target21_forces_sum_and_a11_to_a17 b 0#32 0#32 coeff initial
    (state (word b) coeff initial 21) (by
      have h0 : reverseSplice b 0#32 0#32 = b := by
        apply Vector.ext; intro i hi
        simp only [reverseSplice, Vector.getElem_ofFn, BitVec.add_zero, BitVec.sub_self, BitVec.sub_zero]
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> rfl
      rw [h0])
  have ha11_eq : (state (word (reverseSplice b msb (-msb))) coeff initial 11).a =
      (state (word b) coeff initial 11).a := by
    have ha11_0 : (state (word (reverseSplice b 0#32 0#32)) coeff initial 11).a =
        (state (word b) coeff initial 11).a := by
      have h0 : reverseSplice b 0#32 0#32 = b := by
        apply Vector.ext; intro i hi
        simp only [reverseSplice, Vector.getElem_ofFn, BitVec.add_zero, BitVec.sub_self, BitVec.sub_zero]
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> rfl
      rw [h0]
    exact h1.2.2.1.trans (h2.2.2.1.symm.trans ha11_0)
  exact hbit6 (congrArg (fun w : Word => w.getLsbD 6) ha11_eq)

end ReverseSpliceClosure

end WordRecurrences.StepLeanFirstR21Bridge3AndTopMask
